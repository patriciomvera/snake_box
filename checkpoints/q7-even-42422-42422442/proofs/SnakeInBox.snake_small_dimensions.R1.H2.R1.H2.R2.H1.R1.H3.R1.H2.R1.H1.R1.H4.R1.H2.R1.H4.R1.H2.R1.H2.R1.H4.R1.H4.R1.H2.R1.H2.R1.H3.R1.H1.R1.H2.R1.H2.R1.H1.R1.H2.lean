import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s34635 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114783983) (lf 57349) (lf 57349)) (node (lf 127005875298439) (lf 16107044931) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217785703672605851654) (lf 116560447045686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 6124994647185017716744) (lf 1925349) (lf 1925349))) (node (node (lf 22541129293829) (lf 3227941) (lf 22541129293829) (lf 22541129293829)) (node (lf 11745419407) (lf 1144009973803499566) (lf 11745419407) (lf 11745419407)) (node (lf 130305886871693) (lf 7896125284738862252062) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047028777) (lf 7969885230639977381902) (lf 7047028777) (lf 7047028777))) (node (node (lf 86871016292486) (lf 3490139) (lf 86871016292486) (lf 86871016292486)) (node (lf 101717107957927) (lf 14362001424) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 9371954895824997842998) (lf 1761367) (lf 1761367)) (node (lf 69826438094895) (lf 1062963872275464228) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1302683) (lf 86865915133968) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 10603724830) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 1130531059885998102) (lf 2056395) (lf 2056395)) (node (lf 1135041812513980596) (lf 8781695132953935151192) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1335435) (lf 16913400032) (lf 1335435) (lf 1335435)) (node (lf 89464347826474012186542088) (lf 954852741669879836) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 48933166964745) (lf 116561655005256) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852597349) (lf 9002839845076273135624) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3359023) (lf 9597722763) (lf 9597722763)) (node (lf 3557187603) (lf 10939383872) (lf 3557187603) (lf 3557187603)) (node (lf 12322920488879339946054) (lf 139646432968744) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040943787) (lf 1107999867475509268) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161191059) (lf 3211625) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 5234819088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 8265096220299510841420) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129856946281) (lf 1098992669428711462) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10551960982613777399830) (lf 139648916504592) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 13690830888) (lf 8523358271) (lf 8523358271)) (node (lf 15101304989) (lf 828753601303609382) (lf 15101304989) (lf 15101304989)) (lf 135805995245751))) (node (node (node (lf 11074084997) (lf 3211529) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 1134996726899245086) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013061) (lf 16107044942) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443547845) (lf 936839991353720844) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000833945388945089052676) (lf 3473729) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93091568025198314593222676) (lf 1144026466477916236) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309199059) (lf 8855337969871575646252) (lf 16309199059) (lf 16309199059)) (node (lf 110016382146554406048989228) (lf 7969822184643240591382) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108525670533) (lf 3506545) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416630964) (lf 954863182198259728) (lf 12416630964) (lf 12416630964)) (node (lf 5973401673) (lf 1130504670667014152) (lf 5973401673) (lf 5973401673)) (node (lf 1974509) (lf 9002983986652628320312) (lf 1974509) (lf 1974509))) (node (node (lf 319523) (lf 12080930868) (lf 319523) (lf 319523)) (node (lf 175926223028284) (lf 117659287601196) (lf 175926223028284) (lf 175926223028284)) (node (lf 6375989279) (lf 114362363895876) (lf 6375989279) (lf 6375989279)) (lf 7986683961))) (node (node (node (lf 2617434119) (lf 3277077) (lf 2617434119) (lf 2617434119)) (node (lf 15906218125) (lf 810742501865848876) (lf 15906218125) (lf 15906218125)) (node (lf 15772262603) (lf 139654083887216) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 6789140487533087719438) (lf 15638257863) (lf 15638257863))) (node (node (lf 17043571204107) (lf 3457353) (lf 17043571204107) (lf 17043571204107)) (node (lf 9002857885867424759972) (lf 1135024766928781398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530389) (lf 819754093462863924) (lf 119311307530389) (lf 119311307530389)) (node (lf 130307497500845) (lf 6789149506826970382372) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10256777044239291965446) (lf 3473789) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2056381) (lf 100066027552796) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 138002669076492) (lf 761931) (lf 761931)) (node (lf 9224480056519836713138) (lf 1107999870830952518) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 125906229502117) (lf 1335374) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 139649654702126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321425) (lf 138003206504536) (lf 15101321425) (lf 15101321425)) (lf 2056427)))) (node (node (node (node (lf 548871) (lf 17114718399) (lf 548871) (lf 548871)) (node (lf 1035927981061849222) (lf 17046683683) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127007083520135) (lf 138550679928886) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925351) (lf 936838891573641224) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605864921497911300) (lf 3227943) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452239) (lf 954862087988478004) (lf 16040452239) (lf 16040452239)) (node (lf 130306960629957) (lf 94562295316520) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080992019110461640) (lf 972891878251495438) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 783713206178758790) (lf 3408225) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015777091735) (lf 17046683664) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426781003847) (lf 1144037459110920256) (lf 65426781003847) (lf 65426781003847)) (node (lf 132507192090799) (lf 8560262117887677497380) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10478020865789331144716) (lf 4496818192) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107757) (lf 116558836432926) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 1130512369127571492) (lf 6510321749) (lf 6510321749)) (node (lf 2023543) (lf 9076897090125446414440) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 3154468875) (lf 1144003926019784732) (lf 3154468875) (lf 3154468875)) (node (lf 57729259970569) (lf 138551887888456) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 8560172030501967134728) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3375413) (lf 13624270987) (lf 13624270987)) (node (lf 12282388627) (lf 138549404860480) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879339913230) (lf 1080973869248479272) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727060930667) (lf 936838892513165334) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7748434236364146507923) (lf 3244397) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 139646432772112) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 1144031961552699470) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192107241) (lf 936856486981173304) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14966579351) (lf 13087506460) (lf 14966579351) (lf 14966579351)) (node (lf 4228243487) (lf 15033172008) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 1130522264866586662) (lf 16980353229) (lf 16980353229)) (lf 135805189939383))) (node (node (node (lf 13221601413) (lf 3326217) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856059404) (lf 1144001175226966046) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595131529) (lf 123159530176596) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 972891878117277708) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093899) (lf 3178821) (lf 112710479093899) (lf 112710479093899)) (node (lf 99517816152213) (lf 117653516173347) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309182611) (lf 1135001672419491884) (lf 16309182611) (lf 16309182611)) (node (lf 132507057873101) (lf 7305793441184017317910) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 954848892909928580) (lf 3375481) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516157) (lf 918844280247222288) (lf 516157) (lf 516157)) (node (lf 6510288969) (lf 1130512367248523272) (lf 6510288969) (lf 6510288969)) (node (lf 16175145169) (lf 9076897063737167347768) (lf 16175145169) (lf 16175145169))) (node (node (lf 1368227) (lf 12214362166) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 139649520484396) (lf 565315) (lf 565315)) (node (lf 15101321375) (lf 1130531062973005892) (lf 15101321375) (lf 15101321375)) (lf 7047159865))) (node (node (node (lf 10134560903) (lf 3375389) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 918828887084392492) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1134992876326158364) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 7305658328797149446158) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789811215) (lf 3490125) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002857885867424645268) (lf 10469212176) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771141) (lf 1135006070465888308) (lf 134704738771141) (lf 134704738771141)) (node (lf 8855504637150434525356) (lf 8560036937906308562980) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615985488007) (lf 3383707) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466539) (lf 10469621788) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 1130485979371716622) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389566549) (lf 9076843028238220197958) (lf 8389566549) (lf 8389566549))) (node (node (lf 1026919682161262724) (lf 14227767363) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377215173) (lf 112162266251316) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101272273) (lf 138004682899566) (lf 15101272273) (lf 15101272273)) (lf 14020088513050675216444)))) (node (node (node (node (lf 1204357) (lf 17114833121) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 774708756574732316) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 639040) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990891) (lf 6789149491433807593480) (lf 1990891) (lf 1990891))) (node (node (lf 9195012228) (lf 3457321) (lf 9195012228) (lf 9195012228)) (node (lf 16174669997) (lf 918834384642531382) (lf 16174669997) (lf 16174669997)) (node (lf 8117504253868195217548) (lf 900815587817930792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957033582792) (lf 1107999867072856078) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 149534722342920) (lf 3514795) (lf 149534722342920) (lf 149534722342920)) (node (lf 135802102669463) (lf 1134992876326060048) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 1080973869248528456) (lf 119311441748167) (lf 119311441748167)) (node (lf 140203773452463) (lf 936849888703348774) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12684861589) (lf 5235040272) (lf 12684861589) (lf 12684861589)) (node (lf 16980091061) (lf 138549069316126) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 138002669273124) (lf 8389369941) (lf 8389369941)) (lf 8523800663))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 11611234443) (lf 878300893987373086) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125765) (lf 117661435084876) (lf 119310502125765) (lf 119310502125765)) (node (lf 6778560549) (lf 972891877848842248) (lf 6778560549) (lf 6778560549))) (node (node (lf 42332338626571) (lf 3359031) (lf 42332338626571) (lf 42332338626571)) (node (lf 1482805) (lf 954875276826345507) (lf 1482805) (lf 1482805)) (node (lf 132506252353737) (lf 1008918473160097832) (lf 132506252353737) (lf 132506252353737)) (node (lf 68726792478765) (lf 7305658333195195957270) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 46732801187861) (lf 3244399) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543159) (lf 819750793317302288) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571222) (lf 1130481580922486792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175194345) (lf 9076689898154307928120) (lf 16175194345) (lf 16175194345))) (node (node (lf 15100797085) (lf 1335336) (lf 15100797085) (lf 15100797085)) (node (lf 12819292319) (lf 95669054717996) (lf 12819292319) (lf 12819292319)) (node (lf 6510338135) (lf 1130511270958104632) (lf 6510338135) (lf 6510338135)) (lf 1112522164304265398))) (node (node (node (lf 1105927) (lf 3162383) (lf 1105927) (lf 1105927)) (node (lf 15906218155) (lf 112161125400616) (lf 15906218155) (lf 15906218155)) (node (lf 8560262142083443769540) (lf 123159664394326) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986864231) (lf 6789077437138304417806) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552835717) (lf 3293509) (lf 112711552835717) (lf 112711552835717)) (node (lf 103916265447573) (lf 138551552344142) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610181) (lf 819750794927980590) (lf 64327403610181) (lf 64327403610181)) (node (lf 130307900154029) (lf 8560181045397803286550) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 3506553) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 138546787237904) (lf 516147) (lf 516147)) (node (lf 123709622493385) (lf 1130522262853320712) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986896947) (lf 9076689904751377694788) (lf 7986896947) (lf 7986896947))) (node (node (lf 29140078370853) (lf 548928) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 109962840309806) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 138002669551686) (lf 1843297) (lf 1843297)) (lf 1693418338057388088))) (node (node (node (lf 11208351879) (lf 3522845) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852390) (lf 1008900885470511148) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12249052438445024641036) (lf 9372080982320913285148) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9076870068535266164902) (lf 9002758783581515202574) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863536651) (lf 3539279) (lf 43433863536651) (lf 43433863536651)) (node (lf 65424767508503) (lf 11677319184) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330671253) (lf 9298059832039456702516) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856897103) (lf 7969822192339821985828) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 819742003734659206) (lf 3506559) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056363) (lf 131951865233436) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 1130512367651176462) (lf 2056413) (lf 2056413)) (node (lf 139104664576213) (lf 1071975472529522776) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 56628003282983) (lf 14362001475) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412670172896167502018) (lf 123157382692916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843877) (lf 1130531064315183192) (lf 843877) (lf 843877)) (lf 139104664527037)))) (node (node (node (node (lf 1204359) (lf 17047716080) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 918823944650850332) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964805) (lf 16107044928) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990819) (lf 9076545756577952743432) (lf 1990819) (lf 1990819))) (node (node (lf 13422895236) (lf 3391789) (lf 13422895236) (lf 13422895236)) (node (lf 1966254) (lf 1080963977066709046) (lf 1966254) (lf 1966254)) (node (lf 8707854109071898083468) (lf 1144014369366392872) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960235) (lf 936838892378947604) (lf 16040960235) (lf 16040960235))) (node (node (lf 5570207763) (lf 3228003) (lf 5570207763) (lf 5570207763)) (node (lf 135802505322663) (lf 1134993975837704208) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653084887) (lf 8855401035659521736776) (lf 135804653084887) (lf 135804653084887)) (node (lf 1144046262788374702) (lf 936857585284857894) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 8117414155484147122316) (lf 131948912074768) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 12080021544) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1130533259848810532) (lf 8389369885) (lf 8389369885)) (lf 69826975162423))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 107212987547678) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 139651667968076) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 8560262102494514708488) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143965709) (lf 3350935) (lf 42333143965709) (lf 42333143965709)) (node (lf 93089501971846011145191444) (lf 1008918479804039244) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 131956429430984) (lf 1080980466318344232) (lf 131956429430984) (lf 131956429430984)) (node (lf 68727060930605) (lf 9002758787979561713686) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339626131) (lf 3375473) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825639465) (lf 98961281417232) (lf 3825639465) (lf 3825639465)) (node (lf 1777753) (lf 1130493675550572552) (lf 1777753) (lf 1777753)) (node (lf 16175177961) (lf 1071971072872398904) (lf 16175177961) (lf 16175177961))) (node (node (lf 1835166) (lf 11543273516) (lf 1835166) (lf 1835166)) (node (lf 17114325151) (lf 109962706092076) (lf 17114325151) (lf 17114325151)) (node (lf 6376054863) (lf 1130537659237564472) (lf 6376054863) (lf 6376054863)) (lf 7986913369))) (node (node (node (lf 4764803079) (lf 3457297) (lf 4764803079) (lf 4764803079)) (node (lf 11611185293) (lf 131948912074792) (lf 11611185293) (lf 11611185293)) (node (lf 8560262142083443769480) (lf 131956428636256) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986798631) (lf 7969669057857863204878) (lf 7986798631) (lf 7986798631))) (node (node (lf 918828891447050372) (lf 3227975) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025301) (lf 1080980466318344259) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632900) (lf 1008901980485582894) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104396091565) (lf 8560262110191096102934) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832447049751) (lf 3375485) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 10469310492) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123159866687688) (lf 1130534357481406472) (lf 123159866687688) (lf 123159866687688)) (node (lf 16443662515) (lf 9002983993249698086980) (lf 16443662515) (lf 16443662515))) (node (node (lf 88255274378863047984037892) (lf 13691543628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 117659421818926) (lf 1613893) (lf 1613893)) (node (lf 193520556818520) (lf 1130531063107223622) (lf 193520556818520) (lf 193520556818520)) (lf 1007731))) (node (node (node (lf 13356032135) (lf 3473695) (lf 13356032135) (lf 13356032135)) (node (lf 11745452199) (lf 918829986596020270) (lf 11745452199) (lf 11745452199)) (node (lf 114912724082885) (lf 9297969747952281223198) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047258185) (lf 7969822180245194080270) (lf 7047258185) (lf 7047258185))) (node (node (lf 81605370723245044590043142) (lf 3359063) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 93696104730989123407855654) (lf 13422362640) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406036) (lf 1008906378532094006) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856700463) (lf 936857585150640164) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 963870386419851398) (lf 1335312) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362575925) (lf 94568603549726) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 747682760361295894) (lf 2056415) (lf 2056415)) (node (lf 139104664461493) (lf 1099005866386817128) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88859811120685952352403462) (lf 15033172035) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 12214337590) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843843) (lf 1130538760896692312) (lf 843843) (lf 843843)) (lf 14093884496544902529086))))) (node (node (node (node (node (lf 90117) (lf 17114783967) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 16912769148) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 117659958689846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 8559964864919107715080) (lf 1990885) (lf 1990885))) (node (node (lf 40134926016521) (lf 3309861) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452263) (lf 918833290969448500) (lf 16040452263) (lf 16040452263)) (node (lf 121510062301381) (lf 963857187447881758) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807456308923179341512744) (lf 8560181040999756775438) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 95667109314694) (lf 3539291) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717107957911) (lf 15033171984) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 109956397858880) (lf 65426915254343) (lf 65426915254343)) (node (lf 110621361578709332567834670) (lf 1071971071530221604) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1269907) (lf 2684641296) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 109961766567966) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 747687708499165220) (lf 1663131) (lf 1663131)) (node (lf 1135041812513849524) (lf 9003056061838852423768) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1597579) (lf 3162371) (lf 1597579) (lf 1597579)) (node (lf 10920940896786378424328) (lf 1008895937198424092) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729259986953) (lf 117661166649416) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 7305793433487435923464) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3457327) (lf 11476770955) (lf 11476770955)) (node (lf 12282405043) (lf 123156241842240) (lf 12282405043) (lf 12282405043)) (node (lf 12322848423038629232654) (lf 918844280247222312) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 15772246187) (lf 9002983966861419020308) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 3309929) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 116553870016528) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 9298113888429124780108) (lf 135804116164807) (lf 135804116164807)) (node (lf 202317723713644) (lf 8560262118987189125158) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 10551960982613777399822) (lf 139646432993296) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 639016) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 1130504672680280102) (lf 14832804045) (lf 14832804045)) (lf 140204310323415))) (node (node (node (lf 13221568645) (lf 3227913) (lf 13221568645) (lf 13221568645)) (node (lf 11068316684945203691532) (lf 1134993975838007326) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035269) (lf 16912449614) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 7969741114352389636108) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017446539126980612) (lf 3506497) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973740197) (lf 1144026463994478659) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 9298059827641410191404) (lf 14295916691) (lf 14295916691)) (node (lf 110016824881924623630434348) (lf 8560117995003019984918) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 117110136348821) (lf 3539313) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416630964) (lf 1144014369366392848) (lf 12416630964) (lf 12416630964)) (node (lf 53332287332425) (lf 882790748243132424) (lf 53332287332425) (lf 53332287332425)) (node (lf 16175177937) (lf 9076770962947600744504) (lf 16175177937) (lf 16175177937))) (node (node (lf 352291) (lf 12080144436) (lf 352291) (lf 352291)) (node (lf 175926223028280) (lf 123156845821996) (lf 175926223028280) (lf 175926223028280)) (node (lf 8523603999) (lf 138002669535300) (lf 8523603999) (lf 8523603999)) (lf 7852597337))) (node (node (node (lf 4764917767) (lf 3162391) (lf 4764917767) (lf 4764917767)) (node (lf 130304812884133) (lf 819749701120606252) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 139654889193596) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 936838891976294414) (lf 15638257831) (lf 15638257831))) (node (node (lf 43431850270731) (lf 3375437) (lf 43431850270731) (lf 43431850270731)) (node (lf 9002857885867424759956) (lf 1135030262339436640) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 918833285130879028) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104127393965) (lf 7305658340891777351716) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615985488019) (lf 3506557) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564851) (lf 10469507100) (lf 1564851) (lf 1564851)) (node (lf 1007709) (lf 972862741059141644) (lf 1007709) (lf 1007709)) (node (lf 2007157) (lf 8560262136579375169606) (lf 2007157) (lf 2007157))) (node (node (lf 810742502000967812) (lf 639043) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747322053) (lf 100067638165556) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843423) (lf 127557308735592) (lf 1843423) (lf 1843423)) (lf 2072701)))) (node (node (node (node (lf 77978150488493595035746308) (lf 140204310388959) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 17046986878) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044231) (lf 139650191573046) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990887) (lf 7969732104954111623176) (lf 1990887) (lf 1990887))) (node (node (lf 9740205152082650513412) (lf 3260711) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 96218744414351) (lf 963869287243235380) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 900814488306286632) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957033582820) (lf 1044949472289554446) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9346855575561) (lf 3440993) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505339063) (lf 85764591550480) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426780905495) (lf 918844280381472840) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192058031) (lf 9003056033251550101540) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10478164998020038606868) (lf 112155286855696) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107741) (lf 117658348077086) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 114360215437339) (lf 6510321741) (lf 6510321741)) (lf 8523800691))) (node (node (node (lf 872488965) (lf 3260675) (lf 872488965) (lf 872488965)) (node (lf 7181033515) (lf 1144000075715338268) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745161) (lf 139651399532616) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693605) (lf 936857583271591944) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 3391797) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 139648916504640) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 1135017065582231592) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722712141) (lf 8560027923010472411158) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1220629) (lf 3309933) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 900814488306286608) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 1144052852273938510) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175194349) (lf 936857586492817464) (lf 16175194349) (lf 16175194349))) (node (node (lf 12819095695) (lf 10940039198) (lf 12819095695) (lf 12819095695)) (node (lf 8523341871) (lf 16107044904) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 1044926383417786406) (lf 14832738461) (lf 14832738461)) (lf 1144050111280365782))) (node (node (node (lf 11074183301) (lf 3178765) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865973856010252) (lf 94568939094056) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107668971721) (lf 131955623329876) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986815079) (lf 1044949472155336716) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552835723) (lf 3195205) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702322573477) (lf 117658683621454) (lf 134702322573477) (lf 134702322573477)) (node (lf 8929188018558074372242) (lf 8265096202707324796972) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057873069) (lf 7969876227838769135638) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954862087519248530) (lf 3408249) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 499755) (lf 109956397858832) (lf 499755) (lf 499755)) (node (lf 123709622509781) (lf 114359612276744) (lf 123709622509781) (lf 123709622509781)) (node (lf 1974481) (lf 936857587298123844) (lf 1974481) (lf 1974481))) (node (node (lf 1400995) (lf 13087719478) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 98967723868206) (lf 581699) (lf 581699)) (node (lf 17114587351) (lf 1130537660042870852) (lf 17114587351) (lf 17114587351)) (lf 1693418338862825560))) (node (node (node (lf 11208302727) (lf 3391773) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810471) (lf 94568939372588) (lf 61026049810471) (lf 61026049810471)) (node (lf 42336231399437) (lf 1134992876326354972) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781959) (lf 936839991487938574) (lf 16577781959) (lf 16577781959))) (node (node (lf 43433863553039) (lf 3539277) (lf 43433863553039) (lf 43433863553039)) (node (lf 1499191) (lf 10603446288) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 900818886755680308) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298226494919463764140) (lf 9002758795676143108132) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118208171532423) (lf 3408255) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466523) (lf 116558702215196) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 882790748645785614) (lf 1827037) (lf 1827037)) (node (lf 8389566517) (lf 9076897071433748742214) (lf 8389566517) (lf 8389566517))) (node (node (lf 8412526040113556504708) (lf 14228676692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 12080234548) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101272273) (lf 138005085552756) (lf 15101272273) (lf 15101272273)) (lf 14020088513050138345532)))) (node (node (node (node (lf 1335429) (lf 17114734817) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 783715955829489692) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 14227767360) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 936839991085285384) (lf 1925315) (lf 1925315))) (node (node (lf 109960357789828) (lf 3522857) (lf 109960357789828) (lf 109960357789828)) (node (lf 1425580) (lf 107214598160438) (lf 1425580) (lf 1425580)) (node (lf 8707800064226900869260) (lf 819754091852234792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131957033566408) (lf 8560262105793049591822) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 149534722326536) (lf 3539297) (lf 149534722326536) (lf 149534722326536)) (node (lf 100617327796375) (lf 783713199668314128) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415315) (lf 1135017065582280776) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144046262788374758) (lf 7969822193439333613606) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14832345237) (lf 116561319460880) (lf 14832345237) (lf 14832345237)) (node (lf 12684992669) (lf 139648580960286) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 1130522264732368932) (lf 6241820701) (lf 6241820701)) (lf 8523800631))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 918841536971112478) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 123158993305676) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 1044949471886901256) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143932939) (lf 3424567) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339638464533) (lf 954875276826345539) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080987069898653896) (lf 1135019264605519912) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722662989) (lf 936839992024809494) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10182836931262867980292) (lf 3285391) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3825655849) (lf 95661806960656) (lf 3825655849) (lf 3825655849)) (node (lf 9076770979996205891734) (lf 1130484879457419272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16175194321) (lf 972891881070067768) (lf 16175194321) (lf 16175194321))) (node (node (lf 1294492) (lf 548904) (lf 1294492) (lf 1294492)) (node (lf 17114325175) (lf 98967589650476) (lf 17114325175) (lf 17114325175)) (node (lf 6510338127) (lf 138002669436984) (lf 6510338127) (lf 6510338127)) (lf 1144050110474928310))) (node (node (node (lf 1006706695) (lf 3244303) (lf 1006706695) (lf 1006706695)) (node (lf 95119232770189) (lf 112163272884264) (lf 95119232770189) (lf 95119232770189)) (node (lf 7969930299079227113608) (lf 131955757547606) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927751) (lf 7231799294908138962958) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552966797) (lf 3342661) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702859493557) (lf 139648916504654) (lf 134702859493557) (lf 134702859493557)) (node (lf 48933972254741) (lf 7896026214343152943150) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057823949) (lf 9002902903167637831702) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47830836371475) (lf 3539321) (lf 47830836371475) (lf 47830836371475)) (node (lf 516139) (lf 1135023662652096528) (lf 516139) (lf 516139)) (node (lf 1008925627905638600) (lf 1044920334828765192) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 111830139851395719213236274) (lf 972891881875374148) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 29140078338053) (lf 1597504) (lf 29140078338053) (lf 29140078338053)) (node (lf 1630403) (lf 112161863598126) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 972886381565771846) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1693417238545760312))) (node (node (node (lf 13355835527) (lf 3359007) (lf 13355835527) (lf 13355835527)) (node (lf 11142328842320922066958) (lf 1144008874291871788) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12249124496039062568972) (lf 7379472335485979164702) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1908841) (lf 9076545759876487626766) (lf 1908841) (lf 1908841))) (node (node (lf 43433863667727) (lf 3375445) (lf 43433863667727) (lf 43433863667727)) (node (lf 30239992635415) (lf 12080021520) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470204565) (lf 8265096207105371308084) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856897071) (lf 8560118002699601379364) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 963857191810515078) (lf 3539327) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056347) (lf 138548935098396) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 138002669092878) (lf 1810587) (lf 1810587)) (node (lf 139104664576181) (lf 1098997070293794904) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88858040197222780681601030) (lf 14362894422) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7822338331541218279556) (lf 131953475846196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876645) (lf 1130533263338471512) (lf 876645) (lf 876645)) (lf 9335178535360133824700)))) (node (node (node (node (lf 1335431) (lf 17047716064) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 918820090991370268) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 16912449600) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 936849886690082824) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1138699) (lf 3457325) (lf 1138699) (lf 1138699)) (node (lf 1966252) (lf 1135007172595253302) (lf 1966252) (lf 1966252)) (node (lf 61028197556295) (lf 116553870213160) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726091) (lf 936849887495389204) (lf 15906726091) (lf 15906726091))) (node (node (lf 3422740499) (lf 3309923) (lf 3422740499) (lf 3422740499)) (node (lf 135801968320663) (lf 95660598951952) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881943) (lf 9298239987019668127816) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144046262788341934) (lf 8560181054193896308774) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1302559) (lf 138549404860432) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 12214255656) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 1130534359360454692) (lf 15101305045) (lf 15101305045)) (lf 69826975031351))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 954870333990141982) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 14227767374) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443613413) (lf 9002983960264349253640) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217707533) (lf 3375425) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025198314593337380) (lf 1080976068271767619) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 1135023662652096552) (lf 1728595) (lf 1728595)) (node (lf 62129722466349) (lf 9076545764274534137878) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525670547) (lf 3408241) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543145) (lf 954862082686615568) (lf 4362543145) (lf 4362543145)) (node (lf 53332287348821) (lf 747682759421771784) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507057856721) (lf 1098992670636671032) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1835164) (lf 11677319203) (lf 1835164) (lf 1835164)) (node (lf 1441187619047702584) (lf 112161729380396) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523604055) (lf 1130538758749208632) (lf 8523604055) (lf 8523604055)) (lf 7986913337))) (node (node (node (lf 1543626759) (lf 3490065) (lf 1543626759) (lf 1543626759)) (node (lf 15906218149) (lf 138549404860456) (lf 15906218149) (lf 15906218149)) (node (lf 8560262142083443753096) (lf 138553498501216) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6912794663) (lf 8559964868217642598414) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828892453707914) (lf 3260743) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 103915996881045) (lf 1080980471888609364) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 1135002771931004974) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057627309) (lf 9002983967960930648086) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10256632915856606773254) (lf 3391869) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564861) (lf 94568469331996) (lf 1564861) (lf 1564861)) (node (lf 123159866671304) (lf 1130537656016338952) (lf 123159866671304) (lf 123159866671304)) (node (lf 16577880275) (lf 9076770969544670511172) (lf 16577880275) (lf 16577880275))) (node (node (lf 88255274414891845003001860) (lf 13690830915) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904130) (lf 123156980039726) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 193520556802136) (lf 118761215164443) (lf 193520556802136) (lf 193520556802136)) (lf 2072827))) (node (node (node (lf 1122313) (lf 3490079) (lf 1122313) (lf 1122313)) (node (lf 11745452175) (lf 1008901984982138926) (lf 11745452175) (lf 11745452175)) (node (lf 130306155323595) (lf 900806792127774750) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584161865) (lf 8560117990604973473806) (lf 7584161865) (lf 7584161865))) (node (node (lf 96217938911371) (lf 3424599) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407855638) (lf 13690830864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9002984002601856041108) (lf 1008906378532208694) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826438324303) (lf 8560181053094384680996) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 237595) (lf 548880) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 95668115193886) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 1130494776001740822) (lf 1728715) (lf 1728715)) (node (lf 139104664330421) (lf 1108013065641574504) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100617059360903) (lf 15033983072) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 109963377180726) (lf 1630279) (lf 1630279)) (node (lf 843811) (lf 936825697433911304) (lf 843811) (lf 843811)) (lf 14093884496544902398014))))) (node (node (node (node (node (lf 155653) (lf 17114783935) (lf 155653) (lf 155653)) (node (lf 1035927981531652258) (lf 16912449603) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127008023060679) (lf 123157516910646) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876163) (lf 6125057697579801018376) (lf 1876163) (lf 1876163))) (node (node (lf 9740061023700435124228) (lf 3162407) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819226767) (lf 918833285130903604) (lf 12819226767) (lf 12819226767)) (node (lf 130306155323589) (lf 9298113863140357341214) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404873) (lf 9002902898769591320590) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95668115988618) (lf 3318163) (lf 95668115988618) (lf 95668115988618)) (node (lf 135802102669491) (lf 16107044880) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106488855) (lf 123151745400896) (lf 48934106488855) (lf 48934106488855)) (node (lf 110620845065368920025317422) (lf 1098992669294493732) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269899) (lf 95668450738192) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 112160789856286) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 1130494776941264932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1103514964915290292) (lf 9076843038133824847960) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1080949679992627228) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 123158724870216) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258149) (lf 936856483759947784) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3506479) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 131952334995520) (lf 12148170899) (lf 12148170899)) (node (lf 12322920480632667160590) (lf 109956397858856) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9224444023324234301610) (lf 6125057705276382412822) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161207443) (lf 3342697) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 123151745089552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 9371900864724097204300) (lf 118211661586583) (lf 118211661586583)) (node (lf 202317723713640) (lf 9003056034351061729318) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 10671546511) (lf 10940022812) (lf 10671546511) (lf 10671546511)) (node (lf 4228309023) (lf 14227767336) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 114360350629926) (lf 16980353237) (lf 16980353237)) (lf 140204310323383))) (node (node (node (lf 10000375941) (lf 3260681) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865973856059428) (lf 1135014319085289502) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668906181) (lf 17046683726) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 936849886958518284) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017453136196747268) (lf 3522881) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 101716973740181) (lf 1144026468625399884) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 9371846803936382615596) (lf 16309215443) (lf 16309215443)) (node (lf 110016824868412175078228012) (lf 9002839852772854530070) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117110136283269) (lf 3359091) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515702) (lf 5235015696) (lf 1515702) (lf 1515702)) (node (lf 6510288981) (lf 1130511267736879112) (lf 6510288981) (lf 6510288981)) (node (lf 16175145169) (lf 9003056044246666379320) (lf 16175145169) (lf 16175145169))) (node (node (lf 417827) (lf 13087703092) (lf 417827) (lf 417827)) (node (lf 175926223011896) (lf 131952938975276) (lf 175926223011896) (lf 175926223011896)) (node (lf 15101321431) (lf 972885282054144068) (lf 15101321431) (lf 15101321431)) (lf 7852597305))) (node (node (node (lf 4765048839) (lf 3211543) (lf 4765048839) (lf 4765048839)) (node (lf 130303739076749) (lf 94568939257900) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 85766202261532) (lf 15772246155) (lf 15772246155)) (node (lf 16577847527) (lf 6789149494732342476814) (lf 16577847527) (lf 16577847527))) (node (node (lf 43431850270727) (lf 3391821) (lf 43431850270727) (lf 43431850270727)) (node (lf 9002839869819446395028) (lf 1144037461594194016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 98961281515572) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298240007368016167116) (lf 936839992964333604) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118208171532435) (lf 3539325) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564843) (lf 109961632350236) (lf 1564843) (lf 1564843)) (node (lf 761883) (lf 1130522263121756172) (lf 761883) (lf 761883)) (node (lf 8389566579) (lf 9002983994349209714758) (lf 8389566579) (lf 8389566579))) (node (node (lf 1026919682631049378) (lf 1597518) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840344261) (lf 12080119860) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305041) (lf 138004280246376) (lf 15101305041) (lf 15101305041)) (lf 14020088513050675347548)))) (node (node (node (node (lf 1106053) (lf 9408965512754617893054) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 17046683715) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575462789314) (lf 13422362688) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892547) (lf 8560027915313891016712) (lf 1892547) (lf 1892547))) (node (node (lf 9740205152083120300038) (lf 3309863) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 131403384938639) (lf 1008905283517022260) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 1008900880973791272) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080992019110461640) (lf 1071971070053826574) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1224988445433233416) (lf 3473761) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107859607) (lf 85766202163216) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 8265060189303468556360) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203907735727) (lf 9076843009546522525732) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10478164998020038606860) (lf 112163272884240) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 123155906297886) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 114360216412196) (lf 8389402717) (lf 8389402717)) (lf 7986896983))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 107212987236382) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101460469257547055112) (lf 13690847308) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7852564549) (lf 7969885227341442498568) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3424565) (lf 1155085) (lf 1155085)) (node (lf 16308920467) (lf 112155421147203) (lf 16308920467) (lf 16308920467)) (node (lf 132505178579145) (lf 1144024264971190312) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722712109) (lf 6789149499130388987926) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 29139004465171) (lf 3342701) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825655861) (lf 1135001672419213328) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 9298167936022699835476) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175194349) (lf 7969885253729721565240) (lf 16175194349) (lf 16175194349))) (node (node (lf 14966579343) (lf 10603749406) (lf 14966579343) (lf 14966579343)) (node (lf 8523341855) (lf 16912449576) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 1130531060959739942) (lf 16980353181) (lf 16980353181)) (lf 1144050111280365750))) (node (node (node (lf 13221666949) (lf 3195149) (lf 13221666949) (lf 13221666949)) (node (lf 11611234469) (lf 10939269160) (lf 11611234469) (lf 11611234469)) (node (lf 128107132035209) (lf 138552693194836) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274567) (lf 6124985643284297842702) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049477) (lf 3227973) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322573461) (lf 117660831105102) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 810743594733699118) (lf 1744981) (lf 1744981)) (node (lf 139104127639757) (lf 9076680872263355498518) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954862087049461892) (lf 3424633) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 499739) (lf 1080973869248479248) (lf 499739) (lf 499739)) (node (lf 119311441764553) (lf 138002669043720) (lf 119311441764553) (lf 119311441764553)) (node (lf 1990771) (lf 7969885260326791331908) (lf 1990771) (lf 1990771))) (node (node (lf 1466531) (lf 524323) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 100067235512366) (lf 614467) (lf 614467)) (node (lf 14967038111) (lf 1130538759554515012) (lf 14967038111) (lf 14967038111)) (lf 1693418338862825528))) (node (node (node (lf 13355786375) (lf 3473693) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 954857689941966892) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 9298059818845317169180) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 7969741115451901263886) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750411) (lf 3359055) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339772698647) (lf 327696) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771093) (lf 7822320306140008218676) (lf 134704738771093) (lf 134704738771093)) (node (lf 1957999) (lf 7305739405685070168100) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 3441023) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056371) (lf 117658213859356) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 1130511268139532302) (lf 1810643) (lf 1810643)) (node (lf 7852433461) (lf 1044953874765250648) (lf 7852433461) (lf 7852433461))) (node (node (lf 1368103) (lf 14362001443) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 116560312827956) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843417) (lf 135253889826843) (lf 1843417) (lf 1843417)) (lf 16980549869)))) (node (node (node (node (lf 1597573) (lf 16980517089) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 810737553593761820) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 14362001472) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925283) (lf 7969741112153366380552) (lf 1925283) (lf 1925283))) (node (node (lf 109960357789828) (lf 3309867) (lf 109960357789828) (lf 109960357789828)) (node (lf 16107552940) (lf 963870386754863158) (lf 16107552940) (lf 16107552940)) (node (lf 8707854109071898132620) (lf 1008906378532012072) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1925227) (lf 9076770939857856561166) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3162467) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 819741997224149008) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748119) (lf 1144024264971239496) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372026984762366017710) (lf 8560118003799113007142) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12684861581) (lf 117658683621392) (lf 12684861581) (lf 12684861581)) (node (lf 16980091053) (lf 11543085096) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 1044925283906158628) (lf 8389369933) (lf 8389369933)) (lf 7986667575))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 11745452171) (lf 89620801503262) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 131955086458956) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 1062963870396416008) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559941) (lf 3359035) (lf 15944059559941) (lf 15944059559941)) (node (lf 64325255864357) (lf 954875284275494988) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329734856) (lf 1144026463994478632) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129722662957) (lf 7969741119849947774998) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10182981046450943836164) (lf 3309935) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953542185) (lf 963865983540641808) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061472918) (lf 1130485978969063432) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1974511) (lf 1044949475108126776) (lf 1974511) (lf 1974511))) (node (node (lf 15033680028) (lf 11543085091) (lf 15033680028) (lf 15033680028)) (node (lf 12819226783) (lf 100067101294636) (lf 12819226783) (lf 12819226783)) (node (lf 8523620447) (lf 1130522266074546232) (lf 8523620447) (lf 8523620447)) (lf 9372058511608756486326))) (node (node (node (lf 1543577607) (lf 3375377) (lf 1543577607) (lf 1543577607)) (node (lf 130303739125925) (lf 116561319460904) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 138552827412566) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927719) (lf 7305586271203111387150) (lf 7449927719) (lf 7449927719))) (node (node (lf 774704907278172292) (lf 3162439) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101716973625493) (lf 139646433083459) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610133) (lf 8264961095818015064110) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057823917) (lf 972891878788366358) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47832446984211) (lf 3187075) (lf 47832446984211) (lf 47832446984211)) (node (lf 516123) (lf 1135030259721961488) (lf 516123) (lf 516123)) (node (lf 123159866687700) (lf 1130531058946473992) (lf 123159866687700) (lf 123159866687700)) (node (lf 16577896691) (lf 1044949475913433156) (lf 16577896691) (lf 16577896691))) (node (node (lf 55528894341157) (lf 13422362691) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663171) (lf 11677581358) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 1130522267014070342) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1024123))) (node (node (node (lf 11208417415) (lf 3408159) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 95668450885678) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12249124504285601153036) (lf 7895981169550786134046) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584161895) (lf 7305739393590442262542) (lf 7584161895) (lf 7584161895))) (node (node (lf 81604190059559036492267526) (lf 3424597) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34638307581975) (lf 12214255632) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406084) (lf 9298167918430513791028) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826572574799) (lf 9002839860469435924516) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 963870386419851410) (lf 1335363) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9224227824150015983770) (lf 139648446742556) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 138002669142036) (lf 1827027) (lf 1827027)) (node (lf 134706483601589) (lf 1108004269548552280) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88859811084653856798556166) (lf 15033172003) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 138550545711156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827459) (lf 1098997064119549979) (lf 827459) (lf 827459)) (lf 2089087)))) (node (node (node (node (lf 1597575) (lf 139654890127584) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 89620667285532) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 17046683712) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 7969822176946659196936) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3506477) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 1144014371850010678) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 123151745286184) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726059) (lf 9002839851673342902292) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 3342691) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 100059182333968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 954875276826361932) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144045712696983726) (lf 972891879862108198) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10551816850382935736334) (lf 138546787147792) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 524328) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 1130537657895387172) (lf 15101305037) (lf 15101305037)) (lf 140204310421719))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964965) (lf 963877533244899358) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125705) (lf 14362001486) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676933) (lf 9076842994153359736840) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217805837) (lf 3408193) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593337364) (lf 1135019264605519939) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 8264961094718503436332) (lf 5839167571) (lf 5839167571)) (node (lf 68726792429645) (lf 7305739397988488773654) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117110136283283) (lf 3457393) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416630964) (lf 1135006070465789968) (lf 12416630964) (lf 12416630964)) (node (lf 5973401685) (lf 1130494775062216712) (lf 5973401685) (lf 5973401685)) (node (lf 16175177961) (lf 1107999869891428408) (lf 16175177961) (lf 16175177961))) (node (node (lf 1335331) (lf 11678277678) (lf 1335331) (lf 1335331)) (node (lf 1441187619047702584) (lf 11543363628) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6376054815) (lf 891820488761327684) (lf 6376054815) (lf 6376054815)) (lf 7986815065))) (node (node (node (lf 2617368583) (lf 3522833) (lf 2617368583) (lf 2617368583)) (node (lf 12684992653) (lf 139648916504616) (lf 12684992653) (lf 12684992653)) (node (lf 1663051) (lf 139653010145376) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 9002686725987477143566) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828892453707908) (lf 3293511) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702322458773) (lf 1008923975214694486) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307530437) (lf 7822338317239982850094) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104127590605) (lf 9076843001849941131286) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10256777031044682629126) (lf 3416479) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548467) (lf 95667980976156) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 1130538755527983112) (lf 778333) (lf 778333)) (node (lf 16577880243) (lf 972891882009591878) (lf 16577880243) (lf 16577880243))) (node (node (lf 88255274414894044026257412) (lf 13691805772) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926090784102505085681668) (lf 131953073193006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321433) (lf 118761215713368) (lf 15101321433) (lf 15101321433)) (lf 2089211))) (node (node (node (lf 22541129293831) (lf 3178789) (lf 22541129293831) (lf 22541129293831)) (node (lf 16040452267) (lf 1080959579020197934) (lf 16040452267) (lf 16040452267)) (node (lf 130305886871749) (lf 8855337962174994251806) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584161833) (lf 7305793436785970806798) (lf 7584161833) (lf 7584161833))) (node (node (lf 96217938911367) (lf 3359067) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104703966975552176150) (lf 638992) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 1135007169977630774) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 61030076637231) (lf 972891879727890468) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 253979) (lf 1597456) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 98966650126366) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 138002669158422) (lf 2056403) (lf 2056403)) (node (lf 134705544077493) (lf 1099009164921700462) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 127005875364007) (lf 16107044899) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834058006599) (lf 112162400469046) (lf 47834058006599) (lf 47834058006599)) (node (lf 106994141370981130044981282) (lf 936826796945555464) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544365527102))))) (node (node (node (node (node (lf 155655) (lf 17114718431) (lf 155655) (lf 155655)) (node (lf 1035923583015338118) (lf 16913031292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118210990497927) (lf 131953610063926) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876131) (lf 6789140484234552836104) (lf 1876131) (lf 1876131))) (node (node (lf 9740205138888510980100) (lf 3211559) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040583343) (lf 107214463942708) (lf 16040583343) (lf 16040583343)) (node (lf 114912724033677) (lf 810742494416699432) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388489) (lf 9076689875064563744782) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95668115988614) (lf 3375457) (lf 95668115988614) (lf 95668115988614)) (node (lf 105015777091751) (lf 16912449552) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254295) (lf 1135023662652096576) (lf 65426915254295) (lf 65426915254295)) (node (lf 110621361574202983892762670) (lf 1107999868549251108) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1286173) (lf 10939269136) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 10603839518) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 1130504672546062372) (lf 1810525) (lf 1810525)) (node (lf 1135041811574325428) (lf 9076897081329353392216) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 7158066364012550996100) (lf 3195139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 1134992876326379548) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 131954818023496) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852630117) (lf 7969876220142187741192) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3522863) (lf 11476787339) (lf 11476787339)) (node (lf 16308936883) (lf 131948912074816) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879339945998) (lf 954873077803057192) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1941613) (lf 6789140491931134230550) (lf 1941613) (lf 1941613))) (node (node (lf 14161436819) (lf 3178861) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 138546786926608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 9371909871923351961676) (lf 135804653068487) (lf 135804653068487)) (node (lf 202317723697256) (lf 9076843010646034153510) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 12819095703) (lf 10469531676) (lf 12819095703) (lf 12819095703)) (node (lf 8523341879) (lf 14362001448) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 138002669289510) (lf 14832803997) (lf 14832803997)) (lf 140204310192311))) (node (node (node (lf 11074117765) (lf 3293449) (lf 11074117765) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 1144003926154002462) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119310502109321) (lf 117661971955796) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892455) (lf 7969822179145682452492) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049483) (lf 3547567) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702591025331) (lf 116561319460942) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134419) (lf 7822338316140471222316) (lf 14430134419) (lf 14430134419)) (node (lf 110016824881924623227781164) (lf 9076626829067826954262) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 810733704834072708) (lf 3252619) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515700) (lf 116553870213136) (lf 1515700) (lf 1515700)) (node (lf 5973385289) (lf 891797947497889800) (lf 5973385289) (lf 5973385289)) (node (lf 1974505) (lf 9076843020541638803512) (lf 1974505) (lf 1974505))) (node (node (lf 1351843) (lf 12215148598) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 138550008840236) (lf 1597507) (lf 1597507)) (node (lf 17114603743) (lf 1130522266879852612) (lf 17114603743) (lf 17114603743)) (lf 7852466233))) (node (node (node (lf 9597689991) (lf 3277079) (lf 9597689991) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 918828892922937388) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1053954476615417994) (lf 954848888546983964) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 7231871352502177021966) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603766799) (lf 3457357) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857884217955877012) (lf 1144052854756982908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510599237781) (lf 954862082686713908) (lf 121510599237781) (lf 121510599237781)) (node (lf 9298240007368016167084) (lf 7969741127546529169444) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118209782145171) (lf 3359103) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056383) (lf 112160655638556) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 698140415144149006) (lf 778315) (lf 778315)) (node (lf 8389566565) (lf 8707908146763358076998) (lf 8389566565) (lf 8389566565))) (node (node (lf 1026915284114751620) (lf 14228414548) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 109963242962996) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843421) (lf 138004548681836) (lf 1843421) (lf 1843421)) (lf 14020088513050675347516)))) (node (node (node (node (lf 1138821) (lf 17114833137) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 17047249022) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 13690830912) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892515) (lf 9076536749378697986056) (lf 1892515) (lf 1892515))) (node (node (lf 9740205152083120300036) (lf 3326247) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8781505959233624260750) (lf 1144013272338382900) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 1135001672419213352) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108541542600) (lf 1098992667818098702) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 149534722342924) (lf 3490145) (lf 149534722342924) (lf 149534722342924)) (node (lf 135802102669479) (lf 954848888546885648) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 954873077803106376) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773485231) (lf 7305739406784581795878) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10537312397) (lf 10939383824) (lf 10537312397) (lf 10537312397)) (node (lf 12685058205) (lf 131951999451166) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 114360216150052) (lf 6510321693) (lf 6510321693)) (lf 7986896951))) (node (node (node (lf 2483101701) (lf 3293443) (lf 2483101701) (lf 2483101701)) (node (lf 11745468587) (lf 783715955963707422) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 116561923440716) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564517) (lf 8560181037701221892104) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944059559947) (lf 3473717) (lf 15944059559947) (lf 15944059559947)) (node (lf 8929043885775664726162) (lf 112163272900684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353741) (lf 954875276826345512) (lf 132506252353741) (lf 132506252353741)) (node (lf 68726792478797) (lf 7231871356900223533078) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46732801122323) (lf 3211631) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737953558569) (lf 810743593928343568) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191327264458147414166) (lf 1130480481410842632) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175194345) (lf 8560181064089500958776) (lf 16175194345) (lf 16175194345))) (node (node (lf 8191210140077751713934) (lf 13087522846) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 17046683688) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 1130534359494672422) (lf 1826911) (lf 1826911)) (lf 1144050111280234678))) (node (node (node (lf 13221798021) (lf 3244301) (lf 13221798021) (lf 13221798021)) (node (lf 11611234445) (lf 112155286634531) (lf 11611234445) (lf 11611234445)) (node (lf 128107668906121) (lf 139652204838996) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274535) (lf 6124994650483552600078) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093893) (lf 3260741) (lf 112710479093893) (lf 112710479093893)) (node (lf 103916265447589) (lf 123156241842254) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135158341) (lf 819750793988456494) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104127639725) (lf 936857584211116054) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087519248516) (lf 3449251) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1007677) (lf 954875276826345488) (lf 1007677) (lf 1007677)) (node (lf 123709622509769) (lf 972862740790706184) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986913395) (lf 8560181070686570725444) (lf 7986913395) (lf 7986913395))) (node (node (lf 1351717) (lf 1335360) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 11677466670) (lf 680003) (lf 680003)) (node (lf 17114587295) (lf 114362498113606) (lf 17114587295) (lf 17114587295)) (lf 1693418338862694456))) (node (node (node (lf 10134610055) (lf 3490077) (lf 10134610055) (lf 10134610055)) (node (lf 11142112669538808283150) (lf 963864889196724268) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12249124504285601153092) (lf 1144000075715428380) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15503777959) (lf 8560036925811680657422) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789794827) (lf 3457359) (lf 43432789794827) (lf 43432789794827)) (node (lf 65424767508519) (lf 11543085072) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206597) (lf 8855337974269622157364) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856929839) (lf 936849888569131044) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118209782145159) (lf 3473791) (lf 118209782145159) (lf 118209782145159)) (node (lf 1400987) (lf 123155772080156) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 891797947900542990) (lf 1810635) (lf 1810635)) (node (lf 68727329169461) (lf 1062968273274765400) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30239724216359) (lf 14362632278) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747289221) (lf 117659824472116) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843409) (lf 138005219770486) (lf 1843409) (lf 1843409)) (lf 16980549821)))) (node (node (node (node (lf 1138823) (lf 139654890127584) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 89620667170844) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 15033172032) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 8560036922513145774088) (lf 1990851) (lf 1990851))) (node (node (lf 13422895238) (lf 3326251) (lf 13422895238) (lf 13422895238)) (node (lf 16107552940) (lf 1008906383028650038) (lf 16107552940) (lf 16107552940)) (node (lf 8707854107422429315212) (lf 1080963973643681832) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 6124994653782087483412) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 3195235) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418967) (lf 86865713807376) (lf 135801968418967) (lf 135801968418967)) (node (lf 122610110881991) (lf 8855392028460266979400) (lf 122610110881991) (lf 122610110881991)) (node (lf 1080995317913796782) (lf 9002839861568947552294) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14832345229) (lf 117660831105040) (lf 14832345229) (lf 14832345229)) (node (lf 16980091037) (lf 11677319208) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 1130531060825522212) (lf 6241755165) (lf 6241755165)) (lf 69826975260759))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 15772016811) (lf 86866653634590) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013063) (lf 138552156323916) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638241477) (lf 1071971069651173384) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957921293) (lf 3391803) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325255864341) (lf 963882476215304259) (lf 64325255864341) (lf 64325255864341)) (node (lf 131956429430988) (lf 1008922871206674472) (lf 131956429430988) (lf 131956429430988)) (node (lf 68727060930637) (lf 8560036930209727168534) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10182981059645083369476) (lf 3342703) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362543157) (lf 1135002771930857488) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 738675560167014408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16175194321) (lf 1062963873617641528) (lf 16175194321) (lf 16175194321))) (node (node (lf 15033680028) (lf 11544059948) (lf 15033680028) (lf 15033680028)) (node (lf 17114325167) (lf 11543248940) (lf 17114325167) (lf 17114325167)) (node (lf 6510338079) (lf 1044936279022436408) (lf 6510338079) (lf 6510338079)) (lf 7986913385))) (node (node (node (lf 2617319431) (lf 3408145) (lf 2617319431) (lf 2617319431)) (node (lf 12684992677) (lf 123156241842216) (lf 12684992677) (lf 12684992677)) (node (lf 8560262138234951729288) (lf 139652339056726) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986798663) (lf 936831195394785294) (lf 7986798663) (lf 7986798663))) (node (node (lf 918820095354028164) (lf 3211591) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702591025317) (lf 1008922875703066708) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 9371765740242601426990) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104396091597) (lf 1107999867609726998) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47830836371463) (lf 3219847) (lf 47830836371463) (lf 47830836371463)) (node (lf 417835) (lf 86871887822876) (lf 417835) (lf 417835)) (node (lf 119311374647496) (lf 1130533257969762312) (lf 119311374647496) (lf 119311374647496)) (node (lf 16443662547) (lf 8560262135479863541828) (lf 16443662547) (lf 16443662547))) (node (node (lf 88253503491431971867082756) (lf 13423370312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 116559910174766) (lf 1728707) (lf 1728707)) (node (lf 193520556818524) (lf 1044943975603830854) (lf 193520556818524) (lf 193520556818524)) (lf 1040507))) (node (node (node (lf 13355901063) (lf 3440927) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 918829992434565166) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12249124504285601103884) (lf 7822230222052832739358) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584161893) (lf 936849887092736014) (lf 7584161893) (lf 7584161893))) (node (node (lf 81605370723237347941498886) (lf 3539285) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 65424633159703) (lf 524304) (lf 65424633159703) (lf 65424633159703)) (node (lf 8117540287063797563540) (lf 100060793143350) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69826572574767) (lf 936856485638996004) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963870385950048390) (lf 116561319460899) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548349) (lf 10603528222) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 1130522263658627092) (lf 1827019) (lf 1827019)) (node (lf 139104664461525) (lf 1071984268622545000) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88859811120682653817520134) (lf 15033720928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 139650057355316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 827427) (lf 1130537661385048152) (lf 827427) (lf 827427)) (lf 14093884496544902529118)))) (node (node (node (node (lf 1204363) (lf 17047617760) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 85767142006812) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745223) (lf 13422411848) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315726437) (lf 8560117987306438590472) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885804043) (lf 3522861) (lf 2885804043) (lf 2885804043)) (node (lf 3691421747) (lf 112161125400640) (lf 3691421747) (lf 3691421747)) (node (lf 61028197523471) (lf 138546787123240) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943819) (lf 1044949472692207636) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 3178857) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 4295294992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 963882476215320652) (lf 119311441649815) (lf 119311441649815)) (node (lf 1974385) (lf 1044949473900167206) (lf 1974385) (lf 1974385))) (node (node (lf 10551960965571011592206) (lf 138551552344080) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 13422362664) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 1130538757407031332) (lf 16980386013) (lf 16980386013)) (lf 140204310421687))) (node (node (node (lf 10000343173) (lf 3178761) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964941) (lf 1008895937332641822) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147913) (lf 15033172046) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676901) (lf 936838891842076684) (lf 15906676901) (lf 15906676901))) (node (node (lf 80999653353768227677749252) (lf 3440961) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 93091568007182266614972436) (lf 1135019269370642508) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430150867) (lf 900814488709169196) (lf 14430150867) (lf 14430150867)) (node (lf 68726792233005) (lf 936849887629606934) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516339626117) (lf 3482023) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416630964) (lf 100060793061392) (lf 12416630964) (lf 12416630964)) (node (lf 6510288983) (lf 828747552714588168) (lf 6510288983) (lf 6510288983)) (node (lf 16175177937) (lf 8560262128882793775160) (lf 16175177937) (lf 16175177937))) (node (node (lf 303139) (lf 11677491246) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 116559775957036) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523604047) (lf 1130512371275055172) (lf 8523604047) (lf 8523604047)) (lf 7986815033))) (node (node (node (lf 4764852231) (lf 3195157) (lf 4764852231) (lf 4764852231)) (node (lf 15906349229) (lf 139646432993320) (lf 15906349229) (lf 15906349229)) (node (lf 5302231115) (lf 138554572243056) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 9076473702282449567758) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171471) (lf 3342663) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 1135024764781297750) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771155) (lf 1135002771931119662) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104127590573) (lf 9076897045045469675542) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10256777044238822162438) (lf 3441021) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548459) (lf 98966515908636) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 114359612309516) (lf 761939) (lf 761939)) (node (lf 16309182643) (lf 1044949476047650886) (lf 16309182643) (lf 16309182643))) (node (node (lf 99517413499013) (lf 639011) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 138550143057966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321425) (lf 118761215451224) (lf 15101321425) (lf 15101321425)) (lf 2056435))) (node (node (node (lf 40133315338247) (lf 3195173) (lf 40133315338247) (lf 40133315338247)) (node (lf 12819226791) (lf 1135002774548742190) (lf 12819226791) (lf 12819226791)) (node (lf 112713566560397) (lf 9298059819944828796958) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129453998121) (lf 936857583674245134) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 783713206178758790) (lf 3391835) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407757334) (lf 14227767312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834291348) (lf 1144014369366589494) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826438291535) (lf 1044949473765949476) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1286299) (lf 89620801110032) (lf 1286299) (lf 1286299)) (node (lf 8389140541) (lf 100066161770526) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 1130522263792844822) (lf 1728667) (lf 1728667)) (node (lf 1135041812513980628) (lf 1108016364176457838) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 127005338427527) (lf 16107462768) (lf 127005338427527) (lf 127005338427527)) (node (lf 98530627489893313900199942) (lf 12214452278) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892581) (lf 6051207670890045292552) (lf 1892581) (lf 1892581)) (lf 115457101795695841518534718))))))
set_option maxRecDepth 524288 in
private def p34635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35b46b590550bde1d2c0dd8393053511ae33783d300a211ac20a4e67823a05da235c52b0a5219bc028904b08d64084477c16d106f17bc0dc446b80fa015402c8053050609fc4068e6702da2e8c5bb8baf02fa17040cf8879106e23bc25484a30dea11ac5d584ad1741399e0e480510411394e1bd8f98901b1f744064e4d850240c26b8c3d320bd1d0e175805500ae016402980510e8635c47268e551d620a048294e4d85d6015402b805300a23934759904d20413936175805500ae01447268eaf085e412c3358ebb00ae015402890631d6e01f403f87bd105b20b475a4e4d80aa014c028866f204239347294d7185d6015c02c805300a2399c6b88e7f1e320a04835506587a2071c02780269cfb12fc2c24d719cce1d0c02c805320ca39f403f807d00a6016483882eb20d235c2838c441173d41a6029805900fa01fc74087c91d06110c5cf506585d601448224e678e860bac03e807f00ae014c02890651cce41147354e67a08a399c2178b9e9c9b10bc8254d6f8c8a013c1fa474385d6015402b805900a235bc726906907b202b402a805700a601448108eb31c9e040c05490711d6a17ac21b84b9096a1d0c24b85ab037541c602b8051204201547599063000e3ada837c90511a141b602b805500a23acc83187c91d6d39366b782eb00ae0164029805120d639348298e689c9b01441758d6f20d6015c02990211c9a39aa835c1a502e2007c07f50699d62414e0e4820290ff255c43f5031834a041274bc7550f6135be17583d900fa01fc02a805700b2014c03d80511ade41348299063105a3a5c8188e4e9d2f015402b82811d6e001c75a482d886e2e7a003c05500ae001c74b87c91d5a1f0c1a082d91d71001e311807f00aa015c00480070002134c3e483e11d5a233c4168861026e419e15883409adf0bac02b805900a601448228d6f1cfe416c7354d6f80fa01fc5cf82eb00a24114726805300b235bc6b8c3451ce935be02c805300a20bac8228e4d00ae39a4833844b1d0617ac0dd827904fe35c46b7807d20d205dc0918375071e2e741958b98a0d3016402985210f7e3a1a833c05700b2014c73483d900fa01fc03d8051206340c45cf4e4d80a20f4c726905f8a3e10dc2074e4d80a2418c175904500ae014c8328e6d1cde417c726811d02ee14ac3de8e72a0cb0bac82e506388724186330904aa0bf134c03f8009000e000431183e1119e20b44308135030e17bc0dd505d80a2416e0e4900ca0b3047c1ba505780960b740a65045834a4112055c1850155415613f827906e9414e72a82811d6141460548100a09f0f4c207504d9cae0a04759504b87a61042818c1c9206140fe1e9903ea0630824331866f08ad21ce8188872a093128c823d00710f11f963ea87e4a08b040400f81709f733ee447750438d321c4a729c2811ca541063ee820b0cd219b4406503f8cde104281ec66d041140ee0e4820aa073048c0b85037823a05c281acb8103622d8a819c187037523b6476903192d2241a817c1410276009a816c6110f0140ae2d184f6a05319ac813c3d30829409680285d6a0470f4c3378414a0430724337820aa03f16742558490a03b1bb43538722990306c4640484f928e213a80dc861026d40664b488eca02f233c80ac93310c124a64a38928a0271d543bf50118b3a1242807c957119540363378208a01724a44a388cc91f325a447c500990d62422803c83711dd22664ae8898a00b3eb4484500391f225a44ac48fb906a23ea441c8d1120a220a800c5a9092d3e6e2fe8f9b11913ffe3b583850fd13fd67fa8722915b22b44a7895e8d2718d43c0860b0d111a4634885ff0d253ff630586110e253fee2ff86010e253fe643789629fef1c947fac96712d224e27f9c14507de13fa49ec83712793f2e1c38fca9fe33e7c4ac47f78fae16fc37a87f69fbf0e0c7ef4fef864e3fb61b4828e9fd7072c0e683749fd318d43494f998fae1bd47cc4fe788c616127f2c7db072a1b8c3f94fe38cfa1c927e0c7d51f813f8600781009fbf1f542cc876b0fd13f0e1cd8fc29fbb20dc42c810e9fb722f4435c95d10d53f6641e83bc90b7230c08788399072216a7ebc37f06f6330a455c95d11553f561ea83d70b093f4e25e850e9fa303440ef82669f9f04ac3b184f89f9b1ae41244fcb8b321ae43f54fc985463f1a636c37f06fa31b27e3c22f071a0dd27cec17b0b32062a4adc7d5066e1dac1de87e7107b3eb445e48338faa0e2435c8723127224ec41e883311da256c3f5855d1f393f1619b8be69f870a7c17d4fc18b321fa27dfc64107ed3ef643e871b92aa221238cc7190c121c6a48ac0e91f4504160828017020d23164b983bd107720ec46248a79076229a412c825122a17f27ddc8a30ff93ee649f896e9f6f09d4451c96f127e228a7dac275127222864b488a09f6704740134fb1897e13e27d7c7230fd624ec7d6c95d12b53eae03381009f471f5c7d14fa982fa0e7c1e081a31f4f22ec7d2c96910e53e8e2e0817d0dea0eb43fe81a31f4325c443dc91110f53e7e4b489669f3b15842534f9b92aa24527ccc3a10b7e1ff47cbc3c11f2b259c4b488ba9f270df40bd83c1016e230c0c6886f907221ba7c8c17b016e06347c7c10f10d6257442b43c58b66175a1e1c3c506920f0a7c6c17d0b6e0e7c0d04f8b8df21c922edc461091d17662ed855d0bb1) (ReplayFast.packedGroup 6 0x5c30f8f010c46098477b848d01b11ed633287b50c221c72888c51b0a2a1612887c49f1e0544361888f06a217070432785fca2131fb4883c6e70c221dfa882c3c90c5a13441f051038796066c46d884507fe022c04680e921da14d684a8e628a6714cc2ba8534a07f01e481f5101897e14c287fc7550c82186a87ec4d307c143ee1e480630836142c87cd0e721a2057a87bc64109d241da7dfc3d11f7d43d602a815f000a022a879c2f721a943c63118ef6a1df1f243e18eef05b23c12876c02f005638fa875c3cb08060574868d0d111b543a62828c22a1cf195c2858402a1cb241442343258cd601b4209432386460d8c19250e38c6a1a3a870c05b013a002a86fc77f054e1e0a86ac1c121a9437628f8412a1b700440068170a1b3070410981f521af2cf404550d58c9e01840fb50d387a61032868c93310cd433e227809885d301cc20842e585d20d74172500d80f24032866c51d0819432e22186370d1105e601e8091002e03620bac179003205d2864c3350f0d431e0e3804703c543161cf85b71ca11e1e19d8be48f071e1c3018782a18712ac2ce8498a1831f542ca80bb1cd21afc1248961113724fc44d4d078ed61db4683489f918e227a85fc91f12aa42f644288d503ea03ac84450bb844e09d2272c4e50b0942e605080d4a16f1d543c050b58eaa19043c050b382c6048c1738340a15f0c2c1828374a15b0ebc18e50a7a14e42bc8568f6ca16304740b950afa14e3cd2856c7c71ef13cde79a8f390e423cda855c0eb0df23a32854cf711eda1c847b74fbb84ea1f5c7dd4f198c9a193c78c50a7a14e3dcc3e28f32a14f1f243e18f3aa14b04740a650a382860b8a850c0a101b1427e3ee87db10351ece3aa87848f5f1ebc30587b2841719b4105494f820608c405082669167253c459509d8f2a1e44605509b8cca20043d650998f5a1eac18d852ea12f13043b0509581420402849c1cb0462009a848c801103d423e4b3808ca0fb016483e508d85de07da845c01b0c35422632d9087879610027a4cf490f8a1f0c7a14f499e921f247c3508587960194201508385460dd2840c7bb0f723cfa5a9c04d02912cf638d883e96772d4c59e876916752d4e3b5876d16a541fe4ab8840a0fb0f2c200808912cf23544aa883e91e7259c4b488f2a0f7136483cc95f11eb253c47a4faf8faa3eba83bc3d1088e010c1fb50758c361f7c3ad8584a0e70f2c0e0888511aa07dc3ca8402a0db1974345506986623022831c5511041416e1ce83bca09b257c4a6c7cf106b20d44a64fe986fe1f9a7bdc3c907bd3aee4aa88d49d7315cc2c18490906320c446941d9837e07623f3c7d50fcd3ad603480929d671f541c287e68eaf1f7c3ab4eb18e2e08bc1ba4eaf84a20dd23abc7570b093a1608e814881b7036c00780dc9ca339442ea4e838b460f8c2484e7582fa0ea407981a29ad70e746b54e6f8eee1dc430d4e6987121afc3f54e5d86fe16342d88e5b8bae39461e08477921e2444461447388e6158423b414f8b2a1adc7d7414b829600440a74e4f838e010432182d703d1026604c800d012d35ee02683f2905321040058829104d35e634f8466882b01dc20a4d698bae1ff46b3cf9f120d10561e9852b0cd61052416c3b710191fbe31b83f08e8707241868208889717ac728400788960154003805900ae3ac40298e5505023b3c3a58298800f112c02a805700a601440038eb3209a10de0e4866f040d01fe2768554800f015c6b3844b00aa01440298e4f20c63adc03f8107020606ac0538d69000e1d0c75a85eb086e394203fc0571ace112c02a805100a6393c8318eb700fa01fc142827b1ad2001c41687439af635e43de87c31d763ae418285ef0e9620843f78374800f1d0c03f8bfb00aa015c2258d6700a2418c75b8437085e3ad40038eae9ad3015c02a805120c63adc7568d690f921f143df8eb51d723aec28e866b1d2d39463a584b89ad3015c02a805107a60c94756866b082a14748368eb49acf19bc0e48051040e19bc225805500a601441408d691ace416c7378e5b1cd2394418783011cbe41543de87b71cb239742f5874b0fde2082737c74908721a42734c3d30f921efc72c8e5f086e14a628e841288d70724104444b80ae0164029805108d6112c73f85291e3120de27184ef0b09112e235844b00ae016402988371cd1112e235805900a639bc7bd830d063639d474387c10f7e1eec7408e831d0a1d242258fe89ef71d0c03e8b9a9cdf0144294c1a50a5139ae0e48663040d14a6140810688d7015c029805108d639bc73585291ce139ce3a386350d1539c60d28da582e6007c08045299b4e36942928529034a41442c281b90b4206ca737c46b00ae014c028883720d23dec7378e711cda17ac21b85589ce31ef43e487c31ce6399473890718cd61d5418887b0a0d3147c2958e6d1ce61ef43dc8e6f1ce21d2421c8fe8906f069441b505f85560dd282ec5a309293dee1e984390cc2104a726c2a3063d11ae02881c90cde11ac1034d6d809a05326b5c37f078111ae82e831b061a11ac03e807f00a60a0473b8e91173e35ac21d87bf1d1535ae23580530502417418d8e91061a39dc3e08e8891df23bc7998f350f7a3cf2477c8ef1eda1f047bd48ef8f921efc7ba446b88d619bc028902107a623bc20a446b88d6393403e807f00a641741898b9f085e)) (q (ReplayFast.packedGroup 6 0x44f602c913ca2c718cc33191618e721a2a8aac7550fda1dfa8a2c7b106363aa238aceff1e021c5489b8efd228a3b9402b91551dde02342fcc84112ae232c2fc906108663bdc1e4803107c20f7c88284d322be13342368f051d323c1c71f82d905ee01148528ea8a2bf0f248af45f980ae0704420884712ae2414465888d03ee17e432c8f0720c210cc77b915f80620f8488284d30f663c1416c8e98a2ab44dc77e8057011a451e42089571196211c482888d00ae1f0478381f305d60bb48a3852b1d5107ce0e081f703e619541348f030e5e200438c5145a26e3bf433081c9228a3bbc104830f1e0e1ee48aa515d846e0dd28a3c66107a6104c3d884330eaa3bdc8a38f04a2b73bdc8acc433082141fe83f88caa28f00c488247b380620f8488284cd1e0a18d43d95145a26e3bf43e39154a26f19841e9843b08211c567808eff1df20f2c02c87152286022442488471172241446f888d228a0bac8a58ee5226e3bbc187830d1e0e439c75451379dfe01648a18089108e2414446914505d6452c7728663109222e446f83cb226e3aa48738f07228e194c78188010e5e3fec345514780b23bfc8a18089109222e446f83cb1082255c46584030a0217b42aa8559099a11148a3515787b60a04781849f1cc544de02c91430112211c482888d228a0bac8a58ee5226e3c1c3dd91559e0a454e31a91518cc645363a3868aa297070432d81f6a28b01648a18089109222e446f83cb22963aa48738f07228a45328a5c84112ae245c41f89552295453e3318742a29b44ec772514ba2963c1c32b9073228a3b928a5c3cb0cbe44dc2908ee50f5e1ec40e0865b0e9a17f434b88011e05452626684eb228f0f8477b410982b6002c0cd809b01de042473151458cc611aa89bc663039244da8a1c029006200b474c8ef709d60f4431b844507ed45060e082ed03ee44f689e8884a277197c32d81c10796210442488472276255c45c89050e62245c46f888d1e0644fc34b874d0bf944fe1e581c10cb607dc20182eb0a021ec289dc65b03820f2c4208849108e255c45c8905122e237c446840303ea1404134913b0f61423e77c8efd00b23c1c8479132a27b255441f808c8f6b237489081f48e2b3be438a87b4a27718443a687170bfa44e634b8f028f6b3b9477e80590796196c04688491172237c20185051d5207044238905111a07d40fb82eb0a0244cc783908904d240c4731849f1e0620043da47159df2016477e808d109222e446f91331e0e198c0e487151d5244de18d8208a26b063c0228e84a2670f2c32b850308051c5677c80591dfa023442488b911be0f2c28284030ca63c0c1edc2831cd50c1e1ed8051060e3824036806900d6019c77c8ea91dca3c6473187152263105c04c471583820f2c38a82151dde02642238efd0a0a100c46e88db120a24cc4468867068a0d1c17590ef03f23a64073811702b544be0fc912d85d60d1238ac7151dfa42f62238098a123070485e471583820f2c282840311ba2414446892303ea1a0c136871f0e290c1e6c88d8d2122087c10b83071ddd42461ed9091082e108c2158ef91dfa42fc78287b71e0e147489150bf801a007432084e907ed42461ed8f0100a2424403c807700e63b947548e630c9e042c71f912d1d3200b485f512d801a006400b8d911b1a063c06b847f091606ec0d981490b921392848c3db1e02014477c912d2262022c32683cb00a2212442388b9120a237c492888d210e1a0c897871f0e423aa478190e70bda424478351319df219341e580511dfa022c42488471172241446f888d210e100c89785051d5144be028807500de3b9473181c101d607d22a9c18f0aa544b603d8673005a43b474c818f0aa644ae22c8b9e8aa7003400c84eb02910f6e78083db1dee3824214803100a2154c03c80771dca449c75451298bda1552893c2170c9e42fe0458849108e22e44828925111a1a0c38f87210e2b1c54781455387b6154c7778e091b22363485f8217060f3b940388e6302160d1471f81fb060e0c04149912584ba093c1ba51238bda156288ec311068942fe33983db08aa3bdc7048429173d154e77b8e09085200c402887c90f7e1f1477e8f071e0a17b43aa855300f201cc28e866b1dca398c3d5864f100243641368f028aa7382410f8ef7085200c43398ef908aa193404583c9108221244ab88b91196237c1f08403099a14042a943db9dee42fc01c80371d320f6c71f5119801a006427682d902990f6e0358ee5038201b477c841b00ce398c78c83c900a2003400c8017031e035c0a48469099a0f6c46888c9120a255444688d5210e03ac0fa81f9042a0bac1a28eeea17f3bdc0368ef90836019c731806b1dca01a47548f191e02014485f82151dde447488c8e3ea2432414446511f8aee123a88ec1c10792027423683df11a223244828955111a208c46a800b210e100c0aa80eb03f144660368673013211446c88d8d068e0d1415191190762446e2f681b8a23301b404c845100ce01a400680170bda06ec0dc8197032a06bc1ba8577049e123c06c50bf8382106c85f91178382106c1e486830e3e1c847818715110e223c4ab88b9122e232c46f83df0806439c35585011e0e17f433288010e9a1eaa38ac1c103ee43cc0fa82eb1e0e09a433288012136184438a511584c20364234848d1dee00c41ef5113801a) (q (ReplayFast.packedGroup 6 0x3a6477e818f1d0a13cc8c2518ba3163c022eec1c1108e241444685dca31717e47838059230645c677291211d52070432b91711c7e042c73181a51b4a2374482888d229607d48c4c2eb04d241aa6d2c3cb080614046d2512187960bdc873914b224223728b8c5f91e0e01640458657109220fc45c895511be42448b88e62a30717e4783865700b20fec03d86631cd60f6c13491570aae3c0c8bec8dd0d2e241449a87070e0a1fd438f868b0d2218dc40f85ed08a545de02c808aa2e30f2c873916b9d5245860d290948bf3197c89e85f8a2b7232c4ab8841011541fe24683f48f67015404545f99e021ecc772907f1df217e41e9865f1b223634014803121da3bdc31b843308260fd42918527228f122c23f85848bf314a477e8057228e17e477751478a523bf402b91470115451631b9170a27700c48ad511b8a4616122fcc5f9011541fe3d98ee500ae3c0489d8efd2236015c8a28eef20fe0d128a2c057228945662908176a28b022c0029103a206451475451038cb6015c176850502be43ac4338933220545160168e9921da063c0188ef700523a1427987c71e0944ee78087b31dca015c88d91430115446e423913b120a0bac8b5507f8cb60f2c175831122963aa444785051172237c20145dd83ea09a4081451987a218dc222804907ea0fdc245847f09ba161428c85dd0ab11ece32f8d911b1a072483f8ef90a523bf41038209230e0c5418d8ef71d520f240188055011621044ab88cb0f6644141f08f05099a18d43aa877f07224152294c3d30cbe10ec294507f8392197c02c820704120bac18d8ea920fe022c00291431dfa14140af88671266236c2ab507f80b2212445c8eaf91be155e1ed91571e06194c84342519dfe094430e85570cc21c568c391590d15155e83f8f070aae1c5477282131dde015c2f88ef91d5e44f439e860b2236084c7778eaf0e7a1a4430e84451dee18b48318f049d5f3c1c02b85f70be23c043148ef7228a3bf489988dd120a223489687471d5d45162229180a0ff187432f914c8e2b155c30e81c90cc60824345868f05d6451478387151dde1d0c754907f22b33bdc31487391e0141fe22284331dfa41fc77c47158cc6460c77e873d08761c5478051458cc607242ab820920fa0c3c7808eef0c521c5489fd1871ded423e3168f048dfb1fb440c45578dfa19842ab5073862a0c641ba46fd8be23be402c86fd0aaf155c30e91608aaf3c043148ef707a2155c33091588aaf17c477c80590aae1bf6331865f1dca3c1c8479143011220fc4aa90728aaf016478086291dee189c78285f50be2155c77e8001109222e446f91331e0e1d542fa85f11092211c45c890511be2234201913f0a0214148a28ee48aaf01648a1844509d2022442488b911be100c280855684a33bfc12886fca11b01548be507f8cae4232128d07f0c660944330916084a341fc83e8f071df2016432b913d0c12198c77282131dde1cf4128911b9dfa44cc46e8905111a0d140e082eb1d5f07e4134829884a3084c77783450e7a1a442228ef722860704783865700b20f2c3198d911b1a0bac1288269075e07e4443888f12ae22e446588df07be439c2348ea90dd20c0c12f8eae8fe3255c48b85fc852b1b9437487f11d5d09466c88d8d052a0d1c12f825105460dd41d985ed103d418e3f690630efd41f6319907ca0ff446c33091771dfa41fc78387470d1618d48c2c7b91e0941fe8c38ef700623bf48c28ee500ae084c777907f22bd461633081c9230a08228c3c661086618dc34751838392081c1408e6300a6460a8c2cefd06363aa402a9183a2a218dc31a8ef71e0a45f6018910520ff41fc0435177a26e446e77c8f010e2a3bbc88d8ee522ee182c2ff865d0cbe3c0c34b917ca3031d1c348517d9e0e196c0e08059079645f477e913311ae23544ab8955122e20fc2fe80870e9e00c40168f051dee3a648bfc4f305b21e128becf070cb6070402c83cb2286021c420884912ae22e448b88df0bfa1e342015177a2363b9432d91771dfa0d141758059211a3aa41888f07226623544aa883f010e00c477b86372299423602c83cb0a0a42342015177a2ee3c028bdc0a1020545e6022818f0146093c06a5177a286446c772865b00b20f2c04388411092211c41f8957117224144aa89171196209c46f888d10c642242019177068944e6301874d0d1617f43989138a2ef070417581f904d245dc75483111e0e1d1c34586010c6a1c5c7828f030e9e1a5c2fe51778a02042408a81171d3245242ab84451dee0f7c23691759c7e01140c78148a23701641e581c90cc61d0c1048ea905d60c3c78390e70a16423646a88db12aa24cc41f8867010e00140af47159df201641e5807b04263b940e48663040e0f6c8ab828104d23c0c73186970ca6100446e88d9120a251c49a88530e0a03e438f819b0d161a4431b911b08a51bf677f8715211a1bf28b9c6991e05423639e8661011f18cc345408d8cb24232000c08d0002023a8b8c4330d1145be1878208a2db0f2401883e08dfb1c5437e8efea2d722348a551698e52197438b51678a020bac0bb51658a162e9a89ec63322c11bf677c863322c63b9437e9143211e41f632f91608dfb196c0e08059227a07d413483cb011241f44208849107e255c45c8955122e237c8398f070cbe44fc308874d0bfa1bf478187290e2d) (ReplayFast.packedGroup 6 0x1c473180511b22363428c8ef70bf63c0c2f888d712ae217c8a98f05056e135c09b50e381c2002a2fdc73105060a622f8c653093e421a27fce99022e01c473186631dde0f2c028801b003a210442489571172232c42f88df21ce3c1c87184451dee0ffc28084ff099a0f8409b82b70be218743148f05210e3c043aa849f22e6186a1ffc83f12aa218c42488b911be21044ab88270796100c0ae83ff0bf603bc00550e38cc6438c15f50f98c221c5a846cf0705e3142c17890f889ff3a6427f8f050c5a135c1f044ff8c6a1d543c2877f0f620a8c1c882de87bb084c0458b3d012d088631b86351dee4234782409785da452a03eceff00fa382421f8096823700fc049409780fa382477f8ef90796440c867809701223bf42248011005200fc01e8ef71d3238fc269811b229e088477280650cb6100c46b8957119613fc1ee83e11e0a11a4236861d1e021cf434586090fda1b9208dc07d1c123bfc881809708923bdc867811aa2073bbc04b844f2123405c77e443f87a6198421f8410915f072480644ff8052010c8828ef689f713ec2b684fe857f3a647778f0505ca0adc5f342218a02140c886817682373bf403e8e091df20f2c75480630a0a046c0e0865b0806235c4ab88cb104e217c0488029007e00f474c8e3f022e134c005813501660f7208dcef91dfa3aa428280631dfe01f419483cb1dca0724331820905d60c3c783853321ce2e9c46d82210f7224cc4488f0510ce24fc0af88af0236045c15f8e9905b22fba847c3d107ed41fe8a5808d05d64564783507d8c021c5a80bc7c70f823c1478387470c6a3e6e32f868a9d5f15ec2bb852c9d0b45547804e6b807e024238ac03d0121094601e809281bb00e4269811707c2057c464895510c501f677f825100fa0374330861d0e29369617681f692570f44024907e8bef127c38245f589d613b48478ef68bbb14841888174820f0b64276878481bb03740838ee504260f6c777455785b20d1a1edc345068e36446c69017075e3f2474241079df201641ed40dd9df236446c680dd1dde041c01690ed1d3214a68bc818f03660d1c1a283b102ab0b441628374820f016403e85f70bea17c404588411092211c41f8957117224144aa882711be223420181071dca42440fb81f51cc609a42ee809b0016055429441078aae39aa06ec07d0c3a037400291431dfa45448818ee481bb016403e85f70be2022c06e88491dca22e47578e6a81bb016404590d9108e20fc134890512aa223484881f71cc60bb406e8106811b070404646579cc6042c71f4529a0623aa206ec1a51d5101f606e807d010214a471f810b1b4a398c77281c104263bbc32b8661230e17e477b8efd07920d14175892b1e0e196483e8269051207e478188871f36255c34588cb0e7a0f7c2368f00a0fb0f2414c873d1e0211b41ef900b225d24ae1098eef038241f48af8f0111a211b4482892b111a44bc134828903f21954781512f85320a4c38f873104763c0c381c6970d81195e2948e3f01ba369477282131dde07040858e6300fa3be41e5865b068a0bac3818f07202e09a40fc888f1172237c87386571d511c0e1098eef20fa0c2c780912f0e060a2478147038d2e09a432f865b079607046c88d8d05d607e4443888f12ae22e448b88df126e44e420185010f561fd438183470e3e3f2414d512f8526253c1c683468a530374040807d22763b941098eef22ae14a48974f9b879218d43198f051e021d3c88286971f3544be2fc8efd1dca3c1c32c91871dee0f240e0834505d6405c13481f9110e255c46583e1099a44142698f051d32063c16c814aa02f1d1c14c4935a02e0f82294c0dd22ae461c77b83c90cc244ec77282131dde01f46c88d8d20fa14a47808efd22be2344482891b111a24d48978e6322c20a6c1a28305061644928b0c1c10e3e1cc4781865504da1a5c89c81f90e060bac3fa87aca25f07048bd826905123c0c32a912ea2af037489d807d1df23b941098eef1b2236341a38345054645848be830922ad45f678382eb07963aa4193850b21ce0ec446d81b31266063c4338e9922d7045c0af516184263bbc1a28347054636446c6830b22af4494742513d85620b441698e991e0a135c08b8136a277037403e81c90cc6081c10483af04f20f6c2fc8efd227a36446c69157060244ec1ba51579e0e1f04777513d8cc607241038279041236446c6907322770974742c747053517e621d918087b70f6c78186630392081c134807b1df244f48ab85570ca645f478040dd81ba015402980071d52398c8b08e3e81bb17e47838e851dca037471f90ed0216398c8c18ea921ae19640e081f5231207da06ece851dca037477c85f91e0e44ec8b58e6321ae19640e081f504d209b47818731053146160c781b2a2d7037477c85f91e0e3a14772916b2276460e32c81c105ee435c0fb4e8581ba3be4742913b8cc20f4c89d4e859b4a3a1471f5137834a04026d2c10b1b4a398a742c0dd1df2022c8c38ef7079239ac3308841226e255c77e88cb220a0f7c1f08f0508d2134c31a8e990d16063c14880da9b4b0a0473540dd9d0a36940148031005a43b477b8e99091a063c13080dca2e3183430780269b4b17e47838059230645c232bc1a50cae01646d25183a2c63a1602c85f91e0e3c048c18ee522423aa48c58029006200b487691431dee)))) (q (q (ReplayFast.packedGroup 6 0xc4474b8e6702ee0d0485985ed071e06ea209c3c907c1041e8118f071c120234209807d0f6e3c140458e85005a182c2ff81071d31408e20980890cd63a12209c08907a601f44208849108e255c45c8905122e249444690231dca070432790f303ea435478382eb0cd63a5c3d787b11e0a1d34310868310023c0c13686ef1cc6442c03983c92236104a811c8491172249442089571196023404483d31c1201f46c88d8d039201e43378413201a081c218830f06020a0c82a8ef71e0e3c0c1e4862300620f843258683099a1c7c39087b71e023c1431d825f2211023603e8eef22b23824046805700aa014c7728ea91cc60a04105408d811219ac0468e8581120f4c704807d0002022c018802d21da3bdc74c843109d635ec209848d22260c1a046ce0900fa023402b805500a63b947548e630502082c8ac408d811201f44238905111a02348ac866b00fa450c8a982eb06363c0c77286491b4b07040fb408d8112023475443dd8382193c6d2408d908e24144468849117224941e9807d0f8a1efc7828f070cd61d548a1915305d63c0c86a86491dca01e420984311dee188c341871f0e423c0431d90628113382477c8059011a01f432683cb07ba140420188d512aa20fc46e8905111a36446c68e850a423c1c3db8f050bea3b940e081f703ea0bac134834105a60b1c2f681b9034a069c731837504da02241278f030e6a0a5a742ce091df20164046807d0c9a0f2c1ee8501080623544aa883f11b624cc4338ea9068a0bac87a47b587220dd21eec3dd1e0e01f433987b71e0a17b42ac855509d211522fac30d06890f7677c83dd223a023229ac1c10be209b43da43dd9df2023404b8ee51d520f747048059011600c401690231ded0f760e08e0900b201f432683cb1092211c45c890511be2494446840121aa07d417587af100201f43268f030df21a0c30e86210c3e188c7828f011dee13a48aa4097861e0d12046c07d1dde452c77280971d5202342909158811b452c7728eef1c12016429a884707ba2414783888d011914d6777914b1dca025c75485f51c110f760e0807d0c9a0f2c42488471172241446f8925111a10040fb81f505d601f43e291431e0a199478186f91d0a1a0c27490f0812f382402c807d0c9a0f2c1ee914105da025c014800521da221c447888b12ae22e449988cb11be219c88a840102b6066c0748534a2973bbc03e915900fa19341e58e0900b2452c280840311b624cc43388d512aa20fc46b895711960724290866d1d5243d4000808b05d600a487691150411452e777807d22ae3aa48a591598f7e3c1a8abd15722ca3c1a8abceef1c1201648ab88b91092022c018802d21da3bdc74c84eb0cda01f46c88d8d0f8a450c7828319062a1d54320877f224a1eac407829aa2af19b40e488df228a081c0388e630be23c0c8a9c07d0f8a3c143aa915190021eaa044ce3f21da042c04445f580b2022c01690ed0bea3a628a5c66d22930c6c8a1420b80ea072418d820aa28b0a041418e630be23c0a88ace0900fa005c8899115060d450e03e87c50f621d54782513f8c76455289dc1c9201a01f418791398f7a3c1a89bc055226a03048b551038392440a89ac02d011544be2828402a20b015c88281c91dc944a603e87b70aae3c1288dc4311ded4436218904aa20b015c02a8ee51d52440e186900ca1b301f43e28f05212313b4894508d80e6409a2fac5f5226941fe3aa864122fd408e8118e98a0ef19b48b7502389d644a280bc69910021c4a742c07d0d061f1430e861f1d0a3c1277fc69b0b0935a61f18554926301e481145f580fa108c1e584cd09d617d477b803122b60f82293c5272235214644785fd11722472270c4e10b0910461e98410909b0f4c03b852b082521162d184f88823105c208473d8b6a35a232cc95510a119564a3893080fb01f420b91811dfd17ee0d281728bf3019483f4529801e44da110c5ed0ab507ce4b488b506b103064338933108901f677f807d018207cc0398e6300da382403b8ea900f23b9433080510bf23bf48c38ef72302101c2fd8f0705ee141c8a683c91b22363430e822101ba042c74c85291c7d17ee1e485fb0e7a3c04314915f11a2232c4ab8905110e24bc48d91608bf736446c6868b0c0608843d8810b060a0c2c71f9125053507ce03c806d1c1201dc0288ee51dde084c75482ed0bf6196432a8f071e061cc43748ef70062022c4238905111a07ca374c661228917ee10982ed038207dc4428955107e022c018913e8a33045c2698039026d11162fa90771ded030677f80c100f90f6e1c682e681830f6c06043ff8eaa1eaa15bc19b02090976016811707fe021a060c0c11dde433c84840c19df238240608efd202e3bba060ceef00a2030403a806f1dca398c8a1865b04260f2c86c808b04d209b442488471e0622e448287310cba237c4468403011a452c2808f0705d61c5c30887b08183450c77780511d520f7477280711cc63aa4028800d0032005c6c682b70182042c71f818f0aa6051c0a480d701aa139c276825d04c20b8424783630aee06bc0d940c1a2860f2c04388411092255c45c88cb109a237c2f88f0309fe05240c3818f1c7e027405f80c1047611a457c84451dee11b478086330d321ca437444ff8bea452215bc0711cc63bbc8a183cb00a23a6408b84ff010e042c71f908d022e) (ReplayFast.packedGroup 6 0x224783802d0f7a3bf2016c07d1c12021410b8ee5000601e4337821f1dde36346c883f7005a0b441a3402d80fa382404282171dca000c03c866f1d321044704807d010a087c77782171dca000c8818ea9039201e433782070502398c6c68d9107ee4034175802d12ae02048868ef6805b045c016884110ca021c0ad810b033606cc0ca8e3e810301f4704802d010a087c7778d8d1b22085c77280790cde0fdc8818ea910be44f41a34003810201f477c864d07963824211808d0a02100c46c894710a623544aa883f11ae255c4658085042e3b9410f8eef012e01d403880f90a66398c0438205000609a4141910f01ed025e03e867308b2382477c8423010a085c77281c9043e3bbc0448533061a1d0c10186690bb9020603e8e09011a021410b8ee50392087c777830704ba3a6403e8ef90c9a0f2c7048423011a140420188d512aa20fc46b89571196020407c8087006243b42a98ef6810301f477c864d07963824211808d0a02100c46d893310ce23644a38853010a085c77281c9012e000c002808102be0bac10482030cd209a41408f031cc6127c07b40979c1201f4042825d1d323be432683cb08460234280840311b624cc43388d512aa20fc46b89571196085c77284ff012e021c08a81611cc6042c8ba41618a020724140820305d60adc0b0425d80fa3be432683cb1c12108c0468501080623544aa883f11ae255c4658085042e3b9410f8eef005a097477e808701f2022489c40f980fa3824042821701f23b9212ece0900fa023404282171dca072410f8eef04ba0c1e754851b0a420c3403a8f070e86080c3348281105a3c0c7318ef9093e2ffc3c98c4484bb3824016807d1df219341e58423011a140420188d512aa20fc46b89571196021410b8ee5022e021c04b80f9801a01c488a8656812f01f477c864d07963824211808d0a02100c46d893310ce057c17590eb11aa255441f808711ae255c4138085042e3b940e48209040619a41408f031cc6127c07089df0015023603e8e091df2108c04282171dca072410f8eef011a0c3403a8209040619a414091451e06398c46c849f128e214c03e8e09010a085c77280750392087c777830d04060a04731827f04d236446c6817502ee066c00f8011024603e482a810b1c7e44940ca80d4811b01f47048ef9084619cc754840d00fa3aa412e8e991c12021410f8eef060e44647828019042e3b946c88d8d012e13ac6b682c505a24154046820583920c3c3368204812f382403e8ea91df2108c33984551846025c2858f06860f0c1c754440d9cce3bf21fbc1c90412081c1809054860f382403e8085043e3bbc12e8e99042e3b9404491291e0d097677c830704ba025c783425d80fa382404282171dca01c4731800d08460f2c873850b11ae09744ab810b1196445471f409780fa382404282171dca087c04b8eee860f382408b802d00fa3be4211864d0796021410b8ee50392087c77780891e0e439c28588d711aa236c875895712aa24cc413883f10ce021c0af82eb0412080c33482811e06398c24f8ac921c502260e49076810b382403e8089082e10a4211842b1dee3be477e83d1010a014402b80551dca3aa433790dc810b382403e808908523bdc1e8842b1dfa108c77c8417010a13ac02683f70bfe1904782840d0a3a02363db8f06810b382403e808908563bf42118ef9082e021428f9122810b382474c802d00fa02242158efd08463be420b8ea9022e0214280851d1e0e02340af88671266222c86a903f1dc9021603e8e09011210ac77e84231df210a477b8417060e3c1c2078073217e01e47318f051dca188404290f2881f01f4704808908463be420b84291dee0f44207430787a219ac8664085910a255441f8085060e042c31e892b1c7d022670490b31dca015c8598ee50c9639c442380891dfa3824280807d0f7a1f0c7838f050a561d54754909b1d3243bc83f8ef70c4600c48938f010c761fb43c050b38c9639c4044913b1df9426e3aa807d005a44d489b81171082212417589571172426c465885f124a3c0c32490911dee42cc780861f21d31c8434150b38c8245543f684cd216a0ac409b50918792188c87e50638062022a811c19b03713a167ed83ba9ccf116487448479ce2022477e8e0900fa19cc3de87c31e0e3c143aa8e851dca0704327805720463aa41888e97213619ac7818ef908b214d41e58e6300de399c74c91351092211c45c890511be2494446840103ea1be4341861f1e021d04613502380fa1ef478387c31e0a3a147728057204644d40458e99006241fc77b502380fa3a14772864f1092211c45c890511be223486a82eb1d2e19ac77c83cb225d3a16336830f1d2d39c604488319dfa01f43e48eee89e31d5c2c281250995139627884e48c97022403e8673225517761408f031cc6127c60f408d85d60bdc4578ee4811301f4704808d0a02022428e8f070a3e3aa43df8eef1b2236343db8f050bba3b9487982f7110a222c4aa8933107e219c87a45dd839201e4337900d040e0c0482a810785a60d1a046c0891c1202348828089020e3aa403b808d1c1201f42ee8f070c961edc78285f51dca07048488e991d0a00b43338f030bda39c42ac85551cc610c4266826d1dee07d41e48623111e20c41f04e85820e3aa40448077204d177604481071d5201dc046866b0bba)) (q (ReplayFast.packedGroup 6 0x26c03e87c90f7a1f0c7778f071e0a14ac838409b8006026c754809f00b6398c0318ef90cde01ac0e48281040d027e1688003013601ac04f8efd01da037400240ed8006027c77e809b00d63aa40318ef901bb19bc21e904a813f026c00180291e0e1ef403e409b80063aa4772830f01363a6401f8061000a01b4048409b80c2001400180dd086a3bdc1e4841704423bf4194807d0c9e07046c78d8b022e134c181803911a22324467890512aa24cc446882310c621840058519026a026c731809f01fe07e4076815a81ff0e0c17982f506b222d44b488a90f860aea04dc061000a000c06e84351dee0f2408b8039038201f41108efd082e0c0c46489551046002c04d886311a22414446806d0c9e0c1c0fc815b04d2066c07f430780c2001400180dd086a3bdc1108efd00fa105c18188cf1266218428c82b105d60cf206ec00300c2001403680dd05ee3c1c335904a81bb01841108efd000a0c1c001806d00fa046c04a8e9900863bdc1e48623084a0372110c00300c2088218cc09900050c3e7548ee500c20b42183c3d3060e000a185c06d01250b461688830860f140428383251e0d0c16036904a860700e484842f1831e0b4e0a3801f01a90b460018221800a10f404c42098cce412a102c091008611420fbc63d1255045614c8fc70535022614c829b005b0ebc7e44005800601f4339802d000a3bf43e487bd0f863bbc7838f0520fe114404c4005805a3be403e8005082e106c77b84eb044100a60358088800b00b4001803f00fa3be432680051dca07040148eef22523c1c1a282eb0122019c731811511ba241444681f904d209b414c87351e05045603e864d0796100c2f885011e06080c39a88011ff9025e45c888e8053025c03e864d07961f143df82151e0a3c1c2768755227e3c040148ea907ba223c45c88df124a100c34185010e42080c7814029812e000c03e864d00d2047429081f704062554781891f21d10016001802d007e3be403e806b05a23aa40028eef0112046c78384470f6e3bdc78284ed05b20d0c0a682eb022a43ea002c2d11d52000c03581c9005a025c03e8ef907961f143df8f051e0e43dc276866d1dee0b4c46b8957119644fc78080290412001418c8315040a0f7a169c07d0c9a0f2c201850121b10b4603e85f51dde1efc783866d0a42452215bc21507b90a561da81b883ef07041e5888511aa07dc8b3840282c300fc75a415f88c61252099c03f021301a40484097800601f430e8623088900b603e8ef91d3200b404b87bd1e0e0d1403e841f0c9a0f2c17583111d5214148b590d1080503e60218090812f000c898802d1dfa03e47728e9900fa3be41e5815f1d52025c78287b71e0e3c140018e99068a0d1c18282e7021242f477b410980fa188401c84d7126a44f204bd12d000643dc77b8039022e070403e864d079643ec7838345060a0c2c04b81f9110e223c4458957117224cc41388df10ce002c200815b0136066c0778fab1cc5025e00181c104d2025c781826d1cc603c603380910167003c0814097800643dc77b834700fa045c87d8f070cca00e4311864d0796000c6c88d8d05620b4c1ba86a101e2421c46b89571196209c42f83df001604cc23480b3012d03c6134807d0c46000c38b872d1e0208141ef88c912aa208c431800b021203c40b04205800636446c6846908da025e04b8e3e840719948a8415f80063bf474c83cb00fa01a40af8ef70c4600e41018f050f6e135c78383e106221484467834302ee24cc15881152035080e74c80031dfa057c77b803900fa19341e582050806235c4ab800302be3bdc03e86230796232c1f084cd07be11a46c88d8d068a0c2418180971c7e11b414a82031e010816896850100063bf40af8ef7007201a40e0807d0c9a0f2c6c88d8d040a0c4418483031e0e1e341a382d306ea0a544ab8887056e07e214ac07d0c46000c6c88d8d122e232c88583df0d2a11a404b8e3f08da3c0431d874105290ade13482b71e0609b473182bf814e040a15bc26904bb1cd414c420581ee000a101c63b0fda1d343bf416180ce398a0afc043088e3ad207bc06901ed03e60168e9900fa3be4001806b01123c1c07c8efd083e140c89988db1266219c1a282eb061a45ac75440f9800600b403580891e0e3a6403e8ef90f6e3c1487b8ef70bea3aa408b912d21f503de0bb8011012100b60168830810f01ac048402d805a3bbc001807d1df2106c77b90f70f8a3c12042c06b012900b67778e9900fa3be40168ea9010a3bdc3118039010e3b9403e864d0f7e3c1c10a80f70d061c7c2f681b9103e06944008e630a6a3c0a07bc07d042a070400180690c9a0f2c490891f12ae2554413888511aa07dc0fa85f908020bac134811520d6002c0788e62810f000c0168ea900d202340438f06812f44940bc408d83920c6c81e40879dde1efc03e4085800643dc22382be805b3bbc74c8ef90006045c0428f07005a3b940358028805b01f410a802c80533be41e58003039219b41038281050645147318f0311ae127c4ef89570122209c014803d21c238fa042c3cb05e102067f08090805b01f432683cb000644841ee87c51e0e221c4478f0512ae22e487b88cb124a3bdc3118039222e0f8478084cd227d000e03e8e09010a087c777800300b2441477c400380fa382404282171dca087c777800300f2) (q (ReplayFast.packedGroup 6 0x91a879c387016e0632878c3b9103d43be7aa8e33083a3d7a876c3f30b09426e1bd909aa1d71b5c24750e9897a119a873c3bd21c73e543f44fb78e023edc3f550e18b1a1d4a86ec4c7025143661d685c30d41435631f81e6914f09d445384a6a1a3165435250cd8eb60bd2860c75d1cc521ee43d8274914b18fc0f2487b90f6229285fc1ef04dd42f61ab82baa167228413a45d38b1215142e950ad8c8618fc17945f18b6a17c284dc22704911fe62ca87f8a133117c23a5097897a14f42874fc38b7e3f0a848c789064d42262e3880ca10f07ec85650818daa1b2c30d507f87423fce2dd8ff2a0ef0e843f44ff58b7e3fd23b7c3850ede1d0a479c4bd0a7a1e4426d88f30fd141c62e083ad1fe941ae37b86a0a0cf0a8c17150458aee125226cc8f508ba13641ec8490a08318f48474447888e258a81ecfd90e8540ee1de9021907a1a9280dc57b092911be74c846ea02b117c237500d8c82088247bc65711ed3ffe41d89529feb1bd43504ff38f221fa27f7c67d0e4d3f9649e87249fc312fc2974fcd83de0be27e5c45f094d3f2609582e499db1da43b58cec9f873fd43504fc18a7e17627d9c3ad0fd23e467d081a29e0f19943d54f058cd6434a781cfb909413c0638086a0915b22b415e4efd8d423ee42534ef98b221da43a14ef78ace11d2777c5bf1d513b963cd87e89d530e9c2f8c7930fd111c62f88470914f229c47845f18be221b2753c66b06093a662fe89629ceb0c642c241e38096078a738c077209d39a62a9887892cf015c210865b0116259c2014e6795fa2bc40798aea80df01bc7d947b58f0a1dfc15187b49cc7047c157428d80e20a322fdc06f0bf50006000808a9c7f01cc10448c789ae231a273c07109cd38262f581ba9b2310cc44b4d8f8c1643e26c6c04703cd362e83381da93bf19144ef4d7b8eb20aba495c645009e24aa6bcc645009e0c1a1f9c0a507e535c6017808a9adf184430087848003001c00042dd80960b7449f4ac985ae07a24efc04f211d145e28b85110b09222e026888a80fb012403e49458c6e25124b4c2d503d118be15a862e92bb18d434449578c623dea4a3c661128d18be31781da92ab1184181494788720ba24a2c4330441104612683748187104442580c2927f190c0f449358bfe412a04ac041012924ce31c81e6912f197444b492b88d6081c0f4802d03cd249632281e88d1b1d24346491d8c8a079a48dc25903cd10fe036843e9233019c4884917807a208a488c04101212136327821703e9126602b82172269124e249856f09310a3614686692075139e146884c89c3139c270490f8a0a3a9a482c4511207010c043490185560fda47fc2370c3523f6186817491d313cc18348e7814608e2472c53d15fd1ca632e86330e521a2a470c331182123762828ea481130d14044834691b718d446cc73120d9235e1d98374856f199c813406180c20ada46ac53f160123460c7814a919f167424748cb827a04a2463c62d082522e61ad8326916f010c45ac63704410c2e021830a9163029406b48a9854a04a244bc72f0d110ffe32f83fe912b0aa409448938b46224627b857b0921223e0358852911713cc7df488780da413a442c5cf035d21c623180aa90cf0ebc7f7486590c2188c01c8921201e104a431c53f18452186311868290bf18f4110485d844213f242ccffd0405214e141884d8cd2081a005d015001513c67ea84f0909319b484c414f8faa053a423c3871f210bc602282f08bef194c2fb483f87124302418c06f208920be0e4904090570e247e6407d87a201f2413c0710129208e03380908fff0f4487f47fd8796439a3fdc7b721011fe63ea8e6883bb168c7f9418b82f6062a0cec17d0339068e0be81a2837f06fc0ee41d7837e075a0edc1bf03b506360bd818c831305ec0c447f386563f0a0d0c17d0341067e0be819e83f307040fc44038796100a0fac1c103e91fbe3eb87f88fd71f5c3ff47e98fae1fea3b0c7d51f951d4e3ea8ffe8e871f543f446a58faa1faa350c7d70ff91a5646388928caf231c438464b918e2172223c911088d1876488890e8bfb2444474443d917210f22fcc8b91091103e482840e8beb241446e45f1927e239a2eec93f11c115a649f88908aa724fc42c444592ba11121acc95d06b114d64ae88e48a3f25a428f446792d2119a294c969116110464aa84108a3f25143a9451b923a17f228cc91b0bf913fe48c85fc8997240c2b4446791fa15a2223c9010ad1111647f856886b322dc1ac422d912a08b221ec8970459002e415800a8823208c005440f905e002a206c7ed0c76441a200c66721a5017e02f85f087f301a438a42e987a60ba21fbc7df212d0fd6032908887e70f546bc43f18b8239d21f0c3d11af50f7e03b8d7087bb0f443f7432580ea1d0a094c18302510c6e3ef87608473072c11c42078392081a18cc3d508cd06660bf819883d7071c0f541e9838e07a20f2c1c703c9079e0e381e6861f0f441f9430787a20fe2181c7e10d490abe0e682ae85eb0f5c26541e3838e078a0d7c181035d0bce3ed87f285a30e2c7e0422187a20fd20adc3d107e1023603a808c826b19ac42640ff80ea453a076c079204103761e88d6e813716a47f2407d890e0fd2002c36906ca0c7a001c07d1df20014001809b00d2017c73185290121027e25f852c80fb0c64001843d1dfa) (ReplayFast.packedGroup 6 0x41f2146c28d105e01d40d7521b87ca473a1b7c36906be0dbc47f521986d20d7c170521781f6009a90ac5910d49484e153831aa4230b84171804b03cd483e49e88c0a41b00540484441892e110424a520b811a0a3a132c38d0286169c0cc826505c9482615280269fcb3f94460520785920662902c38d1f8e3fac153861aa40715548e752018b460f8c8cb84f490f70fc41d4887a826f0e242cc8137232147fe2d58198a3fb360c17351fb8ec60b9a8dac7a5236947d641c88c2a29f0e3c0bf82a323e90fa662e8bf110420fa48a78292a3f3118423182389ad311546b48458a3ef446422a866b0f61453e386914f068947ce11a828ea29f47cc0dd45738ae6160c8a78494a3e70a8c1db87dd23e547d61db87dd0f4a1e7c47f51f382fe0e3c1ba827b0372173c0d7911d105947c6024845a91ff3fac47f8374a3df0a741b482f903da0a3a8f6c0471265479e67d80eb19a9332e1ce91e6997b0dfc65e8ccb07363f648b351eb80e211aa8f4cfdb078532c641f8c32991b323441f8cb087d31d041f451e7873633528f2c2a706e9478607381a2a3bb180c2ff87b0a293463417343e98e8e0fa2208c5a703310fa639a81b905220e343ee81810b9e0ee4208880d0e9644740d791dd129e4524039834508aa1e9c3d291e107d215528f1c3751fd608cc30d51e1871a1f74151879f06ea08c41198dab0205477e0ef9065012211528eec94f229201cc22c51db821222128a4c067129d3c8679091491ef110461c682c3082147660248306a3af007c0bb475b8eb6186a8eac0671109474e2e781b8a3a302b408951cf88b611440369026a39b01ac82942c5871a05fc0cc82c51f8d472e1fd845084e30d5c13851c982a20bea8e3c3e3091d029e0538238a38b03a42e081a2a32b168c8ca51c38a9a3f828e0c2c306e946fe2e783b9101946f60a18198a37731648688c32a3731c4430d51b78586099a8dac79f0c3546ce3768724a36302ec84c51af898213d28c1c6bf230546b605d810ea35708cc4aa51a987363f628d3c5bd034546967d291a3873e068a8d0c0e91f51467e3878954907f0dfc3fc883f12ca0d4c8cec83b0781466e1d883749237011c48d519982b216f40d051978af6123a8cac1bb23270e340a180d30331434635b90d0821b037c07d80fd021a009c056813f033146462cc90f2a31f1d842cc8ff921e546361b48266a3170b24133518984ce08bc14c51838176092244ec07b022517f62fe889ca2ff09d48bac8a111751c2e0c782de8e131c24385861aa1f716ac87d473d8fae1cf237ec7410df944ce1bf9132a20f16cc88350f78c8243da835c3ab20d53f4e2d88fd29b2318dc6c8510b8b7e442a7d9c5c31f651266215849890c71524431451f8fb2147a116c1c3045910f60e1843ca2730e1c89c51658b8645d2772c3a71dc9255e1c59164918f00ec4ab41e58c8607923b7c5910edd1ff601c88c680c7018c3fe495b86fe256a7a4cf490f6e1efc3de8f40a2af0b348ab48e98c8223a28a9c3d322a52476027891c916f112445b517d875a3e947cf85c322ea06843c481510a6145ee2c585d6a17b42f412151398b2e44e28bcc141033145d61d687e89dcb16ec772517386f60eea87bc15b0b5643da8b8c59321e5457e2cb915e9acb16d42ea4d639aca358c2c2516f865e0f0a734c1a31cd20442005c09d0066002a8b5c5d522d3359c3f44fd38a763f4a8b3c37f1df145962cc818c9cb3140c72c44e5809a139482051618ba206e28afc0b9031922161dc88848913010486a42ff88fa12242c242fd85fe0d4417e51598b8241240cf5157823e35ea426c057109923a602688e88d1f197c347508b8a3a1eba812c6670e25373e006904a9b6f373c6e084191bb936ae00e908a9b2b2bcc0988ae8885f10bc6ca4da1a04a1a926cac48501b9360e02391569aa7012c86a4d3f809e435269dcd951aa634ec10a8d3e9a6f360c69b8d529b2b45646d04d839b0636ac1078d949b07085c10e8d829b4336dc10b8da09a6f34ec1088d36a2b3087c1098daaa2af18fc13281e6a1ab096c86a5155807e0522564c64315913ef60bf81b29087213c42141d99f7a07628a9c183030a072403c8026a2a30a24082514f8b0605fc2b9818501b60354024848ea297170c0d151498422000a8a2c59907161a928a1cfa7077d10de03c8436a283226c460502d82fe06040d941378cae2594352400b801604da6e9c69922d106d60bf81810369371681686e69b7b36f4210841d1b8936f66de84271ba5405e3958665202d0006015800080b30164201513d830606148b842ef85de324a89dc39f077d24ae33780791255079616b81e4a27302f40c651378d921b4c30d51358c7a18ec27a51338b1a40ea897c3bf225b22cc45f512b8fc21a7c2c25129895a0f9c22d512782ca05ac01350f9895a1b5c2d484bf0a9a0f8c87c84f50bb639ba890c5b50fae05ec2c78444a23714cc29b84bf0ab5446625f854d09ed445e1e883d5091d44563b987790c35444e2da85f11ace1752885c22701d6442a887c60b0bfe1e12886c45b08a61984813510b87561c047dd51098b1e43ca2f8c3a70be140262d9858f21e640242eb510781d2068c43985d8a20b176487fc10f21fb192c48950fb8332222c24950f98d0a101422850f78c82222c84790f5819e0662125c57b0aee14c2123c24b0696))))) (q (q (q (ReplayFast.packedGroup 6 0x9841794ccb80fe06ec2d681b9036a1ed43ed838d05321b64179834505b20b1c1d89125033132561078e408fd716fc77e47b580fe1f6c1c681b5037606e42d687eb1fd61ed41178291242e3f1c153881f0b9e3f5464a82f30dbe1b3c12d91bb0c360b948df866d027e20ba64ac7db0b5a173c7ea8fc7242e08bc1c68feb0ef20b348dd8199237e03348f3920b110907fe0ff828e8f6b01fc3ed838d036a1fac7f581bb0b5a06e414c86d905e61dec3b98779192a0a8c3da9293247249c41188139193a00743068fd5040e06a49394c9da22a009c100816924e5325603f8299101e327464a8ccb078622ec7cf8cd517522f6c62e81ef1a09327664e8cf919b234240f7927699ab335467d8d008fd706e41da83b107320ee43f58c95078622ec7cf8bdb24d231723f5cc9d19f2336468481ef0f261faa911d223182d4a5630686130e254a4e1c68375049a0b7a948c6630d1549d632f92750f59457e1c5915e9f3b0e2c7ce407f80fe305a947c579035d4a3604691bea517106c715527385460c728eac06923a9498e1c59262a47702b493951c38716166491d48038f62200c8e15289a4be2ea2943c06902e14a16836868b2507197c406528192521b0293bc3a324ed464e2d39192a4ff0dd42c080aaa4fb19b40388206a4a71bb4929527b8cf61c9293cc2f50b090ea61d49236a4eb180c345526585920dd2682d275187d1fae68287010b7e499445187eaa4ef341493ad26511463c022bbc577035d49ce4378956a4e30e340ef813f05bd49be03481ae916701a40bb42fd91660bf2325c64b128549b60088176a4d7005c06b52378dee47847d090d880ff01fc62d51bb876e48da26ac4d50e85453e8ce896480ff453c03f81bb06fe46ec8b385ab2326312286dd0db0211499e1da8fc680ff0a4403f8c5aa4cb1c04932432182da0c8203fc07f17b60dfc1d083c111763e7c93451bd8b4e46f203fd22307862f6c158807f175223042a99266a4d33c0461f5267984a020c61f80eb022149960758276a4c73e7416891fb825647ea361c12b0d8549860b58532a4bf020c612428d8b9e0ee4146525d854a047416f525b86fe1d0a363c7a710191b0e05681888be71b1c2f986c2a4b30e348c682dea4af1c4441652378e221c3c902509ba1360dec44c9236a28345041215255a38a03a47ee52538f122032916d22d22bd49463b187cca3930a748e4524f8d4e1fb412281cf05c120be1db85cf1faa186c8f38711051d0a36417828d237d1bbe11586ef04e949363bd82e4a4970d94133524986fa457a923c593031949163768789237d33ee67d8f018b7e3c02921c39f238949062038532a47f15b42bd8496a47b0734904523b8d4a3fe44ab50458ad6411291cc7e104660dd28f0c5c323c147d68fa8110a3ff034c8ff5237917a0f02914c5bd24513f767ee8878a46b108c79a410d8a5222840f7832f021948ce0418681044548c6056905c84d70d5c13582f8a43f0ea40d1521783060a947e352078b320e2c44d818aa3cf03f490b51df80fe305a74cc7f91d3248828d3c13f21e934861fc81ae996f039c1d491a691373fe4168470ba136104644d886c87d3459c65b410d9f9a0d5c137407f837231745f883e91042043403f8293037632541dc81810fba0e347f585cf19960dfc208837504661c2c39a91bf077e22f47d691e71a4217fc12682df05c2050c3bf4d2186fe487c8ef87630ffe1b543be87430b2a1d2c2498d20a3cf0e343aa824d05c1477e90f861b0efe169c7ea470b871a094c3854411877206043ee838d1fd6173c1b482a7054a1cd48df91e721da481c91787470e96477c33587a30821477e30d8dab00460f4c8ef522f8e82099a208c36921da0e340ef82c9033215bc2d585a708220c1c3a58450a40f0da41c686cb23ef0c0c133856f240d479e1bf8ccb192a0a7439a91bf0f120efc45d88c10aa614a405691e705f605448fb8884a3cf479c08751f7815a332c64a837f077e23042a980df021d43b61c686d503c2099a658c19701a643b203fc735037246fc3cf87a50b9e0ecc15187dd00fe06ec0c0838f1fd60dd45e18cb1095a47e42d58fd5226e1254247818f07ca0f8c8f7c77f05c501fe8df879f0f4e1e942e7818107660a8c3ee838d1fd60dd411981bb243e1ffc3a58747049a473c03f82dea017040c44244e1a0161b02208c55509c210422c3c139027e009a086c587104231745f881b9244e06ec386883f237e173c1db87dd245e30cc3a38c950b5606041c78feb1faa0f0c45d88bd118214a47d6855322ce04341ba827b035e105462485ab071e050c1f1819907f21152086c2a70b561e246028c490736050c1f1810d00f647da086c38f054a04348f74c9586760cc464a522f907e12b46194587904231741f4858717e148b67ed83c0a38f168c8e3522b9f4e0f022c3c587037148a691283c08b0f161c8a7c9651076488c1e14587a44e1c348df87a70f4a173c0c0829105460dfc65884ad0e821d1c2c3914f0375480e1f18492a29f0e3c85182e10aaa24748e745878f3e1e9c3d283b70fba1d8c3a182d10b0e3f54901836f229e467c51191b4a4070f943be9202a44f0a445e150a3871e428a912cfa70345488e19d8ba8a443165435f91b09a43459c690521f871a0b8417181e103263f5430d521d828606ea417c20b105e01c4442507d8bfe) (ReplayFast.packedGroup 6 0x23161d088c51fe53f960c092f7035d229648e88a5218e124a696c763265d2cf67f283c2909b0dfc7d44499909a2cf424c4cf58c861e02679ccf31a5a33d2679c76b19e54bde18b8374a25f169c27b4317862e4cc273dc39b225d020603380809ccb003c97b475b9faa1d6c2c24e619cca39841088e7aa663048c7e6c75d055d0a2e2df80eb266109c6145832683df07bc19982711f99228e4518272a3ff0e4c8ff467f8cfe020c11151798b4e0e4c0669178a07301d481c5345842238ca8f0c3ab23c1411e8238fcaa68717348804cf38ed233ca9a0ce6b007e00640a653338d724cca99fc37905794cf635c895aa677048c6bd4005800a0694147533986fe1a9299bc4c702520db42c250758cd641d299ac5950ea54cce3b587e6a6631c047e5532f82560af2896c0cd03310be614f839b25ca44b417c532d872a0dd2897c32b225d4c8e2d1849726461252995c6410f091bce37993298cea1c92993c0a906314c9600f8019020524b604b892ca6470f8c25c53218c021e0298fc5a30b0a11fc27e4d2d8eda34b298ec7590f01457e1c5915ea6370aac18f5319853e0aea95dc3a125754c5e264831aa62b0df47cc53138fbe0ab41ba53118c1e1854389530f8b7e30fa986c37926094c2e1be83c0a45b0df4916530990d64b9a983c38521a13fe69738ff90edd09de13b88baa60b0e84981c337077d4c0645d8f9f1fe5216e42d83c2a5ff1a9c3b182f2a5fb1d543d646c787661b1a97dc6610c354be637c84a6a5ef003408152f581be38161d88e04a5e71d5488787ac85a7011416952f185120a5a977c4c309820aba976c39b22e5371631d8dc4a5d718e40f4400584f2001213bcfa5229509ce13b835304e54ba631a868b0c161e02901c4ad2405195e32b89651fbd49a67cf8c5d075649a2897d12f0fe54b9e1c185930262062a972c39b077d4b8e01f8146a2bf457c7fc90d0a3330e948cc52e18ed2226a96fc5ff0f014b761d38ff4924b013c49252cf86fe390672083baa017007c00c900aa547004400c8090a4db0f5c1e884f4a373391470d810b1ced34361d08ff4848b0dec1224c9d8e1e46e20d6d2cf24da036203fc07f035a0a6a1f4c6690e2506b60dd83e9072216b40d6894d8e820bca0d6d2a303720ed40dd817f07d20e443ed92dd05460dd411a915d1fd616b40d6819905b232720d6c1ad08d24b741f49223101e06e40dd92a3182e0f0c45d8f9f1a1906b61f487790ee61dec3b192a303720ed40dd817f07221f6c96e82a306ea08d48ae922300fe3fac2d680d9063205e496780150022012447f870903fa06b470285550e8e1d2c88691d1209e305c33883c30f12253445f41ad835a06942c283270f520bd296ec3e9101e31749118c17187e4b5c60252db86f6092296cc8990491327609f813913f6327296bc39b0f2616fc96ad0e3078549de1c8927705e54b4e7448e49021638c2968c18f25354b3e00b800d01b14b362e183ad03414a3e1c8877b0b4a0bca042c03d0109452e1d6914a828b0fbc0a2902aa513168c24b857b09f9497e3a58492a3bf010c24948c7882e231a8e8cc490a8e309255cc60b0d150c468df831111090fa662d92a315720ebc151807f037206041f481bb05360e3c8e887dd0b9e1c341ba91bf04f60c440d74cbd83020ebc1868cbc9a1b27dc68651d193ee01fc55c83e903722f0c19492a3182e0f0c41f81bb11763e7c686cc5d074247421f4cab9054606ec03f82b10536488c95c874b10361fd460b91df0786026445e8fad07d2497c70d4cbd85024a3c82a4c8d92b20b4255ccc5b15720ac49118c05182e0f0c45d8f9f187e3bbc8ef928895734a8c0dc83b5037606d403f82b105360d149118c1710361fd43ee85cf23be1d2c3a38099197a387c41f8c8d234e2ae496681ae991b32343408d0c95730ed41c7827b15714b360848e1a95732ae41ba52cb880a1162963c235019221c2954c23d0fcd3f263b18fc8a3a327ec61992a902da4b1a65ec3c31182154c1c7807f197a47448de52c9874216fc1df8f951d514b1e1da85cd035e03f407d91a71572009c09c90dca58b184430487b0a587153425f92c187c640aa95fc169210d2ae6152836d039a11a48d38ab923cd4af633687b0a577231435052b9871e46f40a1929a9f2343641d685c31f214ade16f82e303cd4ad631f86e6a2bb1f848ae4fc38dea3f0a959c4bf0a9a168c1f184f482c705a40b18026a5630e948e251e58fbe4792957c045008e0b92956c66908d539f62d18e7ca5571c5401e801701a94aa67f98c50a54f475404951a78b560e3c8d352a59cd61c540cc52a380fe0a4a950c4c70b094a7e1bd83c0a53b1d5c3bf4ab982fe3f542d58ab8a5370b8c6c682de85c70b7c32182e2a53306a4278529787620c7a949c07702ed4a0e1d580eb0e0216fc22f88a6a1470a8c851519b8546466a93bc2e10c7e48427dbc5bf1f6d49c62d486d705e510462088248a4d70e841e05247809242e277ec5cd035d390641e82d086430a8c1904e178b46123a708c67b0e4d38162e6816d035d342633587ac9a0b21bc4b848299052022a44dc89b232134067088e050436385a67dc57d0ae213da67cc3ab1f4a478266cc5cf1fa9335632e9282999703ac08747b586fa491a162c715007a49aa03fc7b500fe1f6c1c681b5037606e42d68ccb045e0ed41ba82c5058e)) (q (ReplayFast.packedGroup 6 0x4f9c2c085711a7e47b424a43df80a210ac3ed83df27b2112c3df87b709d233d46f5842f1bed112e2bc83d3038e15c43f0858106e6191483a87db1bf237bc217c5e90e9620821efc7df0fba371c1ef93f11b990f7e3df87b71b6233d46e540958d2e1c843604009a5f6355433c8d4d07be01446a293d90af20f4c0e385710fc216041b9864520ea35749cd8d3d082e191c97d8d550fba0254493871b0d0200246d2879314bd0f7e0e380511a8a19149cd8d3d03824f643338d590af20f4c2b887e10b020dcc83a8d5d0c8e105c02792fb1aaa353421780951aae24a434b84ff0e9e356c56487bf1a8102569ec86671ab20374234891d04764bec6aa842f1aae4ad4381405187a61f841b885810fbe0dcc2bc83670ae21f741b681c70792112c31184290a364e6c83a861b0c8e199c04a805100ee01cc036840b1a6a0c9c1478d311a7a35746ac82f704da07046698cd119ae07e437d879710a102562258429038e146c9cd8417084a025469e87df0fc20f4c30d86671ab215e42b8858106e641d46ae8d4d1aa20d9c1b683df1a6a0c9c17b92b50d021d2c64b451b8896109421484170a363c546a6451b8c8618fc2ff862307920ba449a805100ee01e40368d351a7a35446ab8d5b1a62193c9fc8d590d2e09b428d93f51ab9146e0e0874f05ee146c04bc09703f1112e97d844b1aaa105c78a52fb838e18e497d444b884e105c6f2844b1be14fe63f087dd0cce4fe29cdc7e10fbe0f4c9cd53f98e661c4a9fbc7df0fba19b43d553f58fbe1f749f853f38fbe1f7468447fd88361ff29f8c66b0a3a1eaa9f7c4291b8533d63ef87db19e94fb6039810299eb0b5c67a53eb8bde378297dc7e10fbe0f4c97d50a1808e0964850516d87a641d28add15b22d94fa62f6909e89d31f6c3db93db1b7213a49a5506380ae248c87290629ef711b47bd53e78fb61f743a58818a7cb13a43bf52b58fc21f6c38f87211aae096c95a50638852418a9f1c423085236fa9f0cdf1084635429efd3df1aa2375420e8dc6a7bf4f7c6a284211b7d4f7e20c84271a9136ee3de87c91b754f766e8841b1b854f6e3df87bd1b694f663f087df038e0f44322861aa7af37646e4841d1aa94f564ef84ab1af1398e35b8da085930b2473147bb874216343dd53d38a8a16246b253d1873e16dc72d53cf87121ae46d051bb8fba46ea774c3af1dd121ce0748872a79b0cc497253cb871a3f1c91c8716a793118424a51ed84b22472842c25923d906fe32d9084807700ec0df50e3874216ec87192aea78f21ac7ce534f8b6a4d3c83b53c58b3613d29e1c20d1c254f068e28c40a77f15ec2b784f4a77b17147f051698b6a45a29ddc5a309e94ee62d081989f63166c2a58fb0a36f0e341b491b69dff44d437287e11dfd09de13b83c28f770dfc6b2916b1212244c7d6883b24b61eec1df504da09a496a9dbc37f0d72408494f53b58e4624f448653b3866e4eaa9d8c66121a54ebe2ec8477260925563668954a75b0cc49d5d3851f814ea636e877705e54e9e1d68ff2a6070de498153a58b6214fc2ea53a3875645aa8cfc237233d3c061d58f00a62f0ab498b50bd870242f2479c5bb11e536862c68da0a7430e3c2c3923d05cd3a161be8e84a627060c9894543974a150c5cf539f87121d0a0a4c01f02913a16742818c966b01d43384b13966a2c4a90fc0e7243d4e7600b800d01a94e6e337861aa73313e427b877d009208829cbc5491855476624691d8a72b08741078f1ea293452418753939eae38b29c8c5b51cb538b67138e2d1c714e3e1c882f2a69f4d3c4b85169a2d2175a9c6c5b520ed4e2e1b1835b05c14e262da83a11cb54e1e2ec938588ee0f0a9c1c2a707ed4e062d682f2a53b190494e537f88aa0f441f2861aa56f0e8439e42a580220a9409e92b6a37b0e3c8de537d8a922be2465c4c311954dee2148f52a33706048cd53798db24a3a9bbc5b50bad4dce3d685369eaf4dcc7ab841d1ec54dd69b98e271c5b106c7165373884610a47a64cdd8b16162466e52af86fe49aa0aed2af21410306060815c969f162c2c48b4ea6e318d431c82e0a6df3e5483b536d8742453a8a4c04f22914dae1c8911505e545ae2da916aa6d316a42475367854a0db41539278a6cb16ac24748cb854a232a9b1c39f07812cd659891991669478e1c691e2a6c313143ce8530a6bf3d747b684231c614d761d9880ca63718f40ad51d98c7a4762912c36306b60b9a8e0c3b30f3e4c6a78ac06d01293bce1cf92249dd346d44064ee18a7e151462342cf859e470246bc7dd0546235a706d1dd2025381e5cd8331173934067068e1f1c0e084410e8d009c3f383410f82151a01381e70382171dc138367068e1f041a08646804e1f9e2a083c70f4e0d9de63ba41098e0ca6b74d6c9ae8211043a38529aece0b042e3b9a9adcf091c72083c79153598a922e7a9abc6410efd45261c68049009a452292cc34524b14d561b4835f05cd4d4e2e881baa6a30e3c0bf92099fd648241ba534f8c3a175a9a6c83d07854d2e30585ff0efd4d262a28b88a29f0dfc8a7925aa68f1a043e94fd9a2ce0dfc7ec53319f5a1fe2439c5b7073e175c43981a2a65f16342c585891a4547be2a28c1285c70b8c8f74949929223e428651f586622bd2596c37b06fe2cb273cd1f50785391e73c8e1d0216391a8ebc01723ad4bde89c8fdb253d) (q (ReplayFast.packedGroup 6 0x134228dce230a33109471744e180a207941e883d327be13846a384d089c301440f283d107a64f7c6de84d080a30f441e993df00a2135c268c3d507ae134226bce3107a60f447a9841d1eb901461e983d11b7a353a011c023206617b41e983d100a2146c2f78db680a30f4c1e885ef00a113462f284138bc216120f2c1e507a60f44209444f88524a2a209ce25078f106471541e5884e104a06bc59908de4512011c1e513f617b42f38015030e008c4eb84d101ae188c1e384d7089e21d428c84e1131a4fac2ef8fd509a617245628aaf146618b6074914a8bbf17bc6ee44e1817225f21e3c015030e008c4eb84d101ae0f1c55a899309c202e42588d5f1ac2178c7ea451987aa0f5c6b185df1c9113864c9915f15b50f1e4eb83c70aa213821e3c9fb03cb166428c864313ba188c4eb83d1121224344358fad09ae24f47ce895705a2451409580ad03ca1d8c31686a711924a2424984ad15b61aa456d8ac712ee0f1c3b288250de24ca2321c6230c8624244358fad12ae11b48a246438b321462238c0b908e1188e31190328a3314642eb46238bde0f446e18dc10a35134625584d08bf30e841df44d18b3a134228dc5e30bce3f5228cc5b313c913be29f89f289d315144f544d790d63eb47ce84d705a113861e883d70b36138427b84e38ec604ac90344e187a20f5c9e244d38fba171c7ea44d187aa0f4488b84910d4e12ce05691c2889f1344269920688270f4c1e884211e950b5e01e91f085ab1894341421f8c761fb485b41e58c5213a20f1c4f7201a13e20e0c4850c76056c27784e30e7e1fb477f85df096505e633587fe80134fa49f38de100124f6449281c11b660b5c6f587c30f7205e20e0c7c10f9205e66f7865f1bc9025603f8b2480c74f6c6dd8df880bf1f743ed8816807301b44884009a7ce00246e892fb1bca00dc0048dd125f637941e987e10b020dcc2bc8571038e190c83a8cf51bde1efc6d940379bd61edc3e18def27ea3782004d3e70a3600e420981c11bca02546f58063006e078c6b08047218e079c0bc82d51aea1ff44648ebb00121f748508d7300be37a439a8ffa82f336cc10f81791a99078e9f3851b0072104c0e08de5012a37ac03180371bce19341e5800903ca078c16a87c51b65079631184e920de11b46f585710fb615f46ba84fd09ae331c5588d230d621d9428c40378476104c9f381c11bca188c0048de7006e37a434b872104b2358423684e109d100de9f3803704b2358201bd3e71bce08ec20981c11bca188c01c80090fc215e41b387dd006e11b427488cd089e213c6d382171a9a010448c8d73013a03140c38109035e06ca04ac62300121f843ee864300c6246c6f38d6108da13a4466892903ca08ec04a8de9089e369c10b82150bf1079632181e703ca01046d9821f1a9917e66a68e4f1b6507069f3851b0c72249c31c841327ce00243f087df038e379c2fc8de90ca61a5c334861b0cbe198c6f78da7038242146b041c1838218a41e584e911923aec412878d037d19a69f38de70bf237a434b84130c5218e428d80090fba0054499823b1236358423684e9158a2abc46686f5250117e639787e10cba1f7438945e98fb61f7440c444f850619a438e444b8ba2206a209d3e71b85018e3f087db00c500e69f380391b85018e31f86ea80731cec31c86e50c52112c01c812b27ce146c00481c70bd21e5c2668cfb082623244698ebb0bf245dc6a68041089e3ad43478d7d00c637ba3cbc7df0fb61dfa2f4c12b0fc21f7c2b887db0afa13f46f5879709ae17a465d8a550d6e186c3428cb88e771b94225812b27ce146c00485710fb615f439d864309fa37943268deb09ae32ec65786b710c91cee9f38de50c9a1b9431493e70a360f2c00487e10fbe1f6c3ee81c712361cec6b0872108da13a46f48cb314a6293c65a88c90d52186c41286650f1637ba3a4d3e71bc91cee314864d0d06248480784e91ac11b9622593e70a3600243f087df0fb6379c31f86e50e3e1ce46f2864d10ca133426b877f1bd51bae12d86ea8cf31c7c40c444b88960b749f3857d0ae219e427a851b0012354c6f3873b1ac205e43a4473b88da328c2a8909e8cf3112c02593e70a360fec004873b10a2358433c8455194611b486a8de68cf30b746f587db126a19e46f349358c72249e3f087db0e721b92428d3e71b061d246f347978fb6329c3b48caa8e934f9c28d83fb00121f6c48d82590c7211546558ca30d7e322a39dd3e70a361cec6b0817984b205e239dd3e70a36112c6a98de705ba37ac3ed867988da17a66598769195d13a601b8f7a88974f9c6ba43e98fc21f741f4442f809625a2004c417001244c4217844b01ba4f7c2f484e91a9a10746e145e9a262105c22580dd001210bc9ef8dd109d317ac3ed87dd09d1146e2c085710922360c24744e98e8a205a225c42f082e1a4484285810ae2112c48e84910e76125a225c5810ae21b6c3a48494885f10bc8988009082e4f5c6aa8dd9123a249406e89df0842464c9f08e091bc910be00491310896105c06e83df085e13a46a4841f0bd63542274c423085617ac6ea444ba7c6352420d8d44885f002489884170896352420d842f1a89112e00484170852108c6df842f923a24948ca89de87bf35342118dd080a3370c6f084191ba1002620b80511e2a0022028c05125f6105c1ef8dc901ba) (ReplayFast.packedGroup 6 0x9a060c64f00ae086401780c11b4a022c312884110fe0cb40ed40c180ae086401790d680c3412c304831880ab015408b80c100c101f62758d6c80474fa4011406380860c3a030c02f0f65008e03083df004601f43ef85790fba15f4424806280fb40fc030c3df004600241b8837306c20db431080990cf203e415a82ed00c20fa469c8d511ab610946a286411116070403e82df1a66355c697826705dd0fa600483710b020dcc1b085790ae20db42be842b0852364c6fb8dc70c82222c0e0807d05be35dc6f982671ac60bbe1598241190d0bb66da842b1a810ad669e842b1b510186004836d06c21d8c170862106ce018469c8d51056a107c1f48d49026a0c7469a82ed19250186004836d06c21d8c17086210856108c6c98dd5005e17a431782ef10fa04d438d80611afd19e601183df173e188600486790c42361a33cc009043608546c2464990760cac9724621843608446d145e99b6a0ad46fb42ef86da0d9c18f8db51b520bbc6fc43e99aba002469c8d4106ce0db469e831f05df083417743dfa3021d2201bc6330e721b9a011d3e700121f741ef80230c4a187c1f486fd1b31008e3108023006e0f7c10e85e91b4e015c17580090c9219e4490891f124621fc75d90e50e5a35c46cf472d80121f749f987af0a0206fc6c4802f1b1519e632787db0fba19e43414649804600dc1ef8621043a17a43ee8793195908760048217043a36122f4c62107be00dc01185e900121f6c3ee86491b3636bc32780571b4a1c6c40c891f0e3e0b52324c62107be00dc004872d00ae1924001472d8046369a324c6491b4a1c6c48f87db0fba19e416a4621813235321efd1811bc900de8c08de50e5a026401b862127de353201bc03707bd1cb604c80f88c431f7c3ed864127c917a63ed87dd0e6a20621f4c0090c4a18846ce40f99a9a10ac6f0408580da03e2011c0230e6a0fa2011c0230e3e17a2011d1811bca460481f872d065200240018dd11bd21e3410e8d4d010a1dbc01187648f1b1f746568ca50e02127c64882811ae51dbe0358827050202ca3b2c00906e216041b085710fb61f7468a8d131a22340c3a0922f1fae0e8424a8cbf077a342c99888bc8e5b1cb481f93dd1bc91cb681f890307be3792378c4bf0a9613d2334c19909ee13e4024864108fe0882311cd6b1f4e478230bc80b0f550d7e1b4835f05bd18165ce8337173117e600a91c1193911b67b78e4908da3d4a2d7cf011f420fc2277c379275d13a629f916a87ab0cec1e143d386fa4f3200ec7690b2223ca00ac01d0c4626a400a853907a6209427443d3802a14e41e984e902861bc21e9c0150c0a185c27787810e5a19a42d785cd0b96274c00a853907a6283c4e289af06f244ec2fc88ba802b274c31189a9002a283c3b285d107aa281c3b789ae8ecb00542e885ad141e1e340dc401592fa17642da89071f4a3e7c83b85f1002a26bc31689e48c47174481945f99f4a3e7c7c6862320ed17961be85f887ab27ec2f283d48e5b274c19b89c487ab208440f85cf0cd1005600a8789237e283c3c883d48bbf151488943d79ace174a1e8c3ab0e0203ac3f54023893e35ca00ac015003b27ec2f6801c802b274c00a80230dda0f444ee4015802a179450743d587a60f5c4e589f30b9a05b429b43d18b164ada011c01507aa0f4401185df0e5a4d922efc7370029008e00a80230e66177a269c39f253d005694a801509a61d92309c39d0781005600a85ed037518369da85d8812f025c46f4015803a06ec309860d002a1c4a3b2c8070cd2208200ac01d0fba005425b91d30ec90056306860507a60f4400a868b08a120962d3926c8ffb0e7c985479786fe43423b7c58d0ff91cfe2118e248bcb203c9a9817f13a61f743b785ab0eca1cfc2e585e50b1a29145688ae1133e0e7c29f91068bcb4d4c3b7817f0b561cfc3ee87650b9617943cb89d3104a21cc4cb8b2d0a7e4312412c9d3147a4eac19d8a2c8f2f274c9a98ad114722b341cf882527491dbe3b7879713c920961bf890912263eb441d916724b61d4c9e683bf158e1d8c5438a93102f0ca48514797a6a61e5c0bf873f13a6205c5228873133d205e2d985d712123eb41e883d706fe459c92d87530ec64f4451d8a31028613f23fec37f27a11e5e9a985a70b66274c2eb89091f5a281c8b389ea88ef11dc1df478d83021cfa3b7c58d0b162afa3b2c17f0b563f523a2c4ed03311cfe3ee8cd88bbf16a42ef473ba5ce23dc26d45e587aa0f4436d85e48e5f089c079887a8e3b20f489d46b187421ac2378c3d107ae44ba375c39703311b963b4868e8d630de498093048d1f0dfc81e468d8a163b6a334c7db02fe16b47ea46539fb6062a011c9a90046281a321c3a122d5188e0a887890a6517962d580d3092d17864848fad0edd007600e80148bbf0f541e890ea89a705fc2d084d2803b17bc1e983d108a600749064015802a275a270c5c50a5907967f8916680a317142974015802a105c00e8093082e183430283d307a20794028868d09a33d5c210842b084e3d3a028c1e500a21d1427084d08a37172c2c244e187a60f4428d84d78832107c71441e583ca135a268c3d307a238b2028c3d107a6105c306860500a24dd43448e3880a31814306841707a6014420c84250d1238ba028c41707a2389c0f284b907a20f4c9ef805103ca138420c84211a86)))) (q (q (ReplayFast.packedGroup 6 0x284a4d0c58f06fa396a4a6c2e10c0e18643c282f306ee0e5c4a68aa3132b285c5329009154125364a6896907420f0445e886b132a288450a8545275d26568848a4514d925a65398a2920122b4a4a6ca8d15ae2b94511859302620cdc428484786f616249c4473785c206e22f2c3970b5a25320dbc9a1132a0b843ed829b052626f40db8181076a203c7f583910bca29845088a4b14ce29945398335074224ca2f2c5e50e6e294454f8a8314320cd42c7883c8e6f0a4c1da829b0392072c2c58969138e1cdc14780df021e211c2a98a1d121a0f124e3c1c9038e37ec64a800292d329344b483a114b926f6149829585c20a544e549a185c227da4cac2e100f627644fb82e10b1626540898553118224340dd82e113960e640dc83b9136e4a7c9bb8aaa932b02ec4db496994ae29345258a5114ba0dec2c5939085c320544e782e1139625a41da83af076e25d41e188bb1f3e282c4d58ad122c925a617081b110220b844e5839913fe282c4de9237135523361bc8a38909f0b641a045e58bca274a3c6c39123351d861d0839d15010c7e1d7832685c3273c40a8811134a0df417083a1078222ec7cf9311036607240e581cd13c216fc68689a10fd20ed414787890f2606941938a9885c3204450541bd93960ed414c41539f3e4e32012c153134a25a450181bd004a07240e681c70f1a2334170876106b60c7c3d38a0a8ec3071c466884f14c62a743b088131531213e1be839b25ca213c720478d8f1a25d619889c68f1b07240e681c705c20d6c939831f0f4e27bc3c640259406054c4d286070026009430c8974837b280c0a989a50c0e004c012861912ea280c4b481bd134925a60a989a50c0e004c012861912d21e040a38fb1145a280a4b4c9a502a60ca41be8995140626ac1cf913b1fb2390445e89e70ec625a24cac9a506522652518c16d26852656501859912f220f44db838d132a291c50549ef87360e844eb816d153927163b18a8892eb1e040a38fb1145925a64358a928f1b16641be83c1109e453a2f2c0b70172299a0dec38d05c1054e4d28a030bca054c52381bd066e27041c689b7102627fc8c78978837b280c4d285e502a6291c2cc81bd13520e344db883d12f106f69a682d082af46fc144888482a7009400d817306fa06f44ba89ef13560e7c2de89c5146244ec7ec8969056222ec45e815302ae3e94435878c938b0ca419889c5138d28c62cc837d146225944d4874294630df441d913b13551d869a68760945b28c45169206941f07340e383da909f1d8c45e884f05c926866868f0114f90b860e681c705c2138c16f48cd87420df42cc88cc932b0e841be81cd038e166472091fb10a123367208fc910a117964d285e50c32183c3d581c9119a0ca45078322919b282c1d08995119a2b7a4caca0b07420df40e681c70b32268472088510ec61dac0958a8b05ce0e34537883d132926861d088cc8bcb26941be81cd038e17945738a9d15b60e6c1e98e41117a1d8c3b5886b151e3e7409582e7071a29cc8c889a08bcb0e8457085e511763e7c7f98a951dde2b2a570c33115362a543c890e295b70cc454e4ad18f26271a566c2111a792b1e1bf91a90e852b1645e93cc957f16443b4853d20991c761bf83370e3a1d4a55ad00527492ac62d98e50955f163492d4a478302291a549cf9d151304ac7d84a8786f20dec5304a5f816e062252ac7cf1ffe0f0a529c38f2771293e2c6914e948f1f741dc8fea948b4b9c8b88a60945b28b44f34a3d8376272c40d4a3b9356282c8f089bc94733e549824a33a096446a375c5ad0dd528c63b58769151128b64e081311349283e0e4801b004a07340b9929702ed281e7808f9520b527ee19583c293e703a408749eb935606c44d249e5833606ca4eec8bd0bc9275e1cf83a1148d26c668089b093a7284405d8a18939705fc3ed83971fd5271630781c90c32073418e832307661eaa4d7c5c3124d26a64e0876b1405267e2578492932f3bcc1e1499386b60c724c6c70d1019125e330908c888712dc25c8443092d0f1e268935f078e25f626b8e2292ef03e4412865d08a125a68a181a092ab0a8c84349358b360f8c80f85510af613da499c59701723a12493c39f2456487a491c5b907fa12a248fc23712a909963bd8265251d24662c593d092071afc43948ff9ad63e9c1f848f7a1fa0442479c5b10f65237e26381650a61234e3d1879d01f123367f98f950bc9232645980111d6921ee2db921e90e70dfc81083c090cb0e5c2d6814121e921461be86530bc9213e09593c68e7721ac7d68f9d1f9e1d0a0ecc76b066e413202bc59302621cea017c02f041e015c0ec8da484c7095413183749093118c081483da3d243ca413c073209d209634c866701f1202e1bf93628f6716242ea478d8346002e7ce800b12ad1dbe1f380cf0921027e2e2809e8ecb1ec446b87aa814b01248ec83070c820bca037c69b014a0c6200ac01500dd1d2600a8ee88e5b00549d0471b802a478a384c01526d51b9e00a923c8cf30054904464f802a4d422c3c0150b0d058e00a81628c5f005464e4625802a479a30dc015237517a600a92048af3005447f436f802a0dba2b8c015236910a600a908087d3005438443df802a449a1b9c01521f10bbe00a913685db005488a42b5802a40ba0edc0152125070600a8e6e81f3005430d4027802a) (ReplayFast.packedGroup 6 0x18741d882a3130e2c0c2c68aaf274a1d8c580906705ce173470284bf00120b3c02380a1263e094c06c498786fe02b41d882a300fe2914557876320ce0b9c0e782cf044a094c1218bbc930b266c1c782a3028646f44bf89850362263c4c391ff06760f0c4618c37188618744d2c58b0789266e1c782a3028646f44bf8bac930f46f40a182a3071e4a6c194899b036225fc4c78985015a0f0c4608553021e037c702898693370e3c1518143237a25fc583498f80fe2d524c3d3ab18a926161c782a3028646f460d897fa51e1dec8fe4979854636341734977a19218121e8c73d0ac20f421d1c3a3217d22462d1920705a204ac4b1923b112125d636680f892d30cc41968be4923310c429b473d87561c0439e48d38b164dda43dc37b271120be11392828bfb089c91085fd12e9209628385031d791ffe3ff8e1d041e3bc23ffc20d0426382a3f3c04b25d51d6e117828e8e930d8c7f6472f918618742da858d0bad006e35b801a87eb3fdc7fa409780ca025c1fa472d9d7a3b1c2818ec08e172f9c5b2813118411c2632f86888d3718ec34d80f88027004c412462f8026234a312c01312ed17e600985f882f3004c0bc40158026005230cc0130e911856009872c8c1f004c384460780264dfa2f4c0130eb5161e00985868b6f004c8b641638026058a2bcc0130c5d15c600986248853004c2b843e9802620ba1efc01308510dce00983e88623004c1ef42ef80260dca176c01305dd0ad600982ec839b004c15a41cb80261ffa0e0c013038103e600980f8804f004c01341c98e021cba0e3c379271106f61d58fba836b20ec9574025817a1c2c89c402190360c441a2401b8b2a21ca009c979139e004c2bc81bd039a0a440da801b004a26942cc8021255e0e844618f930c3a29c45228a6a804325a4572401b939e004c00d89e1141606d45288579255e230c30e8a4513ed006e4e789e10af20dfc00989d70782230c30e88bb1f4a061c8e289ea8027073440981bb039607240de81cd076e008400d87470fba004c0e3864f01220d1c4d84579836a280a197c6b91f5d07360e681bb039a06d440e87dd037a0edc197829a839b06d440c81bd0c2a183c30387dd076e07343458579205a17a22bcc1b5065e00945548a4d0bde181c0e48619038e1e044e0876b1e4107360da8a03036a16dc3ee81cd0c1e06f41db86070c3205fc2bc83770396008400d80130c9e06c44db89ff036a273c4d586b909a622f47d689a90fcd1d8607485c1132d16de0128a1714ca2a944c3918f155106f614c81bd139d0cbe0bf83931fd506f63b087dd052606d40de817f0726291c7f5839907660cbc1bf83c111763e944bf81b505261d840de8393148e1f740bf8feb07660cbc40987dd02fe0e4c7f5839906fe0f04461861d11763e9452389d9147e29142db8a77123228ba2dbc87b14690cbe4cd8a7f14b6290454d80e7065e265c2db881315c506f60da81bc8ec30a4c0da898515562a0457387611ad622f44618fad0c3a263c0128a3915c9263e4ec8ac10b2a453c43987630d4e28f40c78a0f0ea62a3a4c2c9cf036a280c0da8985255e22ec7d2898f14a228ea4c7c1bb0526263c4ecc0d30db628f24c7c9d9255e230c30e859526ee27da4c2c1b5133626146b588bb1f3e3c044c74a518362009251fca7b147e2b3c2e0892694971dac8a74a39948a2b4a4bfca3912fd27ae52289eb147d29162c683c492b71704426c0e910991b9619d86e4915b0e3446b4351866e0dfc4ad8eb306a222b251ec1cb038e0e4c1334a39930a0fc44c74a2d897e152c2984a29876a0a52511c5a905e528860ef86e6885f191421746c38d864b0250ec4ab1c2d13761cb93808907120c23c84dd0b0900c6018915a94330044006817685f30de417c410d87460432131c00904c51dbe2d5876e92570024495498d8302499a26bc42109ad027e2a5809e91bf173446f46f1876e2632318c59b0de112062d493a8807718c401d436f86ca0dba037c48100dd285636891aa9427002469c4a118012365a417c181105d200e40187ac83df0e8c0f749ef82fe32c217cc32b05f1279e1c792d0835b475c0d649d3873a426a4e5d31b2291271e1b59366937b0e0499949a186f239ea4cac33125ad0c061808cbc92eb0e248c1426b874609aa4a6c3ab1f6d0b3e00482ce91e30ca470f436f86e20dba18dc2ab0635229e1cb809b0dc6034c8ff82dd23111cde26184f688ef0e742ae8561094e229c478834b23390b8623b85d4852b1f6c99641bd804a06ea0dac1b512f106de1db8374836b0b843ed81b7072a06f40da8fea837b0b840dd8737076206f40e480130036071c3a38091068a26c20dbc013004206dc06a89cb015a0b8414a8297101e1cdc1d8899512ea0f0c45d88c11f3e154c4a689a10b6a2b4483b49a1959e3c0453d494d95a6332c5404295802600840db829501a906de0db873705c243c417089cb037506de39b81b705c207240e686d7101e25349478995150e26845388a8d15ca2b3c2df910b260a1ac419b92d714f622ec56e8a97076a3e7c0b6909120ed268640782e1147a1cdc40781b70dae25341ad8399076a49c44d086eb09e6497a4cac2e1154629945558aa1132a442c4e583b514e925360db86d70b52203c4a682e103961f6c0da81cd07220dd439b83b5052526864b485b5132a26845088a1d2216)) (q (ReplayFast.packedGroup 6 0x26a429849a78f4e1bc24d1c39d2459035e06b89849337141c7a849998b9a0c440d740d7934e267406b89c492df0e5c4d190f713661baa466c0c9019e009a1e5c6350c6613721dfd3bf0921035e1df8a05133a0efc4bd81f701ae14e44e183cb13a20e8446689ad0b6a1fa42f88789139226649a143cb933a15244ea85b50fae0f3c1e6817d0796276c2c58467120e175a1e5c2ef1402278c83886f512de401c1e5497b8a7e27c206bc0d7140a152429f89d513e207dc4e8899b037228342d389d10fb605fc2e584bf0b0a0f0c45d88c3203218744bd89bf08c6278c4d289da92f7221406f897a937f169c0b58311039a26fa4e7c88508ee01cc0548571020527162a289e8877f26744e889e306fe16343ea83cf079a16cc1e289071212244c2338fad10760d5492d87c7077d2706203847692f725ec4f144f98b4e12fc27c49a3809a222c82084dc83ef12fc2d389a30ef64a3c0a191bd03ee13f24d9d1d909b9267606b899d13f126c62e584bf07720c448df81af268626a629b854d1c7d26764ce89d0934716b425f877b028613e62a684f8933b4e1c19d89b293370cdc4e1432187721e9c190499982da26b24c8c8c3131718742ec49878de220824c2c0d713f10f2e1e583cd0b661282454c4c702ca04e4454498186fe4f324bdc3cb079a23a62d984a28fd7035c0dc46898b1a2ad43a94307872e16b405286eb009a23a4183863d09b9035e06b89d08963118407c43c987a62722185ccd50d11068e7d6886b1f3a271416840d781ae27541e783cd13c6261c0d8830b13021fac4d3817b034628044098a0d102a1f5c2df8a0508de16643e384671919068e4c3830b13021fac25f859b0362269c0d189db0a7217240c089e301ae261450680230b0a118c23085ef102228141e483ef07da0c4431793428793266c27a430b8bda0c2c500830b07920f2c33d85ef09610c2e2f6897b0346035c4ed84af0616020c4d94987935a278c4c3897a9313171451649818a8e27a22bac77b01350c2e1e483cb061511c6011858488df16644d8430b9c623d741858f52836b434c82785ff001a08820d1c46f1402204c2ba8815036a068c506847111764abc50244718fae26241e783cd08e226024c4c5951339068e0da8989074226b40d189e29313292456a8987873e068a3f5c54113e1165e33582e8834703a40d1457588de2802238c17d0b86119a0dac97b08e206d2237c57508de0e7c3f589e28aeb165c2ba48d78d4e22463b184dc88df22440da83c9079a235c2378a4291af28dc4c2881114912246238897a89633db47ae86e91ea5035e46b80d7096222444e8899909562aec23881b11449224606b84b1095627441e483cd1122262c4c389a310222674237c37f0b2a11ba4c3c9910b7e2622448c8d701ae12ac4e88891155a11c40d88a1e9123235c4e889851122261c40881b11455261e4e880d7096212ac40889c0912327444c288d70302035c25884ab13522af456187dd139e286c8c78a6913ae2a144c38d6b07a622424c3c59902f61f541e783cd117622f4233886b1f5a16e47ce82d1156e04ac3b18fb1130d275e7ef83372699273e0d888d69353274446b847113ae165e1bf85951351035e2cb80d7135926161d087ea81af165c06b898513b220444e881b1145620544e749d99486275e0d88a26939f28941d087eb143d26fe1f59118930b26fc4088815130927061be847115862aec7cc8aac930b27441be8985141926fe06b8a04937305b43d39342930b26e450045758aea281202bc76d00ad035e06b85510a7227444c289e893733e644f147eb9fea3ee43f549a987920f34237c6b708de434206bc0d711ae06d60d889a681af035c0da4891952200b453c41b593a225ec0da8597135a28340c087dd13d2459c3b48ff912ca226c4e189b9107635ac1e989a881af06d42598a0d13b6204c06b8a0089670f8c448876324024efc35384b31d0506d62cb89ad0362269c2cc81b50b7e278a4dbc3311fb106d64e8817b036926c61d0837f10a2271472046a58ec61a94353920093571da483d48d78b2e26b23f5c5bf07960f3437a84a081af0f241e680d68b2f235c40887ea88e30f241e692490b2e11c20d1c3cb079a170482481a28fd728343f5897a935326fc01689c88fd7235c40a83ad079a278c07487eb154e47147d288bb07aa29623f5c6f50fd52666258899893130f2c1e689911312266468686f51e05266e3b18890931f050c7d848d7940a27441cf837f245627441cf88d712f5261e99c876915661adc56c40d78d6e035a4c2c3c9079e25e63b4859120f6459a46bd1c513c5132e45d92ae836b1f541e783cd036a132a2bac811141911de2e68fe086e303ac1ce85b308ee396c1e2834b2166241a11cc571035d02560d8838f0546050c8de897f02fe025446b881a81b31cf45e740958362036403f8095130a46f41c781430b4e08e43b183711822163452289091f5a4e7c5db4371a37a0a8c1b883b102fe4492129d1bd02860e3c95c825305bd08e605183b105460b9c0238253123a058c4bc84fd119618042ba8027047203f40d740d995ee02564c281b101b202541c78143237a0dfc1d8817f130e1d8c55789630c3a29145d14987815a0a8c83382e70652073c1678253078608948a08b9481b326148de838f0362050c0bf833b078622f446188991f5a) (q (ReplayFast.packedGroup 6 0x33344fb8ce491471c044518f0094070064006814c8fff1ffc70a8e43021639b218fc1fd063d1ace2658475102a1acc629489f8b82227a359cc15140629045b6837d0d66315a524c4ab14730f8c2a884528f6b21ac3da4a03982a2c0451c8a031482315c52488a7099529265248915187929266418e5318e9291e1cb809b01a61b8c2f790fa9473314c60a8b01148e290462b83a11471291e58084751482291c68f8d27122a3202523ca41160211d40d88c57187a28d45c54a438bde3a32520c4cb102211d251bc1fb10cd28d607485c10c5a1bd48234a03836211d623a8c508d6b089496d44758376132c23a8c151406290c52086b5099628dc1d085b5146a22ec7cf938d0d421bb452386d709ba247c0e0928f0bb2218c3e087bd095a1a141a38f34948f3b842ec4a41899611d45808a410d69290e58084cb08ea203c1488c57148330f41e88bd8947f21ac9244a378742244c41d8a35a53e2f02501cc15140628dc489883b146928f61549124946f234c6184a0388ea132c35ac80f18ad091e066802683ab1ad40ea8246934319f47f792ff0f99227e1bd91a088eb11d4628472f8742163c7c9447598a6280c60a847518ae2f041bd86b39f3230f223ac1bb0372305450186b318a6132c1cb8b010fb62f041bd8249186230f451a88bb1182230c49e861d0bb20f1429c88631dc228042b1856510ca0f8c23a8bef113e0ee40bf8c0307360a7c4d081f302a2089444283750ae24bbc3974a3587860cec5d3489f913e15c4475c4c30e5d227e44292c702c511d690e877b09f509261bd858b01761aec51a917b0ace11d4475883b113e092251ac37b1212244c44c883b049309241a9929e849302ec35d8248940b1be485d4a03837631442658a37114e305451a8bef140a244c41d8a0307852816618858b140928d60bf87db056200b41a28a3494771b7c36780f893d70de44f54a3996da48b46184a35946a300a51bc6b318a128063c487bd236646fa359ca0118a519de33b86b30e4d28065808c1514022f6251ac33117de09947709386944b16cc075875d8df23f2a324c3790c911bfe839875d2579103e37f86fb081d25b635d872285fb0bf44b647038e4a49143e646a58662416a207c6a50e0508b6207822c943716342eb90050ff127b633e83390fa51c16126825706e91af631c92848cff03a450d44cb98aa2c041f48c150cfe315c35e8b8b09963e943168c3c8d7b0e8435e8bc1253e22f44358a388d7b1af411d81b116da16641d089ed255e21cc8a788bb0c4e3e7c3828c3c8cff2c041bf8a370cfe2e2c1cf83c111763e948e28c3c8cff204c629867f1782463c51a467f83021f740d88b6d0cfe0e6c601802d13ae2fba33fc6bd186206c45b68599045e204c629818106fe0f04439914f117a2304353886b0ad2255c0568a4b0ed22fbc623838d115a28941338c03174e308c0e783310cfd28de5808a3717b128e68c88a34946f30f451b881318a528de0758d6b118224f42a988bb11421be413987250222085c5d346bd946e2e2c1cf883f178228e45ec801b0522314a357c5c3073e006c2ca837f10e6453c1e086bd0d5e22ec7d28f9f0c5a41dc86c86510e9e13fa51cca37171623fc61e40b98172287a51bca3718ae0e840d8922d16d928de0d8881316da457c6294a3583622db2415c17f071e46f41518375015a08944154a2f8956154490047058b7e3fd435090770df61bfc381874f0d4913fe382865509fd28b62df92ba94571f7c82f4a27876e1f7411791ff01a60e4c0bf82c904ce180c8f2804b03d10b260bf839301a647fc1ba82c904cd1b0636086a5925213fa06bc5510d49002e06b800a9053035c41444ff81ae13fa3f8c0d70fe1103e06b840e86974abc7ca8f00829f1adc0a7872306960d247da4a25895615442594a1f9f1e255a325c64b0225286e7ee914a942f1b6c069904484031a141008670941f114433591ce941b18cc185485581ce043c42a88571f4a14d477b921e87d30fa46284a0b87c611421f4c1b9160206ec62a8c1507d2314c5058bd9187a291448489131f5a20ec1488bc1253e0f0c1cd8c03066e459c5f78095188d282e2c68d6b11861874502c3c518790fa61bf83cf18ae28045ec8c3d0b6629149e78e6312262f04618883b07d20f0c5f78a03866a2e9a500c9ff187919e6154857087d30ed43ee9217045e0e4c0c091e5115a0dd42e780d323fe16ac8c991a70592271c2b8826708c6118444286e10cf201d41f449ff8df20dc2113c39d044e45fc8b949f9885246fa4fbc28b1f723c023b2d1e50ec91a96352874287e3170437c80f3208e0fc24f8c3cb250927ae1d08f9720d5271636f85788247048c4e249e9868e0c8a4f1c3a106f63e5c78049e19df240142e949d1873a396a4e2c07502ed267638092b681871bd495b403390d63eb406b838b0b323e740c690d1022e00cc061498586fe3aa47ca93cc8fd71744811472f82764b021e7c72f255d0f3633d8f8a87930f9c88640d7933a0f3c4ce8539079a1fac4e289b9130a035c2c789e30b66175c489883b079227424e2c985138a26724eac66b13a9276e230846312f718bc4d843cd879a28321e7c97b13090f364e8898501ae0f3c1e69121117a27661be926a93ab409c20a89c980e622124e1c2ab0af126ce1d9879f101926b62629212935346fc25f85cf110a) (ReplayFast.packedGroup 6 0x197c68084570a8503662e881b90b9a1cfc53b81531152030406380cd004e01cc297857d01be08e405689c101b20e4c127919a81b30364534910494ef17440dc81530182173439f818f072629dc70281af06c6096416fc34505bd29de06080df0a7229ce056910491ef037c88244b591ee1762060c0c10dd6112a060c9c10ba203042ad81b90b9a1cfc0a988a9027e08e453984b50895136e3b484da896b06e40d5817f0fb60c1c53085df059a1dcc3bc871b096a1d2c25b44b580ce01cc22a8685053103062e881b90e7e054c45489c114e606ac225817f0ba21f6c1838a610bbe0b3482b87730ef20b64039806700e21c6c299865f08ae34049ac84b51c623db41e38f330006030478e4a73889617440dc85cd0e7e06bc1b28153115227041c98a6120ae29fa52cc00924c91cfe2e881b902a622a40b581a71482112c2efc17f14b21baa227d0ef089e1cfc7a540d9a65e03641e785de94c705ac18881db0155296609f8a6103b60b3414a4a41818e2a0a4e0c5d102a607dc40d47ff8b1a162c61b47cb897e27049cc41538ba229040a9473d9ada00fc22b41538ba2054c40d4239876a08e221bc39302fe05940b581a7034a0c4418b81db018e49fa103d1790b4e12fc1c9816502d60c440ed80c7245e249449f84f482a7081c29c81530ba206e40bf85cd0fb616b45308d6f14ea443c535855b060e10dc1c9881f0fda1cf40cc80ad018e0c643ab851701f20f2c3a5845500f613b239ec393031e053402580b304ce0d940d744ed8bb243f408941538ba206e410384370a7216b43ed85cd072605fc25f91790a9a161453084ed0ee2066406383190c1208cc0a9802700c204a4154937282a7176448588350ec6054c2e881b90b9a0e4c0bf87ff0a6e1e2497e90af1c0a41cc033873d0ce61f2a3ffc07900da01cc70283410ffe19cc39e47ff8bb2242c60e8c0b17ee20d419587d28e7b096452c44378b5a1f6c1c9817f02da05940b581a722221cf453c800f063218441579238840f16b43ed81530ba206e42e6839302fe081c0cc80c7019a0c44530881f0ffe29ac6b78347127e0c642c28757098e1e1453c83cb086e14cc9798e0500e2019c52ccd01175d10de1a38a59086e01b46808ca10c0a29ca3ffc0c7019a0c442d6817f05bb0a4453b42078b5a054c2e881b902fe063c5318a61103e0a4453b8a03221e29a405983471cd60b7410387fe94ef1f6c2e684bf268611dc3b885850cd61eb40e08e0508ca4fb2539c3c3118618741e28c4494c7063c0a985d1037217340b6816502d6069c0d28a6314f2003c53e804b14e208bc1a08a6920a61ffe3ff86051c8d29c62d687db072605fc14a8267055e1b3c2628e7494db01842c24a638ba206e40d3816b02ca05b439ec17f22f2076c39e82948167280c99280b294b7003c0a6415382a61744520c5d5103525c68958a1492330fb49dd484982d60694188874583b621c22ead1ff01a616ac0dc85cd0dc6026c1cc8a030baa207c14888490e8a156c22084ad0af624642494849a21e35bc97981cb1c0a212480047458b9a237c2988d6d247d17568ff81b907321b8c06981651ada124c3a5881e8733026c3ed91ff0b5617340bf84bf22f213b42c2846308c20c440e681c1081611da0a9c5d50b16163461b85d1037225c42ea858b0b1a30dc2e881b90b9a054c0d78e0502fe298c2d384bf0fb616142ea858b072629841cc92fd0c1219ac18c8477018e1d121ccc399268614e42ec89131076303c9818be882a705fc53185a70ba206e42e684bf0fb616142ea858b0152207c148810300e611dc29b85390f1217644838153181d175622585d1037217544b8c16502da05fc531917902d6076c0d38393034a0c4406380ab0b020dd439ecd7b14c117565368a630ba206e42e68a73035e0ed41cc8e050b6a175452085d7120e24247cf8fad14e21cf43a98cda8bab12fc2ea85310f124e344b8861d11a6296a536ca630ba206e42e68a73035e0ed41cc8e050b6a29843b88a6d0bae241c7cf87e914e21e2439e9343199e14e48894a6d897e29dc2ea8d090a6117562da85390baa241c4898f9f107629b439e9303179529ce2e881b90356298c25f85b50b9a2a1453983df08ee14dc53b85390f1229042ea93a31212336c7d6875287bf169c25f839302fe01cc08180a90b0a1f7c0048023129e153420283df1dfd29ce8bc85a7097e17341c9817f045e03f407d8571039a4c4c094836d055229cc300860902fe169c25f836d0b0a07343d6931d0a6e13e40304a858ba206e453185a7097e17340bf87db0b0a02a440f8291020601cc53b80d894c7298c2c4858b185d2a0e0668310950305941c98311029a031c0cc856f015529de29b8a770a5d29fe3f6826694e7173407d8a730ae129f60668a7b807e1baa53cc14d004e031c37540b381660532531ca630ba229ac06c4a6392ee16d45314a778a721e243214a75803e29ce2638e7494c70f0c461861d078a298a538c5f119ed29be14888a694db0e8498185f119c1091e063824694d70a4440f4a698a8a313a52cc58914b1299e2a28c3a94cb0aa414a4a6391a617542a28d1c8bbf4cbc62685df1811298626e86d9103d29761bf938894b730b439e8bd281b303646084a598b16349252bc40708a50f5e1eb8f0094a3101c29748ed8b66289447685d2949b01cc0134a4199c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15145eb45439152172c2a180cd148208e22a1c39302fe0ee411791e50fba26342d686eb01860b7c4e291be80b300d402c80cd07720bde063899901be29ca02cc643006a115c2e880c1101e016425b88a9077216b41c9817f0dd604fc06191bf0dda0bdc0b581db052a0b7c3538991078618341988c0685ef05fc1c985ad07721bac06191bf0dda0c1c22b88850d9618342a182f70d4e11b45fe46cb88ae203c60382f7910a05fc1c985ad07721bac0618457051a150c78e8f7505ee3b52321c5d1006a030440780590c85150e18385d10a86156a321cc13181e2f3c60c88ed1821150e0bf83930b5a0ee437580c3237e172c3ee80df09f2145c2c284c50a8611541e58dd30cba0b7c38d454380f612d227cc69f264d030e3ce87a31476183c16f923880b322a41dc85ad0b960e4c06991ff0dc6026c8d3884903ae1de4442823300b218bc06140c18ba203040dc42dd85ba190a273c5cb02fe1f7425f85a70b0a45e441086d5015206944d88477139e1e8c039904b11d6150a060c393006a172c06083b909ce05fc3ee84bf0b4e16148bc85d110421b2c36a80a913620c643d38601247242dc86084f910b91b56442843708810f7e1c984bf02fe0f7c99280a9034a14dc7e6923906311b2e01a826f0182139c0bf87dd0b9612fc2d3858522f2034c8ff846302760c444e7807d24bd190e4b48bf889cf00d48bc85d1232646f40dc80ad018e0ee44cc85d501be14e488240c189ce03048f78977018247bc365932f0c85139e06091ef0d964cbc01a85d10372115c53383c5122620ec27383c28d97081c36d829123fe034c0608539006a17440dc80d9016622140b28d6d24bd03660dc83b90db60a448ff80d30b961f7422b91a7027221241a2888500b214cc3ce87a301b1190e53385f3a70a0f1216ec9690be50b660b78167004d03062e881b901820b644bb82dc8be70cdc5f145ab8ed61da45f642dda70e030216cc2dd006a115c27380c081b305fc06c871b05b2190492f44e7866230246008bff06fe16cc4f042dd806a0b7422bc3b90b961b1c3d38e0502da112e27382d485bb081c01a8441006a0304103826f0772200422b87a30f3a1e243ee839302fe0b74317871b046647da16ec34505b21d8c52a40c1806a03042e585d105ba25a45fc86c70e6a208216ec0c105ba1744225882088af02b406380cd11ee2662225c0350bb2242c41a87cf0f12110639a91be85bb341c674876919cd030601a80c106520c845fc83331739030606085d9121620d44839019006a081c1488c1b1822303c6098bcf0b6603ac3b48fcb248a1f3a137c6cb0daa18bc127c72b237d081e2e88820818322a401a83b90b961f741c9817f0ba216ac06991ff234e2124442823901be016441086db05be0dd491c822503b6475403880c30c5e078410380c10bb1081e194937111e22e72061c5370a66446c2bd84408183242c41a89091f5a241c4508c1b18262f3c5ce8ef90ed20d2425a87d3042e09ba01ac035161200d4060844b0be6115c2e88a61049e06e429c80c303ee16b40bf820705b9030e32180c2849f030401a824f0c87162c57d424f88ae112c0fb85f3006a359406189131076190c4ce8291049d1cfe157860b08d5030e57e80c31609115e01a849108ad190e9868b3888af17440dc803501822d3c6b289131076241c7cf85d10c8629ac22b46438be600d4060844b0fb622a45a786430f120e4c0bf91130e7e38141d8816d005a466c16a8e6500e2076a39fcb4f0b6a2d0459f80c307ae301c1488b308be700d457b45df848e1baa2eac5a7115248748de8a410f96091a2a1c5cd00e606948bc85a70a9a0f7c88080fb047207344549119216a13e222bc457049e3c0457e44e5948206e2248c54515fd115e2da8b47168a0f5c59942df86d2462a16cc1e1243243b216ac2a3064d03062e880c10896207c04d86e301a60e4c16a874b21f50b5637180d30b560bbc25684950926118c1f391ff01a60e4c0dc85d5133204e41b281d6859b1b8436880f885931d14013424fa61a2cba060c5d10182175422541ab8f521e846d54153834a06e2060c0df23fe034c01a839302fe17440dc9193234e04e42e681ab034a08e402c844b0fb6026c0eb881f059a415c3b9877905b2177c11287470e36019c03887351a0219c45948b1b16421e244a64059a3fe04e48d3839302fe016201ac3930ba206e42e681531152030406991ff2326469c4248035035e0d9440d81d78dc6026c82b8266806b054c06091a70ba206e445485cd072605fc0d5803500b301cc12781db23c900d62e881b902a622a406081ab01a600d42ef881a806b17440dc8153115203040d580df01a6464c8ff846905620e4c0bf823b0a02019c038844b0fc61b8c04d881f059a415c3b9877905b21c7c3a392391b561d2c680864721f6105c22c8539000612d4882803503ae21f4440887f1d7624a449080590be60b547b3424fa34e47fc06985ab072605fc039858703b6118c52c82670db61b8436880f9080a008c25c849109ca125206cc36905921b6c14c40c18ba21cfc0a980c101b2063c12c81b90b9a06bc1b18e0507260b7a06cca770ba206e40a988a90182031c06680270b9a1cfc4e0817f01be06ac039806700e214cc297857d098a03641838a610ef2115c12c80ad049d115e15187a90e35093e3d69105068a) (ReplayFast.packedGroup 6 0x217c44582f28bbf010c01f84f68bab01a40368fe08adf1e8407c431b898a0c6a105c20b0a5d156e5bd80e917a90c6e3d0831a8a2b039c28a45438006150c70d820f1e21150e10c93c284273ccc1098f1c8a57000c295821b041a3c7a295cf3504223c42290c2cd08d914560748cde8a27060c82c44f981ce03ac5c344eb97ba2f845bd8bd5146a2f4a273c385070631aa272c42b084a3892183c3fb060d138e608891517011266228804308b111b61c68fd0888715b48cb416782de059c05f443782b619044e543f3827a4b021b8c80106e10f863be891887bf12fc296807722010e662d4860e86eb1da48a74371942a18ba183c5b308be128a137c0df04de11da0dfc5cb0f4e1b1c0df853285931e9c191426f87f623a2119d2b309c64b0a0dfc6ed07f612a20dbc5cb134d065e1f7819381a2124a0b0c7a70931054e1178a28827f0dfc1be8c70821b0dfc1be8b1081eb3f3403840d983064a8201ac03526a502fe16480b38196009a04ecd9515fd01c63ee822f036d01661cf9302806b17440dc809d0ba200d403885a700b211043c487a70166464c90e82910baa139429c888501be02fa059c03500e2174404e84410f4e172c1dc826f101e05fc3ee84bf0b4e16148bc86d509ce02cc06991ff09d6497a059c29107bd02762e881b90ba200d40388059013a02cc0fb882081671e8c3ce87a70726172c0bf87dd097e169c2c291790ba210dc41082dd068222141cc880114760dc425b84dd0eee036488c88030866174425b80b281b31c24059cf371609027601a83b900e205fc3ee85cb097e169c2c29179072626c44d491bf003e08c4063846302da0dd48de82dd068235ec2ef809d0a9a3abc27a8d910682174425b88ee813b174425b88971e7a3cec3db8f3480e317440dc803500e2027405984410f12115c148888501be016424880bf8bb2241c57b8af115ea043457640b380b2124401a8071101e2cec22087890f4e0b743e7898b12a101c62e881b9006a172c3ee817f0ba202fc03880b3018e065c41080d90f3a1e8c2898a3b0b0a137418c8d6f0a860a6206cc5d1006a027405f8071016620841838197031e156c25b85cb0fba05fc8df83f30a2e4cdc12391d508aa0f2c83640c3a3ea2bda059c5d1006a027444280bf00e2156c02c849107720e4c0bf82070b5a0c1c37580b301b2030c8df40d9806a150c37585ad0ba212dc1dc80590b961f741c9817f09f2161428b84c701b2475422a865d1ba60b7c9e540d98dda1bac09f839302fe076c1ba80f505bd02fe453882080e300d42e8809d017e1e8c3ce80590922172c3ee817f096e036406380cd032e081c183880114761374038802711520b2c53a4071910a4754039807108a625747a98f5d1e3a3db47b7935f1c6242a4314865b042e418c34140d98ba200d404e80bf110a0ee41c9817f0c86064c41080c3016708cc05940bf910a172c1c984990a6614c446f8821080a101c262824714761bac26e905702ae253a04ec059006a174404e849103720594520826f017e04cc220852b0a421d2c3a3815301b235b4249415388b20f8423683c7169102fe137816d1482059440784e50ade20c453180bf02a6148422041538f0605b416e834116763d0205fc1df24b102762e881b900b2124401a85cb0fba0e4c0bf85d107720594520816b0cd202742908515237e1bb441085ad222244ac05f813f03b6296413380f58d4e183458240bf829a003c4538318813b19a40b5816d1482059401a83b900b212441c9817f0ba2140404e80bf01ea1e743d18153027e076c52c8267147620820a9c39302fe43040a6873d247218bc1e5882081eb05b452081650772172c3ee839302fe46fc757852d0ada13140a98a63027e00fc02685df0e7a114c2bc8dd3088502fe0b285cb0fba05fc292852b080a46fc41085ad0b0a44ac38b88a70a86296c18c409d8336061c2e8823b0972058472481531c6220840158e8900a625bc04e8f53017e212c75d865901ea09a41468f1d04da3dc41048f5d083a06fa334ca410c87174437588208bbf17fc3018601055e3ac2272c39309ca066224cc2f70a65119670d810b1c890bde8df8e3f110903067198e370e4238d2037c2ad21b901662e881b9006a03041dc8059073205fc3ee85cb0b5a12fc2c281f722f2203c1c985d1096e0bdc29c89b905ba0d0423280c71482063c4f7806f136226644e7847709ee19a474d8789264a10d44a282691c363cdc79a8c19180e2fcc24c82f888cb26e41dc839902fe1f742e585ad097e16140fb917907261bac722813b06e2273c4cc8e77086e08c4085852d052a386c8ab92a7086a13d217bc0350182203c02c83990ba212dc1dc917905ee0e640bf87dd0b9616b425f858503ee45e41c986eb06e2381416e83411c8a3ccc73b854d02164a9c70d43718772172c0d280a909f226a418c86c7218248e202cc5d1037200d41dc80c100b20b2c40785ad0b961f740bf8465045e229c53a837088cb00d4060880f05310dc61b888851c0a2a04520800f0dd6012c538437181fa08cc2ef42cb8d9e35bc26e4233834a05fc1dc822f052a172c14481570d8e430202cc5d1037200d4060854311520ee42d685cb072605fc02c853923de299c32183710dda46fc3ce87a31476183c26e823324720b2c18182670af611940668a41048e14bc03989988c87)) (q (ReplayFast.packedGroup 6 0x1c745f982a30d6e3f1c5ee89a3124e453c1ba8b710b7a1d8c62581431f62314a35bc17f0d6d133e2678855171d21f65ee89a310df06c45b84855873606c435bd22d16e1133e1cd859506fe0cc49e68fd9158e22ec62587630ed63e945f9919918a63ec4499814316e10e961bf90d112c62594437883b1ad60e9426788550d6e2dec578924910eb06c45ae485586fe43444b1886f10aa2bac577913903622ba242ac37f21a2258c4379249107e2d6c3f2c1b116f11ade1d2837f21a2259441d86b707aa2bb235bc22f06fe43444b2883b12c621bc3ee9249078625dc456838d233605fc5ab44cf899e0dfc868896310de1adc2ca81b110e60e6c57a924916c1133e50d8b7e874b1adc2ca839f10e5053e4798c17181e306443e8c19181e1adc2ca8af7099e2edc1d281b11702238c5e780e710aa053c05686ed0cd2132c65b88751f5a4c1c3f28be50ed246f460948e3872605fc35b87dd045e27045f2930712c224f47f78b9c899f217c60743a5830e40d460c8af717f20e942678fa525623042267c17d0d6e16543ea88e312b24c1c3f28be51822170422f91c52132405443a80ad088a46f42678c1291e725344798c5d183a30e46308c6300360e7c4a7c1b1172523ce4a6894f11e6316c51a8a4183622e4251acb07145324546214a1d917645bc5d648f3929e25340c388f3182e40d457b8915182123ce479894e937306c45c2496d83622baa4a7c94d186a3164582894f03622e3a4a7cc5f183227f431186ae929b253461c8b7518c2318c8af8b08929b25344a78c3718362dcc1d0922d160d253e479887d181d23ce1bf88f30be1253661a8c1916e20e849168b0491e71adc2ca83a110e523c61d0922c911748b45b9487d95ee457c5b142b9854607841c682b890bb161c0cc47f382c608e23bbc38d23351cae007800d019a07aa2c7c231115a475a289c2a3028623cc8de444b82a208e21abcf11042e3cd215ccfad10d6498a0f0c7dd071a466c11883b30546060491c81e103be10a40b191bf08962212122c37903a209141ab82b88a13144c0a643558fae117c37a87f71fea1284284835508890c1e2d885b31a5101861838c0f10ba1744030872b0ac2163c2c487ff16ce30bc40781f7186a2fa419b9387078614e445d88c1203214a449e877717fa21f45c28a01185a1fcc0a8826e90fb0c1c6078afb0e561ffc2c78b670b1230bc0fb8be9066e0f0c424c8bb1f4a490c6164777901e19a480e87768e570c1c607803517760dec030885d27a22e1461685b31cb60e6c4f78bfc8be33e646164061860e30e4395803517762bec607837b07420f0445e886b22122d9c2d6817f11763e7c9c687890fb621742e8887d0b1230bc25f85f117fa06e42e68e0502da161407d80fd1092018429b487d860e303c01a8bbb10f630e2395c307181e0f3c61b426f84de2212363c94d27990c1e18391610e5621f444588f10b6645ec4838913203220ec363896d0492253c94f496d93722bd2478cafd04923102445c72b060e162c60885b322f6242429a8c1915ee1aec8d8487d8e560c1c2c5887d10f62c241248c6090fb1cac1838c110b6645ec486893d183a306437a896c8e570c1c01a91610b162f145de83c5120e244c7cf901910761cac5e486c7176a28745db472b8dea4b7439592f51769217e6088af71d32306a183c035060e217c40788f10b662bf443e8c1090bf0c1c2c5888b14520dec42f85b310f6272c6054a2991160c1c01a8bb51792234c489883b143b45bc5ca488b860e162c5fc8c1d074e222c8b44307a2c2162c42e8e05036e037c50e830710be16cc8bd890d0aa621ec8d68b08860f05b401a83b50b162f245de88d30fae16d49a7845f120e1e2480c83070976119c1a69388943b458470280df10ba06dc01a8af7183a2edc46980bb21fd286e1cd801a93df38140d287a702ad272e1cd8e5a860f17340d7853701be0c1a05ec37b25ee0d4c05e49818dea2e1a478c58b0bae23c4489883b1302286c1bd93cd181126065e389811769271633f8c4293830ebc841477789ba207c3b887770af219a24dcc39b253d26a635d8fee934f0364013441187e2311205ed139017a10424cec545177d26462a48b8293171adc35d8bc692ff15245e8420b841614b24b4c5490a8a3082306c04d0c190806204820091e70e444bf465b842e418a0b0c16d02c10b6e16d8a5885bf0e3416f453b8a7623ca04bc65b012d094e1b4825292bb0f8c50e46178cca185a189c3132071139e1bc84e68d3300d435946258d3218924a8c3950db20bca4a7c39b180d25367ca85f0928b16341bf82e092530cec5cb4921a37a2df248cc9131076225a47bc2e70d4e4632478cc0f1836286c5db4897873a4a7a363c5cd0d8e3814376889691d30cc42f88f9506f6416a44bc0df0e55222e3c98bf891030dec577487f86622f3243ecc43185a20fc5de485f90f6311242ec035052507ae2c386ea808f07ac02580470dd5212e01e8a7a90931534880480382da1e9c4d447d38b5e2bf23e5cf491f051e862ea85df01211d161f384548d971b2c345472b8b663f2a384cbff0be23112321c1fd0c851b563b68c848d9f1bd45ea451b8fba146a365c4050cbe14ca2b5c56b223d1a0e735891105c919a62e586c68c6f1164229863720d9196626282fe8c871ea41914629897e177c2ea80928c1b) (q (ReplayFast.packedGroup 6 0x2bec1ea88bd10d607245b39191102a30da0e4cc0f1742204c61c83d511760e847d28afb03622e148e28c2c81c303845db881510bd0386409881501c22f245778bc7074207245778269136a1abc3f240e1902a204c12a828b0742038497b883f16e50a2e1d0929f117a3eb43fc8b07017606c44e28b9084ab2c2441f8c62839348b45ad40e187424bdc5744025817a02940128bbb181e2f4c40983a8804b204c0128bcf17622f841d080e125ee2d72070caf101762f845ea867f04a900964098025183a2bdc5db882f1821009640980e1004a0ae45e48aef0c461f92070c0e1073a072440a888a8393205458340e18362204c0708bc916f22bbc8f08879200e0a2c5de40e1902603841bd881518c626bc5c840e190262c2457581c915f9009607086bf004a2ba42fe8b6888230cc442d43a99872278c61642b98b2a0ae205ecc171866029458180bd0752316c41f9226875302f460b80a518662c0c03f8bf10372203c62e86b1261a314445d88c11f3e154c1d48c050f264c3c83b43a9852238145e180df235902f660b8c33160601fc5f8833706f22f6c1ce83bb117a3eb405e933518b502f660b80a5160601fc5f8837917b60e7419b83bb1176203c93440a5814a2c0c03f80bd037606e440f90f10b9e12dc60b8bf1066e31645d483470cfa27c479a43598852203210cc2a305cd067637b86ce814b029414d40e196b6268c57740b19f32394c1be8b5a814b02f405280b1175630645ee8c3501c220445828c6107aa06c445d8cf9171d03865d58c1906762f741ce8b7106fa0eec45e886b24922c12058c0a50162061c0708bcf15ee067421b8c1c81c302c405280bd102203845e9843d15f50386408821901c2253c1ac896c81c310441d480e087eb020c615421990222bc412a819b09d502c605280b1179e2e740ce8c1d0dee0eac33e83f5182102c605280bd1022086440880b0887b30e41d489b8886f0ea481a43eb979e0f2e2d78c1086b327dc0d88b8684ab06c45bd40b184aa0acc1658f9913ee02c2165cafd13462da2058c37d15d1029605e80a5160a2eac60c881118c20e8461a83d5245a22ec5b88fa503622e3c9218c40814b02f440880a5181e30e45d083a107aa22ec7cf8ff51859029605e8811014a06c40588af709c63072058c17f036220442cf80b107420b2c5bb83d511763e7c7fa8b868597167c1ca881102fe06c405887db045e21f4070891507420d641e188bb1f4a3e7c9668ff322ca054435987890f2626245ff83af005a190c51582cb01f217bc2f683cb11dd0d6619d8977066210da070c3a115da0f5445d8f9f1fea2bf2058c269072a08ec3ed8a0917262c245d786b707aa19f40be839f117622f446088bf1f4a24f441a92431fde1c9433b89a10d561944383892f126e1fc43ec878f0ea2302c0168bf706f20d6421e80e10162216a162c4e315ed086661c8b6706fa17c2052c22f017a067410c83950b3e1f6c2f185ef0bda06cc0c083b5058a18341f588b70d1621f4052929120da197c353828f034a34fc191854317362ebc1d3885487d7183411781b303020ed414a83950fb61a2c43e929120da182c304865f0cae198414792a3034a03ec07e853306460c6415786830ef6271a162c22f036606041ca87db058a21f436f80a5872a0bcc1f580a51af2099a1f5c3950fb60fac9478837127e22c48c442c58366060411783950fb6114422d806d10fa0b1448882670dbf1fb4853460d872a1b7c31a82f2886f27045cd421984320a62159cc1d16ea268c58442198d2221fc33d8099045e0e542cf87db0bde17b40d9818110fa23847198f3501ba18340018e9f056608645cc924d086d23867aa8f6d084e38ca43fcc0d16ca30ac4788af890fb0d1c4e0834490ab2ebc7e18ba2909308bc1d78a6490570e943678be08f0f4e4c268897c8d6f0cec5d7465788b61984229460592522f3a269c60506721e1a1f8c8e117fd09565e78be1074209521d2c6f90dee311217dc87f179d09565e78af1245a2d720cec8110179045e12a835e817b23cc3ee8117186e317c60d8c5b033a2c1c17d8b91074a2f1c4c580bd07e10e961d28bdf0897268c1f8c1b116e50e960c081b1005a2dcc5fa9249066e47a217dcb07186e0e7c17d8bc70176495462142fb960e30dc62f87dd18860e7c9168b7302fe0fc42e080e917be265c016833717e9067660d8c09073630dc583922d16e629045838c09073628747d2814fa38a310a08bc821029e0674479400b822e002a15cc39d1205077e3b58337259d06761bf83a5186a2bec0ef844b17a635ac1ce88bb117a3e947d68ef9185e06745c282fb03622d9c15c8656833b039c65b819d186205443d3898888970e940ef83b3186a2bec3ee844b1776463c5b389b9073e134c9db933d117a16445f48899105630ba225c7dd08962e140c081b1005a2d9c32bc9d717d1112e1bf839f0cad077e1d28c3515f60a6435b8b8503be0bee5dd918f03622d9a0efc6b7170a0ee41bf8bfd07360f0445e8fad10d622ec29485c70fba08bc0d88b670b3206348a280ad0d4e0cc477c8a4b185e2fa40d1838d131a485c6188267053a1e540ef844b05f51ade1bf8bfd0736195e42483c0899f05fc1c98070874b1f741d28b05107e2f142678c0707661adc5c7887d030206c40168b7117e6195c92446b7907e2f142ca837f073e) (ReplayFast.packedGroup 6 0xd601a858e805f2bdc2e881bb0d7e0a4c608853f0a0203ac10982eb03c202542e88555047612d43a5874108821d1c7448f6f000627547b6927d0c563c640178f1c842714fc28085d103760a342e89105096a02b48de85550e960d141098b9c84d71e545a141ef8a52228419981ef04d60e8a0edc53f03b50d362c4911286433b945fc42fb82720bec57b83d118390bee09c8c108493189c360423187de0fb44bd41f7872207da0ebc23110e104e60eb8139179507de3bd9271103d04e609c81d715e104e60eb834f03ee1a6429f80350ba204e440781bb04c2229c2aa8fc1096e2f4c66e89071bbe376c5ea844717ad04e60fb8699006a17449a98a610ef615541248139114d092666e8be10f224d3a0fbc34d0b9e0e443ed8181101e2ec49a9837b0b5a2f545ee85b304922f4c0fb8bd70b1215143d98e5b270e24241a9832905f622641518321233613ac2fe91f909ba1614278900b05e907de0fb80950d660bec9d5434d869a2d745d88bd517c2265443d8bcd0b12144c5eb434d869a2ec21a7c1d726a62f7c1bf858d17aa16cc72d89e107362f5c04a8bcc869b1cbc5f041d783ae2bcc0eb834d069e203c5f589ff17e50f5e2e683970fb606044328e7d0902276a1a7cbeb07a22fda1a6c1d7069a244c41d8d6b17e90d360eb8bf50b1a1aba0ebc1d707d213a401a86b30b624d4c1eb88a715f62bf42c5845f134a2744483834f069a02e41308afe87af203c9bc8afd16120f5c57f44e9873a4d4c36786d90d6616c4274858915fe4a3c8de86a7015a274c57746d983ee1b642c48afe8db30e7427485b315f91b3e24881f711a913a64408e5083b71e448b541d789d20fa414c8699101e4de436786f70a7504e62d689510ef21dcc9bc86d90e560e443ed818101a647fc09c82df03ae1d1c3a5836503b6285c87d871b08121164078926e84c34a3c13091bc8def0e7448389131f3e20ec7f986df87aa2eba366c03d217113a61f4935309d21b3436f8589189627fc61d46df8d9a0fa49a984e9073a1b7c4ff8a67177a24642ec46df978a312c620837b0a8a2ac2366c3e926a613a440786cd0b121b3e61d83d1189d1b363668bbd07a22f22366c897118618741e28a671aca3112274d28f03ee02548de86a70d6602b44e993ad17690fa61f493530d9a00d426585b1073a2c1c01a88d509d11b365968b07073a163452e81810ba20f0452783751612230c3b185cf0c3a4e9435980610d9a2bfa274c94506762bb21f4d35307d21a642d8839d0d9e4eac208c33b17590fa61ce85d109d20fa42d884110d9f16341bf853f1ca110462d8839d08222f1c3678c4c882302548de80ad18863024075841089d30e740c085d100c21734274858d1ad6293c46187630c3a0f143668a670bb11b3625f921d237a4b0c011931e89d313a41ce86cd18862f1c36f8c4c8d9f0dec36746df86f616cc367c5891cb51b3603091a7115217340c085d1097e48748de92c30192233401183111cfa4c7c23087750efa03e4205911b0f46318a274c39d07a21b3434c803509d2464c36744e98ffe297405284e88d9b0f442e886cd07d21b3c1ce80951cba2f1c4748c088d9b0f4403086cd0d9f299c3dd8c428d9b17341e8839d0302174425f921d012a46f49618023263e1d8c5278cfd11d2332227fc5b507360dfc2c6913325ca2b1c95d86271176230c34b8f9f0c3a4e341e2874f0f3213fa365c79b21c51afe34c82928d5f0f145f54381853e0e0445e86af11564c62357c7d5117622f40f98fad25511aae2cc93b681df1a9c918403381de016c01944b1892641741f684b08d071394718467f86ba22e233bc2832519139627288e08c4738cc9af841f1c55013602682208c3301dc0b94605880e11520a3c00d028d17f61c8924e8be30704938459586ba264a2adc4bf0a3513f680b93830af113e63bd92b28897173c36686dd089618642bc87ed120113ae6c789b289c7118c01344db8ee626b2237c6dd0c1d0fde24085a90fb61c3c38888010af2070426083f7100e288c27e836b05fd112e36686dd08510b0644882c0808f0e5c2d690ad008d111e22f80b8887b1b2c34841c5866e416a02bc4bd0a7a015a0e1c1c3038a07ca21bc4f90ab50fd61c5838916b50fae25e84da879712f42238ef883cb0e840f28ff287530cec46242cb8b720ae68b39003212d03863c98c02817316e487440a58f223152012c0a5004a0a4405c40bda6de0f4a05cc0bd014a205405c8c37185a2f4c6078d6b11763e7c7808813187102e605e80a501c2205460d82b91702304457b8bcf01d606c405c8b6285732f3c40983cb18390ace1f58c1c85170e2c39d40e1817a0384052425583622dd20e4c3f5175d038640a81c907420954070860516f62bc4499887481c3038440a82550b2a0a2c6b588bb1f3e0e849b6876313ee292c1ba8ff30d660b2c0d88b7d131e2e22145c37f07422bac57681b106762ba41ba88c515fe11bc35940e1902a038412ac25513762f7c3578af084ab095431187d284ab2c1c5d680e7067609da0e4c81504aa07245bd8b9715e206c41ea8b5d147e22f20e4c8150392095612a881317c1095612a828b06fe16541cf8813124e453c15985bd0ec61da43b586b3189e263c5fb428b91fe2bf212ac81318c50726409894f05650386583844b1721009605e80a5004a03845d08c0f1776)))) (q (q (ReplayFast.packedGroup 6 0x16c40df91790b4a0ac42e884b71822117c5128bcf018e0e5c0c0807122f2173c375813b047215c418b91bf0dda129c1a391db08c9031e1cb818100e2173c05680c72132043c2b586a701be0bcc99d8884837f4d4c0fc833700b2203c0df8c41189616cc9c285d2837f01648b0880f03f20cdc9d9869904de1acc2d683970b9e0f0c45d88bd118222fc4619019113222ac49e88350c3a176429c8545092226745338a010b660f144d085610ac615940df8c01044a0be406f8e7910b6128c0158966837f05b470280df037d09be1e188c30c3a17642a2849114ce312c4ff8bd683f3016440791ef182630643b685d9121620d40fc40c9815a033c064834f021d07e64f68b9c829f219c4e1832080b301640a786890d31053e02c8c1b066e4eac34c405980b243844b2883b09d6016487089630c3a2914608405980b2306c19b9353078622ec45e88c320323eb430e814f00c20f1c9d281f8829f173c0bf87dd18863f042ec83c50d6614e42a48561088e09bc6148e7d08c626fa02ccc1b1722016445d8fa5160e306c1cf814e8ad70aa43f9432f8cfa0cba109c6f91996084c39180ad08ba1a9c91f858486bf0d7c3a4453b85da12b424a451980422bca27ecfa52781085e9ad85071bfe3aac10b8ea481cf039c59b44ed9d223a242818e7e82e701a40b944eb866e0f0a159c2b31701139647f8c4489bf0f3c5fa423f982608fc60d44d780424e944bb938489ab0de44e844d197b22f3c3588be0856b1e6c15a42e183a20b82132c59904c9084e2d9821288e7018460a43eb8b220faa1afd3f706bd0d463b5835088df14e4272444b80121c120e2c37903890fce4b491d087d3060c42441538302054a1e3c7ff00490abe09382ae83af032c0eb43758e7a05321b4c59106e90d7e1b486fe80a70ce49a340318bb2243449e89090a6a226405d86bb135211cc88284ed03aa38440298030847b16d411e42e1867248ca11fc5e10a7508f61d082e0844b0e6c19b8379053e07cc112835f0dda1c8c392823f047a1f0c85e435f876e20b4147878903da0be2197c3390e4a494c3e8432187660c9a183ce8309261fb49df43038cd64232180ced71eea14147b042618bfe098217ec36f06050ad617e8ee4854b0e241974265871621ac7d684d50315094e2e7898683ff1cc414740e181c2315a010c02122c107e66188c550ff22f020fbc3af03f60b520f5c1fd05a906b626183f28353181c28e845a82ef176c389415d8f22326204bd3930f0e134426b8518812b16d4183405f8ada406a02ec91723bd00d61908c1c8043174401a82b10272427c39a809709d614041da818104d206ec1c7815d054602544e0905522ba1554770823504f6017440d80210b9e26cc95f858705c5017604a87410e6a1d2c38f85ad0bca183c32382eb06323dbc78e8e891ee2017c02e81f90d2e0b54444866b0caa17dc7ae415d856204e401a85d103760e3c84f87470e960a4404b871f09d614041da8181068a06a440d8fc10b9e1bc44ea8907258a477447c81ad110a03ec07e828104f60c6432787650c8e07ac2d391bd0b0a4a94850815d0092137c88683e910c605da0f5c5d10aaa3b848098f331eda1f147b941ad8f1214040468151143206b47e981e7237a0fa45d241a9806a0d143a087470e9613ac28085d1101e4a3c3d7855511dd048e76a850b1eb9025e2e88097024602540dd41238ba2025c01a82b1027206a42e78735052213ac280834503760ed41c791a72572094c15285710472048c14741a983ee206a04bc2b102720ed42e8809701f603f413d909f03d606ea0bbc3c71e3a3db47188f530cb6218204bd35309d6140477082b1027200d42e887410e6a1d2c96391a7071e14042aa8291076a09a40bb8885035e206c822856b24e2247c4b7891d056a105c0d4834506020bac43381791d123dc47ae8f1d093e025a0d4c18f13ce0d7c0ff86e682ef1cd43a38291076a06a40b1834502ee203c378867723ba0a3c8098369242105de1a2881b0f5e49c448f8779056a079c92e817725262cd20f5d1a70c9d017e0c09298806b174402f82b102720ed401a80fb01fa09ec9a9864f10421cac14d403583d6174402f84eb0a020ac409c83b50302112c2e788850cee20841c8846f26a616b414d8115045e099401a828f138e1c3c18c446f830221f488e827d237d112e2e8881e83d713ac28082b1027217444108391103e017c0c0844b04f621f40f5444b8b520e441da88850cee11bc3bd928f090215d427e844b051e0d141b4927688df221433b85cf076a060408a85a906d20a9c4e3828f08c21c44237857883d703f407d81bb234e229c0f586e713cd146e7ad850b1d9508c625f81810b46146c230823087330e6436e80f88a2701dc1d144eb856204e42e886b300c213ac0dd44f1897e0512275c3b51152469c2b892c7133110de21b8e6689d3162c0ed44b59f3a323a005c00b0341082e2a48c1e81e70bb42ed40ed81da082a073c0f301ce2d42223c58d0b12313202dc67d0f2a0ccc3e8400b80b6002c0c54139a2c200be0178139179d110630592de855f1d7c15743e98e961d1c295402f827200bc5f243a393aa0adc8df42fb8d4e11b20f7c79503dd0986343921a842703ac253402f85f604e42e881bb005e084c4108261114e2bdc6088c19181e23b4609434f81be2662109c02f052d) (ReplayFast.packedGroup 6 0x3e220edc7630ff63d247c287c71e8d071e341846f26f623820dfc39b037d07063ea8591079506fe1c283bd0d1e15941c040538a820b84029869512a506e629e907907d501fe010807e81931e4413540bb8b7a249a052c5b90df203ac502875d0e4609cc7f187250dde12a4379861f0d8a01944968da4812b1c6485540619ca62da2010c02126a501661da816303fa219c33c8326808f03ec9634035872e17c2018d2c31a5a4aca017c271145500860178021012a011c018803517ea16345f2829110f62eca01ac031012a00bc01a806100b2163414885b50bae21ec4898649176901660308095006a011c60483790d8d00d604a803500c20f3c04a83a1008e16d45e3929f1176230c7d28f9f0c3a41dc0238059012a1e242da85d70bb2111c29c80a50996310c3168a311721029602380950a020292030c1b90b1a02542da85d712123eb48704035805e0a44018c047012a00bc1348061006206fc01a832b0192317c4fe84fe806b0f3c6044031812a011c2da80bb00c21a6404a85b5006206e42c685d7120e3e7c01a41b9808e306a030c047012a01840dc81bf8042137a0dcc061008e025406483cf18bd03261bc8095008e3e641e24061812a16d402380610175031e5148b908177306c0638c1880c300845f2806123fe034c34c802f075e011c04a85b50ba208fc60d81b922f204ec1c285711b424b1c35381630aee4c8a030c047012a16d401083c70bae24247d68225038e2fd45f9879717d1011e04a85b5004201640178031008e018453780bb03b6032445d88c31f4a3e7c30e90770f12427435981bf10ca0bbc384862d0bb214e44c8934311be15c49638310837f008406488c30c3a16d42eb832f0b120dec3638c00817700bc0308a6f008e025401080bb01930e8494f930d176502ee1cb806103b649c405d802f09021dc41b9891f03821b5c02380950b6a016445d88c31f4a3e7c30e90770bb21e2429c80c910c61404105862d14622642064d203040223ac46640bb805e01845378047012a008405d806103b600841cb9271221e00bc1d782eb00b229bc04a8047074216b42da817f0ba207e40e388bb1182230c2c48fa51f3e154c30e820720ee176435987890a720fcc533862d269206fc2e680c904961d5c29d41f9a53e0bcc1e041db805e0cd403040bb9766211c5f64061812a011c03086b307420084358821303b5011e17c80bb072e49c404a81f90d66011c8f7854905de3032023c02f00b20be405d8a6f00422f945db80470bb224342b48b9d03a20b8400184ad181907e63b1802117ca14fc3c88fc1121620d40fc87ce8177016404a8c0f11a6242444c80610d6600845f282f9005e0c5c1a9834905222edc05d8b9d03a2090a197cbb5133a0d345df42f9805e0cd4112cc1900c21acc04a85b5181e30442c582f911a50256010803117ee02546318225188a0cbc5224095812a00c40108bf7044a0d3c19b83c32756230c359861d0bb229a41779396869f0254017833594de0a6a197c91310760cba04ac031183a00c461c858b00c202542eb8913107600845fb832f87860cd45d742f9920e24247cf901906a908fe010823f17c90bce1bc8bb2847b394c57e405980b200c45848b070b1a297457b405980b21462103c6b11825016611e8059040e1a645808af715fa2bbc0308e53160a0bbc9be84ee847b016457b8aff09220de419b85890479081e17c8058805f081c179802f17ba00c45f08bcf07422f64030869917624a7c43d83cf118616245ef861d17ae0bbc4bf85d8805f45840178207179e0de45ea80311f322f82179d1610a02081c017803109a109be5b992e71899082e61e82ef0415081e13782f307a20eac2da9161005e0ac41978c11040e071445d88c31f3e18743f4878927a630ec1a783c5879e310a1a7d161005e060401885d10fb61c2435886b30b9a39f41778e0502da118c081807322350cbe13782f307a216d48b0802f182230b42c584d4862f13a460742f384de0c5c34c82f2862f09bc8b0802f05f31ac457b42f395de2bdc4f18afc84df458401782f3070a08942c6803104de3112179d161005e00c41798c6305f22c24622822506f227fc3098c611182230c36b85530c3a332c2ec80ad24064e5a17cc03122c200bc03086b30b6230e42c584d518390bce8b0802f006208941bc8c45189e1624137c5b313a108960188c1c840f31044f58bea80b32c24018c02100b200c48b0802f04de1acc0db8225040e0bcc2d98bea85e70dfc2c689cb17c509be103858d274a244c41d822507aa00c45cc420780b200c44078bf482730b6429840598042081c9a9813900b2089401887eb16fa2fac13786b307ae00c45f685890be627bc16e426f92ee4eaa02cc0610d660894018805917d108960188be4827300c409c42138b162fa20dfcc4702da3002073c51501cd031e9e78bb680b3162c26b4031a6a6458402c81bf00620cdc06383d727661aca063c06127561aca018d16100b2203c0df84cd0772173c57b8c19018e2edc01883d70d6614fc7e0890d121624f441a832f173900c62398c0f0a7e00c2063c05922c22bdc4078c19037e16942e781810fba1a647e08907121a40642a9893d018e026c53791ff182213cc1098bce818f031c0fcc3391739031e02c9161181e162c57b880f18321a647e0890d0aa6242429a89072032)) (q (ReplayFast.packedGroup 6 0x2ee19784450d66204c1ce80ed16ca0df42228b4d03be346c2cc8d6b01763e4c8a7853f117631f46608763025607846888bfb01d607bc65440ed81fe1112005c3c111761f540bd81c30b32275c45e886b1f4a002c22f401b95f203b428e801a81db0b9c6158b83065e03b41978813184e03fc00d8af9231e30a20b8c1810b8e1f742a58e7d02ca05ac27884e281ff2044197401b81fe0b9c197801b198a05c44088cc282e307b4639401b95f203fc1978445102605c45b28b83184e0cbc4088c29073e0dfc00d83c1117622f47d288ab2486342c267839302fe0cbc1db85c7045e47fc06982fb23ca0b7c1e982cd04261aca17dc12b053a3f1417d876b19d50bee99f8cea82e303fc5c1832f088a204457c80ff05f61ff445d8fa5248605c468941df9a36077c67743d3a332163217dc32f0ffa22ec45e83d31f4a068c92182fa87a70cbc45d88bd1f4a3eb492182fb22ce343a17dc8111a2507b640581ed117500ce2e0839f0066468a07fc1810b1e2d945dc8023088a169c07f802d17cd03fe5b284450b4e2fec1cd833107a622f47d688bb0a520cbc1da88110046172417d86b3042603fc90b85ad0ae226640eb80248b5b008c2d640ff90d60cbc67881a301fd148611785208b5b08bc5f380250a432634153852085f7008c117879517ce16a4614802505f645122d4c3b5242e26348e482388b4f0cbc40889d71851111661582e7888a2e0c57c82e70a3b227c60f42e785ce2ee2222caf905ce2ee4197844507424a7c45e886b232203b2173c2e7088b147461442e786fe0cbc1738b650362169a173c2e717f616641bf83a1065e0cc44c292cf10a23f6496485bb0ec604ac3598fb11a1d0b9e1d0832f088a16a41c682a30b5a22ec45e8f9f10d63eb47f989571f3a451416886b3015a04ac353876303460b9c01289df133d16b61ea8b9e8b530dfc1d083c107420cbc45d88bd1f3e3eb47f982d10d66068c6764445888a32a41bf851d088a0e84197833b07aa11cc462858b8b1622f22d3caf9088a309c5c182910b86249c5e8451d865e205461384458742111428e458787de0c4228ecb6513b222ec7cf8ff5183d1116012832f0b4e291c28e8587122a111465f45878b1e0cbc523858718e514761978a470a3a2caa2d3caf90b4e163c63f89151a25169e1bf8f99183d163e0d8832e875b170c1d68fa51f3e4b343f493a702a21e244c486b28b1b08bc5fd80230eee3ef4016458b9a32345c0d18d1a8b0f394c63d451d9ca62d2a222ce53183d0c9670c85071c010ad61a6838702620f120f6cfa51656490c65f417197061acc2de837f15f23ea40748c1e811b023419240ff830e1c2c7ce8cf081db06c45b2408d83da03b404680ff061a01d419492cb0cde19b42748171065e06c45fd8c2b181a2d9460f837d25910a3624e844482e305c4092852d0b8a0cba0f6c099220603fc48240ed811a0c340f685cb00ea0a34076812502e107b604685cb04260c92046c93103da0c3403a92ad011a46fc47e41ed81fe161c22c851d061a07b40a8832918462fec15a8c2a8b130edc8444587861a03da28ec0ff061a105c46484e88a2f024404c806d08a113667df8641039620dc2308220817312f44ac895f09b202e2288c6f91fc5029e3b1812b03c100163f1871f0aee1f6c2e681810b5a0e5c39a87470b0e162422a85110a3a145c054810305220a0400280a7068d16261cb85ad2549161e03386048aef0d3c18b833500fe15b61d5838706be0e6c407835513f61e4c45d8f9f0fd216fc17c4005876200141914339870e0ce4195456586821e0c0a5809d16763a722b1c3932259028e05180268a931b744ba45459e523ccc2128f348a7f0df4329861285831a9c390925109b909063538241058114d693d87250cfa20a228cc38d229e21cc3b188f68a2b1a2c32b869089ff31845ee8c410b5e2e3a1d2cc41074a2f52279c6e107ca430a277c003272a4d1470944eb8c5e3c12274c62326be10ac2108f5e89bf0ecc21484d785aa27a210cc38d0431135617382a306890d5e1ab8e1a89a32094798435987660d62266c5030a0a3b72265cf1704220bba25bc35b2495129e2cf860c82bb1e540ae44a39442112a248d18700ee4432239c5910dc911be1d090e683c31f740f093550eed119625f84c70299002e2de800a826b251c442813500ee08248df445f873e48a213dc54b1461029e0c0919b0b0a09ec35180a6888f0cc43c992d487130e2490a43f380fe0c5a1ebc1a10b0905de821817687a30e7c1b4422d86fe40ea0f9c22d03e507ae1d787a903d500860108cf2879f008491143cd80422e321e5c02117850f1e0108bda878b008462443ab8042305a1c3c02117e10e0601089f486bf00846024355804231721a7c02118b10d360108b6e866b008462d432f80423092195c02117510c5e0108b0285f3008461f426b870e297a121c35f105908fe11f824304d6084476185051e5d0bce10d82151dd50bbe7928f0b041a3d12170cd811be214146ec42738aa213ea138d1cf080e1142135cf0f0a0a3ab2121cf3f04223c4a11fcef1121e3bb2112c0fb02c504e63d3813884271e8c92b420b87c64b0c08e9037250e295a0d0c7df0fc203e2012c021004900ce01981a0840f33548654201879a483c0e241f983f231dc3b48c7883f31dac36a41db83b61f2c7a48f450f82) (q (ReplayFast.packedGroup 6 0x1966ee88010cca3fec7fe8719050e0dbc032821504223ccc00182cf1249019638c826900ca19340fa888d0bea0e5c280885887fb07fc7b643f789563a0a1f5c9ab22cd0f4e1e9868d1f0d0f5e1ca8a3b2311078e2cd81e2842717141098fe087a714142818ede8793146c7a64397882e100a00dc42d00350e06213801a8687109400d40838106006a19cc54700350cce2a0801a865f108c00d43278842006a17dc41f00350b9e20e801a85b7106c00d42c18832006a150c42b00350a2e340801a83ff19ec00d41e183fe078200ec53d003906660bf81988273172c09c4261895a0982097c5a5025d04d621c8134818b03143074275818a4e3a122c599051509060d085e88453221c9d880dc828f00640a342138b3617144c484bf1f6219ac27b904b001a1362100c4a90ace12920ffc4cd1db2142c7c241ed889a1a420f4cf6b1eca3b4c29985070d6507867688f630a0e3da20efc5ef012d007600e83eb0ed216441a488f512be1d0a0eac9230035074e02791531255071e8de81b2838b017c82284950a6211842b74199871e0b6c0cc41a980d20fe4488918882cb15fc2bd85270a4a0c9a097c771235d039628a80dd838e116c00d40c58b3e0fca045c00901ba277c23c8e7c80ab0ff400d40358e8e025a010c741011600d400d84ad076a00842e48055018a06bc07e8291217217b436683c8818b0a44062405583620086010808b00aa0592045c035003600840458407095a1c540728747025e059638f81c4825f10142e681810b3a153c46f82d708b608e41f2847f0a4a0f5a072c03500360084203871501161734256818127e6148c84591470e8e116a045c405080e173425681810fba1bc48cf879d0a461c543a39147035101562e789d50de100860108035003612b402a88130e8e022c6b44055804200d400d84ad0f5e038c1a280e50d6500860e98035003604bc256871f00aa0f9c067804508a64b0c2a783170aee01fc3f183430f06008419c82b51d39015600d86870d0a1c7c1da8055106205ac188846b046a07fa02ac01b025e173428083b5033606bc11c91eb098e14bc2a7854d062e15dc03f87e3068623443c18021067207a47108ef51d3a3b140b2805483a700d400d812f0b9a12b438f8181012e00bc3a2854f0a9a11fc24583170aee1f8c03f83430f06008419c8db92222036411c412f8b9a0ed401e8109122e06ba062d1d714320352024c65905d900d63a5812f082e00d4174866b018a173410980fd20c20d14071871f0e8201240e2c81b0fc615da024c5cd0bda237c2a28571034a012402f8530825f0d140718417013204ba062c74b082e026401a80fd209e038c1a280c482cb3c5c1078e20825f1d2c062c747018903265948b23164e079458f40c59c3648d47954035818a1acc14880e3068a0324097807f006a0f2a097c0c5102612bc3d780e5a13a3cf2064c0c5062e204c25787af01923cf2062c0e3018a0c5c40980e482332c7c4ca8b2881cb2bdc57e8b09132a2bd2071ce0706760ccc5fc40c5876a105c04c83451dfa05940b580c50376204c2578e1b01062e745cd8baf132a2e8a062c417013223343a591b8812f1164274801a808f01dc15b4035806a00941d58821079e1c7c0238577070e1dac029c1bf06bd011e1c38317066a0f3c359823b1042011c1a3876b1036173c38689b304a61e944ea82ed233e0cac17681d100a61d2c3a38ef500361e0c3039203011700f448b91da808f1d2c4524035800206ea017c455089e006a015c0cf119a058c0c78894800b025c00d4001872e06041f98387004a0eac1bc8001078e0ed4023802b101e15b49388355079e0be435885bf145a1acc23786ed1c0a05b43c4891f01fa00bc00281df006900162e6839724e2443c3c28005146500be3ac802e800b12b436b839724e219049b48005049500ae1d583f3070e0de41a7802b03da0d52015c317069e0eac0128001078e29bc1e583f3079e0f0c46088bf127a20d4015867b1c22235c381402b87560f0c45f8835118224f42a988bd1156226445d834f004a0be42e783b507020e1c1cb802b0226216c0ea80df01c6039406287230e4a1a9c35686750cfa13743b190bd03a614d404582a110824cfc3f8812b025e046428f83c50f120fdc41640c58b9e0e5c3ed86ed237e1e247f282c10d6900ae1d583c3117a22ac44c838706f202b4375812b00560914195402b815a1bac095824080030fcc1c383ab004a11a40c38317073a07841a781c5117623044508553127a0f3c17c80eb0df202ec10082750222216c7f182290056000442180c483db3e6417c41e187560fcc1c38379101e0d541e7905b11763e7c78082f8815302a452641df90ca016207fc38f10b903be2d18599071621ac7d6828b031a45142bd80ee81db05b470284770b2e4d0a00dc01b181900ce1cf86ab117622f47d2803280370b9c00d8c2a81770e7444b91751409006e07f8c290036077c1ce80ff017631b41e088c1127a22f47d68b6505a20da44358957015a3e740959145065e00940f085ed01d907866878511194d03b63538763108a17bc02f40bb865e06c407f81df03c230a200dc01b17a20cbc05d80ed0362078660f88ff170503b66138445101e30a205dc0ed1852077c1ce80bb0a0203b45b2832f03c20da42c58d6a83c31114409832e817702ec0efc01b17a1) (ReplayFast.packedGroup 6 0x2dda06bcb81014e006c1e680bb086e20445c8837f0782230449e81a302a502ee053801b079a035c0708b7b10222e445c0839d079a009425581b306d22e241f180bb16f2034c8ff9193092604ac5be86a706a102ee05d8b8681c3029c00d80e1034719f45bb40e1804a0f3406b881117222bac5c086b302a603844a1883b128220e45758b810a7a2e240d9810f078602b419b892082a700941e688111722029c00d85c70e4a1c9c37686a70d7220b45bc81b30223467c0698a2709e610a2070c4ab127625047d6883922ce2e242a88f6d1d12125c088807b1471035e053801b0d6607fc070812d0dda1c9406b8b86825b029c35983cd0b8e20b45c38f0500aa17bc00d81ff23023d7a070c6b316f62e1c7c586f901af24e480c81d4814f204c1e6403788c200da00dc34f014e006a05ac0eb044d029e0538c071832265462040a7814e0d3c4378c1907420df405a8c531f2e41fa05acb05016a31042df8c190742029c0c089fd069e0094234816d01ae22ec45e8f9f1f5a41dc3508f010f1219443c586fb17ba26240638c4b18be4b9c8b887db17e600b45e240d793b2306205acc1910d602d2063c2d1228a464412440a7869e029c00dc0071022006a053c7f5171e310460c802509fe2c140d9862d113e3e945e288bb14de4abc62f401b98be3064053801b171d029e62f8c19073e0dfc582936309fa22ea00dc7dd069e06040d88b0516e2275c5f9801b18961da41b4889b07360e745e28c07005a2f7200dc34f03622dc44eb8bf3160a006c60380a7016b22f41ea8baa814f16644358fad23223e7492d80a71789006e1a781b116e21664582837f004a0e6c19892e5158e21cc74288bd11821d8c3538c41015a21ac0d185dd1f3a1acc095893525120ccc02a83d91756020c00d40af845e0ebc0168508812b031c5834007983a2ebc0038bc9012a318c584842d17260d541ea88bd10d6464412a4007812a318c0038b09085a2e4c60e8355004a06c45ba89d717ee2ebc19d83d5117a23044358fad0ad23e744ab82d122ce04ac0568763189e086449a81cf01060a2c1114095812a10b45c980b517c202bc60e8b09000e1f6c06f818101ae2f240168bf7066e072473c40d7812a10b45c98c1d16120d540d88b7501be02dc21c885a816b3074057842d17260d540d88b7506fa184c460893d188a20541978c60815f038414c8c1d161210b45c9800706aa06c45ba809501be009407d80fd0872216c05680b7179208bc371839507d2430c8328266800f0d540038c61015e205463140af84ca2dd40038c6101ae3074605839b161216641488f931791001e2168b9306aa09545848095085a2e4c06b8c1d01fa03ec1348c0b0736037c504817b06fa054c63187d50d56166450f83c1179221cc05680b5015e22ec45e88c10d5221ac2a98f9d022204ac00381a917ee0a7c09681f283530ed40c084a30a31054e60e837d18160e6c0a983310775054e60e837d161202542168b9301ae03f407d83b51816037c0c08025117a23044558553021e02b405b8bc902a608bc371809b072a0a741338763039e128c19882ba81af302c04a80df161230745f080d7035231841328b7506fa109c45d88c12032154c49e820102210cbe0ff8f8a84032f8404a80df188a20ac7c5832f0401109e3528c1c84cb10b45c981b106a906a66058c1d0662307458480e118c60dfc60580d70736025406f83bb1182154c0e4811081c320541aa40d7983a0e6c1aa8299066220541aa8025095610b45c98c1d18c60dfc1de88bd1f5a035c2cc8254812b10e404a40d7983a318c1bf8355004a459c06b8c4e812b0d542f7844f01c22f846308b09012a3112070c355085a2e4c2e483b5035e099463184451792054c117802501361d8c1ca86e30fb63074584844f18c20f0c45f88350bde075c0c08baf10fa06a433e91b90f9a03442b5831101c1099660e8355085a2e4c0128445179206c45ba844f078622f47d6886b0bda17bc07789571f3a45146278427015a1a9c1328bf71e66378414c91b71319113e1aa85ed0bde30742168b9303622dd440a8c63089e22f436f444f983a00947d680ef22ce313a226c7ed0885111660e8b0904760d542168b9303620f0c5ba88bd016e21ac4ab8c63102a0a6a216c19b0366113c631844d18c2066c2228bc906aa009453784370859113e2278c1c889b11145e4844d05222f82226cc1d06aa2054226444f988a17044268b08888b111460e444d89ca318a222cb09113e311221cc6b718390aee15d8bf6885b1c7c08287191056290a215c42b170d01860308b6288572e045bc8e531725109e627813116e90efe2d183be884b1ccc8df4423906e4d5a180d1ff0049048e18081230a0e140c76744218842108c283850b1d01108e72c8e5488433a1c74a85051cbd107e4c681b2883b034c0d9441b99361da464f44198a0a3caa20bc3b50b923482201ce491bf60a847254235846a08bc06a40a98b3612fc7f080a90b090f4e4009024875b01b438a43978b8a39f21b7c4ad00490c26006908e82ab0c240aa431b875a22ea167c72d059e3cb42858f42859f141426840e1a13a03820f4c3d303d109f628b80dc83a307441e541f5863615220dcc1b91df1041e0ff872680cb025c032888f1e3901962288f5d0e3e0a647b68ddd1bc209f40328f7511de1edc7b9810710f9))))) (q (q (q (ReplayFast.packedGroup 6 0x4d41c082e71eb904d671582c11c6104b62938f04814b0cdc89d871d117615748d240178bfe029400b904a822f13541a341138bde0372087c37f140d035e78284011ce2219a05dceab1c06083c75b40b588023c1440640a58c020fb418c407f86fa0dec5ad405b94de009202bc51313920e8a029c02b0062009402981b100ae016c25583e30aa212cc5b18b5f0ed60cdc1e188bb117a230445f90191f5a24f441a87531d661c0c2b0855d0e4219cc8e584a080b700ac0d880530e3e00942ce85cf0fba060402d86b30a9612fc73e862908c608c4318902b0d2611040a3904b03bd016e0188053005606c402b80550a02035c19985ef0175015e6088b6913ae2faa029c0250056014c0d8859d0062173c1dc87dd0302015c2c284c100b601fc25583e312ba0fdc2598ae9014a037422891d50745029605686a70ce6335439382cd12824e7441c889d221901fe02d8057004a00ac029871f0b9e0ee406b807f03be283418583ed0bde233a03fd1d504a24a9c021811b0bde224a02dc5ed0055015e01580250e3e17b42bd81450af60f8423180530b3a173c1dc805b0a26058c02b813d0e6e06b423c92a70616025a02bc5130b9e0ee4459805680b715ec1f084630b9e0ee444288cb004e475403980578bde025c51c830a80a7173c3ee81810a9639f40b884f11196273a015c821004a00ac1f9838700b6200c1af832d03021f742e78e7d08c608c4018876b062e0eac029874b0926015c0df83ca80b70fcc1e2802b00620e1c1c283cf0756459c4b2883b20b60f1c0db89fb06bd00ae18b82f900621f540128475079e0eac03f85b906fe0e1c3b5805300b600ac1e285550f06459c25e85910a7a06e41f58df512b2119c15a83d908ba4d9202dc76b0b7210941b7878900aa0ccc0ec87cf0abe2522015c031062e01fc1c3876b08ea0be4015855900aa0ccc7b98f5d0882434a015c0250b4600c418b805307c6176c2478443240600942318317075601fc1c383cf05f200c402b83cb0056094c8df83c70dda02d2015c031062e01fc1c3805713aa00aa02bc3ab004a034c4eb834c80570c5c1d5807f070e1dac1e78025079606fc1af879f08521e94343860723aa00f401580d480a70eac03f83870ed60f3c01286db0d921b4c12783cb0852014a018c335022e016c5fa83350e3e015c01881ff014a31343c183390eda043c2f586911ef1043e2e783b91f063dcc09a82071eca3d6417381ed1c75029602b803103fe016c5fa83350b9e1f740c080250a9612fc73e81b11006118c5b98c0904620e0c14f832d0c6240ac3b184410256051c82582bd0a5a22ac3c4894b0f9900c602d8bf5066a00940d884e718360cdc1e188bd10d622ac137803110060a7c6044057960e016c5fa8335004a315460d8379066e06c409683c316e612ac08788bd00ae21ac6268551238e0f8c2bd86c32185016e5838113014a315419a805b189a1544096405b80b62f1c19a81b116e6306c0a991708227306c2088335004a029462a805b18362c1c09684ab03622dcc5e380b7078620f442d88c10b26037c2a98c4d110a044c1f1851300f6114a052c05b178e0cd40d88b730fba0604012845718122c1c60d833125da22f4435917104d63134095854b097e05c4960821280b70cd4409801b00b6115c604802518360cc40d88b7306fa0ee43ee8181014a4b942a784ab118224f40c491bf0dda1c940c5867314021edc47780651ee6101416393ca8317302460d8331066a009425583451e79062602d84571812009419a8c1b066206c45b9837d25ca22f443588bb0a52406405284ab1026006c1cd859d0b9e0ee43ee87890f461e741b882cd09e60f9405680cb01a2123c621818d133216a422e855d01be4be45ef40a580b6115c6048025066a306c19881b116e60df497288c1127a22ec294881300360e6c2e787dd03fe1c9437691bf0f121e8c6218f8b17be14842d4405b98aa02943ca8c1b07362eb419d833503622dcc2e787dd03020094583916f117622fc6218529106a06245ef822f00b616a4199810f08d9062607581ee814b306c5d6833b18aa0cd43ee8181181200b45ef839d160e0f0c62188bb1182228480c893d014a045e409801a80b70cd43ee8813005a006c5d6805b1811043e60d837d03020094353810f189a164c02b8bf502a645c40c58bc702561b6c00d81170786230449e8fef1759045e1948331022e22b4604415390d622f41ea8bac821f1a9c62185b9004a0cd42ce8c1b0b9e06043ee8813003606242c283f702a612ec056886910da21ac47c8553127a22f408787270e460f0c24f87c90f7e14320c4c025066a154440983e3095616742bd93bf226a0624305808f239d06262e783b90d36189466a8a0f237d054e1f185510d4e12ac1be859d0b9e06043ee858507ee13040568189025613ec31d8625237e27545078a390ce601ec3258726825b0ccc19a8c4300aa17bc05d80d793aa10048df40bba2463d72053c0a70036035c0ff80bb0dda2e043928943107603861ea8b768177035c05d812d086d035e05d80df17020f342e38025086e0edc06b839b16fe06cc0bf80e116f20e4c11780d3099e13cc5158579048503861e68b81014e006c4088b9101ae0e6c5bf81b30d7203844b088c122ce26f47f483c317122df43b1881681c3029c00d83cd10222e4435c893d1fde) (ReplayFast.packedGroup 6 0x46e412942d585aa0c4e46f81b2861f021481f84ee8617021481f8d3f09dd004e31e801285c31884170430983420f94011426d8e2a037209ac4530269091607a81a1204e03e400c846124f102ee9ad80bb0a0e38f4793820f1e1908ce0ff833304d9062e03b8096827f184499040ef8c062ae2076c0ed03e607bc3598c11188631141bf83a9174503b60a6816703de304418480ed036612fc0128b87188a0e7c8be818b11762fac94f9193177903b618481f3000203b40128b690466310a076c1d502ce00040aa8309097e30440f781f301da0fc409f802516d2310c07789dc827f34ac09f8c6f19fe09145624309982207bc0f98c3b188631142c8876926d907560ea8024858b131416241e38426078a007c0dd001e025a16dc69105b50c0e3488109092218da180c49f1ced0bf636d829285f7088c1988b6085f3077c0d942f385da0b12005c39f06d2002a177c0f509290aee5c48b1905762c5a173c1df035d0b6e109810085ab118423180f90816009a01dc8c7110600ea0bbc0f50cce05da168c29b0eb60a62129caf5000e2c1c3658af684430f94118412d81ea11e409641c9a09e434c2ff8308836b0d1c16a834482b7165c129406381ea40ac2ef811d004d013630485ff237e0d6481b40178792005c28185051d99005e4cd8ec8801f003c0e49060801f018c0da8023097e08640fa81a90b0a005c110804d001a003a031c3dd02b6018c18785ff1b9e025a0f1c21903ea18a20c6c1e303190b2621b8420858f1ce4249426d9e463e041368e92858b03e41b982fc858308642bd824b0d3e0f4c29741e383c63d541608f5e83c7063417d83431e95003e0fa81e30352003c53642bd961a2c441e88b0e830b03d40c28fe68577068c58a42b587f6027a157c21926c10aae74582a11bf90aa60f6880c853f19ac9a581da831b3d4c7ae82db1ed9062e0c6818a84f709ec0c5417982f2062a14eca2f031504f609e818a8517129c0c54289882e062a139d3bd03150146028818a83c7078c0c5426f872e062a134d0110315099e467818a84cb13cc0c5425584e6062a129c98903150946529818a813f027c0c5424f8c62062a124cfb10315091e9ea818a84874ee40c54231a186062a113d01f0315088e81a818a843317140c542138a96062a103c551031508062a7818a83eb166c0c541f3902a062a0f7c813031507b62e3818a83cb20440c541df8b92062a0eac4af031506c6255818a82ab179c0c5414d8bc6062a08fc5a1031503d62ce818a814717bc0c5407d8b12062a03ac7910311016e0c5859d0cba374c2ed87168097062c2ce865d02ed00be270818a802b04740aa804501450016180818b005e00540028393036205fc858834702ce016c45782dd0095016e0c5805b005e00141c9822f02fe41cc429858905220094537881880b705fc1b687dd06ce016a017c18b002a00141c981b102fe006403c81fb00ea01ac1808a03004a0a440e7818b05ba0cf4025869100fa00ba025c6b30276075416740158602062c0028015001a01e403a8a0308ca152c0284015831600542e28005036205fc12380f510a60a4413f882d031603d402d873f05560c4c0fe8989029a012c1eb881880b708bc02d40f5845e19b423583af062a1e9c02dc29500b500560028019098e047c08e84cf002a11ac1f4805b8522206200ac18b0b8a19b43378536800b016c148881903160094148816701ea00141c9817f0fba171c0388a27055e1b8417f801501c90756860807082cf17b40c540f5831603d404c855126820c0207ac18b00b600141c981b10b4205fc0b381d50d660a4419e92a3254a01b416e82cf01ea0cf435982cf012b1e2400d8007058a438c04a41d980da0ada0eac18b000a059c1c985a10b8a0c0401f84650a5e01b49524167831606c486d413b8d6605d43d782ce822717ac0c5400580b6001418041018226062a066c18b01a60b342f784b0815f08fc10d820d1d6d02a65098acd1aa900560c585a102fe11ec2094005831608bc1d7839303620d1c002800f001a0334025829104ce00943708101051e17e440c4005868e0ebc1c9817f000a02bc852836d063900160c58347004a05fc1c9829101a6005414480a9036204ec0028323026618640e78691022307540c540058316034c148817f045e0ebc1c98a2b0cca185c16687ab231212c408887e7124a17ac04c80b5000902a60c582910b4205fc2e284652256059c32182c90e2500560c58347075e08bc14788230152047485280150bf6118c1cb83f7004502a60c583af06460c741b682a9015e02a418181cf0d2207562f681d183be062a0e7ca49031502a60c585c50a9602a20e4c00d116906fe0eb89988317408c0c583cc8377037431980e4837301cc8284147828e0bcc17741b7881a07d20d6c0dd09b206a66ee8de30542352a017c5eb005d05e624a805f0926092c230817900a1068e1cd89b6831b0c6c98640fb81f647ca0c5c001037506262dd83a11f2e41da0b8cb91171207945c0401d972200745c4415380aa3d8a0a3c4cb1de9051668686f51fed00060d883f3000100ae3ee85cf0b0900060d8814500020eac19a802b000e207414883c706960be20a2c025028a229400181b1028e07441c3414783620caa0a2c74b036212e40d8836f000200ac40e413d8b3a057a09ac1351ea638941938f4a826b)) (q (ReplayFast.packedGroup 6 0x6cc8ff8292800702bc00480f50132000c0098219040200a40d9817f010200ec04380910212175429980510af615f400b845107ca00f424a91ed230a034c14d80ed03e60bcc2118643028e0b9416e8b3b03f203a4730403d9a7e1d0480b913f05360b449c58004802f02bc055801704d100ee01f83e7007a12643b7884b23fe00dc2494029813202bc10082190052208c0d2805d09321d04319801480530ed414481af02120f9c02584988027026405780090026077c1da803b051206bc08483e70052012e24982c70e52458c168403b80260ed40ef8099015e245c41183e700ba00ec1638633250a065414d403b815e026441183e7001200a60b38450802702040b380af002602ac00b82c709260a6c16686e30e52198c0948818802f1d1c20e829a8027002400192a302e602bc04c84510932021c00b809107ca03d4359829b00260b8411789250912246c12b8955017612540d98583114e47fc0cc8a2705be025404740178522247400986b280074a8c04c80af00120ca40b38003053607bc3a381f30e6a114424c8345068e0f8c1f2891d010e208c0488109075e219c3bf828f0f1208dc9aa81ab025645543598001001211441f1801d01d9000e057816701320024148800303be0ed4014803b035e0a24084808d002d00ee05780991046245c0d2849904ca10f2014c3b5015e0a4495180990052208c48b85fb050212641328f9b036900a61da80af03be0a4404c81af051203dc084830d002f099424c83e700960b42001c0810006026405781b3000a47fc069813304ca02ec0f5834480074a8c0b981670012000c143888f040606d2001c0af0d660a4411d809908d228540b180ab01160d141a38003075e0ac401d82d10052005a0b1c0af0132114424c83e5010e03e409482d10ce20ebc3d7412d8f1204ac00ec007003a3ecc0748af7160e2afc57f40af83620262055c4490131012e1b985790095023e14390550ce100567cd8532802708fc009821b042a3b9c46e8ee28027004c057820d1e46141478d40139e123bec2828eaa8013004c09683e5002a02ac0d8800901760a6a004c12d010a004c00a80ab011e00243378d010cce18241f281a103da058a0d0c013025a0054055808f010a0024337840907ce19ac33381a1038e1b8c14d41c7836203d40af8027038e0a6c68080a9096e0a640d98059242e0cf20e3c29b072646220d3c14d05fd06860558818825b004c00a80ab046204b4333866b05320a6c03e81958dc620620b1c359068904b60098015046202ac166829a811f1984219808f046102ae00a8013036202ac21982c681570054009812d07ca045c202866f0155045e07a80f908c214ea055c013025a02140048d01068e0d1469b83e307ca00540f9877f07ce06c407a80ab208a057c122866b081218540d983b102c606d2055c013025a02140048d01068a0d1c15180a91a6e0f8c1f2801503e61dfc1f3847d05da19ac2048117003e0bd417f81df0c3206d418f8365020a02aa08bcd01068e02a469b80270c2a045c17c82fe822f0d1409281210cfe045a096c013002a040e3a08230802b0eb40098195025a040c00481b10526059c06e83e307ca11fc246837305e615cc335866f081207cc68080a90efe0d141a383af036a005408b9355071e491c147419582060a6a079c0f501f203cc345412d802610cc3308103036203d409680f90bb61b2414d412d8d0e0a6a089d39d031e065408b41038012004c0d880f501a2032c08181130cc210ec16684430bb603e4343828b025a24c44578139103104b621d81b1088610fc096828b0d0e032c06881b1103204e41a28542825b1a1c069828b1032015c0d9412985320edc1684113875a040c00981b102ce0372054c0a9043a28441078dac820703d400981b101a2032c042843107ca10cc23f8039001224c4277403984324b2c20381a1134d002601c91ed0072247400983e5036202ec2028409001102ee07a80f9059a4f22004c039002602ec00483e7204e44f4217891d23fe249416183e7036203d469f805f02be009c09481b3034e112a01cc013017606c401c840902ce244406e4039802606c401c80bb01f218fc118816704e209b201cc0f5007102ee0d880f50cc210cc31c80f9007311842ed8d8304d1002601c81670012004c0d880f501ba074c1f283e7124a247469d891b21aa093402f815f208a25c407c8405081203fc37380bb083e0a6205dc0f501fe1acc0d881ef03e60a440d981030eee094a045c25b04b208c2027d1ff0365004e0b39181002602640804013a30e013c009808b017603d424a820900ee100439a8167058102ee1048077001a0064200821904ba1cd414d82390839022e104800d08020864042903f0176091c0458d3b159210bc12440bb890e4fe40ea820900ee021481f8d371a0204b414d9189071a19fc19f404f810a40fc16a804f02264d6c0e38f051ce21acc05d82a1064a084410b8e0e838f40fc0428d37090e121423c81d501ea086414d84b723120d741b0858502ca340419e838d2311013e16a84790012091c322804f124a079c0b38a1501f219ac0e3821904de0f7c89e41c7904e075481f829905a20ed424381c685ab021407a830b00460c3c322804f124a079c4ef891b049a15d48de81670962125433582d50d6639c441381b305ee1ddc1a2825381c6) (q (ReplayFast.packedGroup 6 0x2eb45ac92e11749003600681b3012a0a44012804302ce02541da81f3003a003c17380fd008a24c481484d6801f059c3a3800f012a05a40228931004101163a3800f03aa081404b402182d20ed40ea8415056e409c07d80590e820b5c8ef9128803b003c13086b30e8e02540ea834501c6008402281a501ee286404b80dd03ce22bc1f1801c808b02540f787af01c60d1435983b503aa0b9c167908d0c16000c0ae8f3c808702541da81df001a075402292a32556009402182e704721d0402e4043801e04240218102808b00943a381d502ce037448e800f012e101c965815503be06040f9800d012a0f9418483e707c601240228185228e0c44013805102f2045c156806f068a038c457812b0296340490883770096020445e83c318ca106c64f889b191102064358fad010231a477c8c66810309ac25a404b81da07bc08c8b1c801f1d1c0b381d5001a06cc0f98095076a026404b903f0096003c17481a50cd64d0c054829e801f00340d98095076a075404c8167012e012c007802301ba07cc1738e0502d614940558345053e412a025ce71104e0b9a006c00d004901162bd82c4801b05340b3809501024b1c0f9811f03aa1d0439a804b00be124c00680ff068e134c0228085237200fc3c18b3b1e7500fe1f181cd20961104422400d812a0a4400081d50e82012c249891d0e6a1d1c040800d00ee01e43a4803f07c646f41878347210e03ca01fc07701021cd404a80790e9202443a081d509260a4448e87470002021c3598407061e00fa043c0770102025403c874901220214148891d010d024604a8329210e038a043c08103e6025400080ed03de00741a28a37025a024200ec1ef03aa34048dc80c8801b003400081d50e82012c249811f092a118402f87350e8e07cc0f78097013201a404383e30a5e1acc057801d04a202441a384d3027500760408095001a075404b80870e92124c04c83e507c601a400c81f30522000407681ef02560dd40c8921106520d1451b8789003902be0348001012a07bc3c1934b039609440fb8557015d012e00081d50e6a1d1c08f808103e60254148817f019e461413e891d08fe036c06b809701320f8c94e81d502260b9402540d781b607540008747019e09f423f80950522247439a8081023e05fc03c874901e211c4011830f01e60ebc0b280d681e7038c01f40f181b607543a380cf04fa006423f80950522247408f817f07c6101c1f2840906120bcc8a38757219a044c0ed40db83aa00043a380cf04fa11fc04a8291123a047c04092c703e6009c38a809701b60f8c1f28039204e182c9a580030c2a134c01f40db823e05fc23884c7209d0206000811f03aa02043a081670e8e025c0dc8073212a1252063c11f01fd02be071813a81530d141d881b4812b00940f78007012a11a40f980a90002066c38f80db015e2e744e682231836000c076874d0b7e3c04075870112d6228c0de886b1f5a07c411580c6815f02bc5ac8b730676043c07640af86fa02bc30940db804a07bc00387d708d202540f980a900021c7c5cb8b5d17be2f3c001833b02f616641c583d5074208b4076874d259e3e4c45d87671f3e0e842df86a10386103a057c8bb1f3e02ba06ac1f5097e1e82057cf0101d902ae0ef81850b0d02a604a800115ee2bb45748af106fa03b419d905b11763e7c78081ef000d025621b81f303de03b400382b3012a0cec13b8b9106962dea04ac00716ee16bc5cb4091848609441a38594811f026404b408d98361ae45db408b98861ae45de403581b600d427c82f080a303d40af849505b207143d4824a8097134c022c0ed1e560c0479c403f973a2bb45d1876116ed00f606e81d908a100d6022814901a900a605181670319005e00b800305320a6c13f827900760e3481691e4802f000c07787df0c22182c14c829b002e022c69f8925018a06cc15384cf1031005e1178d371a0206cc1c9887c8027049c892400981a602ea001c0090006004a004c0030d22005a001c167000600240ea8034802f000c0048110802b07b49ae401380260d141a3902d05320a6c11783af05460a5445688188027000c00982990536005400b83e707ca00f469d8028807b0a641d7829b11b21a2c168865f06463934112803b800a06ca014cd01015200b44924017800600240d88167026900561d781b105060a040fe81fb142a075c16680f904420f94068902d04ce009c2c08a3c802706c400180090026059c31b401381c606c40048f2b01c606c479c801b0532038c0018009039e06c400983010dea0a04142800706ae150c0f686bc8027006c0718bff182230ec33e839b1e6a11cc62181e5188a49d43c98f3c8007059c001801301e2077c01481af076247341ad83632546026400080af001200540f98017068a11441f18b5305c6249429540298006026408483e707f208c417e80148027059c00980150d664a8c0b9800301e207bc00480291e0e0b22014c003052600540f980130132005c3598009015e1264043845107c6098400181ef142a03e43388789086e001c7d98170802f02bc0558028802b000c14c4013815e002400980ab002e026401480150c66088422183f900a1005600a8f9b07f23abc13440298d0a1a1c0794017a19e004e00982010131004e04c80af0006002424c801305320a4c08486db00be0142009c003230a) (ReplayFast.packedGroup 6 0x3ad40ff81e0803f053404f910107be412c104804d237e013a008c14d001203ec3ee816700221d548c0802b0f460b340518197019a007c0d6402b81f60794004801123023c1401483ef216a464c07d8167003e0742008c0a3001a002407d81670d2220144008a1500220fb4275808e803f4a9c0d94011829a093c05a80c88013053407d8167036200241f180110032007c4028a0f19aa3a5c3d884c100b1007e00483e302ce06c407d801f053a016427d83bf0dc2130431291bf2309007e008800907c6059c07d81b103ca007c8df802b239e00e4220402b82ce03ec00f91bf036200241f180110056079404887810073464c0d9401f82ce06c400483e30022236c01e40198032007a015c5ff0c6a473a00fc14d07660f8c0d88a15101a26cc1ac87a5141e0b3431a829c8033003481683e3036207943ee80f5003206cc02b81cf08a2016c01680d70085006600680d3237a0efc0028441027e1c5a008c14d001203ec3ee84bf2586061400887a71006043c0e681b28023053400481b125664b0c25f83e302ce00440d99185009246f4249821f0a6100460a6800d01f600240d880c325664b0c42787dd02ce40b473e84bf030a0f8c582801110020b044d880630156065a008c4bf237e0dc405486351e6d002607d8011001219a4005c00b01f50026004814d01f6004450a826506b2002e0f28038801305340048019030603ec0d887dd02ce002c30584c9204e451c04880c88017053457b80fb03ca034c0868b010012060c3ee80f50006002c2c2845d16162c845918b2702f616e40e0400b829a034c5808011142a002407d81e5024e004c2ff8359003e0edc1dc800b0575007e004818301f61f748924013836203e416683e508850046004818301f61f74404801f0026053400680090032059c07d87dd0362200400f80d306260adc0f288090306451c0648cd500b6485c7398b3b029a003407d816710020064008818303621f7458082b703d204948a383030191007e0a680fb0fba079400481671002202401581b104ca1dfc05d857919aa199c9928451012e00ec02f852d1602007c59d81e9023a23948ff809d1d45007e00c8011003e031c0848885036500ee0a6818301f607943ee816701ea11f417f80d9024204940938b0103d2098c1ed8b3a805700346c79317242e1e0a004c00d02ce03ec0d880090056019c038849304ca3ae43128d8f0c3600ea038c41d00cf03ec0b3802b101200240d8807100ae04d4228806700e60344059407383621ca42494071801a059c0d88001030203ec0158809100200240f2803300d6124c11386250582363c0b6861b01861592035c0d10196009c188924080670034132907d01a2032c2b88998805705340048167036203ec3ee802b030a01ac0d991bf00e20dc413286e101a200cc1888a5080e305341dc81b1141e015c66a813500ce453438a826480d7285407d81e501a6099403c402b801206c407d857b088609a437080d30055002607d83e5014201ac004802b80e646fc0d940098142002423e80fb01ea00aa035c0fb0142002423e80f500d600ae01581b280d70f9407d806b0af200242bf875f04be01c2035c00d01f6059c400800908fa1b4407a87171b1e199c0359031020a14cc17a802a8143003400486d107ca03ec0f2817f000247fc6b680790c361c5c082866700d501e60a680fb06b200e601c8af680e70dc48664009829a0f9407d81e515ee002450a835900732bfc58381a315e900ce01380bf014204f2005c0fb03ca002a004c3e707ca059c0d880fb01ea200401986110c121a7c8cf80bb0012032c0138039036600ac93082f480172bdc086800a807300340a68af701f607941f281b10012043405d80cb07ce059c07a84350dd200e403b80791602015c122836b06420aec005c45f057a002c0734033801a03ec40483e70362044c3338717022a00cc0dc8073212a0bba019c00d022610d457b80fb07ce20243338717022a005c40083e503ca2c1405f807700f2053c15d8a2716162c844c18b2700661ff208ac0570ae206fa089c00d029a03ec0b3880907ce06c403591510ae21c5c66a8823012d01ae07d8167101220041f383e5036202fc076806b00d2137c07181b50a660b3c58040fb801a03ec5828af7000e04540898aeb15fa34347d18973086e20ec537880b160d045657b800d160a08f45774113836603ee57b800115d200341be8b0501f6001a078c7db0362026c1ca802d045e28ac887932b0f0a0a2c8e74047801a05349788047035d03161c882a30fb607ac016915d01e20312087c20102de4902081c00d029a07fc3488333016a054a07fc00d029a1f7410381ff0d2202d402a80291bae120c7af40fd801a0a5a07dcf9915f903ce3ed878c80cf019c03482e681e307cc0db4049809205d2031c06900c503be07a817881db003431b40ab801a06ea04ac4bf0155022e0458094810f056c04340e5801a039206dc0ed0749035e00692e8819f080496540c988a2063205ec1f50ab500ae0c0802a817306c43b740af840e4b02054c1f5226902560768c40812300340774089801a0a6a043c21304e5020608f856280df003414c405d801a045202cc1f509e9012e07a80b88067256c0194049840e082a022c6b116bd010e27a825509864b8a010d02d011100766008c13017a2daa007caed172a)))) (q (q (ReplayFast.packedGroup 6 0x2ffc1e1827b009622f461d930917d500be3fa8039004a006c0c08f7f0dea2da45ff827b009630ec0a58beb02623a82011c00b002210143fa82eb0f26008c46f801b004a00e40138f7f0dea06741f8891f1e7a0d0426d8398804f0094005803b0176461c04283e7004e02a2011c009170226545c34011802200bc262802500062e8a008c7f500723abc0348011003a0024005801b004a06cc2158b7f0172034c13286e300a10076000816d16c22fe498a801a802300242df802f0976027c03487d705d60e9c3c987e91bda3d844b580110446061c01181a5003a3a442c9828c804700245c04011874e111a005d181001200440b38023003600941fe80f506720ccc5c486b3036612fc0f1800b00820442008c16700e6006c00381ff07fa0ce40088c13028a30ea008c16700360ff419986b303fe00940c080230022078c137847f012a38cc2018087007e3a2a039c07303fe006a039c16703ca3db419c83330d66058400d80531826300419883451e6901b6004801b170205145c3406380122e1c00d803b00b22dea02ec049031e005a02ac2a30762060402e404b876203cc0b68e05018a0afa024c1b1040e0f8c057844d09f500f681681b104020f9c01b80cb011e0c4426380a900dd00de077813d0621007e0d88201011500661a28f32802f0f8c0d88207060d00563bd82750d3a081c1f1857503ba0efc11a88e68013030400a808900da005c00480b703ca0cec634401796c600560368077002a1acc04480490b82066c00b817500aa067c0f28877016601ec47d8789212d005e00d86b301120ecc00b81670205005e0f2802500361f7400b81b1003200ac069826500c5006600d80b318361da42c887d50a7a0094044817d006e2edc046804b015a01ca00ac0770d6601b40448049007a0ecc0f2801b004a03fc0818017036200641f18c1b176e023441980730dda02b400a801f141d02060b380a31d1100f603b86b300da05fc08f819b02ea01540f2803d00f7022402485c1033e3e9445d807b17f21e540518ed680f702240049069078500f60cd817523ba4b1401e4055811205645fc800903ca302201ec7890fba022402485c1033e21dc40288fb00aa00f4040807b097601c42878539066600940d88a0a80ab117404c83fb00a90266044804922b1015604480490336015401281cf0362118c7d58e5680ef006c03680990112028c05281e50166005c60d8591016a00dc5db82a512b21bb47d2866900ee2fe205ac1e5004a05fc069826506e2018c002861b00f9018e0598c1b0ed20224024819b020a2f3c7478059016a1dfa00bc025011201242e0819b073e00240318017175902ce0598088814b0224051816703ca029419c80b39826002462640a5a3020ff204cc06d004a084c0bf80bd0336118c00583e325664b0c8c281cd028608c410f80b280170794109817f00224604005406d8112001c036801a80e7022404c807310ae0d4c1a492d881170f8c24080c701c90226044801a8017028c0054089804a30444f280a50112066c1cf837f26c60da445e88c11f5a24f461d87e300f2022c08340798fc606c41f18207019a46140a183bf00f208c2066c20707c606c405784fb08861d8c3538fe8814b03045b4808903363044012839f06fe0da461d9193000a2fac21b80a48113310c04480c116d2066c0128bbd14de079406d84371f22001a044c23b011103263ee84bf04024acc96180bf028204e442740c3977a016c00d40c1830e2792033c01b16c6306c5db808d00cd028635c87a70cd21bb439182a5127215842ae85912032128415a8b88812f1f743ed803880d3048c29986b2804f06c403480dd012e033c1f38525061202fc013406980d2062a020c0dd0352030c0d3808f08c206e420180a1055600fc06086670081008675f84191e6500264ad8008801b003401040c7829a0352061c14d08e102fe0a68184817700340bb40b78ec2002205ac00d1b1d02ce0a683de8157216c00440a9829a08e2050d2d30011027650f8008813327cc00440939f260022047c14d228d020e00693ca81030534120407b829a16da03cc00d1b8901de958800880e749540044071829a3352036c9150011019e09b800880c739a4004405fa2e2002202dd18f001101668558008809f0534298404d816e0022024c0e90011010e075800880830034389403f8216002201ec14d0b0900ee00687188073003440c401b801a006a01bcc1b011a2edc1c48c12805705fc01540178012003403d8017010500260048024805700b400240298af201f2004c0090111007e1188037044d004600681e305b5002e0a683ed0fba12fc73e81e3030a451c2308097237a13ac1ef803e80130534015800901f6007c00881e5001600e43348029060a01b4753934b101a024c08d80c3008202049128564805300340058167001200a201cc01f0012059c05182288017007c0088009039200ac07d86690022002a015c14d02ce03ec004801f15ee079400888010802082403b82af0a62000c25d802b07b22c8c593833912f100ae006801f02ce0024104806d00531a44080401f801246040b381d100120262008c0092302053457b816701f60024008801f0052074481f882700ae02d420083b3076e00ac7d288bb01860f0a015c00d1602059c5828233162500a60068b0102ce2c14443802907de) (ReplayFast.packedGroup 5 0x30041988345004100668168005001a025c0f2801b00a6003c400803100463dc47b986f90b561da45eb802d01c60062011c0050f060154706401d800a16e43c4801b05ce054402c801d00462f5c15c8bce80470014173822f2415007600d8067059600465b5805b177d003e00281e5006200045b480330185003600280290056003c0b38001003a376c07e8011076a055c00681e50552069428085b9004600c4744804707ea3d7424e81c0801f059c002902d003600ac014800b003a025c00883b903ca0aa40298031001e1acc02b802300ca1da40388f730f0618d486f8082801f00140158029002214040074011800a006c00e80070f221bd43598f7111be009c008402b800a002c608802f00022da41be8167012e00cc01c802b0dc60f9c0c94033800a40b400d8c1103ca014c0188c3b0346275c1b48bff17d60e740168bd4805f00145de8c11005200045b480c318860794003879107421e4c359809317fe164c13d8c3a805700140058007007201d4371809b0d6600dc46f806a8053059c019400580122e04004802903660094053803b01a6028c002800b086e0414100826501020dc400e4005801206cc01d802f1722009401487dd000a00ac8c98b7f03462e2201dc009036600a401280a7170e00bc5c8837f00362de435c80a116fe0e6c19883bd1fb222f44608b891f5a24f403c8106805f0794014c029004a006c00381b1007500a600480970052001c3c98b7f0366006c017802b085500ee0ff806c805300240148b80806700747ba4029801200a400d8981000d00a6014800901c100be0828062805300a41d08006805322ec7cf87ef000d0076004800b003a140429e80231712002401281b3014e017401c40238002008c00380390052009400583e3025e000c5ce8791004a06241be807f0aea0112014c79116d6304c1be81888047002c2808001012e006c0c081e5237e014c018805718762dac609806900b6275c0d28bbf17da13b40218bd7005a03dc076401d80460074003800f80de0036359800b000207943ee88df001e0034477400f8d6602448df801b00a60ee40128003005200cc0074023803a1acc011801b000e0794004802f1bde00945c08b8703662e4401d8b7f005602845bc403b8012002c0d183311712032479e402f820a10dc7484023803a006c011800700121bb403e8b870df22dea011c00900361f043de8b3d170100763598023003a00243fa801b170e06cc5bf806d0856025c37a87bd005600ec7bf401d8046002c00884070fea000446f801b004a009c01c802f0f7a1ee43e0803f0dea00747bb8f7d009e461c37e8442807f00940c08c1116d2)) (q (ReplayFast.packedGroup 3 0xf42284003800a003c00680090072026c3aa80030dc6001c0b680ef015a2e74008c01b07420df41e08f99117a1ed461d400f800a0034004803901361d54001800116b100260028009012e0004006801b00160ee40f2880100a600c400787a70f461e740088a1506e2004c13280bf015a03444cc80df013a088c17d80aa8023006c033801103462d8402d8bb4801f001400d8097001e07940188053001a200400086b300ae16e400c83f5002214f46ed8f711eba126c0e040118022006a00cc0050036025c00786b300ae003400083b903ca20040298031003a069406f800b142a006429e8c1316d60274056826513f2) (q (ReplayFast.packedGroup 2 0x2eda007c01b00c201340088c1118261fdc682805e80170014001800900720004006800b002e012401a82d30f5e00540794003801200e4006800b01360e54001801f07c60ffc5074003800a40b400680090072002c00187af076203c40374003800a0034004803901361d5437180970016000c3d6865f0cd6) (ReplayFast.packedGroup 0 0x1280a302ce001400687890036000400480070006002c0078bbd0162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34635 : (runProg 6 (evenMask 217) (s34635,get4 s34635 0) p34635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h40 h60 h64 h72 h76 h80 h84 h88 h103 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34635 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3242 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z982,(R (R Z4107 u12 12) u76 76),Z982,Z982⟩,⟨Z1788,(R (R Z4995 u12 12) u76 76),Z1788,Z1788⟩,⟨(R u113 Z2507 113),Z6766,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z153,Z3491,Z153,Z153⟩,⟨(R u88 Z1180 88),Z4418,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1960,Z5279,Z1960,Z1960⟩,⟨(R u60 Z2648 60),Z7138,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3739,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1388,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1388,Z1388⟩,⟨Z2189,Z5701,Z2189,Z2189⟩,⟨Z2807,(R Z7541 u40 40),Z2807,Z2807⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z3983 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R (R (R Z4926 u12 12) u76 76) u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z6272,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z2994 u124 124),Z7819,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 (R (R Z3316 u96 96) u124 124) 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1013,Z4162,Z1013,Z1013⟩,⟨Z1827,(R (R Z5014 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u49 Z2524 49),Z6836,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3536,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1260 29),(R (R Z4522 u96 96) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1998 u40 40),(R (R Z5372 u84 84) u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2720 113),(R Z7270 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3794,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,(R (R (R Z4791 u72 72) u84 84) u103 103),Z1409,Z1409⟩,⟨Z2225,Z5797,Z2225,Z2225⟩,⟨Z2841,(R Z7609 u40 40),Z2841,Z2841⟩⟩,⟨⟨(R Z747 u16 16),(R Z4046 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),(R (R (R Z4943 u12 12) u76 76) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2359 109),Z6406,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3041⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3352,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z4246,Z1114,Z1114⟩,⟨Z1855,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1855,Z1855⟩,⟨(R u113 Z2556 113),(R Z6963 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z269,Z3617,Z269,Z269⟩,⟨Z1333,Z4618,Z1333,Z1333⟩,⟨(R u109 Z2115 109),Z5469,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2757,Z7346,Z2757,Z2757⟩⟩,⟨⟨Z503,Z3831,Z503,Z503⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R Z4842 u72 72),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u60 Z2250 60),Z5988,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u128 (R u88 Z2881 88) 128),Z7715,(R u128 (R u88 Z2881 88) 128),(R u128 (R u88 Z2881 88) 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4070 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z4960 u12 12) u76 76),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2397 45),(R Z6538 u40 40),(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3417,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1137 88),Z4318,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1905 109),(R (R Z5053 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2604 113),Z7084,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z302,Z3656,Z302,Z302⟩,⟨Z1355,Z4688,Z1355,Z1355⟩,⟨Z2166,(R Z5590 u103 103),Z2166,Z2166⟩,⟨Z2779,Z7490,Z2779,Z2779⟩⟩,⟨⟨(R Z537 u12 12),Z3877,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1488 93),(R (R Z4909 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),(R Z6072 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2942,(R Z7774 u40 40),Z2942,Z2942⟩⟩,⟨⟨Z927,(R (R (R Z4090 u12 12) u76 76) u103 103),Z927,Z927⟩,⟨Z1736,(R (R Z4978 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u80 Z2470 80),(R Z6604 u40 40),(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 Z3246 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z986 u84 84),(R (R Z4117 u12 12) u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1801,(R (R Z5000 u12 12) u76 76),Z1801,Z1801⟩,⟨(R u113 Z2511 113),(R Z6798 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z164,Z3501,Z164,Z164⟩,⟨(R u88 Z1184 88),Z4442,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1967,(R (R Z5316 u84 84) u96 96),Z1967,Z1967⟩,⟨(R Z2675 u124 124),(R Z7145 u40 40),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z352 u103 103),Z3759,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1392,(R (R (R Z4750 u12 12) u72 72) u76 76),Z1392,Z1392⟩,⟨Z2203,(R Z5746 u96 96),Z2203,Z2203⟩,⟨Z2817,Z7546,Z2817,Z2817⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4007 u72 72) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z4930 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z6368,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2999,Z7840,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z35,Z3320,Z35,Z35⟩,⟨(R u29 Z1056 29),Z4186,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1834,(R (R Z5019 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u49 Z2528 49),Z6842,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3563,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),(R Z4546 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2002 u40 40),(R Z5378 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2736,(R Z7312 u40 40),Z2736,Z2736⟩⟩,⟨⟨Z455,Z3813,Z455,Z455⟩,⟨Z1413,(R (R Z4798 u72 72) u84 84),Z1413,Z1413⟩,⟨Z2233,(R Z5827 u103 103),Z2233,Z2233⟩,⟨Z2867,(R Z7689 u40 40),Z2867,Z2867⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4052 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1567 29),(R (R (R Z4947 u12 12) u76 76) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2363 109),Z6424,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3045⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3359,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1119 u24 24),Z4251,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1860,(R (R Z5037 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u49 Z2576 49),(R Z7009 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z282,Z3632,Z282,Z282⟩,⟨Z1341,(R Z4625 u103 103),Z1341,Z1341⟩,⟨(R u109 Z2128 109),(R Z5486 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2763,Z7353,Z2763,Z2763⟩⟩,⟨⟨(R Z507 u76 76),Z3858,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1468 29),(R Z4859 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2259 60),Z5996,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u88 Z2885 88),Z7730,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4075 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4965 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2412 109),Z6548,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3451,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,Z4335,Z1148,Z1148⟩,⟨Z1924,(R Z5086 u84 84),Z1924,Z1924⟩,⟨(R u113 Z2614 113),Z7098,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z309,Z3677,Z309,Z309⟩,⟨Z1359,(R (R (R Z4733 u12 12) u72 72) u76 76),Z1359,Z1359⟩,⟨Z2176,(R Z5606 u96 96),Z2176,Z2176⟩,⟨Z2783,Z7495,Z2783,Z2783⟩⟩,⟨⟨Z555,Z3881,Z555,Z555⟩,⟨(R u93 Z1493 93),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),Z6108,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z2958 60),Z7785,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4095 u12 12) u76 76),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1752,(R (R Z4982 u12 12) u76 76),Z1752,Z1752⟩,⟨(R u128 Z2478 128),(R Z6616 u40 40),(R u128 Z2478 128),(R u128 Z2478 128)⟩,(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3293 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,Z4130,Z993,Z993⟩,⟨(R Z1814 u103 103),(R (R (R (R Z5004 u12 12) u76 76) u96 96) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2515 113),Z6807,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3512,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u88 Z1231 88),Z4479,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1972,(R Z5330 u84 84),Z1972,Z1972⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7150 u40 40),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3763,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1396,(R Z4766 u72 72),Z1396,Z1396⟩,⟨Z2217,(R Z5764 u103 103),Z2217,Z2217⟩,⟨Z2831,(R Z7580 u40 40),Z2831,Z2831⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4019 u72 72) u103 103),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1533 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),(R Z6372 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u60 Z3005 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3328,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),Z4204,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1846,(R (R Z5023 u12 12) u76 76),Z1846,Z1846⟩,⟨(R u49 Z2532 49),(R Z6856 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z251,Z3572,Z251,Z251⟩,⟨Z1307,Z4593,Z1307,Z1307⟩,⟨Z2073,(R Z5385 u84 84),Z2073,Z2073⟩,⟨Z2743,Z7323,Z2743,Z2743⟩⟩,⟨⟨Z478,Z3821,Z478,Z478⟩,⟨(R u60 Z1420 60),(R Z4814 u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2238,Z5960,Z2238,Z2238⟩,⟨(R u88 Z2873 88),Z7703,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u80 Z807 80),(R (R (R Z4058 u12 12) u76 76) u84 84),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1591 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2383 45),Z6496,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨Z88,Z3382,Z88,Z88⟩,⟨(R u88 Z1125 88),(R Z4278 u84 84),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1865,(R (R Z5042 u12 12) u76 76),Z1865,Z1865⟩,⟨(R u49 Z2586 49),Z7057,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z292,Z3639,Z292,Z292⟩,⟨Z1345,(R Z4644 u103 103),Z1345,Z1345⟩,⟨Z2150,(R Z5524 u103 103),Z2150,Z2150⟩,⟨Z2770,Z7364,Z2770,Z2770⟩⟩,⟨⟨Z512,Z3863,Z512,Z512⟩,⟨(R u29 Z1473 29),(R (R Z4881 u72 72) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2279,Z6004,Z2279,Z2279⟩,⟨(R u49 Z2908 49),Z7739,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z894,(R (R (R Z4079 u12 12) u76 76) u96 96),Z894,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4969 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2435,(R Z6572 u40 40),Z2435,Z2435⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3458,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1170 u24 24),Z4350,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1946 u40 40),Z5192,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2626,Z7104,Z2626,Z2626⟩⟩,⟨⟨Z316,Z3688,Z316,Z316⟩,⟨Z1370,(R (R (R Z4737 u12 12) u72 72) u76 76),Z1370,Z1370⟩,⟨Z2180,Z5615,Z2180,Z2180⟩,⟨Z2793,Z7515,Z2793,Z2793⟩⟩,⟨⟨(R Z559 u76 76),Z3885,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1497 93),(R (R Z4917 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z6136,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2978,(R Z7799 u40 40),Z2978,Z2978⟩⟩,⟨⟨Z943,(R (R Z4099 u12 12) u76 76),Z943,Z943⟩,⟨Z1759,(R (R Z4986 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u49 Z2490 49),Z6632,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R (R Z3312 u96 96) u124 124) 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,Z4154,Z1003,Z1003⟩,⟨Z1820,(R (R (R Z5008 u12 12) u76 76) u96 96),Z1820,Z1820⟩,⟨(R u113 Z2519 113),Z6816,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3528,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96),Z4498,(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96)⟩,⟨Z1976,(R Z5362 u84 84),Z1976,Z1976⟩,⟨(R u113 Z2708 113),(R Z7207 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3769,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,(R Z4782 u72 72),Z1404,Z1404⟩,⟨Z2221,Z5775,Z2221,Z2221⟩,⟨(R Z2837 u103 103),(R Z7597 u40 40),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z722,(R Z4035 u72 72),Z722,Z722⟩,⟨Z1553,(R (R (R Z4939 u12 12) u76 76) u84 84),Z1553,Z1553⟩,⟨(R u45 Z2339 45),Z6384,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3017⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3337,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1091,(R Z4224 u103 103),Z1091,Z1091⟩,⟨Z1850,(R (R Z5028 u12 12) u76 76),Z1850,Z1850⟩,⟨(R u113 Z2552 113),Z6863,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z262,Z3613,Z262,Z262⟩,⟨Z1328,Z4604,Z1328,Z1328⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5399 u84 84),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2749,Z7329,Z2749,Z2749⟩⟩,⟨⟨Z491,Z3826,Z491,Z491⟩,⟨(R u60 Z1428 60),(R (R Z4830 u72 72) u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2242,Z5976,Z2242,Z2242⟩,⟨(R u128 Z2877 128),(R Z7708 u40 40),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R Z4063 u12 12) u76 76),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1595 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2393 45),Z6524,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3395,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1133 88),(R Z4299 u84 84),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1869,(R (R Z5047 u12 12) u76 76),Z1869,Z1869⟩,⟨(R u49 Z2590 49),Z7061,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3645,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1349,Z4659,Z1349,Z1349⟩,⟨Z2157,(R Z5537 u96 96),Z2157,Z2157⟩,⟨Z2775,Z7377,Z2775,Z2775⟩⟩,⟨⟨Z531,Z3873,Z531,Z531⟩,⟨(R u29 Z1483 29),(R (R (R Z4905 u12 12) u76 76) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6016,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u113 Z2928 113),Z7751,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z906,(R (R Z4086 u12 12) u76 76),Z906,Z906⟩,⟨Z1712,(R (R Z4973 u12 12) u76 76),Z1712,Z1712⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6580,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3464,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1175 88),Z4387,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1951,Z5245,Z1951,Z1951⟩,⟨(R u60 Z2642 60),Z7121,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z325,Z3716,Z325,Z325⟩,⟨Z1382,(R (R (R Z4741 u12 12) u72 72) u76 76),Z1382,Z1382⟩,⟨Z2185,(R Z5658 u96 96),Z2185,Z2185⟩,⟨Z2797,(R Z7531 u40 40),Z2797,Z2797⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R Z3974 u12 12) u72 72) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1501 29),(R (R Z4922 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),Z6242,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2990,(R Z7805 u40 40),Z2990,Z2990⟩⟩,⟨⟨Z962,(R (R Z4103 u12 12) u76 76),Z962,Z962⟩,⟨Z1763,(R (R (R Z4991 u12 12) u76 76) u96 96),Z1763,Z1763⟩,⟨(R u49 Z2497 49),Z6648,(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3243 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z983 u84 84),(R (R Z4114 u12 12) u76 76),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1789,(R (R Z4996 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u113 Z2508 113),Z6773,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z160,Z3495,Z160,Z160⟩,⟨(R u88 Z1181 88),Z4434,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1961,(R Z5286 u103 103),Z1961,Z1961⟩,⟨Z2651,Z7139,Z2651,Z2651⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3741,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1389,(R (R (R Z4746 u12 12) u72 72) u76 76),Z1389,Z1389⟩,⟨Z2197,(R (R Z5709 u96 96) u103 103),Z2197,Z2197⟩,⟨Z2809,(R Z7542 u40 40),Z2809,Z2809⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z3985 u72 72) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z4927 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z6350,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z2995 u124 124),Z7820,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3317,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1015 u24 24),Z4170,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1828,(R (R Z5015 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u49 Z2525 49),Z6839,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3540,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),(R Z4534 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1999 u40 40),(R Z5373 u84 84),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2726 113),Z7275,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3799,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R (R Z4792 u72 72) u84 84),Z1410,Z1410⟩,⟨Z2229,Z5800,Z2229,Z2229⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z7612,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4047 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),(R (R (R (R Z4944 u12 12) u76 76) u84 84) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z6408,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3042⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3353,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1116 u24 24),Z4247,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1856,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1856,Z1856⟩,⟨(R u113 Z2557 113),Z6964,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z270,Z3618,Z270,Z270⟩,⟨Z1335,Z4619,Z1335,Z1335⟩,⟨(R u109 Z2116 109),Z5471,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2758,Z7347,Z2758,Z2758⟩⟩,⟨⟨Z504,Z3832,Z504,Z504⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z4848 u72 72),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2253,Z5990,Z2253,Z2253⟩,⟨(R u88 Z2882 88),Z7716,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4071 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z4961 u12 12) u76 76),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2398 45),(R Z6540 u40 40),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3422,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1139,Z4322,Z1139,Z1139⟩,⟨(R u109 Z1906 109),(R (R Z5056 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2605 113),(R Z7087 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z304,Z3671,Z304,Z304⟩,⟨Z1356,Z4702,Z1356,Z1356⟩,⟨Z2170,(R Z5599 u96 96),Z2170,Z2170⟩,⟨Z2780,Z7492,Z2780,Z2780⟩⟩,⟨⟨Z550,Z3878,Z550,Z550⟩,⟨(R u93 Z1489 93),(R (R (R Z4910 u12 12) u76 76) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2300 45),Z6074,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2946,Z7776,Z2946,Z2946⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4091 u12 12) u76 76) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1749,(R (R Z4979 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6606 u40 40),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3254,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z988,(R (R Z4118 u12 12) u76 76),Z988,Z988⟩,⟨Z1811,(R (R Z5001 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u113 Z2512 113),Z6799,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3503,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1186,Z4446,Z1186,Z1186⟩,⟨Z1968,(R Z5317 u84 84),Z1968,Z1968⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7146 u40 40),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z354,Z3760,Z354,Z354⟩,⟨Z1393,(R (R Z4752 u72 72) u84 84),Z1393,Z1393⟩,⟨Z2209,(R Z5753 u103 103),Z2209,Z2209⟩,⟨Z2820,Z7554,Z2820,Z2820⟩⟩,⟨⟨(R Z694 u16 16),(R Z4015 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z4931 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),(R Z6369 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u60 Z3000 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3323,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1057 29),Z4187,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1838,(R (R Z5020 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u49 Z2529 49),(R Z6848 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z244,Z3564,Z244,Z244⟩,⟨(R u93 Z1293 93),(R Z4550 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,(R Z5380 u84 84),Z2067,Z2067⟩,⟨Z2737,Z7314,Z2737,Z2737⟩⟩,⟨⟨Z459,Z3816,Z459,Z459⟩,⟨Z1414,(R Z4803 u72 72),Z1414,Z1414⟩,⟨Z2235,(R Z5837 u103 103),Z2235,Z2235⟩,⟨(R u128 Z2868 128),(R Z7697 u40 40),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4054 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1568 29),(R (R (R Z4948 u12 12) u76 76) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2364 109),Z6426,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3046 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3372,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1121 u24 24),(R Z4254 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1861,(R (R Z5038 u12 12) u76 76),Z1861,Z1861⟩,⟨(R u49 Z2577 49),(R Z7010 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z283,Z3633,Z283,Z283⟩,⟨Z1342,(R Z4626 u103 103),Z1342,Z1342⟩,⟨Z2133,Z5489,Z2133,Z2133⟩,⟨Z2764,Z7355,Z2764,Z2764⟩⟩,⟨⟨(R Z508 u76 76),Z3859,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1470 29),(R (R Z4860 u72 72) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2269,(R Z5998 u40 40),Z2269,Z2269⟩,⟨(R u128 (R u88 Z2886 88) 128),(R Z7733 u40 40),(R u128 (R u88 Z2886 88) 128),(R u128 (R u88 Z2886 88) 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4076 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4966 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2420 109),Z6560,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3452,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1161,(R Z4338 u103 103),Z1161,Z1161⟩,⟨Z1931,(R Z5146 u96 96),Z1931,Z1931⟩,⟨(R u113 Z2615 113),(R Z7099 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z310,Z3679,Z310,Z310⟩,⟨Z1360,(R (R (R Z4734 u12 12) u72 72) u76 76),Z1360,Z1360⟩,⟨Z2177,(R Z5609 u103 103),Z2177,Z2177⟩,⟨Z2785,Z7498,Z2785,Z2785⟩⟩,⟨⟨Z556,Z3882,Z556,Z556⟩,⟨(R u93 Z1494 93),(R (R Z4914 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),Z6130,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z2959 60),Z7794,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z934,(R (R Z4096 u12 12) u76 76),Z934,Z934⟩,⟨Z1753,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1753,Z1753⟩,⟨(R u80 Z2479 80),(R Z6620 u40 40),(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3298 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z997,Z4134,Z997,Z997⟩,⟨Z1815,(R (R (R Z5005 u12 12) u76 76) u96 96),Z1815,Z1815⟩,⟨(R u113 Z2516 113),(R Z6810 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3515,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),(R Z4484 u103 103),(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96)⟩,⟨Z1973,(R Z5340 u84 84),Z1973,Z1973⟩,⟨(R (R Z2680 u84 84) u124 124),Z7152,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3764,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1400,(R Z4770 u72 72),Z1400,Z1400⟩,⟨Z2218,(R Z5766 u103 103),Z2218,Z2218⟩,⟨(R Z2834 u103 103),Z7581,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4024 u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1534 93),(R (R Z4936 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),Z6376,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u60 Z3006 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3331,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),Z4220,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,(R (R Z5024 u12 12) u76 76),Z1847,Z1847⟩,⟨(R u113 Z2549 113),(R Z6857 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z256,Z3575,Z256,Z256⟩,⟨Z1321,Z4595,Z1321,Z1321⟩,⟨(R Z2077 u103 103),(R Z5388 u84 84),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2746,(R Z7324 u40 40),Z2746,Z2746⟩⟩,⟨⟨(R Z480 u12 12),Z3823,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u60 Z1422 60),(R (R Z4815 u72 72) u96 96),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2239,Z5964,Z2239,Z2239⟩,⟨(R u128 Z2874 128),(R Z7705 u40 40),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R (R Z4059 u12 12) u76 76) u84 84),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1592 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2384 45),(R Z6504 u40 40),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R Z3050 u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3385,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1127,(R Z4280 u84 84),Z1127,Z1127⟩,⟨Z1866,(R (R Z5043 u12 12) u76 76),Z1866,Z1866⟩,⟨(R u49 Z2587 49),Z7058,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z293,Z3641,Z293,Z293⟩,⟨Z1346,(R Z4646 u103 103),Z1346,Z1346⟩,⟨Z2151,Z5526,Z2151,Z2151⟩,⟨Z2772,Z7367,Z2772,Z2772⟩⟩,⟨⟨Z525,Z3864,Z525,Z525⟩,⟨(R u29 Z1474 29),(R Z4887 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2289 u124 124),Z6006,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z2916,(R Z7741 u40 40),Z2916,Z2916⟩⟩,⟨⟨Z900,(R (R (R Z4080 u12 12) u76 76) u96 96),Z900,Z900⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4970 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6574,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3460,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1171 u24 24),Z4366,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1947 u40 40),Z5212,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2628,Z7105,Z2628,Z2628⟩⟩,⟨⟨Z320,Z3707,Z320,Z320⟩,⟨Z1374,(R (R (R Z4738 u12 12) u72 72) u76 76),Z1374,Z1374⟩,⟨Z2182,Z5633,Z2182,Z2182⟩,⟨Z2794,Z7516,Z2794,Z2794⟩⟩,⟨⟨(R Z560 u76 76),Z3886,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1498 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),(R Z6140 u40 40),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2979,(R Z7800 u40 40),Z2979,Z2979⟩⟩,⟨⟨Z957,(R (R Z4100 u12 12) u76 76),Z957,Z957⟩,⟨Z1760,(R (R Z4987 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u49 Z2491 49),Z6636,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R (R Z3313 u96 96) u124 124) 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,Z4155,Z1004,Z1004⟩,⟨Z1821,(R (R (R Z5010 u12 12) u76 76) u96 96),Z1821,Z1821⟩,⟨(R u113 Z2521 113),(R Z6831 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z194,Z3531,Z194,Z194⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96),Z4506,(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96)⟩,⟨Z1989,(R (R Z5366 u84 84) u96 96),Z1989,Z1989⟩,⟨(R u113 Z2713 113),(R Z7240 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3773,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1406,(R (R Z4785 u72 72) u84 84),Z1406,Z1406⟩,⟨Z2222,Z5784,Z2222,Z2222⟩,⟨(R Z2838 u103 103),Z7599,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z724,(R Z4042 u72 72),Z724,Z724⟩,⟨(R u29 Z1554 29),(R (R (R Z4940 u12 12) u76 76) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z6388,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3018⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3339,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,Z4228,Z1095,Z1095⟩,⟨Z1852,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1852,Z1852⟩,⟨(R u113 Z2553 113),Z6866,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z263,Z3614,Z263,Z263⟩,⟨Z1329,Z4607,Z1329,Z1329⟩,⟨Z2083,(R Z5401 u84 84),Z2083,Z2083⟩,⟨Z2750,Z7330,Z2750,Z2750⟩⟩,⟨⟨Z492,Z3827,Z492,Z492⟩,⟨(R u60 Z1431 60),(R Z4831 u72 72),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2243,Z5978,Z2243,Z2243⟩,⟨Z2878,(R Z7709 u40 40),Z2878,Z2878⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R Z4065 u12 12) u76 76),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4957 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2394 45),Z6528,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3397,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1134 88),(R Z4306 u84 84),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1870,(R (R Z5049 u12 12) u76 76),Z1870,Z1870⟩,⟨(R u49 Z2591 49),Z7062,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3647,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1350,Z4660,Z1350,Z1350⟩,⟨Z2159,(R Z5540 u96 96),Z2159,Z2159⟩,⟨Z2776,Z7380,Z2776,Z2776⟩⟩,⟨⟨(R Z533 u12 12),Z3874,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1484 93),(R (R Z4906 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6020,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u113 Z2933 113),Z7752,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z907,(R (R Z4087 u12 12) u76 76),Z907,Z907⟩,⟨Z1733,(R (R Z4974 u12 12) u76 76),Z1733,Z1733⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6601 u40 40),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨Z141,Z3465,Z141,Z141⟩,⟨(R u88 Z1177 88),Z4402,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1953,(R Z5269 u103 103),Z1953,Z1953⟩,⟨(R u60 Z2645 60),Z7122,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z340,Z3719,Z340,Z340⟩,⟨Z1383,(R (R (R Z4742 u12 12) u72 72) u76 76),Z1383,Z1383⟩,⟨Z2186,(R Z5682 u103 103),Z2186,Z2186⟩,⟨Z2801,Z7533,Z2801,Z2801⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z3975 u12 12) u72 72) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z4923 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z6244,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2991,(R Z7806 u40 40),Z2991,Z2991⟩⟩,⟨⟨Z979,(R (R Z4104 u12 12) u76 76),Z979,Z979⟩,⟨Z1765,(R (R Z4992 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u49 Z2498 49),(R Z6723 u40 40),(R u49 Z2498 49),(R u49 Z2498 49)⟩,(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3244 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z984 u84 84),(R (R Z4115 u12 12) u76 76),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1799,(R (R Z4997 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u113 Z2509 113),Z6793,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3498,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1182 88),Z4435,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1962,Z5296,Z1962,Z1962⟩,⟨Z2660,Z7142,Z2660,Z2660⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3756,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1390,(R (R (R Z4747 u12 12) u72 72) u76 76),Z1390,Z1390⟩,⟨Z2198,(R (R Z5727 u96 96) u103 103),Z2198,Z2198⟩,⟨Z2810,(R Z7543 u40 40),Z2810,Z2810⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z3994 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),(R (R Z4928 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),Z6352,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z2996 u124 124),Z7821,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,Z4175,Z1042,Z1042⟩,⟨Z1832,(R (R Z5016 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u49 Z2526 49),(R Z6840 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3542,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),(R Z4538 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2000 u40 40),(R (R Z5374 u84 84) u103 103),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2731,Z7307,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z447 65),Z3800,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,(R (R Z4794 u72 72) u84 84),Z1411,Z1411⟩,⟨Z2230,Z5801,Z2230,Z2230⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),Z7620,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4050 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1565 29),(R (R (R Z4945 u12 12) u76 76) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2361 109),(R Z6418 u40 40),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3043⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3355,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1117 u24 24),Z4248,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1858,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R Z6984 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z272,Z3619,Z272,Z272⟩,⟨Z1336,Z4620,Z1336,Z1336⟩,⟨(R u109 Z2121 109),Z5472,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2759,Z7350,Z2759,Z2759⟩⟩,⟨⟨Z505,Z3833,Z505,Z505⟩,⟨(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R (R (R Z4851 u72 72) u96 96) u103 103),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u60 Z2254 60),Z5992,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u128 Z2883 128),Z7720,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4072 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z4962 u12 12) u76 76),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2409 109),Z6542,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3424,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1140,(R Z4326 u96 96),Z1140,Z1140⟩,⟨(R u109 Z1917 109),(R (R Z5077 u84 84) u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2612 113),Z7096,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z307,Z3672,Z307,Z307⟩,⟨Z1357,Z4706,Z1357,Z1357⟩,⟨Z2171,(R (R Z5600 u96 96) u103 103),Z2171,Z2171⟩,⟨Z2781,(R Z7493 u40 40),Z2781,Z2781⟩⟩,⟨⟨Z551,Z3879,Z551,Z551⟩,⟨(R u93 Z1490 93),(R (R Z4911 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2301 45),Z6076,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z2947 60),Z7779,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z931 u84 84),(R (R (R Z4092 u12 12) u76 76) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1750,(R (R (R Z4980 u12 12) u76 76) u96 96),Z1750,Z1750⟩,⟨(R u80 Z2476 80),(R Z6608 u40 40),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3263,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,(R (R Z4119 u12 12) u76 76),Z991,Z991⟩,⟨(R Z1812 u103 103),(R (R (R Z5002 u12 12) u76 76) u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2513 113),Z6800,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3505,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1193,Z4450,Z1193,Z1193⟩,⟨Z1969,(R Z5322 u84 84),Z1969,Z1969⟩,⟨(R Z2677 u84 84),(R Z7148 u40 40),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3761,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1394,(R (R Z4757 u72 72) u96 96),Z1394,Z1394⟩,⟨Z2210,Z5756,Z2210,Z2210⟩,⟨Z2822,Z7555,Z2822,Z2822⟩⟩,⟨⟨(R Z695 u16 16),(R Z4016 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),(R Z6370 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u60 Z3002 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3324,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1065,(R Z4192 u84 84),Z1065,Z1065⟩,⟨(R Z1840 u40 40),(R (R (R Z5021 u12 12) u76 76) u103 103),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2530 49),Z6849,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3566,Z247,Z247⟩,⟨(R u93 Z1299 93),(R Z4591 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2068,(R Z5381 u84 84),Z2068,Z2068⟩,⟨Z2738,Z7321,Z2738,Z2738⟩⟩,⟨⟨Z465,Z3817,Z465,Z465⟩,⟨(R u60 Z1417 60),(R Z4811 u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2236,Z5845,Z2236,Z2236⟩,⟨(R u88 Z2870 88),Z7698,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4055 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1569 29),(R (R (R Z4950 u12 12) u76 76) u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2365 109),Z6428,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3047 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3373,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1122 88),(R (R Z4270 u84 84) u96 96),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1863,(R (R Z5040 u12 12) u76 76),Z1863,Z1863⟩,⟨(R u49 Z2578 49),Z7040,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z290,Z3635,Z290,Z290⟩,⟨Z1343,(R Z4628 u103 103),Z1343,Z1343⟩,⟨Z2136,(R Z5510 u96 96),Z2136,Z2136⟩,⟨Z2768,Z7360,Z2768,Z2768⟩⟩,⟨⟨(R Z509 u76 76),Z3860,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1471 29),(R Z4864 u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2270,(R Z6000 u40 40),Z2270,Z2270⟩,⟨Z2893,Z7734,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4077 u12 12) u76 76) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4967 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2421 109),Z6564,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3455,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,Z4342,Z1167,Z1167⟩,⟨Z1943,Z5155,Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z7100,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z314,Z3680,Z314,Z314⟩,⟨Z1368,(R (R (R (R Z4735 u12 12) u72 72) u76 76) u84 84),Z1368,Z1368⟩,⟨Z2178,Z5610,Z2178,Z2178⟩,⟨Z2787,Z7513,Z2787,Z2787⟩⟩,⟨⟨Z557,Z3883,Z557,Z557⟩,⟨(R u93 Z1495 93),(R (R Z4915 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),Z6132,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z2962 60),(R Z7797 u40 40),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z936,(R (R Z4097 u12 12) u76 76),Z936,Z936⟩,⟨Z1755,(R (R Z4984 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6621 u40 40),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3304 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z998,Z4138,Z998,Z998⟩,⟨(R Z1817 u103 103),(R (R (R Z5006 u12 12) u76 76) u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2517 113),Z6811,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3524,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u96 96),Z4490,(R (R u88 (R Z1249 u84 84) 88) u96 96),(R (R u88 (R Z1249 u84 84) 88) u96 96)⟩,⟨Z1974,(R Z5358 u84 84),Z1974,Z1974⟩,⟨Z2681,Z7156,Z2681,Z2681⟩⟩,⟨⟨Z406,Z3765,Z406,Z406⟩,⟨Z1401,(R Z4772 u72 72),Z1401,Z1401⟩,⟨Z2219,(R Z5767 u103 103),Z2219,Z2219⟩,⟨Z2835,Z7582,Z2835,Z2835⟩⟩,⟨⟨(R u80 Z711 80),(R Z4026 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1535 93),(R (R (R Z4937 u12 12) u76 76) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),Z6378,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3333,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),(R Z4222 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,(R (R Z5025 u12 12) u76 76),Z1848,Z1848⟩,⟨(R u113 Z2550 113),(R Z6858 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z258,Z3589,Z258,Z258⟩,⟨Z1322,Z4596,Z1322,Z1322⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5389 u84 84),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2747,Z7325,Z2747,Z2747⟩⟩,⟨⟨(R Z481 u12 12),Z3824,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1424,(R Z4820 u72 72),Z1424,Z1424⟩,⟨Z2240,Z5968,Z2240,Z2240⟩,⟨(R u128 (R u88 Z2875 88) 128),(R Z7706 u40 40),(R u128 (R u88 Z2875 88) 128),(R u128 (R u88 Z2875 88) 128)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4061 u12 12) u76 76),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1593 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2385 45),Z6508,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3051⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3392,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1128,(R Z4288 u84 84),Z1128,Z1128⟩,⟨Z1867,(R (R Z5045 u12 12) u76 76),Z1867,Z1867⟩,⟨(R u49 Z2588 49),Z7059,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3642,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1347,(R Z4647 u103 103),Z1347,Z1347⟩,⟨Z2152,Z5527,Z2152,Z2152⟩,⟨Z2773,(R Z7370 u40 40),Z2773,Z2773⟩⟩,⟨⟨Z528,Z3866,Z528,Z528⟩,⟨(R u29 Z1475 29),(R Z4896 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6008,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u113 Z2921 113),(R Z7742 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z901,(R (R Z4083 u12 12) u76 76),Z901,Z901⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6576,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3462,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1172 u24 24),(R Z4378 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1948 u40 40),Z5216,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u60 Z2633 60),Z7119,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z321,Z3710,Z321,Z321⟩,⟨Z1377,(R (R (R Z4739 u12 12) u72 72) u76 76),Z1377,Z1377⟩,⟨Z2183,Z5645,Z2183,Z2183⟩,⟨Z2795,Z7519,Z2795,Z2795⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z3899 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1499 93),(R (R Z4920 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),(R Z6204 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2982,(R Z7801 u40 40),Z2982,Z2982⟩⟩,⟨⟨Z959,(R (R Z4101 u12 12) u76 76),Z959,Z959⟩,⟨Z1761,(R (R Z4989 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u49 Z2493 49),Z6641,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 (R Z3314 u96 96) 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,(R Z4158 u103 103),Z1005,Z1005⟩,⟨Z1822,(R (R (R Z5011 u12 12) u76 76) u96 96),Z1822,Z1822⟩,⟨Z2522,Z6832,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),Z3533,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,Z4510,Z1254,Z1254⟩,⟨Z1990,(R (R Z5368 u84 84) u96 96),Z1990,Z1990⟩,⟨(R u113 Z2714 113),Z7245,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3774,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R (R Z4787 u72 72) u84 84),Z1407,Z1407⟩,⟨Z2223,(R Z5789 u103 103),Z2223,Z2223⟩,⟨(R Z2839 u103 103),(R Z7605 u40 40),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4043 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),(R (R (R (R Z4941 u12 12) u76 76) u84 84) u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6392,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3037⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3341,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1102,Z4232,Z1102,Z1102⟩,⟨Z1853,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1853,Z1853⟩,⟨(R u113 Z2554 113),Z6872,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z267,Z3615,Z267,Z267⟩,⟨Z1330,Z4615,Z1330,Z1330⟩,⟨(R u45 Z2084 45),Z5449,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2751,Z7344,Z2751,Z2751⟩⟩,⟨⟨Z495,Z3829,Z495,Z495⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R Z4836 u72 72),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u60 Z2245 60),Z5980,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u88 Z2879 88),(R Z7710 u40 40),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z830,(R (R Z4066 u12 12) u76 76),Z830,Z830⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z4958 u12 12) u76 76) u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2395 45),Z6534,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3399,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1135 88),(R Z4310 u84 84),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1871,(R (R Z5050 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u113 Z2602 113),Z7065,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3649,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1353,Z4674,Z1353,Z1353⟩,⟨Z2164,Z5552,Z2164,Z2164⟩,⟨Z2777,Z7386,Z2777,Z2777⟩⟩,⟨⟨(R Z534 u12 12),Z3875,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z4907 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),Z6024,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u113 Z2934 113),(R Z7769 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z908,(R (R Z4088 u12 12) u76 76),Z908,Z908⟩,⟨Z1734,(R (R Z4975 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u80 Z2468 80),(R Z6602 u40 40),(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨Z147,Z3488,Z147,Z147⟩,⟨(R u88 Z1178 88),Z4406,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1956,Z5273,Z1956,Z1956⟩,⟨(R u60 Z2646 60),Z7128,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z343,Z3733,Z343,Z343⟩,⟨Z1384,(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),Z1384,Z1384⟩,⟨Z2187,(R Z5685 u103 103),Z2187,Z2187⟩,⟨Z2803,(R Z7539 u40 40),Z2803,Z2803⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z3976 u12 12) u72 72) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),(R (R Z4924 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),(R Z6264 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2992,(R Z7812 u40 40),Z2992,Z2992⟩⟩,⟨⟨Z980,(R (R Z4105 u12 12) u76 76),Z980,Z980⟩,⟨Z1770,(R (R Z4993 u12 12) u76 76),Z1770,Z1770⟩,⟨(R u49 Z2505 49),(R Z6740 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3245 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z985 u84 84),(R (R Z4116 u12 12) u76 76),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1800,(R (R Z4998 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u113 Z2510 113),Z6795,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3500,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 Z1183 88),(R Z4440 u103 103),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1963,(R Z5314 u84 84),Z1963,Z1963⟩,⟨Z2666,Z7143,Z2666,Z2666⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3758,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1391,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1391,Z1391⟩,⟨Z2199,(R Z5736 u96 96),Z2199,Z2199⟩,⟨Z2813,(R Z7544 u40 40),Z2813,Z2813⟩⟩,⟨⟨Z671,(R (R Z4006 u72 72) u96 96),Z671,Z671⟩,⟨(R u29 Z1508 29),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z6360,Z2329,Z2329⟩,⟨(R Z2998 u124 124),Z7830,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3319,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),Z4183,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,(R (R Z5017 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u49 Z2527 49),Z6841,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3543,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),(R Z4539 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2001 u40 40),(R Z5375 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2734,Z7309,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z452 65),Z3810,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,(R (R Z4797 u72 72) u84 84),Z1412,Z1412⟩,⟨Z2232,Z5806,Z2232,Z2232⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),Z7621,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4051 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1566 29),(R (R (R Z4946 u12 12) u76 76) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2362 109),(R Z6420 u40 40),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3044⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3357,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1118 u24 24),Z4250,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1859,(R (R Z5036 u12 12) u76 76),Z1859,Z1859⟩,⟨Z2575,Z6985,Z2575,Z2575⟩⟩,⟨⟨Z281,Z3620,Z281,Z281⟩,⟨Z1337,(R Z4624 u103 103),Z1337,Z1337⟩,⟨(R u109 Z2122 109),Z5474,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2760,Z7351,Z2760,Z2760⟩⟩,⟨⟨(R Z506 u76 76),Z3854,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R (R Z4852 u72 72) u96 96),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u60 Z2256 60),Z5994,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u128 (R u88 Z2884 88) 128),Z7721,(R u128 (R u88 Z2884 88) 128),(R u128 (R u88 Z2884 88) 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4074 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,(R (R Z4964 u12 12) u76 76),Z1659,Z1659⟩,⟨(R u109 Z2411 109),Z6544,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3427,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1146,Z4334,Z1146,Z1146⟩,⟨(R Z1920 u103 103),(R Z5081 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),Z7097,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z308,Z3675,Z308,Z308⟩,⟨Z1358,Z4730,Z1358,Z1358⟩,⟨Z2175,(R Z5601 u96 96),Z2175,Z2175⟩,⟨Z2782,Z7494,Z2782,Z2782⟩⟩,⟨⟨Z554,Z3880,Z554,Z554⟩,⟨(R u93 Z1492 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),Z6106,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z2957 60),Z7782,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4094 u12 12) u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1751,(R (R Z4981 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6612 u40 40),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3292 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,(R (R Z4120 u12 12) u76 76),Z992,Z992⟩,⟨(R Z1813 u103 103),(R (R (R Z5003 u12 12) u76 76) u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2514 113),Z6804,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3506,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1200,Z4466,Z1200,Z1200⟩,⟨Z1971,(R Z5325 u84 84),Z1971,Z1971⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7149 u40 40),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3762,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1395,(R Z4761 u72 72),Z1395,Z1395⟩,⟨Z2212,(R Z5761 u103 103),Z2212,Z2212⟩,⟨Z2828,Z7579,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4018 u72 72) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1532 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),(R Z6371 u40 40),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u60 Z3003 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3325,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),Z4198,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,(R (R Z5022 u12 12) u76 76),Z1845,Z1845⟩,⟨(R u49 Z2531 49),Z6850,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z249,Z3568,Z249,Z249⟩,⟨Z1304,(R Z4592 u103 103),Z1304,Z1304⟩,⟨Z2070,(R Z5383 u84 84),Z2070,Z2070⟩,⟨Z2742,Z7322,Z2742,Z2742⟩⟩,⟨⟨Z469,Z3820,Z469,Z469⟩,⟨Z1418,(R Z4813 u72 72),Z1418,Z1418⟩,⟨Z2237,Z5956,Z2237,Z2237⟩,⟨(R u128 Z2871 128),Z7699,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z776,(R (R Z4056 u12 12) u76 76),Z776,Z776⟩,⟨(R u93 Z1590 93),(R (R (R Z4951 u12 12) u76 76) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2382,Z6436,Z2382,Z2382⟩,(R Z3048 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3375,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1124 88),(R Z4277 u84 84),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1864,(R (R Z5041 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u49 Z2579 49),Z7055,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z291,Z3637,Z291,Z291⟩,⟨Z1344,(R Z4630 u103 103),Z1344,Z1344⟩,⟨Z2144,(R Z5521 u96 96),Z2144,Z2144⟩,⟨Z2769,(R Z7362 u40 40),Z2769,Z2769⟩⟩,⟨⟨(R Z511 u76 76),Z3861,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1472 29),(R Z4869 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2273,Z6002,Z2273,Z2273⟩,⟨(R u49 Z2895 49),Z7735,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z883,(R (R (R Z4078 u12 12) u76 76) u96 96),Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z4968 u12 12) u76 76) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2424 109),(R Z6570 u40 40),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3456,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1169 u24 24),Z4346,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1945 u40 40),(R Z5171 u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2617 113),Z7101,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z315,Z3684,Z315,Z315⟩,⟨Z1369,(R (R (R Z4736 u12 12) u72 72) u76 76),Z1369,Z1369⟩,⟨Z2179,Z5613,Z2179,Z2179⟩,⟨Z2791,(R Z7514 u40 40),Z2791,Z2791⟩⟩,⟨⟨Z558,Z3884,Z558,Z558⟩,⟨(R u93 Z1496 93),(R (R Z4916 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),Z6134,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2965,(R Z7798 u40 40),Z2965,Z2965⟩⟩,⟨⟨Z941,(R (R Z4098 u12 12) u76 76),Z941,Z941⟩,⟨Z1756,(R (R Z4985 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6624 u40 40),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 (R Z3311 u124 124) 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,(R Z4146 u96 96),Z999,Z999⟩,⟨Z1818,(R (R (R Z5007 u12 12) u76 76) u96 96),Z1818,Z1818⟩,⟨(R u113 Z2518 113),Z6812,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3525,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),Z4494,(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨Z1975,(R Z5359 u84 84),Z1975,Z1975⟩,⟨(R u49 Z2682 49),Z7175,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3767,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1402,(R (R Z4773 u72 72) u96 96),Z1402,Z1402⟩,⟨Z2220,Z5770,Z2220,Z2220⟩,⟨(R Z2836 u103 103),Z7585,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4028 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1536 93),(R (R (R Z4938 u12 12) u76 76) u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2338 45),Z6380,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3011⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3335,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),(R Z4223 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1849,(R (R Z5027 u12 12) u76 76),Z1849,Z1849⟩,⟨(R u113 Z2551 113),(R Z6859 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z261,Z3591,Z261,Z261⟩,⟨Z1323,Z4599,Z1323,Z1323⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5398 u84 84),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2748,Z7326,Z2748,Z2748⟩⟩,⟨⟨(R Z483 u12 12),Z3825,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u60 Z1426 60),(R Z4824 u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2241,Z5974,Z2241,Z2241⟩,⟨(R u88 Z2876 88),(R Z7707 u40 40),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R Z4062 u12 12) u76 76),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u93 Z1594 93),(R (R (R Z4955 u12 12) u76 76) u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2386 45),Z6510,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3393,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1132 88),(R Z4294 u84 84),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1868,(R (R Z5046 u12 12) u76 76),Z1868,Z1868⟩,⟨(R u49 Z2589 49),(R Z7060 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3644,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1348,Z4654,Z1348,Z1348⟩,⟨Z2156,Z5531,Z2156,Z2156⟩,⟨Z2774,(R Z7375 u40 40),Z2774,Z2774⟩⟩,⟨⟨Z530,Z3868,Z530,Z530⟩,⟨(R u29 Z1477 29),(R (R Z4904 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6012,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u113 Z2927 113),Z7748,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z904,(R (R Z4084 u12 12) u76 76),Z904,Z904⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4972 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6578,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3463,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1173 u24 24),Z4386,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1950 u40 40),Z5240,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u60 Z2639 60),(R Z7120 u40 40),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z323,Z3715,Z323,Z323⟩,⟨Z1380,(R (R (R (R Z4740 u12 12) u72 72) u76 76) u96 96),Z1380,Z1380⟩,⟨Z2184,(R (R Z5655 u96 96) u103 103),Z2184,Z2184⟩,⟨Z2796,(R Z7523 u40 40),Z2796,Z2796⟩⟩,⟨⟨(R Z562 u76 76),Z3946,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1500,(R (R (R Z4921 u12 12) u76 76) u84 84),Z1500,Z1500⟩,⟨(R u109 Z2319 109),Z6208,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2989,(R Z7804 u40 40),Z2989,Z2989⟩⟩,⟨⟨Z960,(R (R Z4102 u12 12) u76 76),Z960,Z960⟩,⟨Z1762,(R (R Z4990 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u49 Z2494 49),Z6644,(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 (R (R Z3315 u96 96) u124 124) 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1009,(R Z4159 u103 103),Z1009,Z1009⟩,⟨Z1826,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1826,Z1826⟩,⟨(R u49 Z2523 49),Z6833,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3534,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1255 29),(R Z4518 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1996,(R (R Z5371 u84 84) u96 96),Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R Z7266 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3793,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,(R (R (R Z4788 u72 72) u84 84) u96 96),Z1408,Z1408⟩,⟨Z2224,(R Z5790 u103 103),Z2224,Z2224⟩,⟨Z2840,(R Z7606 u40 40),Z2840,Z2840⟩⟩,⟨⟨(R Z746 u16 16),(R Z4044 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),(R (R (R Z4942 u12 12) u76 76) u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2358 109),Z6396,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3038⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3351,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,Z4234,Z1105,Z1105⟩,⟨Z1854,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1854,Z1854⟩,⟨(R u113 Z2555 113),(R Z6951 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z268,Z3616,Z268,Z268⟩,⟨Z1331,Z4616,Z1331,Z1331⟩,⟨(R u109 Z2110 109),(R Z5465 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2754,(R Z7345 u40 40),Z2754,Z2754⟩⟩,⟨⟨Z502,Z3830,Z502,Z502⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R Z4841 u72 72) u103 103),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u60 Z2248 60),Z5986,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u128 Z2880 128),Z7712,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4067 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4959 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2396 45),Z6536,(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3413,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1136 88),(R Z4311 u84 84),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u45 Z1873 45),(R (R Z5052 u12 12) u76 76),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2603 113),Z7066,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z300,Z3651,Z300,Z300⟩,⟨Z1354,Z4686,Z1354,Z1354⟩,⟨Z2165,(R Z5564 u103 103),Z2165,Z2165⟩,⟨Z2778,Z7395,Z2778,Z2778⟩⟩,⟨⟨(R Z536 u12 12),Z3876,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1486 93),(R (R Z4908 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),(R Z6070 u40 40),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u113 Z2939 113),(R Z7770 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z926,(R (R (R Z4089 u12 12) u76 76) u103 103),Z926,Z926⟩,⟨Z1735,(R (R Z4977 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u128 Z2469 128),(R Z6603 u40 40),(R u128 Z2469 128),(R u128 Z2469 128)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨Z148,Z3489,Z148,Z148⟩,⟨(R u88 Z1179 88),Z4414,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1957,Z5275,Z1957,Z1957⟩,⟨Z2647,(R Z7137 u40 40),Z2647,Z2647⟩⟩,⟨⟨(R Z347 u72 72),Z3735,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1385,(R (R (R Z4744 u12 12) u72 72) u76 76),Z1385,Z1385⟩,⟨Z2188,(R Z5686 u103 103),Z2188,Z2188⟩,⟨Z2804,(R Z7540 u40 40),Z2804,Z2804⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z3982 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),(R (R Z4925 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),Z6268,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z2993 u124 124),(R Z7813 u40 40),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z981,(R (R Z4106 u12 12) u76 76),Z981,Z981⟩,⟨Z1787,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1787,Z1787⟩,⟨(R u113 Z2506 113),Z6765,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3237⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34635 ok34635)
