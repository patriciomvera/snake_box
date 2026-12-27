import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s35594 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 3391789) (lf 8707655914397899292686) (lf 1161964990027153418)) (node (lf 35737416622125) (lf 107214598160438) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028197523471) (lf 1135023662652096542) (lf 61028197523471) (lf 61028197523471)) (node (lf 1621361843598311524) (lf 8265105215404137693238) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 9597698182) (lf 3440993) (lf 8781397859094644441110) (lf 9597698182)) (node (lf 93696104703966975552176150) (lf 117653516173379) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254295) (lf 16107765872) (lf 65426915254295) (lf 65426915254295)) (node (lf 16040943791) (lf 8855401037858544992332) (lf 16040943791) (lf 16040943791))) (node (node (lf 1261056277933637652) (lf 1116978477548462108) (lf 9002947953457562779696) (lf 1261056277933637652)) (node (lf 1548349) (lf 900814493943431196) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 8855355984270085161004) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664330421) (lf 972862741193359374) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11745452171) (lf 783720904101576748) (lf 11745452171) (lf 11745452171)) (node (lf 1468229558850871362) (lf 109962705862686) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 942147) (lf 8855401021365870575662) (lf 942147) (lf 942147)) (node (lf 8389566525) (lf 1071971070926241872) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 10000375941) (lf 3522871) (lf 9076734911060837531662) (lf 10000375941)) (node (lf 1080969475564880044) (lf 105564055650368) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7583965261) (lf 117659287601196) (lf 7583965261) (lf 7583965261)) (node (lf 7449976939) (lf 8855355995265201438784) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 3342703) (lf 8781478923887937257494) (lf 12013723795)) (node (lf 135801968320663) (lf 1080980471888609364) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 117661971955796) (lf 118211661586583) (lf 118211661586583)) (node (lf 7584194609) (lf 1117015860944044110) (lf 7584194609) (lf 7584194609))) (node (node (lf 14832345229) (lf 105564055535646) (lf 8707908139066776682552) (lf 14832345229)) (node (lf 12685058205) (lf 7527091322972686172188) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 9298239971626505338924) (lf 6510321693) (lf 6510321693)) (node (lf 16712130791) (lf 792718756635082774) (lf 16712130791) (lf 16712130791))) (node (node (lf 130303739125925) (lf 1116999921515298860) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 1116988373152940062) (lf 128107668906181) (lf 128107668906181)) (node (lf 1597603) (lf 9150449850652492824628) (lf 1597603) (lf 1597603)) (node (lf 8389599297) (lf 6124994649384040972300) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 11476770955) (lf 3162439) (lf 6789149498030877360148) (lf 11476770955)) (node (lf 64325255864357) (lf 1135014321366990912) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 100067638165556) (lf 16309215443) (lf 16309215443)) (node (lf 139104396091627) (lf 112163608445004) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117110136283269) (lf 3441021) (lf 7674638258362913259556) (lf 117110136283269)) (node (lf 8120639541) (lf 1135030264486920288) (lf 8120639541) (lf 8120639541)) (node (lf 66526963769431) (lf 7084333445201925619756) (lf 66526963769431) (lf 66526963769431)) (node (lf 1085498367919587504) (lf 9150666042126304673878) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 417827) (lf 131954482479134) (lf 417827) (lf 417827)) (node (lf 1564855) (lf 7896125283639350624284) (lf 1564855) (lf 1564855)) (node (lf 16980353181) (lf 9150404811357684154414) (lf 16980353181) (lf 16980353181)) (node (lf 8121147481) (lf 828753601303609382) (lf 8121147481) (lf 8121147481))) (node (node (lf 26941189349415) (lf 963865983540813870) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388921869) (lf 1008906378532012062) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638241445) (lf 7896161325630509187124) (lf 15638241445) (lf 15638241445)) (node (lf 3449251) (lf 7969930265536739541004) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112711552835717) (lf 3473749) (lf 7969930269934786052116) (lf 112711552835717)) (node (lf 103915996881045) (lf 112163272900684) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510599237781) (lf 131953610063926) (lf 121510599237781) (lf 121510599237781)) (node (lf 9298240007368016167116) (lf 1080987069293920352) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 100065692762246) (lf 864780749122306076) (lf 8781478932684030279718) (lf 100065692762246)) (node (lf 516139) (lf 963856087935860764) (lf 516139) (lf 516139)) (node (lf 136904298930377) (lf 8855256905078282829868) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528305913909) (lf 972862741059141644) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8412526040113556504708) (lf 1638563) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 11677319198) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 1135017068938100782) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905775456473) (lf 1062950677531951160) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 97318524477583) (lf 98961281540148) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323589) (lf 138551887888414) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798663) (lf 9298023804341949300790) (lf 7986798663) (lf 7986798663)) (node (lf 3359007) (lf 6789077437138304417806) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3506479) (lf 7674674275065304383502) (lf 1335429)) (node (lf 7583703087) (lf 963870381587324982) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929465358) (lf 1117015860944044062) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789404873) (lf 9298167919530025418806) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95667109314694) (lf 3309923) (lf 7969786155846221561878) (lf 95667109314694)) (node (lf 135802102669491) (lf 131948912164931) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151126) (lf 116561923440716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856946281) (lf 9298167931624653324364) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1286299) (lf 1135014318951071772) (lf 8781695110963702595632) (lf 1286299)) (node (lf 8389140541) (lf 9150359765465805717532) (lf 8389140541) (lf 8389140541)) (node (lf 1810587) (lf 1008900880974069804) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618382004) (lf 698140415546802196) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 24741897609229) (lf 109962706051116) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035945575462789314) (lf 1008900880973791262) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990885) (lf 9298167915131978907694) (lf 1990885) (lf 1990885)) (node (lf 139104597409980) (lf 1099008061853302892) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 9003056021156922195982) (lf 13221666949)) (node (lf 3691421747) (lf 954868679756505152) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353741) (lf 138550008840236) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040943819) (lf 1080969471202017344) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 3162487) (lf 7969885235038023893014) (lf 1220629)) (node (lf 9076626847213796245654) (lf 1080981569252753494) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068439) (lf 138552693194836) (lf 135804653068439) (lf 135804653068439)) (node (lf 111225344864161882050265136) (lf 1135043453861691470) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10551960982613777399830) (lf 13423370270) (lf 7969885260326791331908) (lf 10551960982613777399830)) (node (lf 16980091037) (lf 9297978754052024352796) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 7527082325669036064814) (lf 8389369933) (lf 8389369933)) (node (lf 136905775308983) (lf 972862741730230294) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 130304007577765) (lf 810743594935025710) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044949476249747652) (lf 918833285130780702) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7852597349) (lf 918833285265195060) (lf 7852597349) (lf 7852597349)) (node (lf 8121098337) (lf 7674521151578461880332) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 7453250302387237781643) (lf 3375437) (lf 7674638249566820237332) (lf 7453250302387237781643)) (node (lf 93091568025198314593337364) (lf 13422411843) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610181) (lf 116560312827956) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127639725) (lf 123158724870222) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087049461892) (lf 3178881) (lf 7674737337554715590692) (lf 954862087049461892)) (node (lf 136902151184567) (lf 1135039058432458864) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288981) (lf 9150368781461153497132) (lf 6510288981) (lf 6510288981)) (node (lf 1990771) (lf 9298276029010826690656) (lf 1990771) (lf 1990771))) (node (node (lf 1466531) (lf 138549404860446) (lf 1466531) (lf 1466531)) (node (lf 12953575609) (lf 963856087936253980) (lf 12953575609) (lf 12953575609)) (node (lf 6510338079) (lf 864786791201767470) (lf 6510338079) (lf 6510338079)) (node (lf 8121131113) (lf 882802294390292528) (lf 8121131113) (lf 8121131113))) (node (node (lf 61026184060967) (lf 1116988376039227438) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162573) (lf 109964048203806) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443547845) (lf 8855401024664405458996) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 8707836057283482812428) (lf 3408145) (lf 3408145)))) (node (node (node (lf 918828891447050372) (lf 3408215) (lf 9002983966861419020308) (lf 918828891447050372)) (node (lf 9002857885867424759956) (lf 1008918473160097859) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 112163071557696) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298226494919463764140) (lf 1135043458961997944) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117659959222406) (lf 109964250284060) (lf 7969885243834116915238) (lf 117659959222406)) (node (lf 94905178124558540946620442) (lf 95667980976156) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1117015867454570696) (lf 7896071249239915102252) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641320629) (lf 675618011243266062) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10847144912193109418018) (lf 1597518) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1459221259950268482) (lf 1638430) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 123709890961617) (lf 9298077843139431333934) (lf 123709890961617) (lf 123709890961617)) (node (lf 136905641238713) (lf 936856485035114564) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 96218744414351) (lf 1008905279020490804) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 1080976068271767582) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577798375) (lf 7822338321638029361206) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 7969669057857863204878) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 9002839848374808018958) (lf 1335431)) (node (lf 11216124835161333678124) (lf 1080963973643788342) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53331750412365) (lf 1135043453861691422) (lf 53331750412365) (lf 53331750412365)) (node (lf 136904835899593) (lf 109964048318528) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5436219407) (lf 3260777) (lf 9002803823975835500566) (lf 5436219407)) (node (lf 101717107859607) (lf 138549404860494) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415315) (lf 136353133035596) (lf 135804250415315) (lf 135804250415315)) (node (lf 62129856913489) (lf 963886874261880910) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10478020865789331144716) (lf 94562496643102) (lf 7969885253729721565240) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 783712102304301084) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 7896161321232462676012) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 882790749048438804) (lf 2023543) (lf 2023543))) (node (node (lf 59926672416781) (lf 94568939372588) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614661) (lf 819750793317302302) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990887) (lf 7084369478396991160372) (lf 1990887) (lf 1990887)) (node (lf 16577847519) (lf 7674485122781442850828) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 7674521155976508391444) (lf 13355835527)) (node (lf 16308936883) (lf 1080969474624847936) (lf 16308936883) (lf 16308936883)) (node (lf 131956429430988) (lf 112161863598126) (lf 131956429430988) (lf 131956429430988)) (node (lf 1941613) (lf 9298113881832055013440) (lf 1941613) (lf 1941613))) (node (node (lf 5704687637) (lf 3375481) (lf 9002947939163911618582) (lf 5704687637)) (node (lf 35737953558581) (lf 1117010368419266646) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 138552827412566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507192074449) (lf 9150593983432754987092) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1573020) (lf 13086867486) (lf 8560262142076933308496) (lf 1573020)) (node (lf 4362592287) (lf 9150449837458353291292) (lf 4362592287) (lf 4362592287)) (node (lf 15101305037) (lf 8855247898978539700270) (lf 15101305037) (lf 15101305037)) (node (lf 16577781943) (lf 1098963531296833558) (lf 16577781943) (lf 16577781943))) (node (node (lf 130303739076749) (lf 109962840268846) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1080962874132037662) (lf 1663051) (lf 1663051)) (node (lf 7315693637) (lf 8855355988668131672116) (lf 7315693637) (lf 7315693637)) (node (lf 1729450434685173856) (lf 7674638245168773726220) (lf 1729450434685173856) (lf 1729450434685173856)))) (node (node (node (lf 5167620109) (lf 3539277) (lf 7231952420594004721684) (lf 5167620109)) (node (lf 99517816152213) (lf 131954818023491) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 136351522422836) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057823917) (lf 963886881912307796) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3691175955) (lf 85766403506204) (lf 8560226089090658467876) (lf 3691175955)) (node (lf 136351858475188) (lf 1135043453861691459) (lf 136351858475188) (lf 136351858475188)) (node (lf 119311441764553) (lf 7896017206044386557996) (lf 119311441764553) (lf 119311441764553)) (node (lf 16443662515) (lf 698139315498287116) (lf 16443662515) (lf 16443662515))) (node (node (lf 1315106070263537698) (lf 13087637548) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 12953559217) (lf 8855392004271011168284) (lf 12953559217) (lf 12953559217)) (node (lf 15101321431) (lf 9150449847353957941294) (lf 15101321431) (lf 15101321431)) (node (lf 8121032793) (lf 1044931880975925296) (lf 8121032793) (lf 8121032793))) (node (node (lf 61026049777679) (lf 819754099167117364) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 1080969471201902622) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1892455) (lf 9150666023434607001652) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 6493920524759159963662) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1171471) (lf 3359067) (lf 6493992586751244533782) (lf 1171471)) (node (lf 1499191) (lf 1080976073842098252) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 131954281152576) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856700463) (lf 1080976068271784012) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5972877333) (lf 85767142006812) (lf 9002839867066505691184) (lf 5972877333)) (node (lf 1548443) (lf 13423050780) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 109962706141228) (lf 761931) (lf 761931)) (node (lf 139104933028069) (lf 747682759824424974) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1035927981531652258) (lf 15033983072) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125908377215173) (lf 14362001438) (lf 125908377215173) (lf 125908377215173)) (node (lf 1013431976714764496) (lf 1080959575597367342) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1121531563521933496) (lf 1071964473856475204) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 131403384938639) (lf 1135006073083625524) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 117653516173342) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911047) (lf 9298077847537477845046) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 9002686725987477143566) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597579) (lf 3359031) (lf 7969930266636251168782) (lf 1597579)) (node (lf 132504104607917) (lf 1135007169977540662) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510223439) (lf 13423181868) (lf 6510223439) (lf 6510223439)) (node (lf 1080992019110461640) (lf 1135017070146060352) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1225023082331226124) (lf 3244397) (lf 7674674279463350894614) (lf 1225023082331226124)) (node (lf 135801968418983) (lf 963886881576763476) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 15033172046) (lf 135804250415303) (lf 135804250415303)) (node (lf 7584194665) (lf 1008923970718318670) (lf 7584194665) (lf 7584194665))) (node (node (lf 10537312397) (lf 98966985670686) (lf 8560226100085774745656) (lf 10537312397)) (node (lf 12953559213) (lf 900818891990007836) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 9150548925446248644652) (lf 1810525) (lf 1810525)) (node (lf 113038991888536552793096246) (lf 1044920335634071572) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 97318390292645) (lf 1008900880973979692) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035271) (lf 954858784151683102) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925315) (lf 900825490670485556) (lf 1925315) (lf 1925315)) (node (lf 15973728446) (lf 6493920523659648335884) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 891803995751956615) (lf 3195205) (lf 9002686729286012026900) (lf 891803995751956615)) (node (lf 1482805) (lf 1116998268757762112) (lf 1482805) (lf 1482805)) (node (lf 7718215763) (lf 123156980039726) (lf 7718215763) (lf 7718215763)) (node (lf 68726792233005) (lf 9298167925027583557696) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136283283) (lf 3219847) (lf 9002983967960930648086) (lf 117110136283283)) (node (lf 66524816023607) (lf 1080987063388209219) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777753) (lf 136355548954736) (lf 1777753) (lf 1777753)) (node (lf 132507057856689) (lf 9298276022413756923988) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1835200) (lf 117653516083230) (lf 8781695128555888640080) (lf 1835200)) (node (lf 12953575607) (lf 963880281889751068) (lf 12953575607) (lf 12953575607)) (node (lf 16980353237) (lf 7527091332868290822190) (lf 16980353237) (lf 16980353237)) (node (lf 8121147509) (lf 882795697320525860) (lf 8121147509) (lf 8121147509))) (node (node (lf 8707709976289488486540) (lf 95662746656814) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772246155) (lf 109963377033246) (lf 15772246155) (lf 15772246155)) (node (lf 6778560549) (lf 1008905279020580916) (lf 6778560549) (lf 6778560549)) (node (lf 3195139) (lf 7969822179145682452492) (lf 3195139) (lf 3195139)))) (node (node (node (lf 112710479093899) (lf 3539279) (lf 9002839851673342902292) (lf 112710479093899)) (node (lf 134702859493557) (lf 138551887888451) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704738771155) (lf 112162400469046) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104127590605) (lf 1135023667752697940) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5838921751) (lf 783712101566103580) (lf 9076734923155465437220) (lf 5838921751)) (node (lf 499763) (lf 810733698323562524) (lf 499763) (lf 499763)) (node (lf 136903762043081) (lf 7084369473998944649260) (lf 136903762043081) (lf 136903762043081)) (node (lf 1108019665060905138) (lf 792718755963994124) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 810742502000967812) (lf 12215148598) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 581699) (lf 9150666010240467468316) (lf 581699) (lf 581699)) (node (lf 6510338137) (lf 954873083842953262) (lf 6510338137) (lf 6510338137)) (node (lf 113643491687329514818043960) (lf 1107982275759226928) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 97318524510375) (lf 109963242922036) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082829) (lf 13422411806) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047274535) (lf 7822284278442500816950) (lf 7047274535) (lf 7047274535)) (node (lf 3440925) (lf 9002677718788222386190) (lf 3440925) (lf 3440925)))) (node (node (node (lf 5301985295) (lf 3539291) (lf 9076536757075279380502) (lf 5301985295)) (node (lf 65424767508503) (lf 116559171977294) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 1638478) (lf 1761367) (lf 1761367)) (node (lf 132507192090799) (lf 8265096220299510841420) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 466965) (lf 963856087936163868) (lf 7969930285327948841008) (lf 466965)) (node (lf 1466539) (lf 123155772080156) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 918828887218683948) (lf 680011) (lf 680011)) (node (lf 136905641205941) (lf 891797947900542990) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3154485291) (lf 16644595832) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 16912449566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827459) (lf 8855392014166615818286) (lf 827459) (lf 827459)) (node (lf 1121530463204868280) (lf 1062958374113345606) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8781505959783715651726) (lf 109963377139766) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523139655) (lf 138546787237918) (lf 44535523139655) (lf 44535523139655)) (node (lf 15503777959) (lf 1116992771199713334) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 6789194530728616263694) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 1106053) (lf 3457325) (lf 8781442890692871716878) (lf 1106053)) (node (lf 3288719405) (lf 954863187500105782) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929465414) (lf 1008923970718318622) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1621361844068098150) (lf 8855401025763917086774) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 95667109314694) (lf 3473761) (lf 6789194535126662774806) (lf 95667109314694)) (node (lf 93696104730989123407757334) (lf 117660831105102) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 16644636792) (lf 65426780905495) (lf 65426780905495)) (node (lf 16040911023) (lf 9150548943038434689100) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269787) (lf 1116999920441557020) (lf 8707836077074692112432) (lf 1269787)) (node (lf 4362575925) (lf 7527046286976412385308) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 9150503889449974857772) (lf 1827037) (lf 1827037)) (node (lf 134705544077493) (lf 1044920335231418382) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15772016811) (lf 878297596391964716) (lf 15772016811) (lf 15772016811)) (node (lf 1468229559387742274) (lf 918828887084204062) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 106994141370981130044981282) (lf 9150548926545760272430) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852565098911132447113276) (lf 1062968269717995608) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 8560262105793049591822) (lf 11074117765)) (node (lf 131954281685166) (lf 105558351306816) (lf 131954281685166) (lf 131954281685166)) (node (lf 7584096337) (lf 123156845821996) (lf 7584096337) (lf 7584096337)) (node (lf 16040960235) (lf 9150503900445091135552) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 3375473) (lf 9076626829067826954262) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 1117009263874179139) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 123159530176596) (lf 135804116164759) (lf 135804116164759)) (node (lf 7584161873) (lf 1135030259721961550) (lf 7584161873) (lf 7584161873))) (node (node (lf 8117414155484147122316) (lf 105557613084702) (lf 8781695115361749106744) (lf 8117414155484147122316)) (node (lf 16980091061) (lf 819740899323330588) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 9298276000423524368428) (lf 6241820749) (lf 6241820749)) (node (lf 16712130775) (lf 792716006044074006) (lf 16712130775) (lf 16712130775))) (node (node (lf 130303739125901) (lf 1135001675037114412) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668971721) (lf 1135002771930857502) (lf 128107668971721) (lf 128107668971721)) (node (lf 8929278100447367282850) (lf 9298023803242437673012) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8389533793) (lf 6493929530858903093260) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 13624254603) (lf 3211591) (lf 7969741118750436147220) (lf 13624254603)) (node (lf 64324987297813) (lf 112163608428611) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 105565196386356) (lf 14430134419) (lf 14430134419)) (node (lf 132507057873101) (lf 1117004871196672076) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 810733704834072708) (lf 3473789) (lf 7674674287159932289060) (lf 810733704834072708)) (node (lf 8120705081) (lf 1117024659922944112) (lf 8120705081) (lf 8120705081)) (node (lf 6510288983) (lf 900815594528817196) (lf 6510288983) (lf 6510288983)) (node (lf 1085498367919390896) (lf 9298276023513268551766) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1351843) (lf 136350381572126) (lf 1351843) (lf 1351843)) (node (lf 1564847) (lf 8265060165114212745244) (lf 1564847) (lf 1564847)) (node (lf 1826911) (lf 9297978763947629002798) (lf 1826911) (lf 1826911)) (node (lf 8121147449) (lf 936839992360697894) (lf 8121147449) (lf 8121147449))) (node (node (lf 26941189349391) (lf 1008901980485607470) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928820162629) (lf 1080963973643681822) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443613413) (lf 8265096207105371308084) (lf 16443613413) (lf 16443613413)) (node (lf 3482023) (lf 8560226075896518934540) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112711552966797) (lf 3490133) (lf 9002947938064399990804) (lf 112711552966797)) (node (lf 134702322458773) (lf 954875282128011340) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 136351656640566) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298240007368016167084) (lf 1117015866312949856) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117657878806662) (lf 864776894858919964) (lf 9002839861568947552294) (lf 117657878806662)) (node (lf 1007679) (lf 1080949679992324124) (lf 1007679) (lf 1007679)) (node (lf 1008925627905638600) (lf 9150404810258172526636) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 68727329169461) (lf 1044920335097200652) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1368103) (lf 1638595) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 12080021534) (lf 1663171) (lf 1663171)) (node (lf 123710025179345) (lf 7822338317239982850094) (lf 123710025179345) (lf 123710025179345)) (node (lf 136905775456441) (lf 1098979474550980664) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 131403519221927) (lf 954862087988478004) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724033677) (lf 112155421147166) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798631) (lf 963880283634581558) (lf 7986798631) (lf 7986798631)) (node (lf 3408159) (lf 7231799294908138962958) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 7969822180245194080270) (lf 1597573)) (node (lf 4362477613) (lf 963877534855512118) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929432590) (lf 1135030259721961502) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136904835915977) (lf 9150666024534118629430) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 122893) (lf 3178857) (lf 8560081966206000955414) (lf 122893)) (node (lf 105015777091751) (lf 131954482479182) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511405016791359471638) (lf 117661435084876) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7584211053) (lf 9150666036628746534988) (lf 7584211053) (lf 7584211053))) (node (node (lf 1269907) (lf 1335326) (lf 7305793459875714990136) (lf 1269907)) (node (lf 4094074925) (lf 6641611578635998052380) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 1080958476085739564) (lf 1827027) (lf 1827027)) (node (lf 9150688575524852891828) (lf 747682760227078164) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 59926403964941) (lf 109964250415148) (lf 59926403964941) (lf 59926403964941)) (node (lf 1035937878814244998) (lf 1080958476085461022) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876163) (lf 9150666020136072118318) (lf 1876163) (lf 1876163)) (node (lf 139104597278908) (lf 5534662810227242549260) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 9076842997451894620174) (lf 13221798021)) (node (lf 92487031301390908245950482) (lf 963875884313002048) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132506252353737) (lf 100067235512366) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040943787) (lf 1116998268757852224) (lf 16040943787) (lf 16040943787))) (node (node (lf 5704425491) (lf 3252619) (lf 8781541974282720559126) (lf 5704425491)) (node (lf 9076653869361651826838) (lf 1080981565829988419) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 123159664394326) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507192107241) (lf 8265105231896812109908) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10551960982613777399822) (lf 112155286855710) (lf 9076689904751377694788) (lf 10551960982613777399822)) (node (lf 1564735) (lf 864776895597117468) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 810743595673223214) (lf 6241755165) (lf 6241755165)) (node (lf 16577880279) (lf 972859991139221526) (lf 16577880279) (lf 16577880279))) (node (node (lf 103915728511117) (lf 819750800632234030) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044953874296258756) (lf 98961281417246) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7047258181) (lf 7822338320538517733428) (lf 7047258181) (lf 7047258181)) (node (lf 8121098305) (lf 7969669056758351577100) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 1155085) (lf 3391821) (lf 7969786154746709934100) (lf 1155085)) (node (lf 101716973740197) (lf 13423370318) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972254741) (lf 117659824472116) (lf 48933972254741) (lf 48933972254741)) (node (lf 130307900154029) (lf 131954818023502) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087519248516) (lf 3244417) (lf 7969885242734605287460) (lf 954862087519248516)) (node (lf 136902151184565) (lf 1135039055815114819) (lf 136902151184565) (lf 136902151184565)) (node (lf 8120901717) (lf 7527082324569524437036) (lf 8120901717) (lf 8120901717)) (node (lf 7986913395) (lf 9298276037806919712880) (lf 7986913395) (lf 7986913395))) (node (node (lf 1351717) (lf 138546787147806) (lf 1351717) (lf 1351717)) (node (lf 12953575601) (lf 1080949679992717340) (lf 12953575601) (lf 12953575601)) (node (lf 6376054863) (lf 7822284274044454305838) (lf 6376054863) (lf 6376054863)) (node (lf 8121131097) (lf 891809493645049904) (lf 8121131097) (lf 8121131097))) (node (node (lf 61027123601455) (lf 1116988373153112110) (lf 61027123601455) (lf 61027123601455)) (node (lf 59928551661581) (lf 918839882200645662) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443547813) (lf 9150548929844295155764) (lf 16443547813) (lf 16443547813)) (node (lf 3457297) (lf 8707908114877520871436) (lf 3457297) (lf 3457297)))) (node (node (node (lf 918828892453707914) (lf 3424599) (lf 9076770943156391444500) (lf 918828892453707914)) (node (lf 9002839869819446395028) (lf 1008918479804039244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 12885540928) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298240007367613317292) (lf 954875276826361932) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 963870385950048390) (lf 918820090991370268) (lf 7969930279830390702118) (lf 963870385950048390)) (node (lf 1564861) (lf 98966515908636) (lf 1564861) (lf 1564861)) (node (lf 1117015867454554312) (lf 8855301941074556616748) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 139104664576213) (lf 698140415144149006) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100617059360903) (lf 14228414548) (lf 100617059360903) (lf 100617059360903)) (node (lf 1459221260487139394) (lf 13690830878) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15101305049) (lf 954858784151945262) (lf 15101305049) (lf 15101305049)) (node (lf 136905641107641) (lf 972885282054144068) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 131403384971431) (lf 1080962877555081268) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 1117004865827602462) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638257863) (lf 7896125297933001785398) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 8559964868217642598414) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 9076626824669780443150) (lf 1597575)) (node (lf 106114751783085) (lf 1116992774085738550) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843434573) (lf 95669054717996) (lf 62127843434573) (lf 62127843434573)) (node (lf 136905372803273) (lf 954873085050912832) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 401421) (lf 3309929) (lf 9076590800270807924758) (lf 401421)) (node (lf 135802102669479) (lf 138546787237955) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 138552156323916) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856913457) (lf 1080980466318344270) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10478164980977407000588) (lf 107213926793246) (lf 8781541992974418231352) (lf 10478164980977407000588)) (node (lf 8389107757) (lf 7895990175650529263644) (lf 8389107757) (lf 8389107757)) (node (lf 1728667) (lf 8855392013067104190508) (lf 1728667) (lf 1728667)) (node (lf 66528440148023) (lf 891797948303196180) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 59926403915789) (lf 107213927071788) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 864786790262095902) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892547) (lf 7527091336166825705524) (lf 1892547) (lf 1892547)) (node (lf 16510730462) (lf 7969633027961332547596) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 7969669061156398088212) (lf 11208417415)) (node (lf 12282388627) (lf 1080969471201927232) (lf 12282388627) (lf 12282388627)) (node (lf 131956429430984) (lf 11677581358) (lf 131956429430984) (lf 131956429430984)) (node (lf 68727060930637) (lf 8855401031261475225664) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46732801187861) (lf 3424633) (lf 8560262110191096102934) (lf 46732801187861)) (node (lf 3825655861) (lf 1135024762163740739) (lf 3825655861) (lf 3825655861)) (node (lf 9076770979996205891734) (lf 131956428636256) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507192074417) (lf 9298167936022699835476) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1835164) (lf 116559171977246) (lf 8707836094666878156880) (lf 1835164)) (node (lf 4228309039) (lf 9298023790048298139676) (lf 4228309039) (lf 4228309039)) (node (lf 16980386013) (lf 9150395804158429397038) (lf 16980386013) (lf 16980386013)) (node (lf 16577650871) (lf 747687708499165220) (lf 16577650871) (lf 16577650871))) (node (node (lf 6936768500368374268044) (lf 109964250431534) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302231115) (lf 1116991671687872542) (lf 5302231115) (lf 5302231115)) (node (lf 7315693605) (lf 9298077846437966217268) (lf 7315693605) (lf 7315693605)) (node (lf 1729450434685173824) (lf 7969786150348663422988) (lf 1729450434685173824) (lf 1729450434685173824)))) (node (node (node (lf 5167751181) (lf 3359055) (lf 7305739396888977145876) (lf 5167751181)) (node (lf 134702322573461) (lf 131954818703472) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632852) (lf 138550545711156) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104396091597) (lf 1008922878186094676) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5838659603) (lf 10940022812) (lf 8707800041680603316260) (lf 5838659603)) (node (lf 136352328261814) (lf 1135043458626453624) (lf 136352328261814) (lf 136352328261814)) (node (lf 136903762043093) (lf 8855247897879028072492) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577880275) (lf 698140415009931276) (lf 16577880275) (lf 16577880275))) (node (node (lf 10773348927599370608674) (lf 11678277678) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953526449) (lf 9150539909450900865052) (lf 12953526449) (lf 12953526449)) (node (lf 1843423) (lf 9298023799943902789678) (lf 1843423) (lf 1843423)) (node (lf 8121032761) (lf 1062946279485440048) (lf 8121032761) (lf 8121032761))) (node (node (lf 91276186993368266130636814) (lf 819754092724666420) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939107644646129676) (lf 1116998268757737502) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449944167) (lf 9298276004821570879540) (lf 7449944167) (lf 7449944167)) (node (lf 3490073) (lf 6789068429939049660430) (lf 3490073) (lf 3490073)))) (node (node (node (lf 3154239499) (lf 3391835) (lf 7305649325995941199894) (lf 3154239499)) (node (lf 31339772796967) (lf 1117004865827602499) (lf 31339772796967) (lf 31339772796967)) (node (lf 9002984002601856041108) (lf 136352327729216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13503521126143666995246) (lf 1117004865827618892) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 466967) (lf 954852741669879836) (lf 7674728336952530599984) (lf 466967)) (node (lf 1564851) (lf 112160655638556) (lf 1564851) (lf 1564851)) (node (lf 1007709) (lf 963880282963492908) (lf 1007709) (lf 1007709)) (node (lf 139104933028053) (lf 792718756098211854) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1035923583015338118) (lf 16107462768) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125908377247941) (lf 15033171998) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 1116988373153202222) (lf 843877) (lf 843877)) (node (lf 1121531563521802424) (lf 936857584546742342) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7010555477762724118670) (lf 864791194952532022) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132620) (lf 123151745400862) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911015) (lf 963870381587415094) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 6493992582353198022670) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335443) (lf 3408183) (lf 8560226076996030562318) (lf 1335443)) (node (lf 105564995961004) (lf 109964048228416) (lf 105564995961004) (lf 105564995961004)) (node (lf 7583965263) (lf 112161729380396) (lf 7583965263) (lf 7583965263)) (node (lf 1117020816129425608) (lf 918839882334961728) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10134659219) (lf 3162479) (lf 7969822184643240591382) (lf 10134659219)) (node (lf 135801968418967) (lf 1008922871206674499) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441649815) (lf 16107044942) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129722695761) (lf 1080981565829988430) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12684861589) (lf 98960543219742) (lf 8707800052675719594040) (lf 12684861589)) (node (lf 12953559197) (lf 7527082315773431414812) (lf 12953559197) (lf 12953559197)) (node (lf 6510321749) (lf 8855446056262632734764) (lf 6510321749) (lf 6510321749)) (node (lf 16712130803) (lf 1062934734143586324) (lf 16712130803) (lf 16712130803))) (node (node (lf 97318390292621) (lf 1080958476085649452) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906183) (lf 963865983540641822) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925283) (lf 7527136372163099492404) (lf 1925283) (lf 1925283)) (node (lf 135255903944894) (lf 6789068428839538032652) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1138699) (lf 3227973) (lf 6789140490831622602772) (lf 1138699)) (node (lf 31339638579237) (lf 1116999922857476160) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 131953073193006) (lf 14430150867) (lf 14430150867)) (node (lf 110016824881924623630630988) (lf 9150666030031676768320) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 99516339626117) (lf 3375485) (lf 8707908120375079010326) (lf 99516339626117)) (node (lf 8120639543) (lf 1080987068958376032) (lf 8120639543) (lf 8120639543)) (node (lf 53332287348821) (lf 138554572243056) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507057660081) (lf 8855446079352376918102) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15033958556) (lf 123151745310750) (lf 8707908156658962727000) (lf 15033958556)) (node (lf 12953575599) (lf 1135017067730141212) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 819750794927980590) (lf 14832803997) (lf 14832803997)) (node (lf 66528440393833) (lf 936838892849070116) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8707709974640019669132) (lf 954858789453594670) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1053954476615417994) (lf 918834384642424862) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906709733) (lf 1080962874132250676) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 8560117989505461846028) (lf 3219847) (lf 3219847)))) (node (node (node (lf 112711552835723) (lf 3375445) (lf 9076626827968315326484) (lf 112711552835723)) (node (lf 101716973625493) (lf 138551888470140) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 12214452278) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104127590573) (lf 1080981571735781462) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47832447049751) (lf 810737553593761820) (lf 9076770951952484466724) (lf 47832447049751)) (node (lf 499755) (lf 819740897712521244) (lf 499755) (lf 499755)) (node (lf 123709622493385) (lf 7527091331768779194412) (lf 123709622493385) (lf 123709622493385)) (node (lf 2007157) (lf 882790748511567884) (lf 2007157) (lf 2007157))) (node (node (lf 1026919682631049378) (lf 13087719478) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 614467) (lf 9298239962830412316700) (lf 614467) (lf 614467)) (node (lf 6510321753) (lf 963880283097710638) (lf 6510321753) (lf 6510321753)) (node (lf 136905775554793) (lf 882806692436803640) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 97318524510351) (lf 918833290969448500) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871749) (lf 116561655005214) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986864231) (lf 7896071254737473241142) (lf 7986864231) (lf 7986864231)) (node (lf 3473693) (lf 6051207674188580175886) (lf 3473693) (lf 3473693)))) (node (node (node (lf 25840603750411) (lf 3318163) (lf 7305658333195195957270) (lf 25840603750411)) (node (lf 65424633159703) (lf 116553870327875) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587207) (lf 14228717652) (lf 48934106587207) (lf 48934106587207)) (node (lf 16175194343) (lf 8855392030659290234956) (lf 16175194343) (lf 16175194343))) (node (node (lf 729109) (lf 1008892084880957468) (lf 8560226095687728234544) (lf 729109)) (node (lf 1466523) (lf 131951865233436) (lf 1466523) (lf 1466523)) (node (lf 1007699) (lf 7822338316140471222316) (lf 1007699) (lf 1007699)) (node (lf 136905641074869) (lf 936826793187565582) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11745468587) (lf 16912769148) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 783720896249823262) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 827427) (lf 9150539919346505515054) (lf 827427) (lf 827427)) (node (lf 1024123) (lf 972891879123910736) (lf 1024123) (lf 1024123))) (node (node (lf 8781505959783715618958) (lf 918834384642531382) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028331806791) (lf 963886874261880862) (lf 61028331806791) (lf 61028331806791)) (node (lf 1908841) (lf 1135007169977630774) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 7674638246268285353998) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 1138821) (lf 3359023) (lf 9002803819577788989454) (lf 1138821)) (node (lf 62125695688749) (lf 954863182198366262) (lf 62125695688749) (lf 62125695688749)) (node (lf 100948774286038799349235726) (lf 1080981565829988382) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1621361844068098148) (lf 9150548930943806783542) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 11678113930) (lf 3490145) (lf 7305703369191469744150) (lf 11678113930)) (node (lf 101717107957927) (lf 123151745400899) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 16913072252) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1080995317913796782) (lf 8855446073854818779212) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 237595) (lf 1134996726765027356) (lf 9002983982254581809200) (lf 237595)) (node (lf 4362575917) (lf 7895981168451274506268) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 9298077842039919706156) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618513108) (lf 1062934733740933134) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8633859947400709554314) (lf 810742501865848876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118210990497927) (lf 94563234840606) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892581) (lf 9298122879135705120814) (lf 1892581) (lf 1892581)) (node (lf 139104664527037) (lf 1062977065811017832) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 9002983963562884136974) (lf 13221601413)) (node (lf 131954281685164) (lf 107215269249088) (lf 131954281685164) (lf 131954281685164)) (node (lf 123709085556937) (lf 131952938975276) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906726091) (lf 954868679756595264) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161436819) (lf 3457393) (lf 7969876227838769135638) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 1135023662652096579) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 131955623329876) (lf 135804653068487) (lf 135804653068487)) (node (lf 7584161841) (lf 1117024657037197390) (lf 7584161841) (lf 7584161841))) (node (node (lf 10551816850382935736334) (lf 13423108126) (lf 9003056044246666379320) (lf 10551816850382935736334)) (node (lf 12684992669) (lf 7896026204447548293148) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 7084360467899201519662) (lf 8389369941) (lf 8389369941)) (node (lf 16712130743) (lf 828747553654112278) (lf 16712130743) (lf 16712130743))) (node (node (lf 103915728511141) (lf 1135014320024813612) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262142083443769540) (lf 819754091852234782) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1876069) (lf 109963243012148) (lf 1876069) (lf 1876069)) (node (lf 8389533761) (lf 6789077436038792790028) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 11476787339) (lf 3293511) (lf 9002758786880050085908) (lf 11476787339)) (node (lf 93089501971846011145191444) (lf 112163609403468) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 13423247412) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057873069) (lf 1135019269706186828) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954848892909928580) (lf 3539325) (lf 9002839860469435924516) (lf 954848892909928580)) (node (lf 106115288719541) (lf 1117024657037197379) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120901719) (lf 7895990184446622285868) (lf 8120901719) (lf 8120901719)) (node (lf 1085498367650955440) (lf 9150666047623862812768) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1368227) (lf 136347495456798) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 8855355975473992138780) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 900825490267832366) (lf 6510338135) (lf 6510338135)) (node (lf 66528440295513) (lf 1062940781927301158) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 61026184060971) (lf 1080959579020197934) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535388872717) (lf 1116992771199516702) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676933) (lf 8855392017465150701620) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 8707800028486463782924) (lf 3547567) (lf 3547567)))) (node (node (node (lf 774704907278172292) (lf 3539285) (lf 8560262109091584475156) (lf 774704907278172292)) (node (lf 6936804533563976614036) (lf 954875276826345539) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 138550679928886) (lf 119311307415701) (lf 119311307415701)) (node (lf 8855504637150434525356) (lf 1117024662405972080) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117659959222418) (lf 109962102800412) (lf 7305793449980110340134) (lf 117659959222418)) (node (lf 417835) (lf 1116978477548159004) (lf 417835) (lf 417835)) (node (lf 1117015867454570708) (lf 900825490133614636) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 139104933028083) (lf 1062934733606715404) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1324114368627269666) (lf 13691805772) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1728707) (lf 12214255646) (lf 1728707) (lf 1728707)) (node (lf 15101321433) (lf 8855355985369596788782) (lf 15101321433) (lf 15101321433)) (node (lf 136905775325369) (lf 1107986673805738040) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 131404458762415) (lf 963869287243235380) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306155323533) (lf 954875276826345502) (lf 130306155323533) (lf 130306155323533)) (node (lf 6912794663) (lf 1117002670965456950) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 7305586271203111387150) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3244337) (lf 8560117990604973473806) (lf 1138823)) (node (lf 7583703085) (lf 1008906378532118582) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644899552838074382) (lf 1117024657037197342) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905372803301) (lf 9298276005921082507318) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 401423) (lf 3211625) (lf 8707655918795945803798) (lf 401423)) (node (lf 105015777091735) (lf 136347495546947) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215052822) (lf 123158993305676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129856946257) (lf 9298239989218691383372) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269899) (lf 1597470) (lf 7674728341350577111096) (lf 1269899)) (node (lf 4094074909) (lf 6715398554930970476572) (lf 4094074909) (lf 4094074909)) (node (lf 1827019) (lf 1116987273641574444) (lf 1827019) (lf 1827019)) (node (lf 9298262528114529304756) (lf 792718756500865044) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 26941055082509) (lf 918828892922937388) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 1116987273641295902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876131) (lf 9298239972726016966702) (lf 1876131) (lf 1876131)) (node (lf 139104060407996) (lf 6493893502061884063756) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 6493929535256949604372) (lf 10134610055)) (node (lf 12282405043) (lf 963875879145463872) (lf 12282405043) (lf 12282405043)) (node (lf 123159329734856) (lf 105564793733166) (lf 123159329734856) (lf 123159329734856)) (node (lf 15772246187) (lf 8855392024062220468288) (lf 15772246187) (lf 15772246187))) (node (node (lf 3557007381) (lf 3309943) (lf 7969930271034297679894) (lf 3557007381)) (node (lf 9076653868811560468630) (lf 1080981571400237142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 131955757547606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192107217) (lf 8855401042256591503444) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86441664369572064459407374) (lf 10939383838) (lf 7969930296323065118788) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 7896071240443822080028) (lf 4362592311) (lf 4362592311)) (node (lf 8389369885) (lf 7822230230848925761582) (lf 8389369885) (lf 8389369885)) (node (lf 16577880247) (lf 1044920335768289302) (lf 16577880247) (lf 16577880247))) (node (node (lf 130304007577741) (lf 864786796906020910) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044953874766045382) (lf 954862082686615582) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7047258149) (lf 7896125296833490157620) (lf 7047258149) (lf 7047258149)) (node (lf 8120967233) (lf 7674584201973245181964) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 3020005387) (lf 3440973) (lf 8707655917696434176020) (lf 3020005387)) (node (lf 101716973740181) (lf 116561655005251) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 123157382692916) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104396091621) (lf 136352864600142) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237015) (lf 3277185) (lf 9076689887159191650340) (lf 1237015)) (node (lf 105565532897460) (lf 1135039060579942512) (lf 105565532897460) (lf 105565532897460)) (node (lf 8120967257) (lf 810742496161595436) (lf 8120967257) (lf 8120967257)) (node (lf 16577896691) (lf 96767426125872) (lf 16577896691) (lf 16577896691))) (node (node (lf 1315079681447600162) (lf 138551552344094) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 106115557171377) (lf 1116978477548552220) (lf 106115557171377) (lf 106115557171377)) (node (lf 6376054815) (lf 7896071250339426730030) (lf 6376054815) (lf 6376054815)) (node (lf 8121131065) (lf 936845489918836784) (lf 8121131065) (lf 8121131065))) (node (node (lf 61026184060943) (lf 1135002771931029550) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 105558351282206) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15369543845) (lf 9150593965840568942644) (lf 15369543845) (lf 15369543845)) (node (lf 3375385) (lf 9003074034455920082956) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7527046286980775231620) (lf 3490135) (lf 8707908119275567382548) (lf 7527046286980775231620)) (node (lf 9002857884217955877012) (lf 1080976071694614604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 117660629778496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1957999) (lf 963882476215320652) (lf 1957999) (lf 1957999))) (node (node (lf 188437) (lf 918841536836894748) (lf 8781623047872106397734) (lf 188437)) (node (lf 1548467) (lf 100066027552796) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 9150449846254446313516) (lf 778333) (lf 778333)) (node (lf 139104664576181) (lf 675618017685717006) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 127005875364007) (lf 15033720928) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 639006) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305041) (lf 963865983540903982) (lf 15101305041) (lf 15101305041)) (node (lf 136904835801273) (lf 1044942876092203076) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 131403384971407) (lf 1080962874132160564) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 1135019264605519902) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257831) (lf 8855355989767643299894) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 8707538820807587446798) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 7674728318260832927758) (lf 1204363)) (node (lf 132503030849709) (lf 1116992771199623222) (lf 132503030849709) (lf 132503030849709)) (node (lf 5436465229) (lf 98967589650476) (lf 5436465229) (lf 5436465229)) (node (lf 9150666052579048063176) (lf 1008916280579457088) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 663565) (lf 3342697) (lf 7231952421693516349462) (lf 663565)) (node (lf 135802102669463) (lf 138551552344142) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653084887) (lf 14227767374) (lf 135804653084887) (lf 135804653084887)) (node (lf 7584211025) (lf 1117009263874179150) (lf 7584211025) (lf 7584211025))) (node (node (lf 10478164998020038606868) (lf 95668450738206) (lf 9076689898154307928120) (lf 10478164998020038606868)) (node (lf 8389107741) (lf 8855220867485170778140) (lf 8389107741) (lf 8389107741)) (node (lf 1663131) (lf 9150539918246993887276) (lf 1663131) (lf 1663131)) (node (lf 13798705064518622167126) (lf 936833944576983060) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 90671650296583557193433100) (lf 954857689941966892) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147973) (lf 109962840096798) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892515) (lf 7896026217641687826484) (lf 1892515) (lf 1892515)) (node (lf 16510730430) (lf 8707502790911056789516) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 8559964871516177481748) (lf 13355901063)) (node (lf 16308953267) (lf 1080971125838446656) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 116559910174766) (lf 1728595) (lf 1728595)) (node (lf 68727060930605) (lf 8855446067257749012544) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339626131) (lf 3449251) (lf 8707836062781040951318) (lf 99516339626131)) (node (lf 66524279136309) (lf 1135024766928781398) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061472918) (lf 136354475212896) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507191877809) (lf 9150666041026793046100) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 15033958556) (lf 116553870237726) (lf 9002983999846767853648) (lf 15033958556)) (node (lf 4228309023) (lf 918844285615964188) (lf 4228309023) (lf 4228309023)) (node (lf 15101304989) (lf 9297969756748374245422) (lf 15101304989) (lf 15101304989)) (node (lf 9150697582724241866934) (lf 792723704772952100) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8707709976289488486564) (lf 918841538044854318) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772262603) (lf 1135006070465789982) (lf 15772262603) (lf 15772262603)) (node (lf 7852564549) (lf 954862082686828596) (lf 7852564549) (lf 7852564549)) (node (lf 1729448235124916288) (lf 7231952416195958210572) (lf 1729448235124916288) (lf 1729448235124916288)))) (node (node (node (lf 42334217805837) (lf 3408207) (lf 7674674278363839266836) (lf 42334217805837)) (node (lf 103916265447589) (lf 136352864600131) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726246480931749908) (lf 105565330604086) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104396091565) (lf 1080980472224153684) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3691241495) (lf 878296495806578716) (lf 8781587017975575740452) (lf 3691241495)) (node (lf 136352328261812) (lf 10469228572) (lf 136352328261812) (lf 136352328261812)) (node (lf 123709622509769) (lf 9150395803058917769260) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577880243) (lf 738675560435449868) (lf 16577880243) (lf 16577880243))) (node (node (lf 99517413499013) (lf 13087653934) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118384) (lf 8855401011470265925660) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1827031) (lf 918844286823923758) (lf 1827031) (lf 1827031)) (node (lf 8120901689) (lf 1071953478740197424) (lf 8120901689) (lf 8120901689))) (node (node (lf 91277957943850287122169870) (lf 864790095440904244) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082885) (lf 1135012667535654942) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986815079) (lf 7527136373262611120182) (lf 7986815079) (lf 7986815079)) (node (lf 3375389) (lf 7674512145478718750734) (lf 3375389) (lf 3375389)))) (node (node (node (lf 3154370575) (lf 3440987) (lf 7674584207470803320854) (lf 3154370575)) (node (lf 31339772698647) (lf 1135019264605519939) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 138551351017536) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 110620845065368920025317422) (lf 1135019264605536332) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 729111) (lf 954848888547205148) (lf 7969885249331675054128) (lf 729111)) (node (lf 1564843) (lf 10469621788) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 1080973873275338796) (lf 778315) (lf 778315)) (node (lf 139104933028021) (lf 828747553117241358) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1035927981061849222) (lf 16107724912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172896167502018) (lf 16107044894) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876645) (lf 1135002771931119662) (lf 876645) (lf 876645)) (node (lf 9187586568371679461560) (lf 972886381565771846) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8781505959783715651750) (lf 864791188510081078) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 131948912164894) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781959) (lf 1008906378532208694) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 7674584203072756809742) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597587) (lf 3424567) (lf 8707800029585975410702) (lf 1597587)) (node (lf 1080969475564880044) (lf 918839882200670272) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62128917192781) (lf 11543363628) (lf 62128917192781) (lf 62128917192781)) (node (lf 1117024664621465800) (lf 7822338327135587500096) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 12013707411) (lf 3285391) (lf 8560117995003019984918) (lf 12013707411)) (node (lf 105015642742935) (lf 1080980469741125716) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 16643981390) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129722695729) (lf 1117010363385823310) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14832345237) (lf 100066497314846) (lf 8781587028970692018232) (lf 14832345237)) (node (lf 16980123837) (lf 7896017197248293535772) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 9298167914032467279916) (lf 6510321741) (lf 6510321741)) (node (lf 136905775538391) (lf 738675561106538518) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 130304007577771) (lf 1080971124496269356) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311039013061) (lf 1008901980485435422) (lf 119311039013061) (lf 119311039013061)) (node (lf 1990851) (lf 864790089736650804) (lf 1990851) (lf 1990851)) (node (lf 8389599345) (lf 7674512144379207122956) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1006739467) (lf 3293509) (lf 7674584206371291693076) (lf 1006739467)) (node (lf 29140480991253) (lf 1135012670153392192) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309199059) (lf 136351119769646) (lf 16309199059) (lf 16309199059)) (node (lf 110016824881924623630630956) (lf 9298239982621621616704) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 117108525670533) (lf 3391869) (lf 9003056025554968707094) (lf 117108525670533)) (node (lf 4362543157) (lf 1117015860944044099) (lf 4362543157) (lf 4362543157)) (node (lf 66526426882133) (lf 138555109113976) (lf 66526426882133) (lf 66526426882133)) (node (lf 132506789224625) (lf 9150593984532266614870) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 303139) (lf 131952334995486) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 918820091125661724) (lf 1581247) (lf 1581247)) (node (lf 16980353229) (lf 7896026214343152943150) (lf 16980353229) (lf 16980353229)) (node (lf 66528440393785) (lf 1062939682415673380) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8707709976289488437388) (lf 954858784151855150) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 100060793061406) (lf 1679437) (lf 1679437)) (node (lf 16443580645) (lf 1116991671688085556) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 8707691942095406694412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 95118293049477) (lf 3391829) (lf 7969876226739257507860) (lf 95118293049477)) (node (lf 134702591025317) (lf 112161125417036) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319253) (lf 117659958689846) (lf 134704470319253) (lf 134704470319253)) (node (lf 130307497500845) (lf 1117010368754810966) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782145171) (lf 819744752848519196) (lf 7674638259462424887334) (lf 118209782145171)) (node (lf 1007677) (lf 864776894657314844) (lf 1007677) (lf 1007677)) (node (lf 136904298930389) (lf 7896026213243641315372) (lf 136904298930389) (lf 136904298930389)) (node (lf 68727597867093) (lf 891797947766325260) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1026915284114751620) (lf 12886237248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 680003) (lf 9298275991627431346204) (lf 680003) (lf 680003)) (node (lf 6510321745) (lf 1080973873409556526) (lf 6510321745) (lf 6510321745)) (node (lf 136905775554777) (lf 891813889544077368) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 131403519221931) (lf 918833285130903604) (lf 131403519221931) (lf 131403519221931)) (node (lf 112713566560397) (lf 117661166649374) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927751) (lf 8855301946572114755638) (lf 7449927751) (lf 7449927751)) (node (lf 3490077) (lf 6124994650483552600078) (lf 3490077) (lf 3490077)))) (node (node (node (lf 43433863667727) (lf 3375457) (lf 7674593214670058078230) (lf 43433863667727)) (node (lf 93694038668630720082395158) (lf 116561319460942) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254343) (lf 14362935382) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192058031) (lf 9150539935839179931724) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5973155861) (lf 1080949679992627228) (lf 8707800048277673082928) (lf 5973155861)) (node (lf 1400987) (lf 136349911810076) (lf 1400987) (lf 1400987)) (node (lf 679963) (lf 7896125292435443646508) (lf 679963) (lf 679963)) (node (lf 139104664461525) (lf 936833944174329870) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11611234443) (lf 16912449603) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 810742494416699422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843843) (lf 9298113871936450363438) (lf 843843) (lf 843843)) (node (lf 2072701) (lf 1044949473161969744) (lf 2072701) (lf 2072701))) (node (node (lf 8781505959233624260750) (lf 100066497511478) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197556295) (lf 1080980466318344222) (lf 61028197556295) (lf 61028197556295)) (node (lf 13282196226605860044900) (lf 9150539923744552026166) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326247) (lf 7969786151448175050766) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 1204357) (lf 3457327) (lf 9076590795872761413646) (lf 1204357)) (node (lf 4362477615) (lf 963870386754863158) (lf 4362477615) (lf 4362477615)) (node (lf 100949364581849158054887438) (lf 1117010363385823262) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 136905372803303) (lf 9150593966940080570422) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11678113926) (lf 3514795) (lf 7674638250666331865110) (lf 11678113926)) (node (lf 101717107957911) (lf 131952334995534) (lf 101717107957911) (lf 101717107957911)) (node (lf 103366625961301253300994070) (lf 13690847308) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1974385) (lf 9150593979034708475980) (lf 1974385) (lf 1974385))) (node (node (lf 253979) (lf 1134992876326379548) (lf 9076770958549554233392) (lf 253979)) (node (lf 4362575901) (lf 8855211860285916020764) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 963864884029276204) (lf 1810635) (lf 1810635)) (node (lf 9298276040563618513076) (lf 1071941932995690510) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1417261) (lf 864785697394393132) (lf 1417261) (lf 1417261)) (node (lf 127007083520135) (lf 963864884028997662) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925349) (lf 9150593962542034059310) (lf 1925349) (lf 1925349)) (node (lf 139104597410012) (lf 1071986464089030764) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 9076770939857856561166) (lf 11074183301)) (node (lf 1466419) (lf 954868685058244672) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 136350985551916) (lf 132505178579145) (lf 132505178579145)) (node (lf 15906726059) (lf 963875879145553984) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7674737329858134196246) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1008923970718318659) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 136353669906516) (lf 122609976533143) (lf 122609976533143)) (node (lf 7583965233) (lf 1135039055815114830) (lf 7583965233) (lf 7583965233))) (node (node (lf 10551960965571011592206) (lf 13422321694) (lf 8781713129760258621496) (lf 10551960965571011592206)) (node (lf 16980091053) (lf 9150404801462079504412) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 900818893197967406) (lf 6241820701) (lf 6241820701)) (node (lf 136905775440087) (lf 882790749182656534) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 97318390243469) (lf 810743601377476654) (lf 97318390243469) (lf 97318390243469)) (node (lf 972891882211819716) (lf 864790088797028382) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7315726437) (lf 954873084245606452) (lf 7315726437) (lf 7315726437)) (node (lf 8389402689) (lf 7231799293808627335180) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 13624500363) (lf 3342663) (lf 6789194534027151147028) (lf 13624500363)) (node (lf 93091568025198314593337380) (lf 13423108174) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 112162266251316) (lf 1744981) (lf 1744981)) (node (lf 139104127639757) (lf 117661166649422) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954862087519248530) (lf 3383707) (lf 7674728330355460833316) (lf 954862087519248530)) (node (lf 136901614297269) (lf 1117024662070427760) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769429) (lf 8855220876281263800364) (lf 66526963769429) (lf 66526963769429)) (node (lf 1085497268139327664) (lf 9298240000213807661152) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1400995) (lf 136352529055774) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 9150503880653881835548) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338127) (lf 7527136368864564609070) (lf 6510338127) (lf 6510338127)) (node (lf 66528440295481) (lf 828759098861748272) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 26941189316623) (lf 1080959575597277230) (lf 26941189316623) (lf 26941189316623)) (node (lf 59929625501773) (lf 1135007169977434142) (lf 59929625501773) (lf 59929625501773)) (node (lf 15906676901) (lf 9150539922645040398388) (lf 15906676901) (lf 15906676901)) (node (lf 3375377) (lf 9002947933666353479692) (lf 3375377) (lf 3375377)))) (node (node (node (lf 918820095354028164) (lf 3359063) (lf 8707836061681529323540) (lf 918820095354028164)) (node (lf 9002857885867424759972) (lf 963882476215304259) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 13423345728) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298240007368015970476) (lf 1135039060915486832) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 963870385950048390) (lf 109961632309276) (lf 7674737338654227218470) (lf 963870385950048390)) (node (lf 1007667) (lf 94568469331996) (lf 1007667) (lf 1007667)) (node (lf 1117012018962530504) (lf 864785691690139692) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 136905641320661) (lf 698139315632504846) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1324114369164140578) (lf 1335374) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1613893) (lf 12885426206) (lf 1613893) (lf 1613893)) (node (lf 15101321425) (lf 9150503890549486485550) (lf 15101321425) (lf 15101321425)) (node (lf 136905641238745) (lf 891820488761327684) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 131403519221903) (lf 963869282075697204) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629957) (lf 963882476215304222) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040927463) (lf 918834384776822838) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 7674521152677973508110) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3309875) (lf 8781478919489890746382) (lf 1204359)) (node (lf 7583834161) (lf 1080963977066709046) (lf 7583834161) (lf 7583834161)) (node (lf 1712209) (lf 1135039055815114782) (lf 1712209) (lf 1712209)) (node (lf 132506789388489) (lf 918844288031883328) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 663567) (lf 3228009) (lf 8781442895090918227990) (lf 663567)) (node (lf 135802505339063) (lf 136352529055822) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038389123694614) (lf 131955086458956) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7584211049) (lf 9298276018015710412876) (lf 7584211049) (lf 7584211049))) (node (node (lf 1286173) (lf 94568939094046) (lf 8707746009480191049784) (lf 1286173)) (node (lf 8389107765) (lf 7527055294175667142684) (lf 8389107765) (lf 8389107765)) (node (lf 1826971) (lf 1135001672419491884) (lf 1826971) (lf 1826971)) (node (lf 9298276040562678857908) (lf 828747553519894548) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 59926672416805) (lf 918841537910636588) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575395639430) (lf 810743593928343582) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925351) (lf 9298276001523035996206) (lf 1925351) (lf 1925351)) (node (lf 1139544861982818492) (lf 6789041407241773760524) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 6789077440436839301140) (lf 11208351879)) (node (lf 12148170899) (lf 1008911876090257472) (lf 12148170899) (lf 12148170899)) (node (lf 131955422757064) (lf 13423198254) (lf 131955422757064) (lf 131955422757064)) (node (lf 1071986469458493610) (lf 9150539929242110165056) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5704491029) (lf 3342711) (lf 8560226081394077073430) (lf 5704491029)) (node (lf 1515577) (lf 1117010363385823299) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 136353804124246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507192107185) (lf 9150548947436481200212) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 15101075613) (lf 5235040286) (lf 8781623065464292442182) (lf 15101075613)) (node (lf 4362592303) (lf 8855301932278463594524) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 7896017207143898185774) (lf 15101305045) (lf 15101305045)) (node (lf 16577781975) (lf 1062934734277804054) (lf 16577781975) (lf 16577781975))) (node (node (lf 130304812884133) (lf 864786790463569966) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044953874766045380) (lf 963869282075574302) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7852630117) (lf 8265060178308352278580) (lf 7852630117) (lf 7852630117)) (node (lf 7584096321) (lf 6789194529629104635916) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 3020136461) (lf 3457357) (lf 9002803822876323872788) (lf 3020136461)) (node (lf 134702591025331) (lf 117661166649411) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632900) (lf 131953475846196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057823949) (lf 138551887888462) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2080563219) (lf 89620666892316) (lf 7969930278730879074340) (lf 2080563219)) (node (lf 1116998273120780468) (lf 1135043456478969976) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123709622509781) (lf 7822230229749414133804) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443662547) (lf 698136016963354636) (lf 16443662547) (lf 16443662547))) (node (node (lf 1315106069726666786) (lf 11544059948) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 12953559225) (lf 1134992876326469660) (lf 12953559225) (lf 12953559225)) (node (lf 6375989279) (lf 8855301942174068244526) (lf 6375989279) (lf 6375989279)) (node (lf 66528306077785) (lf 972874286937866288) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 25841409253391) (lf 1135014320159031342) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 963875879145439262) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9003074085041038983332) (lf 9298167918430513791028) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408153) (lf 5534689832924518449166) (lf 3408153) (lf 3408153)))) (node (node (node (lf 918828892453707908) (lf 3539287) (lf 9076897043945958047764) (lf 918828892453707908)) (node (lf 9002857885867424645268) (lf 1080976068271767619) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 123158187999296) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856929839) (lf 1008918473160114252) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3825393685) (lf 89620667285532) (lf 7674674293757002055728) (lf 3825393685)) (node (lf 1548459) (lf 105563585773596) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 918844286689706028) (lf 761939) (lf 761939)) (node (lf 134706483601589) (lf 738675560569667598) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 819750800901554310) (lf 15033172035) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907840344261) (lf 14227767326) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101272273) (lf 1008901980485697582) (lf 15101272273) (lf 15101272273)) (node (lf 1121531563521933528) (lf 1062957274601717828) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 105015105872015) (lf 1116991671687995444) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 116553870327838) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577847527) (lf 9150503894947532996662) (lf 16577847527) (lf 16577847527)) (node (lf 3195173) (lf 8781325797102559870990) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3506485) (lf 7674737325460087685134) (lf 1335435)) (node (lf 132504104607919) (lf 1135007172595253302) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192783) (lf 105564659515436) (lf 62128917192783) (lf 62128917192783)) (node (lf 1117024664621465828) (lf 1080973874617516096) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 663601) (lf 3195245) (lf 7305739397988488773654) (lf 663601)) (node (lf 100617327796375) (lf 963886874261880899) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881943) (lf 14362001486) (lf 122610110881943) (lf 122610110881943)) (node (lf 7584210993) (lf 1135023662652096590) (lf 7584210993) (lf 7584210993))) (node (node (lf 10478164998020038606860) (lf 95662008287262) (lf 7969930289725995352120) (lf 10478164998020038606860)) (node (lf 12953559221) (lf 9150368772665060474908) (lf 12953559221) (lf 12953559221)) (node (lf 999920077649821850) (lf 8855401020266358947884) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 13798705064518622167094) (lf 972862741596012564) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 90673421238059478307651596) (lf 963864884029186092) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311039013063) (lf 95662746484766) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990891) (lf 9150404814656219037748) (lf 1990891) (lf 1990891)) (node (lf 16510599358) (lf 6051198665889813790732) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 8707538824106122330132) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 1116998271643877440) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 117659421818926) (lf 5839167571) (lf 5839167571)) (node (lf 62129722466349) (lf 9150593972437638709312) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525670547) (lf 3187075) (lf 8781623039076013375510) (lf 117108525670547)) (node (lf 4362543159) (lf 1080987066810892384) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 138553498501216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507057856721) (lf 9298239993616737894484) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15033958556) (lf 117658683621406) (lf 8707908152260916215888) (lf 15033958556)) (node (lf 4228243487) (lf 954873082634993692) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 7084369475098456277038) (lf 14832804045) (lf 14832804045)) (node (lf 2039929) (lf 828752501791981604) (lf 2039929) (lf 2039929))) (node (node (lf 8707655931444491223180) (lf 95668451000366) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 864791188308672542) (lf 13758980235) (lf 13758980235)) (node (lf 7852564517) (lf 963869282075787316) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 7674674273965792755724) (lf 3162371) (lf 3162371)))) (node (node (node (lf 95118293049483) (lf 3457359) (lf 7969822183543728963604) (lf 95118293049483)) (node (lf 103916265447573) (lf 136352865214584) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530437) (lf 13423263798) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507057627309) (lf 1117009269243183188) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5838725143) (lf 783715955829489692) (lf 9002947946860493013028) (lf 5838725143)) (node (lf 516157) (lf 783712100156686364) (lf 516157) (lf 516157)) (node (lf 136904298930391) (lf 9297969755648862617644) (lf 136904298930391) (lf 136904298930391)) (node (lf 16309182643) (lf 747682759690207244) (lf 16309182643) (lf 16309182643))) (node (node (lf 125906229502117) (lf 12080930868) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 9150548916650155622428) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 109962840358958) (lf 1843297) (lf 1843297)) (node (lf 66527500640313) (lf 1098975076504469552) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 91277957943850287122137102) (lf 109963243708468) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323595) (lf 112163608428574) (lf 130306155323595) (lf 130306155323595)) (node (lf 7047274567) (lf 864791189248278582) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 7969660050658608447502) (lf 3391773) (lf 3391773)))) (node (node (node (lf 5301854223) (lf 3473755) (lf 7969732112650693017622) (lf 5301854223)) (node (lf 65424767508519) (lf 1135019269370642508) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834291348) (lf 13691846732) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175194347) (lf 7896161338824648720460) (lf 16175194347) (lf 16175194347))) (node (node (lf 5973155863) (lf 963859940924637212) (lf 9076689893756261417008) (lf 5973155863)) (node (lf 1564827) (lf 116558702215196) (lf 1564827) (lf 1564827)) (node (lf 1007711) (lf 1135017068803883052) (lf 1007711) (lf 1007711)) (node (lf 136905641205973) (lf 882790748645785614) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1400875) (lf 16644333688) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 16643981342) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942181) (lf 8265096203806836424750) (lf 942181) (lf 942181)) (node (lf 1121531562716496056) (lf 1044943973456347206) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8781442908838841073806) (lf 109963377926198) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898083468) (lf 136347495546910) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781927) (lf 1080963973643878454) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 7674593210272011567118) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 9002947934765865107470) (lf 7158066364012550996100)) (node (lf 131953275027628) (lf 918841539252813888) (lf 131953275027628) (lf 131953275027628)) (node (lf 6510223437) (lf 116559775957036) (lf 6510223437) (lf 6510223437)) (node (lf 1117024664621449416) (lf 7896125303430559924288) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 14161191059) (lf 3309935) (lf 8707691947592964833302) (lf 14161191059)) (node (lf 135802505322663) (lf 1080980466318344259) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 16912449614) (lf 135804116164807) (lf 135804116164807)) (node (lf 7584194641) (lf 1080987063388209230) (lf 7584194641) (lf 7584194641))) (node (node (lf 12684861581) (lf 100060054863902) (lf 9076770962947600744504) (lf 12684861581)) (node (lf 12685058221) (lf 9150395794262824747036) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 9150666019036560490540) (lf 8389402717) (lf 8389402717)) (node (lf 136905775538359) (lf 792716001010737174) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 95119232770189) (lf 1116987273641484332) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 1080959575597105182) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990819) (lf 7822284277342989189172) (lf 1990819) (lf 1990819)) (node (lf 8389599329) (lf 7969660049559096819724) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 9597722763) (lf 3342661) (lf 7969732111551181389844) (lf 9597722763)) (node (lf 31339638464533) (lf 1135012667535679552) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 138550143057966) (lf 14295916691) (lf 14295916691)) (node (lf 110016382146554406048989228) (lf 9298276011418640646208) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117110136348821) (lf 3416479) (lf 7674593222366639472676) (lf 117110136348821)) (node (lf 66524816023605) (lf 1135030259721961539) (lf 66524816023605) (lf 66524816023605)) (node (lf 5973401685) (lf 6715398563727063498796) (lf 5973401685) (lf 5973401685)) (node (lf 1085498367919587536) (lf 9298167937122211463254) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 319523) (lf 131948912074782) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 7822338307344378200092) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 8264961095818015064110) (lf 14832738461) (lf 14832738461)) (node (lf 8121147497) (lf 792724804284579878) (lf 8121147497) (lf 8121147497))) (node (node (lf 1433647) (lf 963865988708352046) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 963870381587218462) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638241477) (lf 1135006070466002996) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 7674728317161321299980) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112710479093893) (lf 3424597) (lf 7969885233938512265236) (lf 112710479093893)) (node (lf 134702591025301) (lf 112155421147203) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007239381) (lf 123157516910646) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104127393965) (lf 1135024767264325718) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782145159) (lf 819740898585133084) (lf 7305739406784581795878) (lf 118209782145159)) (node (lf 516147) (lf 85767141703708) (lf 516147) (lf 516147)) (node (lf 136903762026697) (lf 8264961094718503436332) (lf 136903762026697) (lf 136903762026697)) (node (lf 68727597867061) (lf 936833944040112140) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1026919682161262724) (lf 13087801408) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1614019) (lf 11543085086) (lf 1614019) (lf 1614019)) (node (lf 6510288977) (lf 1117002670428586030) (lf 6510288977) (lf 6510288977)) (node (lf 136905775554745) (lf 972878684984377400) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 105015240155303) (lf 98966985883700) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886871693) (lf 131954818023454) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449927719) (lf 9150449851752004452406) (lf 7449927719) (lf 7449927719)) (node (lf 3522845) (lf 6493929531958414721038) (lf 3522845) (lf 3522845)))) (node (node (node (lf 95667109314694) (lf 3408225) (lf 7969741119849947774998) (lf 95667109314694)) (node (lf 93696104730989123407855638) (lf 117658683621454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 15034024032) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194287) (lf 9298113888429124780108) (lf 16175194287) (lf 16175194287))) (node (node (lf 729145) (lf 1080971123422527516) (lf 8781587024572645507120) (lf 729145)) (node (lf 855787295240175770) (lf 138548935098396) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1007691) (lf 8265060173910305767468) (lf 1007691) (lf 1007691)) (node (lf 139104664461493) (lf 936826796073680910) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15772000427) (lf 16913031292) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 864785690750451742) (lf 1630279) (lf 1630279)) (node (lf 876611) (lf 8265105211006091182126) (lf 876611) (lf 876611)) (node (lf 8389566573) (lf 1062963871671484496) (lf 8389566573) (lf 8389566573))) (node (node (lf 1450033) (lf 100060793167926) (lf 1450033) (lf 1450033)) (node (lf 43435743043599) (lf 1117009263874179102) (lf 43435743043599) (lf 43435743043599)) (node (lf 1621357445551800420) (lf 9298113876334496874550) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3375405) (lf 8560081961807954444302) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p35594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47a2940c13f25014b8e07d903ca5c300cc01690bf1fea04fc03c8164a5bf0464001800f08ca031296ed2cb25b71d2486b41ab8356066c17f52d98bde1d2496bd29b21ad4b5606c838280e701cc00052d3a1ae4b46226903ca59f03cc83a52cd9052211a965c003001e119c12f80c8a5930d4c16952c78e6a17bc90852c590f61fea961c50d07d94b0639f90d8a57f125c30090d30b5606b486383eb00d1125e2d386008927125c2498516a57b07240b252bb8b2e1c1295cc3570b6a11241b544b58d02168a259c4b30a1612d28d1c03723454ade21d84b0a56b1b342e485a2a29f0d7c8a752b386d20ef4076808d012640f47fa92af1f594ac601092af82324982956c27b25394aae1c986010b56431a954c35302610aae2f0848307050aa615482f305554a9e2de87670c354a962de87690c3500f601e8000a45b04f4916529d827e4a72951c49b07194a86003800301c14a7e00180e2a53b17640b3529b8d9a1d7c39a438986c20e2294cc031071509be391872501c909ae13782ed04d5461601b9184a52f12641c45295873e16fc30a52938a0603a61a0879681cb03a400780e4a5231c948f7528f8286008c0ac528d80ee01e45b0470f8136030a384c6e30dbe2d4a335c70f0b121c22333c66b0b0e199a945c2eb0f314a26212853107ed4a1e4618803914e200a942c6df0dc238c2941c5d70c014a063fa884102ca01e4928527f82f2075222dc45b0a2d49f601f8064a4f71b343835279851e0a2417f5277867e0a8a93ac09b01c51a2688c911d0d12446a939c753204549c642588bf10a949be20d8423084239ba873c5d70bb2439a936c09b019149ae01f807ea4d300fc0345267a2e60bfc36a8236a41f0cec907526586be14bc298837c903b22d440e5263836a06f40be8066a4c300fc033525f821a0424033525d887a1b6292dc03f0101496612680c2a4af051c0be801ea4ab09dc0b352538022168a928c5e5249f0d641c0524d8076020a925c3590705492611682fea48f00a40625245828a17cc2d148ab85e2145a406c8ab1019490e2ff81652483021c445523f82f607ca460c8c110bf22d442f523d8bce185a459cebb08323a6a3e0c7c1116548ee1ab8368a47322dc420414f827a053a91bc3570b560da291ac4cb194548ce342817b05fd48c60ce82fea45f1b3c28b522d847e16b40a8522b8b561802914c17b008a01fa913c7010f1501be04d80c480d701ac002806ea44b107c04c52238a6e0db41f752218aaa1ccc3cb521f8f2a0a4c0fd521d820e0cd406a8128a437041c19b807d0255486630984270d8d485e19e871b0f2d485637e86eb0b45484e19e85530f2e17bc18e85330f1a188c90152118aa64832907c17b042607e2906c33d0f31482e2a6810701ae049c904c489240f21b43f252058a7a1e32901c78b0f1a1b342e185a28197085c36040c7818e001c0655201802a003c04047bb80021eec3dc51ff8c520eea8fdc03523f547f638d87970a161b623e8c8b50fa147ee1b084ab0bea0e3a8fcc3430f3547de2e08618a3eb1a4c2e98602a3e716b40a751f1828a0a440ba51ef86821e528f6c46709c947ae24c838c826f155c09b51e9828a17b40b951e7808a07a403f51e5863604ca8f1c7190aee18028f0c0e3002a02028efc1390a6a04c28eec23505fd476e29b83f2a3b308b415251d78ada10c429f8136a3a3474403f51d5805203228e9c02908d603228e8c01501c5473e45b888aa28345045a380531611473604d80e6a3970d7c0a1802b003d47262e283e706f9226e45b889aa38f3c1c28b51c5872246d28e1c5cd00560de28e0c87b107946fe070801500fd46f635e82228fdf22e43f751bb873217ac8da47f3813a0bfa3dfc7bf0fe50126086804883bf077c0ec82fea3730eec28b51b7a3260eaa8dac361071546ce2f891b18bf207d28d1c361234546be8bc8ef2a35b15242a78d08a3370cec1aa47e1a3361f828d5c40523531f0c3f351a78102005407051a58aaa1e628d1c5f9071546862fb8174a33f0284070519d81360382429c8532337231c43e5199817a02dc00f5197821e04ca8cac53708dd464e1b0838ea3230d842fc838ea31f10ec23a5183918e214a31dc369230618ea44cc8ab113146363668704a31714c41f748cb9156232a8c4c53306461e328c3c8b9107146162fc8174a3072264455883a90cf21f442bc8c710cd1f0e3e18856900322fc400486d8f8221aa40fc86d110e207a8c0c83d10f61fc28bfc31922e145f640a88b50fb145ee41c88b9111945e60868080a2ef188c331517582f607d230fc5e90c29187630e85850c3d22963e188a4a2e7051c0a482fea2e305ec0dc516f8fea22dc41b516d841e082c67a516b8f861f2c04c5169905a1f5e45f87d6a2cf0c241828cf6a2cb09244168813917e204a8b1c36306ca145a8b0c3130a5a45128afc437091145761259156a2b70d842f8803507154566116915696770c241838b3aa2af05ec18f82fea2ab04142968114a2a702a4080515183aa0b9413f514f8b920dea419c7ed010f22dc3fa4085810a003404347c58f8a20ca405c7c51015201e4538806900b231c402514d887611c245ec8bf1179452e4159149918e1f823f4c8870fd1451e18f81b4a28b04140278117228702643eb88bf0f91450602780511a0544fe0838549066204a289ec3b507d9) (ReplayFast.packedGroup 6 0x3ec81e8021072a4cb486b43958b5e16d48698395218d22869868575807a15dc2b990c90aea1cdc45090c30eda1d8c867932921b1228686480ff249a433a33ac3eb06f915ee1af802523d509e62bc85770ae6120c1558279108a4c9c38c4575a19215ec86780ff0ae915ee9268575a1860fa4860803d0af615e42b9857506a60b4c16a82710cea3eb404593451fea42fc98387fd1052211c1c188a125f641d2450c271260e1fdc45c87b9045a3cec97b80ed01a6436481e8001051e095c01d82ff03b6020a33ac35305aa0b4c11682711e764d4c81e80ed20ea0a4414690bf0356496c983821b044a3fd43fe81bf0d0e1acc41490d51142100433a524d807a03cc07c9075207a026c96492e91f5a022c9a28ff5217e4934071849d21b14b262328467266e431a22bc5a51e76115c86385b521ae1b34952903d01da41d4962c49d268d4a9612f84670e1549560ed82fe913f095c12682fe8ec34b148f4403d807a1cdc964876121861db43b18769219e436486b86cb113e432407d80f5207a41d41a993511f5a022c7fa91e10272477c2538570913f4b9c23e85e124611d863b0889ea3d304fc92a4761807a0d643b090d923d242fc13b93070ffa20a442392e7219e49349a68ff524b3022c7d651e9a5920d649a291e91f5a4cfc42188b9107203fc9a590cea49b09dc97b930720ea1ff49669330913f4c4c86447618ec24c423dbc289051e06aa01ec7b7219200f486c934f217e49647d68093011643047fa92a520ea4a8c86785e30fee22e441c80ff01f6430c81e8353249a0b54863825f113d178e2f1813f02ca4c2c0b352a58bd603d407990cf21860e6c64192a50e72435a92cc7b721923cec92d8ff5011a43049aa92a3219e03fc07d90c3207a0d4c01081190136066c16982d524b20a3412b82fea6ab41d407680f3207a430c9a9c11925514d4608c8130a54717ac1b092a288c315ac23084eaa69f1edc86485eb06c24d3c8f890c301fe433c951c39b25454d16049808b21824d147fa534fa0ea1edc864930d8bd60d8407a930d219d4d160f091e8a5cb164c2ca801e8f6f00f486c87b725c94cc62f092fa8f6f1edc2dd85ed26624b223dbd0d3007a43643db92e5a17e4bdc83a813f0bc24b947d6808b1fea4bec422887b0ff64c1c0b2930b84e206fc8df52fb86b20e0c23c91e0a5ef0d6413d82ab260e4b169628844a5cb00f486c83e92182178492d8ff5250222dc41b92e5219e4b9c07f8845218621ec1a987fb05a609c498352e5a1b217841ac934b21860d4c1698271260e1ff4414884705560e0c83a8479051a4bec2b287968f6f00f486c85e1259247a497281bf26164cfc3db90d4a59343041f4c08d01263fd492d8fac807b17a401e85bb26620fa4860439586c216ec012839523d70fac1bc43e9a3d64bdc85f93452592433a1eec3e907ba145a9a4c49f0a2d00f601e91eba19247ac86792eb01ea41d42559347852a039201ed2f7217e00f486792c9218203fc8618353268e0b4a964c08d01263fd47d680ff2692430a01ed2f7217e434c9a290c10bd24d3c861803d25914d162f28359027e023404993451fea3eb4861934d02ca06fc935534f81e603e483a903d093a49d29a6c7f7117220e49a5c0f301f241d481e809b0042046498180c4a6934d1c2f28359027e49ac0df81650ffa20a4423838308fe469c83a53478bca0d641388295260e41d43fe847f1052211c1c1534581263eb40468ff5007e179409f85e91e76115c86392b325a64bc40b252d381263eb41ac87f70ffa22e44148839108e0da41b58383077a11e4957929b25a54d0e22690d6a5670d641388295260e41d43fb88b910724acc07680212079115e1af85bf074200941bc837b07d20f7422b8517092a159427451eb86c217a41cd91eaa6834b3c861533fa5ca4c2c86a85dd249d4abe010808d255e3fd299ec1190042019a99dd24d0c2e431c35c85b121a54ce60ed819d008a061299bc5b521ad4cd638d85a2a6671b4417f429f85320a7c17f53318d72185a997c0f924ea40f2996c11904be1c3a995c3950c314ca6973847d2463211443d88ad0e291e1633086650f0a48c2993c87b11594ae624d92cea49b17ac1ca85bf0c35227e95c90d68f6f188444f463b88d6097c385403d84e2179409f83591e760a54144828f20ea03b481e835305aa097c12b90d705fe066c7d6863b0b7e431c1e58369107a20dc43d88b70ff61edc4208169070606fc0698001007a493231dc6170c361a1c35983a121aa431c3bf8621079618ea0cdc021023201040cd8064a64b03d4867489f908a21ec44f868b0ce949562f19254a647188c3325321852605d298fc35706d54c763118684a6371aac2f38684a6330d0c3cc52f586be4bd2984c6cd26114c5e3eb87e2a62b060c17f438ba18e0e541c55313a61e4c4607f90cea61f17ac1b0930d87360e2a97dc4e509d2111c1d092faa6174b940f090d508023fd297ac02925e94c26385844708c64bea983c13f0bca059a926d24d1fe94c162f691f0a607111c23292fb86d6431a97bd2f720ea4bec149930181e6430a97fc50110e64bf645f887f0ac14bee2f692f9828a05d297bc5ed028a0a840ba52f587420dea979c1c702c94bc60df8088a5df21149628164a5db03d483a52eb81fe430a974c119004201ba973c3590bc211f41c152e583c6)) (q (ReplayFast.packedGroup 6 0x211443d80ff01ea03ec44990c320ea40f404d838f21ae097c0498fad00421b2e08c80c2871f16a43a79282852b00f408f86cb07d203d483a8035115242fc2ec838f0ffa20a444a80fb207a026c8e6829521b21d148e9d22b0c02431c2d490d704be474a454c14525a50e3e01e85d906c248c495c838e8d9700f408f84b90bf643241d683e918fa11f486c847f268e41d21f4d2eb023f00f4867811f06c20fa439b92a70eca1dac86c90d70d4a17542d486cb0bfa222c45b87f5115248c495c92af071a11e424d871920ea4af6138827b08ee42fa957c88d117220e401e85a90726431c1ab92af25a20daa95cc5f90be242fc86a813f25794a9e08f90cf21864ae4861811f01e603e483a8739207948c601e8037006242fc9658ff48e77119427343e9823e1cec81e80ed20ea00d41f4486b8a0221ac45a88748e77047c867803d0e76126486c85d523ea320c96f92aaa3eb1cfc01e473ba19e4a9c861811f007a47d483a80350136039c1388291052a42fc86c813f0bb2059c3fe8829112a48c42738c8308ce1cec86b51f5807a464485f92e10b2216142fa85f1254a436486a90d70e764ab492091f4a5c302341c08ff4a5bf4abc1c990c6a5a70a448c252cb8bb20a3a953c11f219e4ae4967811f0e7300d493a44958ea600f21c0c0312325047e867803d21920d6408f84950eca1dac86c90d723ce222c45b884105560e0483a4495a18603e486790c9023e430c07990750e6e40f439c803d08ca4b2486392af2505118697e885c823f432401e85d706b2047c85f84952186118423c8383108a21ec3fd8893260e0a3c1388ff505a24a9c83a802d07d14a9e01e80ed207a097c86b85a90e924a0a230c4952186432401e85d708c241d496290d907021a9439f8602a3cf16a439d9282870300f42eb8359111622dc3fa884107024b841f44461892a430c08f90bf219200f42eb85fb25ee436423083a901da40f431d90d70b521a943a485ff195e222c06c88b70fea4a723b0d2db0c771b342e4863a88c303b42304495823e42fc864803d0bae0d640799075092a127423c90d90ec20e0a24ad0c901e641d401e85fb092a0ea407c903d08ca1ce69748738892b03e4230d24d2079047e23090c3023e00f42fd80cd01da40f48f38494a37f17dc9904461a19200f42fd91bf01e603e483a903d08c2479e95383a8a37f03cc868d07500664cba08fc11f20e9124e0d182fe88c33cec23090d10925047e14880331e7602340498ff51f5a46fc8cf91e703de0bfc08f834f02614abe01e85ab06ae223445c883906d20ef404992af1f59464601b9190a56700f42ea8393218e0d5c23392fb21ae20f439d887b11264aaa953c02906be051404680931fea3eb4017803f2402007a94bc77f1d9512568648461249a125401e90c90bae0d6423c8383108622e441c81451e764bec275808d012615447fa8fad22c612dc017803f0042110c00f4495a49a118479d84950922145c868c03d0bae0d6492684790706211443d889301263eb495783df21a1493601e835909ce111c23292c908ce431c86b874906d645ec9415231807a175439f92aaa1a3434c2d3869d0bfd129625293489bcb0d8401a84ab07190dee235837a912f1acc30c4823872a18623fbc34502611ce60498fac8bc3155c2d7c3450271115e23184e6849b16fc23292f482d3231c41182e8807b434401e8169006a41d412684570eda4c9222bc0311fea00d483a8037217e004c22b457586a6089222bd3250bd60e6c04690c10c3a4a9c35990d7252e436413d873923de3792126c035268105a6868803d261643242ba90bf0bca05a439b876d0ec61da486790d921ae4b9c23e86cb246108760ee82fe82d3434401e930b0aea42fc86485e5049a115c860802d1fea04fc79d835305aa0b4c1168271051a087412b82ff0b5e05a43fe8829108e4b3486a86b303ba088a2d7d0c121a206fc0e890d50bce1acc3158684843b179409f8359207a08740b487f70ffa22e44148839108e4b3486a85e70d66185c2d285bf218e17841b5421d837e074486a85e70d66185c10e85bd063e09b222bc02d011a3fd2147c13f25e509362ba90bf2616432479d9075007203d407690cf207a4b2c86b92f721b2115c860835305aa0b4c126825704e20a3c98382ff249a1fdc10d82231172061c0ce86870d66225c2d744578aea42fc83a90c925ee43642f480f5219e03b481e85e526160d64001800f01263eb422b811925be031486392fb256620dc96988b7260e210496a45afa1aa16bc869463d80c603122d7c6210b5e1dfc31e524d83b604c419082fe8bc316fc2de9343218d15d60199075264a00bc7fa803320ea4c2c86480110eda03b481e92cb261a15d41698353249915d686b835904e20a4c86c85e105561b2c2ba530d8bda11e406c848301ae4364149873502e2162430b867f21aa10045de530ba186432498890c3268200cc01690bf1fea17941ac80f9207a022c9408fad116e4ba441b92fba5924c0a966c5dd0802493a951c5970d09493604690c088ef05148c2447388e6141423b51eb8e5212ca450c35f06f515d6422887b115a1ce438c43958b0e1a121c5c5e90c2d00f6868803d0aea0d842f5931321860e543b490d70b6a0e2a1cac5750bd600f42d283951f5a024c99d90c0872b15d498990c3007a228483a92a3219e) (q (ReplayFast.packedGroup 6 0x231c40c4747913a2332280c8790a011d1643a85008e7721dc280471990e2140238bc8730a010ba641382e88d932094174422b901e08aa000c7bd000119d61b092988cdf154c945463b86c647fa2f1c54f243517561af91c8814f042c0534185828e06120b9c14502e505c60a2817087770d8c1dd41238212048a0b0c14302c1057e0a1815e82b7050c0ad415d828605720b7c14502dd0dde1af837686fb0d7c1be438d86c20e3211bc149046d11161b2844482b3050c0ac437986be0de21bac35f06e9047e019811e8b5317d46f2458380664c12155c147055515ee1a092208aef0d7c8e1449d87c60de224dc2f905ea0a92150c43b095906f611c870e82cf176409f82a102cd06de0db82ef0379126608c80c3092b005403244698be246d2231c6230cc1116e2e2857a88af0cfc8ac43e98fba0ba44438826872720a43fe4383850a0bfa1bdc13f03921a4c921436ba48217fa1b4c5ef0c46168a1a6c74723d20a869208600823f051415091a081cf051414985f702e102ae0a291be807b22fc42e403b807a02ac85f811f01ce11e401d92a7219d0a563af863a8157047c055803b2462433a08fc0ab01ce11e401d90cf007a17ec86483ad06b2175c1c18843108a22e443d883911260e3c07d90d7207a047c941922b0b4a431c1af802906f5047e07d903d007a1cdc3a290d90c76431c2d584cb06d5039e01e80ab01ce047c14a90d90baa0d3404d8369006a22a48e690bf04e204fc0b387fd105222548e94369807a0a5486c803b219e17ec86483ad08fa31f21a6c03b25c6433a14ac11f268e02aa08fc11f20e905d68b48346823f00ec99240e780763eb486740d18bee0a4c94d40ab80764bac867407388d2116a01dc11f218200f479d80e7007611e424c849b21b241d407990c300e64af48f190bf028a00dc2fc918502e60a1407681df207a0d3408d813080e700f401d80e709324b0201dc29501ce047c860803d007641d401a817501a243642ea91e11fea02ac3b590d70b52180444588b70fea01cc2fc85f1217e435409f81d102c901ce1b4903d006a0d841c691f100e642fa055c03523c23fd41a9803d21b217541b4903d06c21d8485f8073071a13a42f885650f2501ce09f803d07264aac863888d11160d5c2d588b9116e20e43dc87f506d60594055807286d300d401e91cd04e20a4485f813f02ce1ff441488950c024aac2d492c921ae1dac2734175807a4b04068c03b20ea4b1414a403b852a039c01e83e9217e176401d90d9255a1ff4414889501a2180495585a90b56435c863876b08ad0346420803b87d242fc14a80e70eca03b481e81750076431c1c9873a807703b481e85f5007a176409f83611e760d5c2d58601111a222c45c88b710721ee43fa836926064a741de84e504e203442b585650e6a00042cb86d3007646e20bac5f5007a17642318393218e0d5c2d581750bfe222c45b87f5253a1d2413892d682eb1d9401e85d9027e05d441e887b11121fec0b2929d04e21cd433a86c921aa19bc2c141758eca00f43a490d704be05d2231c361007a4b741c643e9852a039c1b0811f21823cec0a280370bf20e348c2817301da0a4c14281df207a436408d92b304ae031a14ad0c32682039c01a932e84f304fc0b34175807a4c242e1869921a5039e08f90c1007a43241ac85d704f2039c23c8383108a21ec3fd8893115a05d494185770b5216ac86b90c70ed6118c14a92591fea0d4c1f4903d01da41d424e802d0ec243642f190be87d3097c31d82cf21b209c438c4175807a039c0ba849d258105d601e92c120ea1cdc8648279007a175c1ac80e708f20e0c422887b0ff6047c8608175217e04fc0b3827101da40f41a982cf04be4b6a155c627267105d683a90c9023e43040a282930bee05d40b8802f03c63fd486a840118b603545b640e7a192125486c82ab20ea434407390bf07d2039214ac02505290fa601e85d704e24c1c3fe8829112a22bc94185770e2d039e86890c904f20aac83a811f218200f42fd8145052200cc8f8816f01ce17cc0f083e9000e43547fa88450802496443d8c9d18f2224c26f82950751434624a8841a3ea43623b0c29105a50aae24a90d9219209e41ac803d0556120c422887b1126479c86b876b0e7e32ba24ad0c9092a4b1413c474f827e4b340e892ee892b432413c8765007a175c1ac811f218217ec83a8495217e1d3c076903d249a0ea431d90d70b524a0c44588b70fea210496a929c8e9f432413c90750eca00f42fd80ed207a49343b083a88ceb4b6401e44958eca3cec0a282930bee1cd40b886d503be0d341694279807a430c13c90bf01e641d424a849d08f243643a3827723c512568618279217e03cc83a803d0bae047c86080f9092a40f493a800d000600b47fa928124b2473c95f44978bde4c7213cd0c3007a175c1ac811f2182051424b84790706211443d8893115a19d486c874723ce4a0c86b85770b5609e438c90c720ea09c4231803302de078407c8ff5207a4ba492c4675892e430c24e92ce892f430c98090d087d307840f18ff5259a435214ac35f007a175c94184970b4a19d4869411f807a047c14a84790e9e43241f49231217e4a9e07a9075006a12ac86c874501f640f48f182712339478e2ec813f02ce1ff44148895115e478a918c8a925d93eb63a8803c8e9f00f41ac85d70706) (ReplayFast.packedGroup 6 0x17941478f3d031a16e40a780870fd90a3e2c5815c810f021c147813f25e23c122d9c515021614240868145003e0d7c2c583f50b663b9446a815d1e792356084818d26f116ce284851506be0fd41b09377031e16cc4c788d51dba4dec771869d0bae435c407537b8a1214541af83f5031e263c46a8edb07864dec76f48d58212063c46a537b8d621a844ce53778b1604249bb819126f3263c46ac05111a94dde0ae8ed49307042c08689831302007a9bac0d7024d489e29c8323244d4dce05f82cca6e3015408b536f8c86193c2d1536d8822147402a8117254a4d8a9b5c5c50b8611b29b4c3290a824d4c3c686e526c14d9e3148516a697051c0a281f284c7098c9a5536586be0d8c1f653638a3a4bf29b0c64d0c82168a9afc6ed0dfe168a9aec5910b0a1c2a9adc52126ad22862e4884f11424d6602f8122a6af0c440278116a6ab14ec379935291831494371816511824d3a9a9c3290f154d3e21b84bf08a54d368fa8516a60715049815345860a08049a2534b8b9605821dfc4f9077e11429a4c343268f1c8c0fdc5550f2d07de0fd82f503ed4d160bc8196a68710dc38c53418cfe4c6299fc52323994cee2a99318a6731f743f353378a661e320b8c5f702e14cc63718248a65f110c053532d863a1e32995c50509614ca62aa920ca64f171c0ae480b83aa202c20452418b864904332532582d60b42990c6d308894c4e36a9280a6234c240ea530d8b8e056a985c7250f2d206e364881b04f94c263f488088feb172c2e3878e89fb0924408881702d21fd427e8452a60f05e41028196a60b18e42948164a6070ca43c653018cfe4a4297ec3b307a14bee37a878aa5eb170c99152f38e220aa2322c6510c8a168a977c6230b86198296dc533064e154c1a0878d0f2e1e6432492daa5930c9c96452ed8f861022975c50d07e54b9e2e288a0a5c70c9c970c5330f1504b619a854d01b61c4c096827f25bf20743f252c98a664b2296ec5f302e14b6e2f79202a5b31f7c43252d78a9e01f409652d583724b4e0d992d18b8e057a967c43b095d4b361d98408a59700bc00f52c98caa1e32960d1a908114afe2fa8388a57b02b408a52b984da0be40da52b589ea0f42959c85f089d116622c8516a55f036413f52ada54a0f3a955c5e70c314a9e2f681709017202c42c52a58fba1f6a951c3bb0a2d4a762e281b302fe19820acc02702b14a663e18404a44b014c03a82030256489494ac7cb0fcd4a2e2df932aa507179409f5281813a08da92cd1f105fd49462a98796a49b00c423452438f861cea920c5970e1548c62b78132a4571644951522180460572069c5cd01a5207e40f8488a43f1ac494a51c3804e470a90dc6d1046d484e434848486ef00941bb44a7894e464a8ffc5cd00560df28fac0430c7547ce0c282fea3e318ac0c2489d845a2272445c09f08891eee2cb85870e1504f601382632289034e01588a0809b0d6409e888d11161fbc91c880f2496034c02687baa3d30f5428b50d580420464974870f088e08e486a931ea3cf0e4424e51cf8b56473a8f1c56f085947862dc923b029e0ef40c39268a3a700fc0178080a3a316fc1cf849c909f00a4427449d804a12728e7d31f2476148c21b91cd87a247263ee873aa38717048dfc25b02bd46e62dc923aa34f1af41cf8618a3430ed431750d3845a0a9a225c44b21a54616016925aa2f706fc41c51698bf205ca8acd23b22f617fa8a7c85f0e8945162e5815ea1b7140c25850d98b82057286bc7ef111a17fa86ac83f0f7e0542869c5b9029e460498f50d1a5f205cc0af845702b9433e2e6815ea19b17340ae50c986a604e2863c4670191430e00a80c8a183176409f43f7903609fa1f8c3f10a0e0fda431c5e503920fec41c485d90ba11fc43150bf8bae22344459187247248dc20a924ea0f31b942d15075834641ce31388c6a07b08b41324ff58bee05ca7d6c23524b93cee0c185a29bcb11ac1be4c7d8b1e19825dcc2ff119b18ac463c0410309180e3019072917f13342618ec09173179c2dd86ab0c2d22ce2ab8423116522de0d686be916b1acc91e48ad837e087a454c5bd0bd2229e3ad8616913b0d0417f4895821e224e2ab8132911306b4357821e910f2fc406a8df2910b14cc3c3487b8be2464a43cc7190fa921de08c80c690eb14c41f641678ea6059a3abc5ab0eae059a05cc0b9014d21ce4398bdd01aa378a439c0d901ae2ee2438c5e90ec6186a431c48321b5217683b847d20f1181628585708c0711fc24090cc8ae718142b98602909f11ac8a7484b8aa615c2422c3b7009121063558618907b16ac2ff4839a4a2211c1c9813e906b078c2f98172871b17e41c647858b861e1225ac5ef096920a61a0921e904f0c448a24499804212621bdc5d906f50d362ec834c8e9f17743a74825805a4742410c02d234d12761af849c90330d7c95a48158ed64a92407c13d23e51e0e9099210822b041408a4125820e0492095c107025505963bd878282a704f40a9414d827a05320a8c13d02a1045e0828116822304140884113820a044a096c107025904a60838128824f041c093413f827e05923fec83510411fae41a87ea8fbf20d43ef47fb910e22123fac88710c51f4e44387d2800321ec00047dd914e213a3e5c8a70f951ef645a88148e2f22fc38b46c9917e1b223dcc8bf10951c6646387188ec3)))) (q (q (ReplayFast.packedGroup 6 0x1424782d20326f53b960e88ef29dc7188c2f886ad0d0911ae011846a8edb0bdc28787990bda051445c93890eda3b8a76ac0350959273e35789ce932304240868990939f17cc0f1931c936b1ae42f68ed2932306b4032446b8b8e06c40ae43fb81e23d7a1cec3e524bd0e2e3b1838a871f1ae42dd8664837b042c08685990b36007a043c5ef0d090136084804d1f0604cc1fd856f1efd01369d3804d1e0a00b48bc404d81163b940268f6f010e3cf42dc90d50379021e04380030046273a043c08707f63dfc1c78f8507463e0c1ce91c3234d0e76043838f1f0a0fec7bf83a3037a3e0a1c7c143010e0fec7bf810b021a0e3c7bc8361072e007c7c18035274d0e3e04385fb009a0dfc76a83aa809b0fec7bf899107f63dfc043839d1f0601340dec0fb1e3501360268f3d00560fec7bf8087073a3e0c085810901fe030c12d8f60809b26d478d802907f63dfc04389b51e360e7c7c285ad07223de42eb839d1f0604242358f89071e223402687ef1e5e06f40a8446b936a3c6c085810908d603124dac3fb1efe021c1ce89b493233b5c7724087a3a2021c1fd8f7f1ea6264407a8f2f005a023478251d19daa3e0c7c391a781fe3d827c3c1092551235e46b804f13013b561fd8ed4810f021c4e7cee522f2273a200c833029d021e0438f8507f63dfc76b8f6f0b56042408684011f0e0ef48d38065030e069c79e91b1a37220fc3df814ea34f0fec7bf810900423c6c07d92311f053e1e1fd8f7f0212043403380211e3603ec8f18f829daf00941f1925e880310047a9444985fa0bc4084810d00ce01ac01181b48803023476b408787f63dfc63c91bb1ef2043422480870d7a46c47b785bf234e179c7c3840101023c128d8c3fb1efe14542848367236111261fd8f7f18f246ec7bc85090a2647447b791791e0a10047c385e70d62186421985bd0ade3e247c1846d089231ea8d8c3f5085d3d16085810d028a00dc00f43fba7524eac79e80951dca103c08693af1ea64eb40c383fb00624a2c03f8f6f037e079c0f085b91f0e3d142ef91b1029d0fee8bc802f1e8a4ebc7a983fb22f7079c04243fb9ef217947c383fb22f60212945c0951dca00941af840f275e3d4c9d6810b021a00c403f801f19de079c10a8f8725163e143488972a75f4eac04a8ee5081e0bf417881ff036a4eb628a81090a1204340358065004a0fb29d5c0951dca008c084810d012e3d4c0d38064a753023c78253a781ea3cba2d3c5a70bfd4e960fa8084a7473d341fd8f4aa2d300dc8b453a1900620c276fd3a10116023c76f53a19d9e025477e539f821204c29cec76b0f154e6e0848132a73316ec420c5e710814e5e2f8931ca72b05a443e52e590fa1582769c5bb0c31263639184ac9227244c046891318ee4b94767898d005a3b4c08480f524623b82972c093122731dc76c92e512254e4e5cd807917e14b960168f2125ca03d47a7539180ee3b3a9c7c0511835230605888c0a71b188c98d419185fa0bdc0c851c7a2f2471a9c5c6e50db14e262dd82fb0a26188c45c85a30ed21d8c36c53878dca1e2a0c8c1f503214e160fc8172a7070b1c13451b1906604fa131c02704c5022617e82f7021a02248d88674a7033dac2348f66a6ff45e4777537d8b2e19a263bd17918ee02340498ecea6f7143c17b87968e1f00a438753798c4649129bbc35f06c20eaa86bc5c521ad4bc62d585ad1e9200ac79a52e5821202549188f4ca1af0f841bc4ee39e9e0d847a5835f1e92143c28485130ed21d8c7ab846d1eb212b4224847d15313b76379878a9db7253c02788d299df042c08692e498ef3b648bc891381163bca09ac58f0cd1021e17882fd0372021c4898f531db204d47a48c77005633bc04a8f4c99df0e7479a8193183131de014815b1e1904d64898ed91ea6021c17882fd03721454284836707960fd467781931e6a009c786813502b703ec7a74135804e3c341b381090a12144c09a815b0b963d5c23a844d1b5602b459f413598ee009c786810b021203b407c8f211e8e4a8407182c509aa04d2677c5090a2a0d9c1fa89131db23d4c17882fd03720f2c60d4b0196020144677499193223e0a76bd1791e093b564c88f7e939f022c7824469872e11a24dac0fb1f05264e358842e93230424918498d8126025c76f4913812645e40468ece91db1e7c68148d5821a07c4044429185224a82043c0870b67143c147c2f70f3106460868088810f0bc417e81b90a2a042c284810d010e3d4c76c81911e6a064c2d9828f07e916ce79a8193021604344c683cb051e3d220c8ced91ea60bc417e81b90a2a042c0848509021a050c8e5801f07ea3d241e5898f009e23b2043c08705e20bf40dc85b30216043446a818f03223b540a1801f03220434085818f1daa472c284851507ea3b5c17e82f722f207cc7678913038e18e44da49139dae0bf417882f70a1207cc76781c70f1a273a46ac2f105fa06e42d9808711aa142428a83f522f2244a4c6c10b021a26344c7801e9307260c1e483c31db5260e76f83cb1ed1244e17e810b05ee04340f989831226007c4c8890f1dba2632489c993131e244c76ec07d1dee0f2c76748d585e20bf40dc810b021a0a3e1af894f003d06368bc81f2810f0bc417e81b9021604347728087003e050c79e818d129d021e17882fd037216cc7a28ee5021a0d7c1b08f6f1ef2) (ReplayFast.packedGroup 6 0x3c4637d8f10914317244504ecd8a8a3b32460c30f11813d1e20893629e8b15349ba4f43861a4af279fc02d01c508ae0a0822a9e7b0c4478d4cef864633ba46ac31511a9129e2f884a69e730c4c9824f358b82057a234c25308d10e762e4839c9e5f00ac8664f27863a4cda790c54126a50e3601b838c86d30cf490683690f2d22ae1f083d511561e3278dc52b26e13c56295817526e13c4611680bf27053c1e29280af062a0452074c55301d13c1629884290ae13be6182820b068d22861ba853f11413bde2939356906714ac4194ef3a1f203d48434ef181aa44fa770cee10a2d3bbe19a82bb01aa04943f387e5100e20748a84ee5a41204a2771c54d01ae04a276cc20d104d3b3625d915e9bcb0ecc291850099df1bd43c4403f83ea07e401f92ca91ab14b408b4863867a319a421c52b00a2210604c87c70f9245243dc92b5025520fe014807325cd20f632f9204906f155c09c483380a2045a407c3430cfe1e523dfc54f0f2e1e4c195866d0edb4b04095474f8e424cd21f3c2e5065a0d1c139c27303a50f6e1ed83e70a2d0a0e2e1937885030a0c16f82808d270d0c04245ff8a9e46ac0934469813a486a1cec0291bc90e5e06b80d917890dae8128749204506c661e820718e5056e085810d02b506463579396827f0dac09f41038fde203a044c1910112235448940898112040c0d880971ee506c648981b124b6112c08141b1820600c4225408983220134489839d0112244c08181b123a6112a0d8c2fd05ee07d4042844a8113244c081804d011216ec31186ab072e198433183e5036211a402683e50bce1aac3118685037e17fc0f8844b812e112a2ffc04d07ca0ef404b8f431e5e4a0c8b791b888d3025c01d4397809a244c0c88109021a019c32f80648523004c929410381120134081829127323d52148c04d020617fc7a6819105223d2c084810d0bba4e8c04a924f1db2023c421845b00ca3bcc8c387ef1e9206c48f08f34820717fc7a6819105223d2c04481030bd21a4c67741039226022408183a11e920bf417b874f08d20e5c779802f274a0044009804d0b760bc428486230d56168c90186cd0cc2198c7ab83bd030e06c42da91b11e6911a648985ff08d11d3e2ff8f4d05223d2c41e86939eb2023c779802f005a3cfc97b8f20820717fc14883a7122601340c881028bff01342ff83e5122517fe0c887be873f0e7c86b4291852200c47798397832201340458ed9011e0e747a64191872e06447a58003052331dc044804d052211a67a6808f24b63bca0c8c00318ee00841cb8f0d009a02242dd80f91e8e1db441b8f3f1eaa06443a78ef2872f000c04482fd05ee0e5c2f68469270a000c92d8c7688d302241cb85ed000631dc234804c872f0e5c0018c77009a02242dd8837000606440468ef0872f000c044804d02c61a4c2ff83970322000c63b8021011a20fc07d8f00872f1adc0018c770b76188c1cb45ff800631dc01285ff0d26013404485bb10660e9c42046938bfe000c63b804d011216ec3498833106f188c35583978bce20dc1cb48398bca20e241bc6230012002c78d483382c6000c0c8808d1df23bf44318f068d27000c63b83a30d6e0f9421745ff800631dc044804d05224c3c01085ff012e3c522ffc0fb012e3dea234c009001616ec17885090c461aac78283978cc2018433142918bd61adc1cc8ed2831b20cc407415b8286008c00f40898112244c7a8815b0006023492d8f0282b7013404b839d1ef9040e1f5925e811320dc08189130112056c148818d02b60d841bf8f45004a00847b48f1101f64e02148c913020602241b083971e8a009401080231e923dc43498290872f244c08188370112056c026810b021a11a48e5839700763e047a68f430b5a0dea234d1791e92023477b43978b8a479a0adc04d1e5e000c92f4089906e040c489804d0112000c018839d08d102260ad8837020602240c6c397031a45e4225418d809a0bf417b818c872f013417e82f71e9a06360c68ee28113056c2d588370206244c17e82f703ea17fc79f8f4d1eaa23540108f0d01f63d3c1cb80891dca30ba46ac39d009917fe8bc808d1de20dec2ff415b906e040c489815b006e0bf417b917903f245a20adc3611e8a008c010803711aa20fc0ad84699e9a112e0468efc82b7013408483e508d201ac0c3844b011a056a225ceef08963c0241fcf0d011a3b9a2ffc5150a1e142428991c685233ce478885ad1ee2174c2ff888d0fde48b40768f5b05223c9a41bc8370006025c41ec08f235d20de48987bf009a0424086809700ca20dc8c0883c8f7f497c48941039226040c0268109021a3b3404b8067073a019479e8187036220fc3df803a9e7b0ef491b8f2e9d9b013400180211ea63b341de8f3d230e48dc04b8f2e9ea7008c0108003030e3cf43f7880f011a4dfa79ec10b1086023479e85d7249611e48bc80e31dce03b47754f3da2f23be2766c10900d5040e0818f4a907b0ef41f592371e9120de02681870362203c79a4103809a0424086810300ce01941de83eb030e06c47a492371e6a20fc3dfc7bf101d040e2eb8ecd0096040c084802500464bc47a48f35106e01ac0c3880f0fda1fc491c91c1249e492c91d83b30a9610548e74837804a3d2497885d7009a0ef41f2923b1e9a20dc85f9239107a106c9274f2f87ca0fac7b44f1b85e2)) (q (ReplayFast.packedGroup 6 0x84c1aa4fed863e20f47f64fef863e0cf47f78354a2ab002c00e80c49fdf0864053831f107a0d2c0998fed8212150479093030c9206b43c2825302453f762f68616908710844214f5380a2044a374c3151065029e0538679867a04e22d3c31522a912ae220871d0dd24bda0ebc4371dc9039e2aa9318814f04e40538cb703ae039c0998109095617dc2f9879489570b14165821302f64be48e7801325164fe2254c62321a9075e053821302f645d40f980e7059604cc08481d71ea619f433c84a90522020400c928a83af029c0bd813327c204240f99175196e1a0425590d5086200c445c86610b8a0ea40eb44ab82f60c7c040917924b600640d9815727a912a62ce928a83a708b415140e7814e084c9f440a7a7e2029c09c82c501ce4b743ca40a782724fc416582c5014e074c099424b88420f420e9c2af063e30e465a8c5f235e2dcc19980d51ef61f9c3f287c30fa2021464c854f033e493c6468415076617fc204837f0cda00e43cc8795095203920cfc0a9017e48d4080414da1221dfc84640a7996e074c9f882cb058a04cc12580a702120c7c0c3823912e225b461c8cb518be46bc5b980d505fe48a40cf8fdd1fbe3f6c049809703921e7444c814d1f163f9c7f787ef03461ac44468fed0b4e3faa0cfc31f026604249d582c5233a0394136924f0aaa1e5c9068711258a1cbc25586cd0cda20642d18eef0b7a170c44c86c7075610b2053c25b04ba0554084831f12e232d48d782ff2452067c92b8123217e14142818ca3014e1e5c36e84cb258a4092125c31f02920be4117824b0366015c02e8971003d50064628164a7e304e40e993e9863e0d52864cf8d012a3fea44cc209196518fe16281388c43188444c863e83a743240e94f698a763da20e9c13927e2074ca0053a989ca0eaa0ebce630f3a39820e9c22d02c607fc18f8c39235e2dcc19b857b27521f9c40381d703a619b40bb93e9241950069f393f1a7e204e410c8cb719664fb49fb53ff8c2e48f42f48794a7e34ffc9f88138a7ff46bc62f8b7301aa4d1c0728cab026602147ee8fe104ee4ff405f8ca3273312fc9cc53fd9fc203e47e753fb888a145a9fcccb327ef1e7465a53f584a20bfa9f9c7610fa94fc665b8cb504324fbe3ce8cb2a7db08b439282a4a7d719b43cc53e98a1e0bfa9f3d2dd02e21e523e7c03d0f9d4a2e7a986790cfa4a2a9f2cfb301163ff29f1c227015209b29eac34327a94f8618f924f00c6096c0d94f538ca23d4a8afc4bf22bd4f7e06a827ea77319b40ea50bf8a7642fa762cec527714f7617c826c8f371ccc3cd4ea1a27a3a829edc32327694f6616d8346a7af190c8d053d58d061a0494553d38e4a4a4c3c553d18dea3c829e7c657036d4f363ca93cb8aaa1cd29e3c41b278d3a7e20a8e9ea793099417f814b02ee06529e3d13d278b01dc8b548418842148c4205345a7424d129e1c65526054f0603b8ed8a77f4c5c41953a9a75230e29ded16324054eee0289142a7733b243d58ec6a76f106c04c53b58ca648129d9c30710654ec6198913ca75f033415153ad82924b2a886c21502f60d0c33f880f239e17dc8ba43cb87964432975c50325d54eae0bf82fea49f018c927516ba2d61f9a8a5d14b068d4ea65b993a79efe32aa9d2c337025538de2fd86a89c6b38d43ce8e36a74713149ccc43724154d6605d93589eff01d419b8f7ea72f200c3ed5389884e195c35f5385a4d64e0e0019268a7030c7c328815703754d360908063269905ce0198172a46f48dc3f1537f897e3ac29bdc70504d14dd640287d4a6e302d405d801ea3c30d04116861325e24a44392928d0af619dc33d82a5054e0a44922801d01c52f065e08df50a9e2f048f0812aa6db18c41f653638a9e48728a5d14b02494d4e1b683f0a66f0d841d44f838a5218e47c143958b0a0e5299ac0d9020118f6010863ca1af435c17f530f85f20bbc17e8f3aa60b0eb41f083aa9c03380406b8bc0a5ef08c436c4abb84ce09a4013815c956f2adc55d85a299ff18d467f52f184621ba48fe52cb845e007a95ecc9900ee2dca954c7a519654a3637c8770a5170c7c8ab91730462168a929c5e3066e4c42927c53f024548de3eb8f60a46319fc3624f858e623e12916c00323260eb2912c20b1845473e0fa91cf03f10ede1da83b7030948260c081fca3cf142428a93ad07e5478e01283ae9e7745cc79d82fea3c337d403b8bc0a1b3008c86c4d3f865e34fa8e8c0310755473e01792f89a7f0cb469f51cb8522168c00c8082a38f08c417f51c381b604928dcc5890b0a1cd28d8cc391932178c5b950d5863e43528d7d28d1931469e8a58346a30300941be516f840e30e28aec6d30b4545461f28430a27f05ec18f808922ba06ca89ec0770a9e04aa86bc17f0d0943560da90cd84960bfa762c7a10f4a3b1285fc0bf0245408e18f853f00c6048c12d81b69f131a0c2d14f858e5a168a7c1c0531f03105497e4f558c723d527bfc54d02553df6192806303713dee03a8f7981aa04927b9c681234137963f58de49ee30db489e4f6f81b615340944f69863e02fc03181229eb3137c05f8f589ec314b49ab4f5f82320fca7adc36f0b9d3d661b684729eaf06dc0dd817b04453d5602981969ea70c7c10a815702f606d27a7c6790cfa168a7a5c337244922ae29e88aa8b4f17642d343bf89e20efa7a4c31126d9) (q (ReplayFast.packedGroup 6 0x474162907302661504790825f0246012c6598c5f19324c445b9411d823a0cec0968323014e4e6c1aa83fd045a15ec10e931503be04cc3c581d3054a35fc37686ff0e624f221fec11d067604b41919227273645cc72980a7026615049e893031e420ff437686ff27fe3afc33290c905f2094c09183e507d64abc9cc93370d06505c0fe5337a66e4d7a9ccd25b00620ea2864c12d1e421bfc98180a7023a0cec19191730dda4f4475f8665100a0d5417f81df274207740ed80b5241a1e542aa80e50e6a43242fa80389f773ee43a88fbaa4df000c0624d7f823235fa74fd26f1d3e3a129c1c00d000601a2957c4eb1c6e392488b5209809e4c4275fc33b0b32163c34093cd06d1087619d85030a1208749064e618032002c0324e53823a0cec0968323014e085c9da8355273619fc4078133241a1504790855504be093c068812305fe07dc0c0938301013926724841b1cc138de72984cb1cc50ff69d38cb4825b04e471b8c0b023a0ff419f822d025a029c18b82c5273604cc9d18eb303be15ec1528ea31d7e1c4403b9398a193164c2f79209003d38de09c811d025a085c1fe813327f204241628317067e08b40ef93ec980718e474243fd87fa04e2452c32d068d0ff665b812d023a085c9fc8cb702660474096821706760d4c18b81ff1966317c0538c230c6a0c4c3bd934718062dcc64c8cab020e106c98893630a9e012c3f187e70fca1fac85f88bd114a21b46518525097e10dc0b28489090e140436d871107fa38dc3b8463f8b764ffa0cfd3631ede3a62096d2af0c7e04e465b92af069e0d249cd8133059632d49f782cb196a029c6118313023a067c157880f0cfe483428585030a861554072942b18be2dcc64c8cab1806487403b812d21221f8c172877f219220047aa908d217e02fc23a83eb191938067008c0381b20354601419f85960abc08e80a720e632dc407867f241a1c4428585030a861554a15819f196950b62cb858f0e69067e053808d1846317c5b98c991956035490e8c7f098a1f8c3f2920b0f721f4421b8f83033e328c646836d08e950ae12f824f2536048c98a85850bd2032c36283e50cd150a6268843b06da4652a12c67f03f1505e98c87950aaa50362fb8734a55f4abc09c53cb828e05140fa53a78576317a9d1c321217e02fc6bf51d383f2474c0fa534b81024d2a9d0c265157605729acc43b09a214dc1b6846ca62301dc20d916b26c54c2e7d8803303e54abe08e91f1862e466a864cca30dba32d2839cc23041a32ca7d8c1f903e617cc97c4ec586464bea71acec51c6a38e2022c04523e1047608e81389d574324045808f1f611f362658eaa823b1f34191811d014e0d249cd81330a824c0c790825f049e41cc09148058a7e0c849ac47cd8266029c61c8c23196e047409c82c518be0c4c3bd8179023a04e41a482c5014e5034165832102120abc1998cb5235e2dcc40281071ef603543e687ff0fc61f9c0cf8f550d92201c646822703aa14fc17f866d024601040c2920d0f2a165c2c793caa4431c4c9574f5f8fca361e3e881009aff2aec91082649aef4ce47c04bc186824c2a55dc2650b9609a2461d3a1032d047609c81330642029c19e8355023a087a3f4c17928291c163a1900a823b04cc190833d06aa07fc08e8f212606489c9da86af235e48343ca855516e61c4437a80a70e0a4e9c3f387cb184632340298099082a3262382cd771b0e4e8c6bf41d78a9a12fc0eb411d814e04740998321282d04765b981330642504c9888705014e041c08e86af118648341138555187205e419b8cb71ebe4e9a174c7e905d104760998321067a46bca0981ff26221c1461c8179100a1ffc65b833702f2041c09980a70ef60c4c7aa811d044e08b417487e91ef62f0208ec3210212099c1348abb05fe3cbc08c811d0b0e061402383f519193d7e3f1877b06261b22461c2670b8e2aea382c133064230e47af833d282607fc35786bb235e48343ca85030a1a4c445b981790d9a042419091730b8618c436d8337100a22ec461804b00a642fc38294250e42190c40c83ee9187230c65b54259cf23a24292831302c94f26091829124e9230e18981970ffe200c8a488c3025613b40b24f5f9ebe04cc19080a700960cf498880530212323429f8c7f0246109c129928707e54c460538c22a50f0edc17f4ff3a002064c7f951b18cda4c427afcb731872029c0998321284a07fc19e91af184605e436d8109020e0cdc40287c70ffe02642078cb7236232643bd8313250e1f8c9298c8d0d9219b429f8227241a4f242868f5ea84f184c35f542582660c84a095073a0e60bfa420c0751081508e9cb8196a8430adc1a3541f805a0382a0ec4d32299505e19e9416a8371c94153526ba4d6000c93e5419862e505e10f8354a50f0c4c79c92871ea950563389252a7d718c49024805866e4524402812b03aa150c9f542738fc61f9c364880704e550063ef9400a8270cf41aa54118b8616f435f540f8cf61e529ebc67727ad503661c82031845029e0538138a8171054a04c0790131501e38984371dcb153477252358a4e48d2a02d26b00064982a01c527060e48d60578114a2df4be40f94fefa2de31ba053d2351fde029c9cd813309270c7c2a08f212606097c127849302454fc612f8122a7d319549f0d30302654a2e057934ea46b0d247f752298676) (ReplayFast.packedGroup 6 0x46bca46821f107a382224bc33d06360d5408481db05324d1c2aa87970e22302490685ef22e61a047508dce85334e640728e01257a3f820edc08522f6076c90092670f290a4619e8133063604241488299092e226431f817b050b0bfc14281f28c7f4af419e8291059232cc24b81330636226465a8e490c7e41cc14c88290d061a0408491731ffe1cfc4b8931b200e15049014e4982664c0c98d4c038f86510a44cc33d05220b2444c8133063632cc14c810922e6300c0f682ff046a32d498d8f210b8625c408e4c03867a0a4416481330636125c6598299021245cc8f7920d0e620a4c144850303ea4c540c0949501012266099930305220b247248cb2892f0d4c148429985220b2419e8133113202148d78353196632d43ce82990c7e3ffc39f868f200e125c8014299a60632da148c57b067a04cc18d810906aa431c6018cb3053247bc0ec86810d06078c17f82a928a208cc071829127ee170c7908e48853304cc18d833d180632cc863810922e61cc414c86810f223a8472442998e620cf460194671966483428193f70c7e0a64a438e9f08624464347911c85330cf4601813306360d54863857b19661cc4906850302120a648b981fd05f2060c93b94a701c652560099494a94f04cc19e8109063645cc00e9495a4063922a43c33d02660c6c659810922e6525400994871c915256099831b067a4804659810922e6020492d80050032048c0648e491e42191c90a53f782664c0c724d3f7196d0a6614c81de980704cc18d833d06aa431c109857b021245cc3928bc125224a4c0ec850d0d021a0c8bd81e305fe0aa4a28823301c6004c1488cb328ae4c0c95e94a70c2252542198e4918064072a53c7710dee32ac65b8c4d1846328c31a88c0a8af16ec2e18770a18f04cc18d833d06aa021410f8cb3218e519ca468cb5107a4c6e3ce8cb6a18f04cc18d857b067a0d5410f8cb3235e02143928bc125224a4c28694a729520aa415280a101c6000ca2b88890c464c6c0918777218e1dc2a2bc1332606515c74f8431203a32dc3198c8ca8af018c9279457019152a610f8835139e17cc00180330d0a161c315815f0376018c08c8e9f08623f540778fe6a94f2f04286872525264a44099831b067a0d5410f91af010a15eca468063249e3e3ca5382a9054a49d4050800301920254a2b90090c464c6c21984df0eed529e41a89cf001e515c8ea83f4a94b4c4c17f4e098f3a302c7048eef1b113a860848ea0a8cf31341608cb49b9f1e746058e091b9e3a8ca30c33528ce44f2a25d44b28c1528e0428ffaa94310c47fd4ea18a824ef2604cdcd1812381c7509335866a519a6e1cdc3266a373a6e1c6df1b8549ce939900d0ea2402a939c75524e5472ea2d91caa8e70c942a094732605527e1598fe0a4b300541199258a93b14ec237548585365212a4dcfc101f63e72983c005260d526600280030101525e0af800f0b1208da8aed16322ba145a421c33700ea210aa4ac6110b7e10cc1f65493a40208daa48c65b291f1bc43c4548da35e10c474f9008a917013c19893c6a9130cf418e93ff0b7a16ec3c454878c8e480aa42c0a10daa08daa41c22925bf0cd496f41e983d20ab2a40c5c30e1951fe192924ea8570354a15547d824604f40d9547ba352510a6e1c6dd1b8551e639480e2a8ef0c74a22c339288951d618e8edca8e706b4091547186060922a37c027036516de0d68220829f16dc0a7546d8db61dbaa35c1c104f951a6058934ea8cf1f9440e93dea8cb05e418586c89efb195c7be53df84520acc9ef5463861e0592861c2b304913b1e00290c299ff01740914c0398063a2468e86371d8d300e601863319fd300e6018d1aa8c31b4408e53bfa77e44f29c3c327270d4d2e00b801126954aa69548c6ea8af14dc1fa945707e5517e0d986230b8e1982957c30d255e0452a2ed3171efd516e00b801100fd5166324865b1f09020e00a800f01054ade39192b6a8af0db42194ea19812381c19a8ea0a8ab0acc13f53358dc23aca998c4c5266945f6186811522fa4cc2a29c6d7088608daa28c2350549513e1148246a89b1364072544b8b3a007411b5449802a019a76bced708dd20f6193883ca88f0b441aa544585920d5276ec5391db9510e1d9841508114abe05992aea88308cc15352b789a64adaa1fc0d7020150c68a4943085cb20ac15882e4a87314f4a1c543d8a563e02a1dc31d0f1550e632c94378de21e1a3cdc3410f3541e629e92050f16191c32c9078a86b19c420454338de61e1a983c00301053c6e98393971e350fa61f48110847b08f40ca543190563be2a17c66d0c621b02a15c3350ec2452413e812502c601c40f9541780ee3d126c3cd870fb110f621f843d046d0b961968ef8808b07b4022423b85ca08ec0ca540186261dec08283e91ec14fe60bd917127df06d40118f34893708d4373925c83b3076424d53cd8b8206da9a9c42726a54cc605993308def1bdc373811ca79314b47a153a78dee1de208ac30d0a4e02cc08a4f6f866a3dba9cccc4d0566317a867c02b219d4b7e06d854d04fe4b7c094519b842e466a99bc5bd0e0d4abe8be8248a28b1bdc2d150c98a5a0c54a0088d49f1306e40da8ebf8046451244cc8991871394e00b800900cd0ff6388827e843b3edc0459008825b3ebc0458ff8823b1a047c440a7827204b419180a71ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x3794a5454f980160064a5b93c300d152761af8365293953d61948122a4bf0c5c92f549b8a7a3b12a0dc22d0682506a9f6c229056a1c4c96f5391821215048b1525f845a0b141345155845a0b147e2c3390545296e30986c6943f106454a494da886460c3ea490988322a2a474c34127d9229e47494f5114d23a647488a72a020d8c1b289090d7a159c2148a1f0a2d242642588e9949615b42988a450a6a23a4297800b0032019c8aa8051082a526a453c94d1212540429985930b1653e417b850f05e21e2c4538796943f004c005925f18ed25364ce8909aa024e4448495050aa616642c5800b003215c4298866100ce25345258a5b148a23a420d863300a23f124a6d5012722540c484d5050aa616642c9858b002653e417b91790f321a144848a4b152a10943308a610c660132484c5930b1618642cc858b0026002c00c84250cc2019c0268c77143e253453b80771d9e01444844a1f931e18cc1098a1ea7235414009800b0032294c54588ff2a0e1094a7c8a7100ce45e402893911281541ea818a52aa0b042429a94e6a2ff084c8bf550386c20d7c1d3550186be0d8487ac3ab12c5287e50f87a514e12676299884a931f263c53886391339263e3198635131d0e0e1c190f4a9ff1544257523f867648faa7ec5550a2d2b06281920c956f0c5ca09498d8f46263455a4a6b8b32164c2c5859d156e29ac3198ac0a9f71e8c54a498d8aaa2632a7cc36306ca53e29b2c53126c953e62b685670a2d53de95686e8a5030c5c94054f586c20d7c21583a688f711ec38c498d86c20d944c654f3899a2b1a956c051255953c605485a6a9df1f741e654ed8fb2217c22854eb882a2a2aa74c56b29cf154c8b154e58eb61e4aa71c5531e09441e2f786af26390e0e883848321110a2e1458382a9c316142c7866495ef02c40568af6a9bf31240578aeaa9bb46041ce8122a9b7154c21954d98a6650ea94bc7490d324a5aa6bc4191ce5535620c8c9aa9a353544ba94d119715356309860912f2168aa69c4df09b632d2433c8670ac146fe01391bea9a3182c2d152b187c64ac2a67d2011e7d533642887df1e794a06165919a84a3094494045d98eb649ea09fc5d9027d073e198830304520d1c0e7882aa99702bc6c392348fd301f43f454c98c3a062c2f48618a5f70c8c29992faa98f0cf43cb54c581aa48741598f5e9d7f097475f50d7863e455c86b54c38e52038286cc1a721b121ae435848ea97f17949254c6781e642b20c5c18b0c22319ca5f94c30b7618443ad8c850f0e14cc3d78c7ea97f530c0c586110f4a319a937c7250e46378a73dcd130c7239ea60cc53708d9062e30686110b0e1d8c2f4818b297e30646405209801e49ba60ccc1918f208343928c57025e2da49048af0a97f0c6419e921106aa084c342418b8c1a52fca6187a30315530e3068611190153062178570a97f1d6c2dd86730c223212a5ec637185119ce18e87888bb7176c33944618a361514230934ea97714d4091514d8a5e133c8a653178b4e4c5c09454b99e864c5c77154b7863a4ed2a5ac3430f29468632391a0a96701f4960541580fa5052a58c4d702654fb616393ec9ea714ac7a951e1858e47827acc6fb1eb152461939490a3870cd48e14f7383063dca788c3211e21129e01a84a6a7970bf4044863105e206e201fd3cb007d3c561888f14a95f005406254ad86560bfaa55c5c906f952a61988ee2a94f00cc93a53a580ea4e92a4ac08d1d55519e006800300c94f96a3390f89f274f9404680931f2546061f59180823f047c256548d8a3a146c6445487812e519e0469018a8670c8c3c753fb85e60bac13353f7802a001c034531b82864c6a9eec5410f1d4e661d4835f06de168a9bec51f0a3a324a85fc321217d02e621f80b8904f1484413537b860e045a98dc14703694aee2e192bb0cd14bd62de85c104cd4af6191935f0f1d08be11792bca59716249be52bd84624fea95cc53f07d92606105820713014abe7b78a2aa4ef08b41a082a2817308bc05c41358b0a04d2933cf2f08e9117e26684c31cb9116622f8458985f30bc1038c6687970f2c88d52639c4633b479e8b309307260c026524f863e4ae28d7c5c506e946062e29180a2a70d043969450a19b1f84094425584aa43328a2d1b9231944762e085bd24c606dc0da802127b9395e26684c91cad21c62e08870a18f00b401781d2a007080c6a64dcf9b9e400a839d149243941c61908109200f45cc96582fea00730b41018c169e4713342648bfe9e3f081c5b04f1b8a3e147428d8e7e9d3f2aec9bd4e49a11203b48254e09898613342648eae9b9f082c1038c12890b151424241cf866e041c0e746e78dce4512659c5392865302602a86371e35226679092f5260518fe2e18664892f14e490a878a8817131406b8f5f1dc50a6637092ae839f45243b08169024a073c13e429181b63f9a0edd1a72279067e09c818b814e0cf4099829103b60abc14c82d1268e062c6598e01067a0c6c5b98cab189a317c64c92bd066a067c2a6822908361f9c3f292df0f861f4438887950cda510c2058c8d08fa454c927418b9c0203948398cb31e463c7c5b98c4d1846317c64c8335033e08a418593110fc61b240c58189211a4c34838429986a6076e148833d02660c6c084835503fe4e6465981db05324d1c2aa920d0f2e19b43888c09092e) (ReplayFast.packedGroup 6 0x25c24a3c1370b32162c332836512f2251c4b84979850a28022cec5990b1626343324285850a04dc1b285990b16263c2ce8f2712f219924d0c5470ac1263e73087911317154c2b585990b16198c1b1835f22c60fd4026898f159a269431b8a7692f30d944a3c56f14151e464b883a3128116760998285aa0a25c41d18365050a13aca8289710746042429d91630aaa13a2142c2852a0a25c41d18838850b5414142951308610a162cc85930d0a54144b883a30636042419e83650aaa1e4414281e303ba0bfc272801d0026167407183530552251c11b42858f2215542cc85930d0a54144b883a30636042419e8365003a004c00c835501021394071828505fe07ac15682d1128f489c4a0c94713162b32142c31b0212164c00982f9050a45ba09bc5990b26004c00c813702120c944a0833d0d0a05ec109835501020a147d849478f461e7c5634941826e541451a48ff8a92158241cc5930b160d841af89a0826f16642c98685001600644a08067128e23fc09b883912e104de09b94e906c904de4a085990b1623fc33085930d0a00640058067128e0d940099179009a04dc535895f8ade3b7a47fc5990b261a144a080190016019c4a388ff06ca29f42a9853312d225e43d5895e94fb16642c98685128200640058067128e28d2520c53329cd251e0bd83430b32162c0058319042606e40d986310cc2251c89f815e946b25c41d18a00928323fc41e85990b261a141b28131042625044b883a313171e8c3d48ad292830d8c1af853129ce02242b7936c91ff0d9425c85990b2623fc4a089710a420e8c563879f159a0c9c3428a8b0a8e158443f87d70f7220f40bd88ff001600640338a7100a220cc7c083070c62262c51a494186ca2a2c00980190ad60204a73894100ee15bc77e49a18c2e0ea24bfc3111811251e18e8354920701dca21436586be25fc1b08365074a229c4b885930b160e8c30b4365914e25c40098019081e0e8c2188365158e2a2c3cf8acd0102250403b81331282229c4b883a3003a004c9c894f30aaa038c5208aac86cb229c4b883a3003a004c00c87a30f522b4c547883d0102251c4d08077041a209c481939106ca15540718ab11483035c7f44a3ba2d604aa512c6371e9125fe4538971074625fa50fc213247d282e2cc858b06c60d7c73083ef07e2263629e86629317084c0dc4365914e25c41d1836106ca262c2aa898d095928065008a350f5228ea500c7af0f5a2b1a4c6c8a712e20e8c1b0801d00260d944c584af0e6603824bfc8a712e2294c3d48a56921b03e48194839907228d43d38acc90731e8c4bf45e1862e52821d1c3a3148224242f0890d0a9202ac00e8013144a0cf49a380e3150626342618a011ede452443e85610f46146c54a947514f90e8e2ab890d00ee04e452080ab0aae20e4219801900260204484890d003a0cf49a380e3131a282c06b83a29417282c06a83a2931b0cf439282c9054e0bb450f43a38a92049c3f391490f8621f41d184b90992130c4c6947515310e8e7f48561074613c47f5868f081129060558557107210cc00c8013010224242f0890d0a92007451a8a8b067a01dc9a380e3155a130c06b8f451fd2452426f887d1542146c2b048398032004c04089090bc22434055801d107228d4545833d00ee4d1c071895b155920e648689090032004c0408557015620e4520807729f52906484890d0aae007400987a302720cf49a380e3156a256e06b8fe69073006400980810266164c1b0801d00260ca49c881390aaa01fc07181bf143e4be44ad80d51fce429c83e80771071242605584231211287e2cc85930e4a4a4416494450552078c342497f8f5e29024b4d16305ee0bc43cb875d0f1502ae2f080aa92c70d0ca124955864e1e324a8d183126319b420445a18f86220c2b040ab943e20dc48689310d0e02ac10c821712d225544a88f4b12ca52dc2d040ab92d2004c00c8081015624c43438557026620542d0c5a10b32162c2ce895512fe178c28f914910fa158425c84cd12c653449bb40ab867a19fc407942503ee02aca8ac2ef282524c62a38549126151ce03c9442a1eb02c4a624a4b8fc2158250fd0f528e6287c20785a10b32164c1b0859d0832292c3099398943f52dc50f879f08322a3aa89c1090a7e458aa88c53708e953e619b94b8a9430b2c1aa54738832289287ac41f083229827f6c2c5156d2916056810092eb178c1d9807d08224b02494c467024501fe40a897100fe00642cc883d030a087c4948a451fda51dc4bc87a912e9291679083290212093c5224fed8652042400e859d046e29161a482fe925320f410f8329282501fe40a93030b32162c332892900fd26ce19e82fe80ff004c00c807f12e225544b2890d12ea107410480752941262e26684c3156124a679083290b26162c1b0801d00160d7ca39834b1fda032476e84670c2e43d240ac36106be52dc9818655102a085c35d86b9075224a240ac329102a504a494d3910a8625c44c58a4512523d2c4d948159e424c0c194854129f2048c2c5859d102a258c1b0835f074e1adc9bb550f8ca64c0a35ec6bd0865543619386550f11542e08a92d908a55426a5480d71ebd541e100950382f2494e03e9252a5fb104c97e4f9b8a723e5e32a932c84830c74a09418f9f363e647cb8241031e0592a80c33d268d37962a78107086e)) (q (ReplayFast.packedGroup 6 0x2400b8985026201940278349063a3b448b949d79e42536409847ed8de650721cfc985107a276a0a9d057028a41040a1903b1e1e14cc1cf878d0012099c4f1859b0b1a005c25f89e513ae15442b8842b084a0df433283bb20a2061c28b85b902a61fb491c94bf20a6127c1cc8776873f002400d82eb0652236c061826713c602bc1cf9057097e4d1c4f2439f89c2275a133c53319661bcc26e84730ef211c41cf86048487099c121895687f70cf48b9424391a6006c00482670186090c056814520820044070902f01aa036413d83fb126d3c262aa92b687f71c8c82d42a385660adc4ea42438566099c4ab423f8012004400d810904ce030c15180e1247e08fc48c80d51e4a03e4784423f8036004415180e1028a050c11f8f411e6e3c94787827b04863d947b1875d07f508fe0a28143248a08fc78e82751e65491678582751e1148fe00d801105460384004810904ce030c48e88dd13a202b47878f0901ee035c78b94b1140d0a8e17b81450022006c0a482a284cf002400d81490286099c13286fb01894856084832922e5480e48c8075134d46862a99340a33323bc03b88ce85470a8ca3c82a4a30f08a4a2a516f8e421c6c4948cb28c5f0ac4a4145078c82141c3cc85030a1a1e34177862e8a0f0bac17a878d0a0e18ba8b1c97123dd0d8e3978ac683f30cfc0bd81f902120c9417f8233046a0d8c02b805d003d456620992cc9d573aaca4a809701263e42866c4230832342a82ad055213203e4818505581da03cc82a50a7884610645fa507d801a000c0334d879b0e169a83cc4bd280d41c63bd85250e2d25364a68832a00f060c8d04ff5a27a10649e24f85840e50227afc7211e9f1a0ca5a4f3b8b7a4632730ca830f2d3286336921098131cbc395859895ef15249d24ad3809e508c9ad4401a69e1004771436382f607cc8b8836303652b362a994c68e1f11c4387846c958f15543c9463f8a824c0c7908a8b0c7d2b067af8128956b0c8c3c54ab180ee1022556c5530a661e5c5418798954352cc2f14a998a4e02cca8541d781ae075a200c85f0fc906be2008278834306840d782fe952b1e2c28185090f2e45cc3a7438b87161d8c8dc4a8f951e2a5463887a318e92a563d787a719752a3e9548cb695170c9c9c394910f1a19242cc4a838bde1e34311859c94fb1c940744a778c4617c42cc4a7189c2184c3b74a6b9dba32cc17682eb23fa1e5433d892894c310dc2a2848694af01dc1d984150bfd0a862a882a094a7152486685609483227439a4025804a46041be85c90f1d28d631280430775002e00592bc9417002c9d64a018016401a4d2c00b20e1125e00584969323002c9b846e780161b9a4c7c00b28b126360059078823b002c08e46f780161bda4c5c00b27a9260e0058f3a92f3002c987497180163e1201fc00b007d1d3e005874e8507002c1414645801619124b4c00b1e9d0da6005836892cb002c9b4492980164d82453c00b26dd20e6005935e902b002c8cc47ef80164b6a25ac00b09691e0e00592568d97002c9224669801648522d1c00b0f05167600592028b33002c2d1401f8016007a2c9c5550e461e4a0b7cff5054e05ba2c5c09b0d9505468c387ef263e1b8c0a84113815e044a2b4c6670b8a0fba2b1c56305820af4639456398860b0c62843a395ee537a1b2c3651946130c6504365899212fc65543638016171c9bc415b8016056c63b428f800e4a7a09bc00b22a6047200cc85f1099002e00c800b12e10066453856b0aca04da005c00b003104de09b828f29cd00661d180188157154c3c9407fa44e139200cc0ab1401004e1a0879880170d944b8800b0ac604dc00980190102483c03f8132803b0ce400e4361858a47621afc33b042645d2005c365001604ca00ec2c521a5002e33493910a820d9440a8363063616742cc85930b160d8400e800b06be1e3433283e5024603249e8861729b615549d44563874620e21b1c5690b3a0d942b1843306c651d42b1853b063616742c9858b06c20d7c3c68f210c2e0f9449483aa86c7158c29d836512e216642c5836306be198c1fa8119293a259426f883892cb16741b284329283184c3bb4839815625023c8c33d0f2916761b289710ad21e44055859c8f230d944b880ab0ad2002c00c806506c60d7c95c87910b32162c331896510721e424b2c36106be3c841d3876707511e462b18a5306ca25c43d483a314ad16761b1835f07de16741f846698ac60d943c845698b32162c2b1866506ca04dc3c88ac12659158e1b280ab12e10d96908813786ca25c4a82836512e204dc1b1835f0ac610a4298936507de195c730456392ca25a4098836512e2229c09b800b0032158c2b5856500ce15a410c89788ad316642c5835f0cd2260c8b1456386ca25c44538137001600642b485630d6a019c4bcc01318ee458a4b4c36512e2229c2b2856b026e004c00580192592458c03682f118ee1abc3c649478a9e51ec2f143bf886e02bc1df87189213469ca544365815604da142c5ab22b104de09b8285121225c2142c137081e0a14005836306be14c49b294e707de18c44c88088850b04dc14294eb14e10a1620d842114c104de4a3813706ca002c00c82852a0a25a4032898a92d314cc52082f10f190a161428a34928f0d9409b85990b16198c2ce8947074625a42a98970928f0a144a395051402) (q (ReplayFast.packedGroup 6 0x7360e881cd21b921063d28a168fdb013c08846058c0a2b3c3d58ac88c0b1e843d28ac2888f0c84a5d42e788322682133c3470f5a34fa124c54129e9063e3d18a3080db0cf400481470022052400b818f063a485417f808918ee18c4902806c831f063c0a3814904920bfa0c7c31b062e0c04004801b0286005c03280c31db6234c4ab897b129e235429680ad0fbe23141a7818e8493002400880170212019463b424380ea271211fc077276d0706087813080cf255c11f81c1025e019c12182af0592234c4bd896b0c0a2562121c58d0b3e019c386801b0012030c469897b12d602b44b086e309c2416407f9068847f006c00481c1025e030c0338267121608fc1a9835111ed08fe0088017010208fc00d824901c61374297812f05ce511412191730a1e111c2b8424386560d2412188dd142e281c29694b885cf002400b834f06320b9c0328f9313ee035415982a2888f144c76b8912847f1374297823f06920d4c9a5859b0b2a154c908857108561a1211fc59b028e052419e8553159a48442b8842b010e4d2c1a8823f05fd0b9e0a281491f890a8e07d902e84cf006c008824901c6137400b891913ca035c04089df00ee3fa407d8fce8493137429785510876099c2b8824908dd07060e084d70aa2019c2c680110036167c8ef82a30e1a15c453e872301c21dbc8dd84b2854707042a891df09ae04c41338571087604242a8859b0b2a004400b91b5084a4a8a133c4d70aa2004400d92cf29860a82124c595002247120e0c2e70fda28ac098892101ae041c2238a2709ba019c4bd830f0ef6006c00880e30a6a154c53e857113e6099c1518229066a1f8c3f292df10261b2440e871104fa1e5c1a1945b135a01d40e08fe91fbe46f407d876f0db609223f6c067026225ec187877b088e1e9453e8553057a1fb449b8aa9140e4d0406a8841137d1fb62a985350fda24cc49e84dd0ae210ac49247ed857a0cc4771914910560d1c0ff82070fda0d0c9a547ed83fe29f42a98535137627144c089ab09ba0c94317857126361c4435687928c0b08a48be44478c0a002400d8447019216342cf80670e1a0b9c4ae80110036005c3f6894914fa038450b80d51522020403b8fce9083081c0e747ed8dc61fb40a290450022006c53e80e1123a40e406c827b126e1c8c83747ed8dc614942cd8595066210043f687a515524d1c3918ac706861a123f6c0110036154c53e934101c2516c81c8fd901aa01d44d5460581620b9e4ea806713e20c2448c855314fa274406a82a30c0a4d04173460592320cc44d39203040e452a173c7a513d5054e29784dd0ae1019e03384e112c1019e033921506564d549818f21065204240a985330012004400d80c9025e048c02586030c0a0b9c4908a3101621fb410489ad067e03844f980d5054640bc3b486a520691fb602593c714410b9e36d832b06060b9c49e80b1057a083c1a3882d102651c41148a7d12390b9e36d8533133a0af40588303009618c4195859b002e103c2b383e50776145c21a87ed28e20b9c5368a5d041e4f1a3f6c81110264524416913d068e083c54342e78a460cac17382290fda27f4543833f041e21044db47ed820e153c3f646059266289c54e820f278e29e2301c009002e4b249da806880cf054c004801b0186242c30188e500ce02b40a3814911b618147688131063a0bfc19c83490486280a302c04f00a2265441e8a6280cf0c340a381490166019c78b8131063a26ca033c8db0a6648d425f87d5229204c418e8f2711e615442b880670022005c0408605148d019e098859b0b1a051c0a18425085619940d9806711ef0d2c11f91728c0b051c0a4860491e7051c0088149002e020453f860580ee44f477394ac8c0714cc37984710c061812472c01b0012030c0a985330b3616340a380110292050c00b88db13c623cc0588985097e239447b8551010246642b881311dce1094215831d1e4e199417f834b0365278ea3a8130930b051c0a48f1702620c7417f83390692090c46e4603930a180a4edc4250ae1180e299858d00121bcc238860308e6142c1bc89d7885615c24c2ccb30de60f8423948db8012005c032883d1ca52176a18913c8c07166c2c68edd19660c9c332439f90ba180c8654267a55e27ca0a9c15304ce0e7c15781450292261439488db0549261615789d104860c7415148db82a60e7c15782eb14fa276a1cfc12f0546275a133c26713c6054c15781450022006c4f28919073e4854097832b01c60a8c0eb92f313a10e7e46d826713c6054c1578919130a0e7c3ea91491ede275e53e89d0873f236c13389e302a60abc0a3814913ae0bfc1cf89d50672276e12189d093af054c157823e873f3bdc9d9839e930b149c1758327063a26144ea833113ae1f8c3eb935693af15340a281491ede04a49d789d084cf054c157800900364d5406182668fdb0ecc8e64153933a24640a989e501ae153400d801101c6041c29980090b3e103c4eb85670de6278c0648445086e12fc79590331e5202bc28b88db07620ca498181230c620f5c025933f13b5054e004801b13ae054c37980c882a714cc2a885711232002400b815306524854981812f02460cac4ea804b07ca01a496489eb041e4f1c4ef41538a661fb44f188db015e054c787883d064e019e00481470286005c098806706a606ca787c8db015e) (ReplayFast.packedGroup 6 0x255a477c0091329238600489a08f2b00243ca48cf801225aa453c00922c521060048a7690730024604481980122a0a40ac009151518fe004863e8fdf002455641f9801207e209bc009026d002e004800a8e9f00249cc46f78012457224bc009092d1b9e00489908cf30024750466980121b9a331c009131d1916004898c823b002408e460580121bda2d1c00912e1167e00493bc8b3b00243a7459b801219122ccc00912d10da600483688b2b00244b2458d801224a225ac009114d0fee0048838831f002440a414780121fba0a2c0090969050e0048818825b002433440eb8012168a036c0090b39019e0048598803f002400f401ba6661e2a004c12d12f600244ae89150f4e1e844b689770aa64d045e08953040e23ba004c009028e050c0368319036a18c404483fa802f07fc92940118aa2135c78240098b2a00240a381450cfe0d0c0fe8011002e0202004c12d0012063c004812d00362b2421185950426268c50389051522252429093c0803719e4004c595025a166c2c6819f00120d441fd82130cc601344bd894f0c6a25ca004c5952676079c1a1812d0b1a00240a380110036005c3028a7d00ce4d1c42089a50fee23845188a3d144228ac296841b01d6248403b80db1dd63b644c589868b2b242c467859f0b36165434292109217167c111418f92161e9c0c7490b947a1ebc56448cf8b3e04b40cf897b0cf31e8c4b946058c0a28c451e879d146d167e2cf8219119e0d0433c8130919f07fc09688cf11df25ec4a9895906120cbc485807511af035415b914a919f167c10c895c8cf3042419291728b3f086c1a8859b0b2a1634004859f002e281c1fd80652396233c46b8678919f086c1a883fb0a1e48342cf858d0b3616548e58009002e281c03281ff119e243c03a8edb1d9d233e3368179141e233c92988ee941f013c33cc6791d9d275e29789d6940f042418d83fa823f11dc08f429da5ba05c43c94297853a0a5c17f4a0384664cba4fec5e7243d1c7e38f8235054d27de0c593a693e7010c1ec863a93e308548b849eb86524f724f2c5bd0b761e1a30dc5530a5e186c30b89d789b6275a44bc5e70b82225a4f1c79d18e1277e8b786f314d527560769056904f106441349d189762982472c33511c9044e29381128fd308143f448dd8a5e2372150c4cf0541272618c922886c30ce41b0458b8042162a4e2c2c7283517662de85d892f30bd44bc43df87be28d212bc2570236031a139c33304e526fe084934c87cf0b641f349bb821649620a4c149289526de192947c85f70c846bf422f85f608ba4d9c2bb244126b615d933084770b6411d44938212124a4d5c3131ea9269e19a93de92d715548fc900718111e562aa8c090f2d156e4998519025a20dc4d0896b1266146441b932d0cb2191c18e883d0ab604b428d84ef134e1ea44d58c1f194e083419e898d0e9e32543ca87e90d0630d24d5c31d0f1604b4a3a8669195e309c1068c9d00ee1fa49058c3d0e223d3a4d3c96b1266146441b932d0cb2191c18e878b296e20f42ae812d0a3613b42788ca5195a3094a3a92270cd232e462793ed18c2458c64d866d0d0601dc61d833702f2080c40549a18aaa265618e833d12ad260611a86d892d724cc28e852115e60ca4a46812d09de14642ad8f2126063b743758c910f5a1ea46348c8f12520cf44ab867b0aaa321c3c88c8b00ee2586388920a92af3984906493d82f63df2499c51f09de13b4278855d0ab624cc65e87ad0f5231d465d8b79193e01dc4ab8c3f0bc61f9c3e184090cda483449e879092af4d04407893d8aaa1c449058cb09267147c2ab893d18ea24cc547493d8ab6157428f84ef09da13c449e4943840624da49ecb79067a4d1c65880d7127a3194948866d193e01dc20491a9024d24f619e934719620cd47b78ee50fce1c443e187950cda2ac464f49338ab6146c28f8ca926fa148457f84ed126630a47b4947f18a602a415e893d18ca53145bc493d8af632c4a848b789267147c4998c65065a0adc77c851f105645247788b789267327c3929291101e19b45bc9507187d24b61a182fe922b25cc3d2897a9083283c42089f291b70ac411494708cf319e403c8077122919e64db80751259180e20c9408825b04b433c812d0c05209e1018079104d180e90a8132848715247a5412d91b64854194895704864b24301812d067e516c4998eab08562582499c345043504b646d832904864b243018957068a25ac49991a11302516c10d812c8487236c90a83430036004446d9215068203844ab896b12664c0ca2d8995068a0ca42998243041e1eac50989431392035403a89a08487006c00880e11266516c1a28c61127a271406a8243040e26867f08fdf059e16dc9f849959e42236a4b3c25f059d255e46d812f12b9236e3fb895d1342236c4b585950b1a004400b899512ae15bc30b89771216259c040807724e5255e0a3831d0292236c4ab834b05fe00448bc8ede9343236c0a38149134e268418e8f2712ae466ca2d86bb06963b7c17f49a791b626544d0c7f712b926561a98956825b0b4c096498580ea10849dd93b292d74bec0334957828e050c18e81b300d924de57b807522d524ce16182b7142524969958570923b51747b049198e22075a47bc549243923ce100834691cb036c83c48dd8aa2133c2b848d3898a5422462c4cb2995)))) (q (q (ReplayFast.packedGroup 6 0xd6c2a9848b15164d545478523079a213442f844f09725302547c9bd142e29ea545c32909162a3450b89ca950f0f34541c019089d26c64d88a17149129fe2a68987240e52a2523c407124d28de549835906b6153c50b89cd06864c649a3866d1566100c8d48f6e82eb0c1c15e81751e85285e03e8a12931b101c209c413149125ee06a8a3689170d0c3f74407891610ac212840f131a25ec495892f127e101c3d2894a880f25ec4c68a1711a20d5c1ac835b06524c0c3f786310686245c03c8671080e21543dc83cd0a461eac49a8edd1289122e4bd8a47091626744a54a79a76a24fa53bc345038129b620a8a16891712e426d8a6d091529c63708a9894db26344bd8a6b926a298e1ab835d0a4e02bca7694028917291c26a84e1097226344bd835d06b22514468893912960b0c19489910fde247c195834301b21c4c48b848b040e21bc3e287fd068e0b644d94a4794c613845234a6394c629ac4c6897b1256298450b4a6b8a62212a531c97b0aa615c429a88d0948f26344bd87a1128926564ae8869090d26364bd898d132a248a510c52d06ae0d7405794ed1e0d26564bd89950aa625ec1ab835b144214b452385710a6224ac02886e90fb61f741e78a61882a24ba523c97b062a12e426d8935148e297696c9234948f14b44efc35706ba277a510c0eb12f6252a507c85710b526364bd898d124624bc212897b12564844336833d0856103c4bd835706b20d6c507852b00a20f3c42491830806152c49c894b127e4d1c3ce8944941f25ec4cac12f11a12636075892292f7041c4ca8a21131a103c212842b01d62874511854f12f601dc4d78a1306860b8c3f78a0f0652238a4c6c995131a2672510c995131a267420784250856288403b807514be26e450b834311e228f619487ee94430cc41ab835b1426297c5448a1711e20ca498189910c6227fc06a81250fc61ee41e685230f5629ec9aa8a8c942f0d5c1ad93b30a564ab2509c35906b6153c8d5812a941f0d5c1ae835b0a56014438c87d510924ecc1e784211465268e8e483ce932b284c2158425081e26545078a5f14de153c3d289a31439283e509842b084a103c4ca835706b614a4507854f0a9a2a045448a210c660cd406a83cd109221448a487df024a1ba403a88f1137204bc1a18a23268e285a507c5290ef6041c1ae835b141e140419887eb1dc6487489e8a20942726544c68a13147a14bc4254a3d8ef6041c1ae835b148e28f454b88f90a4a3c1c3ea871914af153c5404a3d8ef6041c1ae835b0a9a035c51588f50a5a28c438c8a3715461f5419a8a7d147928ae2a6810706ba0d6c25f90711455291e29a884a942726342a885710a6a146428288dd08f226545098a470a9e23c453d8a8d144202bc26582bb01aa361a523c77b020e0d741ad87190a021f543f5921d0af628f646f8f071409284e2a889950ef626341ab835d2a024d1c391832b0962033451b854f144623c453d9403015e1f6442f87a508aa284c5444a37820e0d741ad85010fd604a24cac98d132a2acc2a88a370ae223742988535154a29d448380af0a320d5c1ad80511ea61f6c3ee83cf082a2a4a51bc99515660d642128a751526295c06a857b143126564c6835906b6035c2a989950ae22a4c20785ff80ee17fa4cac54d0a3214bc55284bf130e26544344a358a9a52a426287e510da261a518c10706ba0d6c2a684c50e2e28ae4348986944f01dc4784a21950215ec4ff4a178f422a32509c6db14e1283e3bd810706ae0d741ad85290e3221241e686331466268e09789a293b714c44ed4a07860e4efa4d1c9a3134b14b429488ea93471dec083835d06b6140439d87df0f86268c52f86e911e1268e1ac835b1942100a4d0d2990e75263e1ae835901b6121c43787eb1edd263626d84d509c212e41ab835d131a00f44c7854d130e21bc3f594a91342268c07589a511c6149c4efc0af08a126962a6898710de1fac19487ef06563b8a4d1c9a109c2135426d898d007a263c25c854d130e21bc3f594a901d628a24d0c4e109aa136c4c6803d131e12e42a6898710de1faca54899513422a94514852d025e23d24d0c10706ba0d6c8388527147e04bc48349958a9a261c43787eb020e25741718ee2931f12e41ab835d152e2abc4c78ab30dba1494227498f931e148c2938a6711f20ca40978a2d276a1eac555498d89b6135425c87e310d226342768987152e149429389951565263626d84d509c226342a7854d1501263643487e30972041c4c38a97155e2634559898f10ca1f7c0758a2d2806265690e88f914120ca44c8c3410fdd263e25c835706ba113c22886db015e3c8447c498d86ae0d741ad877b0dba4acc3a2498786ba0d6406b848692f7153c03e835906b6103c20288590fd6178a4bbc317249125ce19186f527a525c64b8807900ea2fd24b8cd7100ee2e7a13dc27b035d25b608c946f019125ae0bd82ed046606d44f88023003d25a602893a500ea08248b549659e864fcc8c3495d86b60d7438b49598c26109c1d7476b8a661dac3b2878b05d649424abc2b3056e36824a9c79d1665253e6e18dcd1d621b8c7644949981a01dc7524905867a0c7429e89049253120423e9096924309ec24190e8922b009c79a490fa12e428c23e909a9217242c05680b1166d242e58c80af1b4d17f62d685fc801300244ef49058012) (ReplayFast.packedGroup 6 0x148c534484d8a3614745324675909a1ebc3d68ac48b430d641ad85a1080517fe19b80790832284a203c5ff01ae101c46845a9a76a2b12203c4070cea17fc47380d70b5117fe33a840710a6237c47385a9926a16a44a5851f0bfd16a618d9475128a1ea449f93b50b52147449548e7832604e21f3c3e704fd237e42988d0915714e4477485386b20d742a2848710de1fac0838a7f02523dbc17189950a32147428f885311ea238c4758907296e51d447e87a91201214e093885300ee29ea429c129066e049c429807715260c6c790878d0dfa1bac4ff8a5f1372047432388a690a728fc50e83291dba4ed4426ca390f5228ca3a2c417144519d60c9893b032615344c3886f0fd63d1403b8a84804b0ca42a08025049200a41ce837d0b8a27aa250ca1b14a2290ca5b8a58880f101c250840711a11286250894b0a4a064c49d85ff8f4624fc2d4c193127615141ae8359125e10642d48561122e21f440788570e2212122d4c35906b6106403c856110a61012250c4a10a3615141ab835d1e421b6c227803d10fe15844978417082224fca87892a8943064c49d440783260d741ad810714fe153406b8987145621bc43687eb02520b8c3a2851b0a4623ec5178abf14d20c6c9da819e80330d5c1ae835b00310f5654994b714bd064e42683d5025e101c0c9892687a70d741ac8b32832703ac2038a5903261dec1e988f90a5a295c083835d06b614043f587df243a4e947a19357141227044f389970827084c7f643d3959a1c442a6877b020e0d741ac835b01ae123c434886f0e2e1fac2968a271e89006629183cf003211420c9c3d30b5212840c984cf0972101c5218a4d082617fc52c44138a4612840c984b906ae0d741ad8f2729b218c436d8a8687a716a420383d31486104c52843d3880e064c2678a4d0d0e19d42d484a1032612e4203835706ba0d6c5218a59131a148c79394d900a618c436d8a8307a519d62038193099e293425084b90bff288409788e68b53064c2678407149a064c25c85a9144216a42ff897d10ca1f7c2d48407107a3bdc4c445ff8a4e064c25c89de8b532aa409784a08af346a420144b1866e285a257c35d06b20d6c63b80770a9e0b8c4d041938326128642683d5880e286a13dc35706ba0d6c08280511345064e0c9840701d654042bd812f04f6104c1de89a507aa252c6c3833514310f563ce83d5128909ee203827b082a292213dc0eb077a26942508acb04f623f2250c0eb077a26948d084a11296361c19b89cc89430d5c1ad83d529ee23421eac27b11e228d446f427b86ae0d6ca7b41938326101c52141938aa2101c2988f050ae2103c0c98a5104f60f5425780cd094214c41ab83591e4e22ac1eb8f670a2d0f56203840f14a210ec07a840701d654041ea8d3f0f3a2a8a13dc27b0af2101c2a885310ae2064c1ab84b107b24844566924d23f603d47f1808b1f4d12c620384b10b522b32258c579080e468c2a88f050a62064c25885f50cea46d42ff95010e560da469f936b1499185618e864700d917fe2038a510a6204bc1ab83f528ce287c2a892112a02145c342804d0b0e1a6430a8f6c8af3101c2a88f050a6215c40c98a5107c23c9c20780f509430f543ce95010af6251450a8a3515190f561ac835b152617fc4a541938aa214c42b8812f080e064c566843b0af20d5c2fa8675236a003c00183d508de3dac23680c30a2e1c0c366849f876a019a1eac43b07c60f54770851701163c020c9c5510a6215c40978407032615e424f91fb0941127e2038551025e14c4523857923460d5c2588361006a467424f4a4786ae031c24f457986ae0d647ba91e9225112861ab84b1095e17d48da800f0006031424fca4720ba3c5c8f4419386ae0d640c9912904f7127c5664193888615442988571025e101c2be857906b20f8c1f080d3248e291c7cf903f20ce417c0c991a30942127c821903304f641aa523c8e7015e293251ac33518ed21e62d3852d10f126964d289070a5629d24cac35d06b226524ecca550251213652387ab080e21345218531148e294454584b913b2133c5278a35124d27661ae8a4d153a194c902878726060c8c36d88e715322762545c40715162942536ca7f152e298c60f4a55a40e121a523ca6d080e291c26b8a54948f291c536ca6d1517213420394e3148529b653684071516249c6bf8a489517106c5244a6d958a29b425c84d7159d29b64268a6f0a62154c5e0884b1422103c544832d18ee24fa426c84d1516101c5368407151e154c9a08c090a6a15c420789b096330e2495f8b1894db292453688e6936326c44934d87929631dc5494d7f866231da69fc4cb14a931de03b8a12983f29fc47c4c09865e0cc448b4b3780f2202a599c95d242529ae53588d0963319ec0554acf95622aaa547ca8f148f12e42038a4714fe293a564c46708b20f7c1244ac3956629fc4a54ab194fe24fa556d18310b52a3e26784b9080e2a3c5548a6314992aa620388e6951f135c2038a55099e0ef45478a91080e2a763d08a58952314d408485511e424c0c2e18641107202ac33d858d07f648bc1ef83bb1d8e0922547c84d1517101c5284a37a29e11424c6c40714a229649648988909b291c4c687a5109a1eac5688553178228641988a36909b1fdc98186311e421b6c3d58329131a14d452383310d0e0ef4203835706ba)) (q (ReplayFast.packedGroup 6 0x150c33688fd120e2b2c549880f139a10362f1807d0819241e39292930af609dc0c9835d12e624045558a3313da50eca3a86db153e12ec54c49018e4a2f0428588ff25264a4433d86770b1a50dc03348ff846a4e2a47ec923129624fc99686af28ed19d613b87af0f4e19d222ad34706860bac391819304ee148447a93b511fa101c08a84b90abe1f644d8885f0c2651b422a48fd84ee278448d89a913ba104450b48f9952e101c4f348f59d8a33bc19186f50a0a140c3268641152a167417986d90f2619ec2c648af8b3a1e5a203c2770326045405987d910be101a33ac8f5115e19d413b88f91566130c56148f984ee002455584c3156119d613b8193021e19d45368a6a915f09dc9a382eb068622bc76e8a9f126a26f49da8a7b13122992457c8af15951c9e393871d00cd23d613b81930992298a43cc193020a0d741ad887891e314e43c5878705da196432385a3114e497408e486588aa21943ef811491c7110497b459f8f3216cc175859f0a2e18943c648d184520ad414c48a18cee141a435c1930a5a1dec082835d06b20d6c435445583260d5c1ae80b308a9217620a90548f9f012c05482488e1f0af4198885c881b46a42064193832609da0edc0db1ede481c24741938326076c25c84c9099a130c47a890111f210eca808f0911c61c3c3d389068e1f14e43798ec50e1d19d626484c3152d064e0ed87cf0cea064c468463f8b264c0c2f8863e909b2a0425d8a7a8c7f0ca42c986450b2a188c31f42b990721e5456383430be21a120c9c19311e217fc426813884030ca415c88a104020922478c54111c2239a02fc05900be007a468caa5098e12ec4688ad08ceb1f3c0ed867526aa130c468cab310c222bc3d78aca8ceb076c3e7867490a72acc2608ad08ceb13342618ad10cea2aba426c4c90986540454b47cf83b61f3c26684c3128a24e4a8088528f9f147c3cf855f020e064c2578139151a130ca808a808f8b178c4d745ff8bfe2abc2638a968bff130425d8aa28b0324e425d8934880f0d5c1ae851b08a10ae6014884f25ce27aa13bc19312dd099e3e78100840346044f541db91a2101c0c981db04ee160455f8aa7032615044708a2f157a08043d58ab88403064c2a088e1145e1554194835706ba4ed49e188fb268221344cc8f210af62a6c4e183050db62834100844f057221943e282668b03101c46881db04ee23c42ff8ad10a820ca44708555147223f4551851b128a15243d78ac50b5229cc98186410c9a20e43c98a8d0cda160247ec67511a1237e08e89cb151a105c25845ff91e2101c46881db04ee1ea446f85550cea252c5659341152617fc4e646758a76238447d867491bf1eb4478840703b609dc2aa88fd154a28fc28d920d0cda2a4c2a388de91fb23c42aa87ad03b623441ab835d0a823c8447086db0cea28a449193410a36113c4d7885b2292178c51148fba6063c84320812d0cf60d8a478c40703b609dc5598aaf11a20ca420389391502041c20c84af0a3a299c9da87a9155509de13b8aaf03261e7c553427784ee23c42a4877b0a3e041c4ae87e30f3e15ec90e8a1491e309dc475c79f128909de0c98abd04ee1e8451742778aaa1dec0c9879d15724d04906857b150a270c3368a0d066601e413b81931276153c4bd427783260d641ad84ed081a21643f5921d1275076e4688407032609dc0ed886111d62a9ca808a2e91d71dec28f88eb06ba0d6c54085470832158443e8719020e24e2475c51f0ef60d741ac835b0aaa54043d18a332682164c51189af0cda248c2a3807d020e490c20648619566540451f41db83b62acc4578861159522be2aa8193157e0d641ad93410b262a4c4e68c090cda252c2a3807d081a46a4095486183261ebc55f47158a8e160620885a083b71e9c1848193154e029c2aa89e912760cc40cf857b268228344e18a850562081c0ed457d95120f6e1ac835b04f3151c2014277865209e40c9858104ee2a9c53393b50af909de790930306523b742a08ec5021209dc2aa802523020f6c124844323a916061948edd04f2064c45788eb0b02146c4268aa710c228ba2c0c3291dba22bc79086db03260d5c1ae844f10b6460c2c085932a021c543368a2f0a8e25f22c0cf210db60d741ab83291dba22bc227803d10fe064c55384230b0123ae13c88eb1556543c53348eb86523b7479093030a8209dca808025276a28ca457ca65152e28a4430c55512091c56a808a228b0323fc49c4279865215040c9835706ba0d6c1de88eb26063c8476e86310db653744268277154e2a5c13c8aaa8afb1ebc5554279889e1074a77886084ef1b942e187370b020d5c2be83590e46164c4208283225644a48728715273a22bc885839304ee09e2475c3bd03260d5c1ae835b26064d5479085950c62213436d88f1089e21843ee83cd11d6236455348f191b22a5a475c4111502236633d859291a3101c0c988fb11f223c448b88e30f4e1ebc3d6890711fa24042aa9341268e236417588d1276a23ac4c4c4110961245e0c988fb11e2151c20388f906ae0d741ac835b0aaa483448b9501067a19b448087970f3e1ea4397872b120e23f42c6831d120a22ac3c488eb11ea1b6c208844f155a100a4bec35906b6105c2014917832623ec28c851f11de241a202c35906b6151c20248df88321682429c7a7124521360c9884d1536) (q (ReplayFast.packedGroup 6 0x1554a16932d0cc618c432384030f5229cc5468a25133d100e13b819314de2a247a4899a87b7141c13cc00904ee10142bf827907b62b4455284c70832101a1edc277080a15fc004879f080619b433f89cb06b60f6a201c2770f3e1dec13c857f0a8e239c00481930a42041490687910aaa1c442ff83d3155d09e613b84050afe151c47380090326148408282790cee48343c885550e22100c206877b0f3e2abc1e9855f095d1036473840504f219dc90685550a0615fc3438345001209dc5688853080e103c208848f0942190c7b8440392960f6e13b800911d509e62bf8277083209e21adc2770a8e0d641ad840c84f30064473833d0f2a09dc2bf854703261484082835d06b609e42d085610cda21f43c887190e221dec13d8ab284f309dc2bf85470032239c00481930a4204141ae835906b60cf43ca88530ef61e7c39d8501155e1f0c3f58403128a19b47b788a71429006613b8019099a09e21abc31d092d09e613b80190abe161c2c288e70012064c290835706b609e418e849715460f5433986310cb619644cf83db14e50f560c982770a421b6c1fd886513dd09e613b80190abe156425c85870b0a239c00481930a4204141ae835906b62b442bf877b10f21cec05487c3080619b490687910a16140c2aa85ff08de050c23840198012064c13b8521020a0d741ad83d5003209e42bf8547080e2b443bd92fe880f09dc2bf8547032614841ae83590f3e252c2588561139a21f4407934110ae1c442aa8485156509e600c83d50b0e1614473819304ee148418e864d05ba125c99686db07f6140c13c920d14f619b41e6c5470b4109e613b88e7032614841ab835d06b20d6c227885b2306101c90689e10cda09e200cc5870b0a239c0048405063a125c1e68aa3003219cc1fd840713dd00662c384050b0a239c18e849700120f3455183d50326196c32c899f14e601540578018879b101447383d5032609dc290835706b61ea422a8579287619cc2818631241a0f343368849230615f22bcc587080a1614473831d092e09dc3d48a9f07f6101c4f644058af209da1eac27707aa10142bcc5790f3e1ea45654579801209dc56887a3158910161ea88e7001209dc18e8579158a10742028a728af30f542bc82770f522a221eac277083e0f522bfc57f15250f562bc83d50aff002413b879f15190f561ea88e68af3106413b45698c1e1b1a247c00904ee29d43cf8a7288ab239c0048277158a29bc3cf8acb063a101629e86590f190b76326867282cb14e40968786822f1bec92f40098cea002408b9501268e0594195834305ba26bc50b8a22822f09dc00487a30cea064c473833d022e2184a3a8a97080a23e47628cef05961bd497885030a7a0da42e38a67292209ac20e89970152015400c440584ee045c49c81930a4204142af84af1501045e33a800904ee1e8c47381930a42041408b855f080a51d42c084af109910160c982770a4204144a584af1525045e4738277022e107420b8a9328ea297c53d853d080e3b144f0411791ce045c0c982770a420d741ac827b0ac21c4443e8791298e460c42b866d0a16140c4be8487080a2a4c06689ff11fe4cb4a1d82c905060aa21edd4cd07990b763a2827684f7064c13b852106ba0d644338484822f045c13b4165aa02248a004c67504ee002408bc5450a92248ca8089388013059408b867504f60b74171877b0cea11e4a8088610012115451442dd8e6e19d408b816504f61dec3d988c9113609dc20282dd07b6248c4a5947511ea160449a840712350b760c98a2d05ba2acc3f1947511ea1f5c4b743db84ee15fc4c78f6f03b6157c3f384b10f86176c1ed440584ee288c540892f1526263ca3a884c84f7064c13b8521020a0d741ad85010fd6101413d861305ba3dbc4934405aa024d1c4918a2306861f1213dc193020a09dc290895d10aa0d6c1ae85010fd61c643ea82dd1ede24bc20c827b26b60f6c49589110cda4e2449342dd92724d8c5404165822e19d40c982770a4204141ae835906b628cca808aab0a8a059438880d910d6123c565886928ea1f5c38b8a9f05ba48d20edc2770a8a0d741ac81da82cb09dc33a8a332a022aac2a2811706b20d6c3c8893f0cda263c7b78a890abe15e208bc675032609dc290810506ba0d6c47e877b0efa0c542028725178215ec94892930a1a150c33687190a0225743ea87eb10aa21a408b804b123e0594519893f1512178c1ed8411138e103c53789c925d615a48bb41659782150c286850b0e4a4a4c9488341101e19ec33b8164923f09dc1648a2d1246130c4c34165832609dc290831506b60d743bd81050e321f5408b88bb10fa216c24d89170db6059449d891f00cd25be54b811513cd24ee31886db0096064c13b852106ae0d7430685c90eee0fd425c8561089e0f24532491f8e3e05cca2849178ee218344c08066893719a43b8860d0936019a202c1930cea23f418a877b04ee1484082835d06b627d4a808a0913fe151438c895d0faa215408b804b122e24ec2af840500ee247a49dc19304ee14841ad835d020a540450485450e3221f41e985610e22103c20894c713f627e42869222922f064c13b852106b60d743bd81050a8a1c6443e8a050976241e20c856091fb09dc47e89f514322844a80947511ea282450289d30976101a47ec35906b61c945e092912526) (ReplayFast.packedGroup 6 0x9ee139835b049600ac13d848504e610a42989211159a538c33d8677010a2f7427386290f8a1f548a484f50e5a3fb42d184b506e61b1c1f683f1266e144424c84748f8b23540258eaa8c5319b40ff8cf3192e540c6ad44858852195c10c86c706322b34a719413010a1c4443881b7009623543ea87d922921f0421e867510ce21e221ec0851736301c5f8807910cd09ee21e8bdd0aa62f0413d8629246e13d221ec3190432504c566876529c50d3e7b08f071a2106f610c8484805709cc125853106b600ac1a7855310b610942b884db037a32b4296879d1d3a3abc03b841b1e0e3b643ea8d19229227241099363227a0abc70282df1fda45f46e5434f8e8a396c2a9921724220474566818b17820cec298852d17ba1f1430284dd06e61de44258c1908e60d3c165840f0a2610f405482ff0b4e05ec3ea8c97229201dc9b18ed919b91f164398e4724de39442a783350f8918a66838d1119ba153c426402b84960d6c139802b0a62484456685ef010e4c74314885b084a0fcc0de804b11aa1f548a488790f3a36042f18e9a90f3360c2f18e9c90b739743ce8e5a853b360c42d8e04837b301c3ce8c04805714c42a99211159a2f043a2826f0bde021c95f931d0c5618a401588d50faa452427a8bdc80570214025804f00920fd46798bc1067a0c640dd829d219e00ac01c81bd1401092e1ad8273049646846458315242219b45b88675192e21ae2a7894c83b70c640ed485b866a3dea27ac67510f2153c6b68df3066e3de2125c35b062a14b4139824b1192484437480510cda1f6c3ee84f50c661e747c08e9c8497226c1ad852d04e6092c7408be70aa62b345e087111bd639b419a80d5083601dc4b28ed910d5092e37487db0fba1f548a48051062a14b42a99211178219b412584f590b63012125c63304963e0427a8bf1243a37ca44dc35b1136232465686e90fb61f74028852d08421e741258d83180e13d44b448c99d021e74741489b86b609cc6458553178214b437480510faa1f6c8a487cb0fba23245cd8c050412226a464c87909ea153c1258e9a91372e6ca058bf0849718cc1254879a74a487469e486b99fa09e46d6485b9d3621562a7807712990d6e139835b2342216c5708b491626178c3f287c1010a01dc2149211159a538c336871110aa2d5c4338b050406540a433c4b90632086432b94130d8e0abc2fd87590efe407404b900090b72d0442d8ae090cb05e4101819690c30864a09485ba42246843368b130cea251c5a4435b84e62d543ce8b5706b62d0442ac74516710d6e2a98bc1164a48443368ae11692153c03b835b26c5214e38a8130909b0cd406a87c5815e4c5a3a2c531084a1cee270884a8e33450c46a471584e604bc636467580ea01dc6b6464386ba389a2ffc07501321f1c3e491490f724ad49d245db86da137c4ac45a98cae018c9a945a1842a24f22c0c32d1a7915fe03193ce8afb4f640ea4279842609e22bcc419083e39b22afd1c71481156610c85e084e709cc09c4501865a2efa263c41f0ac112c61059002891f153c74c4273995609cc65887a3195911563d1879f1d8109ce099831b04e632c45b882172826123c22a93410a06142c407867f0a3e0cec10b87650e421c6c3b191cf12f21b14360840f26d612be62e8365066a128606a8a52891f085ca2284558f3e32ba139c13319622dc422a83530f3e30dc22a821903fe09cc2478cae84e7039403a8af7020e1dec0428c5d01aa3f84610831304e5123e10c851f15ee452443e87e7100e0cdc03a81ff0a924a44392866d0d6607543bb81790972241c68344858cae486222acc370f3e32bc18d944501ca511419b807515ee041c3bd808518ba03547ef833d282617841578c4b061e08a41e9444f8e22269a206c0d51c0909ce0bc8272880f30dc1018c20880b0074a5383608807166c4b543db8a823e5a1eac72101550f4e3f187e50d922074a35435d8a9e0d721e6c3270fdd0d76338807d0bc60d6e8d4915886b34cd490e427b89ba3c1213cc2cb23e109de0bd83430cfe0854407917523a61b542fb859b13e1076e10c94448327206442084ac8033155421d85390f0e1e3437e82eb05e21e549b38798801309ec0ed866d11ce09e418e80190012064c13b8521067a0d6456285a90cf619dc53983570f2a2a342ff871486b3239c19e827b03b609e400c800904ee25142a488df0b22165c1ab8795154617fc55783d5131e50ec50a85a3252509ee13d88e7067a09dc3d481db0cda09e418e80190012064c290893f14f219ec33b892b06ae1e544978a610bfe0f3213dc8e7067a09dc3d481db0cda006413d87950cee1a04544835b138d09ee13b85490f52076c336827911ce00240c9852104f62aaca5b867b0cee299c1ab8a81082217fc2d0427b84ee064c2908a3104ee130417180d704ee15241ae835913b1076e00c88e7001209dc1ed827b067a1e443ca88a70e220f4c3d4893f1556076c50843d3928a2abc0ed8a1484f709e4473800904ee064ca5b920d0a063e5c996863104f629cc5468f49133d09ee473879107b609e418e920d0a0601b42fa85e9265a18c47cb87110a86006419e8795296e064c13b8521020a0d6420184c107a609ec7bb840f0ea61b141a98f5c880709dc0c9899714ce3d24540427b84ee130413d43db84f2239c004827703260f6c90687910a06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x252c75d42998b321b0a11fcfc71f7e11347ce41758262002409c81752592468425881a5010a0ca44c88553047e31b498186411e42042414c834f059e3fe435786bb0f26267433c8ac926b90a66004813902ea46840d28085065226442a993030c823c841fd867b0f2617a4004813901ca4b248d084b10532086c362429988561aec4398fde847f31b4004813902ea4b2448d8299001105d615f8009027205d411f8c051d360cc424a914910560b7c76082c31df220f468b42dfa5f620f46e4870f1a2d0afe15f823f02ea04e4004883d05be15f43d5820f1d3a301ca458d1885cb013c9e342df907a154c10792fb28721d1453e896506b6140416f8301068e0b9476e8cb305d6191c45743018a02083c180804f087a4f1c5d782b1177d10f66db82b11be50c0666882b119b90b96415882d106245243eb87cb05ca013c77b809910b63a42172c715170d0b7e2808b050f8a2c74592914905c90afe11f820f00120ca40ba8139091620f43d58299053b3a746038d190fd2360a14ccf210db60ca424592fb26aa10f211fc299165a38cc0ba81390012154c41e891119d2013c713841b179e4f1c2a78077047e0cac76c87c70f3213c44a8429980120ca471981750272122c41e8bcf1a9a248c6744175827200243218175053a3a0474d8ec1076610541808b5500a24ecc29587db0fae1f2c3ee882d1f0a0f446c086310a66154c24593190f0e0c8c19386830d02372468b812d057e3be475682df05310c0619485530916241c3798d80853b190c0ba84f5001204e414e864302ea17fc245830106460c9c429834f041e0d1c17087ab16ae160468c4853905a1f5c9d9857d8f562d5a27ac7ab1d050a7600483290c86083c0ba81390aa6122c3d5829c82eb190c004813902ea3a6c97d8dc906063014198913d229220ac15e8853068d05d600481390c8615f41078a7d09ea37ac196817489eb04e400486430afa13d4299895d14fa4bec4b288db14fa259410788d7068e20ac41691490fae4ecc3e248db841e0b841968b2519ba16069d99397127d13d61078a7d0b0205d453e820f25f616044b288d7068e20ac41691490fae13d49d98ae08afb002409c83290916002409c93551e421b6c32192fb041e10f621e81a50aa629f446b857d06060d1c415882d2292204c27a8bfb177e02c446d457d91ae34bc5d7857d1b29235e15b82bd1b2921ae1938edc8de73b0416183291322301470180750afb0cbc06a83e70afa04920bad2fb1b5a2d041838175015a0af429383471cee20b437987d725c6235c08845ff920e190c3d58b571b062614603429d887a0ca44c88c071b0601d4702829d0bfe0f9c2bec7e722921c44403882b0afa1e4a321c1390012387c3218bcf1c4e01dc2a9848b26320c04194866d10d62cb24c3c1ad0491190e6a68e331c3e190c5e745078cfe141c9a08503101e1c8438d89730b1a50da4c0c54707662cda4bed4910b3925ee33688a692e71674a5a496f8a36147473b423d847a51924b5c05d003d25961838303163925664ae8343065204249e889591e424c0c37286f129c204744c1929108d208dc9fb824892b30ca479094390c8a1b944ac495da92220549c38959823a1c84a5a49238fd2389a0fec92303f9252e20d8e98928f1c6c08e494586524f4476e80c8927f014c31b8196927b19c493f493b8da6028c22249398cb61924033491f8a8e01e43389158923730841058c6c9223246c48844b18962247a429c85318d924d6610820d195924be4fb859c925724ac6c0820d198924ae10482031a2d249e61b82091959248e14f86d52819247e662820719d1246e105820d1c652446674820f1a2d241e4838d4d041e3602483c207041238ca47fd07d24b523f68f1926091f323f436f88f891fb370436e8dca8b030cbc2c048f98dc63aba475c5432681239e2a4854717e119d63888790834b19d49c941998332069417f48df9b06346460382431d05235e46b805300a22c1246bccfd009e2d02464c7a3033d226e1f381250e221f9c8a480ab100e20ac2bec66d0af90f9e19882b701aa04943f387e52292201c40e882b07cd00260048cb090f349c47c0486780ee21ac16b93c68e33014438c485b80ee2fea38ad13d1a0d0d3e16182bd1b950026004802b04e60d3c38a4853841e32b21a7d1a1069d1f16570913d16911db61a1817b28fe018c192810904a206ec2c491c7004e057a128c109064a018ca3f82ff04a206ea38ac009005609cc2a991a10f4a4c647408e9b180a19b403b854f07661054198876c8a030cc428044959d3644f4602435b8836391a1a7c35b0e8a1e9472d4009805609cc24a834e800300240004629a6723e0a24ac345038212543d08cae8bff0b0c15b8e048a230adc8d34495861212545898535090a356a24ac34514fa12548ef8484892b081c21e8bdd09ea45244158347056e378a242c42b0e750d3e0158273069e0d6a21ec331065e2e6a1adc7a50f423b021a7c7a5061230146c0833700ea081c53e88d718c1092e02885fe805709cc38a885300564684125427b892a038a125c24b04e600ac1ad827b087a10a42a99211159a19ec33b89d716e20d3c3ea914909ea1cb42d184b50c1e0dbc944946723261d3a21ec4290cae0864363860f0d861d1456694e30cee168c38883a12512012c46a87d50fb245243e084f50879) (ReplayFast.packedGroup 6 0x23480f4995932a40224cbc2bb058231024cac08d21dd263e87d808d2035216e42d824881bb0e3c08c80dd140525be950907d12dd2636a80883692b301d44ac4989a7de06e24c2cfc1012643e24b7d44901c125ae109817b06324b4c8bf49658b0a31f24acc0771ae91fce08587f292af01e45f749518a92292c57b43b981f641240468fd4809305fc00f83b90091252e08c9054926b418407690ac925b06cc49591be8107020c98380c8925706e42e381b2924f47742c04923a8a60bfa024c01f071e012248dd21d1a7524462668560920f228441c80670cf62b1a46fc07900ea2fda46dcd331af602cc58b48d79aa61e7c6a848b3845202b486144ad8cd212b2457c3b300fa1efa429c8530f5a1ebc3d38eca90b7098c8ce485390a61ea43d18e3e90a738ec3cf8e3c8f0b214c3c28bcc90a701dc03c8b92907f15549a048318aaa192432d898b107247e23e6c6f90c1a1de23e4c5f50bd20eb23e3c839158d1256381849489a7083c1038c3a895b134c391876f0c2612b2005c53d00151f1608e88ce8e671ccc15444ad89a610ec2aa87231e122b1c8ad84ac8f0b01d46a447838832108c725445f88be016c00f475781a64b9c0dd471582f624b2325c5850b12161c11b92328c8701d403b8d6a8b43192c2d086431bbd0afe15f8bfe8e1f021c3cc46f3841e081c6c5464b8b42192a06fc0df01ba007a373c54917c51ade6ba80771745192e16182bd1b2d190e1608d908c2b18546d08e3f0dc638ba30ad2851b461b746cf45ff857631522dcc50521b5168615d89568b031974325806688bf117c00f457d8b4202121f7c3ef107e0fca2bcc039254e0ea2280c6dd08a513d62118419083e39c2258c76f04be1dda257c2cd0ee512561b98c1888bf1e0c422444d8832107c720443d800a03241244407884636c21c7c05712d50d6e0bd821503650d3628d851d17c90afe37186dd176506960d28c110f52303a0d2c7a30f3e30320cbc30d277d05c62ab8167826600560048175025e0054a5b8197034a05c4004801502ea150499686410c9a3e5c097840704ea0c74203919b296e0b449138166834b05d40048015296e04bc0cb8015001205c40ff817528ee51d4a5b812f02cf059c655417182e200240ba8015296e04bc0cbc579195505c60048175002a150409781710a0e32ac996831d233619043268275296e0b44913816792de059a0b8c17500120054a5b85411f2e05c49fb938301c604649969385032e0694155cfd101da3f7a0cbc3530d7641520b8c009002a05d42a0932d0c821934790831d049205c48cd825f032e0b4413ac5a3101d065e00480150a0e05c6004824902ea00547908541265a3e5c097817104ea47b400486410c9a065c0d28085114e1ab47fd427582e200240ba812f28ea51dc6558b710ab612ba131c00f000603220f6c59d035f19ec3c8419781ca05d400494b7034a02147ef8ffd1ff6380435b88df0ea23ffa0b8c17500120054a5b8f210a824cb4320864d1f2e04bc1a986bb071e1abc0ba8009296e0e743c888a7034a02142ce817101ca40247f38ff7202a406c8f682750eae406200ac175025e0afc00481750a824cb479085c303da00541248109063a065c49a892703460cec00d833b023a474a0cbc00902ea0c740f6835b06760d5421e8541265a3c842e18015049211ac318812f033e012c9ff9151055600ec87d8271058a0d3413185ad00ee3fd404c8ffb05c20b5c3e4925b10024c94018819721ba439c0d7435b801205d42a0932d025e07b400a835b049110f60048175025e07b400a8249001205d42a0932d053a0d6e8a881a529450aae131834d1fea0cd470287a91c0507b60048015049205d42a0932d035a087c318812f033e07fc025829d057e098c1a680771fea026417082d70f9220040cb81df9a2e1ea468c4167895e2dc200ac175002a046409780090a8250ec99685c3053a0c040b3864703be090412f81ed0dd6047445382d083db00242a081752876090412f830102ce0a748f6932d0b860cec084831d05be4d743858615003652d40f68f9283bf1504a1d833b265a170c18e810906a610f4072846905fe077c0c081dd05561e4403685f506b600e40c7435b8a824cb4a1d85c306a60d6c21ec8a7139e04da1adc33b0a820c74996943b0212039423482ff03be06040ee82ab0f2201b49ae85f500721b9a1a6ce9b05131ea474e4263980a1ea46034167801215040ba943b04c60a748f6833b057e4cb42e1819f02120c741ce84310cca00ec3408627262a1e44129809d24360a7c144827127fe0ebc22f912d2262445c87585b902cd0c062a0943b042605ec180429d8a82256200ac175067a0d3400a8085034a05d409780090a8250ec41e819f23da24ac14e821f1ffa1ea445f429d853a3b0200ac0090a8204240ba831d28ea4f44996883d1e42191c00a80c9000a061417f921b069f087ca3b434d810a06940ba812f057e00242a0843128760d340cf91ed203222fc3d48e83180e360c1ae8e9c869b04bc15f9475004a405479086f10a824cb49e88109063a0d34a708665263a189c3c8929129490d369968815124e04f43908ffb00761e4481083530b72273c9c690091fee0d3480d4015802a02748f943018a8226da0cec54102120c749968f210b8619240ce87850036094c38542df9c121f3475e42bf9166)) (q (ReplayFast.packedGroup 6 0x1e7c6b94a2f85ae20ca512cf210dfe4c0c0848317113a3fb431388d10d5e229a50dce7b1d6d285e98185412876170c0f6859494031b84a34455f8bde157a4f6d36b12f108ee11d946493d749b4a2080c8939b1fcc0644975971e2e644a0c0b108c11e2610b89748e5f3714a3a8dd08c0f130ca1f42a78eee0a9c152860702e50b764a0872f05ba4d243c446e78a8e1b9a3c4c55526821e244f649c397d21ea45f545398a724dac00c49758d86032c309842c888311049c5472f82420b742ab855506864d2441f80e70f2e1a04341894110a619e4397494185ba20fc2ab9349120626ba208c7c3082124468f2944492072864099441180ee104233ec67d13d523b615b8bc491a3150498194e114051cbe468872f181a1eb45e848d18f5e1ea47158ced144a2cc2397c5490af61cbc3ea9149243a37743d68e0a8e5f15ec39785490a3a23443d68b591e7a347a468d26314022442397c5490e5e1ea4413472f8a9221f4397914916623bc459348b3971a2fdc31b8f469157152450d482790fa452490e8c608e5f21f443f91490fae487479e8ce28a0b1ea473344ff81aa0cd450242dd906e0b74a808555067a15ec3cb920d0e5e13fc6b38d390f521e7c6b28d690cee141445586791a52358c4688b0e8f7b2c543d48b168c532e7c3d48ba089ff13fc28cc981106d13fe41b8555241a19b42bd950105ba048427e841f0a3a240c26689c31b1e35cc3148cc889fb2e8c3cf8ba085bb20dc16e84f10a3213b428e851f0aba155490688e10cda2fb45508e7485bb20dc09095010aaa0cf42bd8797241a1cbc336897511da2384455854112820b745148827142d0b76101817911c215042aa88ab0cda54044e3850505ba1b6c3de8b3d167e2d1c5908b1b139a151c20c807906660aec18582290162202c27f84fc8f7b4d5c41387d91bce36a43de88b2928315ec66d8b031a0633ec3d488d112823402476c8ed040605e45159253145b2fb43cf8bea945739d43cf8e7291db23b46824975906e26044ba4a2196961ea45a649ff97161ea45c6498191c215044494975906e1554906866d2a0204844ba8203048605e420f8555241a19b42bd950114420ccc4c08bf90f3e2fda4bac9ff1a1a25d45c649ff883e1e7c2668d0f0a8e27fa4fcc41f0a8e27e2514cb450f522d1a513c0d505762b02394c4d90e51288e5118d210f52348a511c7a30f3e347a510cbc50f3e2f1a4bac54912e9287666a879f19ad286e26490f4943315044704a15942a39d250bce710f5239ca4a0c50519951ca63948940942b51d4735494185922502509c4cd09923452508c4c9099a35ea4e1c549099a270a506c315141907360e68ffb03923fda316c62d077528361878ad893d7182436249a185822912316c62d05fd24b6192892c927f083449f4921890224820b0c16113d5104620889a091670c34459426184c24fd214ec507053907b62c781ec80571df40154977867225da429c8531c69232634388c882e304840b8475b8eb63cea504c21323e1073e15881ce88c3130c23045b586222b4a0a8c5b502a119e619486788f131eb43d78e8a8a0b22841918a0307f614143c4864d0b1a20e497b44ad895a164a502c0ad262d280e19183fb0f1528065008e21082238a2500c417083a386a4ffc56110fa460c03c89a0895b236433b84ac93f71eb43d78d8a93e727cc6a849f98ac2220c3e589f580a6080ca0549f38f52353a4f7c77b0dc60acc11480b109f927b671087a91c4527ae4f58d4f041a33024f5c209040633aa4c6c4ab0df2019a0b0c20f040e082c663402382c2009c0118248930f03240208248880705ec2014923a92e3ec2418c92329f9112604484492795128626484a0833b20f41a59303033a261a090c121107e20dc09089c9042605ec18c8557106204cc496d47f00c624b2418c837024227244c689eb106e0484109833b131a26a40bd89d3106226ba00dd3030a82006a4e3c677138d279e33b806693c31064727879f1c99048641b898d024227844f385570266195c18c8f7d05ea0d5481189eb8af60b424f4c08f1ff9279e090883d131a26ba4f0c98d024220f441b8219135d277e20c84231d4e1e7c75249c181263e3a090c83702424ca24dcc9c1137127762668d5e93b3421c0769048937b237c6b980771741006e00d89389343151c96641fb9cca1e8c73441218af604849c689bd131a20dc4d081fa93a70c6486a835493430c6419e94130cee1e544d085c10b7a0b449278119223907ee4d481fa824315ec41b898d137a26a40fd83190aae155419e94130f2e19ec33b879505a21cac2cd81570d8e43540db842d13e60be40be933d04da1724090813289532de4252c79f16ed048609089bf094a12441d541fb86320cf41aa81fb05a205fc25449c7867a1e52481c5490ac2254443e9149230648744e389031a75273626684c91cf9272e19c91dc938f152457b921d1a71270e90e8d4093831e7c3d48d8c937b20dc10c898d0aae155419e8797220e04cc98189ae936326c43cf87a91d6d07ee04381fa9373363c3d18d8a93633ae43d18eb4935f26bc3d4879f197526be65c87a31979100e0b5840302b60bfa0fcc213143e05ac0fc49a98112244c224c6310891100e11a816d080526963708c00934701e45b649a18b764f324cfc5032585266e28e855b16d51e6e2aa879a9333) (q (ReplayFast.packedGroup 6 0x85c35d90ad0aba1b2a0d7c8b309861b9c34384c709de146c0d78beb17762ea45c18713057608a4185848910d221bc42b88130ffa22c412341af914216b419a83c11dca39f438881af06ad16b64508de71bd201dc1ab920b0cf619d2263c8b309861b9c2638be317d62eec5d48b8308321c4c15d82290616158443e887f11021d8440987c1048f461c14082470eb20ccc2d6813e898f130c263833514a6535c9f684191b51131e2618de7282e1064525449b944a131a226c1510aae0b740b3849b089a1d74940899b0d9705445b581510d961064643475d9166130c3ae444d9166130c3ae899b1166130c2268ba91b2636a419a841914a5113645986e718b22dac261833506b222ac52987110f2219ec33b844d0c2623d4644475d923623cc516833514a613bc28f88c08937155c16e889302ce130c0a886e709363fb4162822d054e08649d1891b1e36158443e91490eba25d43cf8bec8937224c2ab82dd02ce130c0a886e70936246c5168975229221f44cd856092eb505c51549499d061ea4740491b883228aa479cdf10f3e37ba477cc930f46323a460c3c11d1d22ce06c80d7177521ae4508a030a3b161428e4861858a1c94a22929103b218ac2f944c78a820ca413a84c689370c6c164919b09351d765f594171ce519963328b1b01622cfa332c0ad015e36aa28ec67b114d107610b867f14990f0619a87131dc907f60fe87d4877f0af4181834683f30c1419788f2822707e408983c5078228da137c8571d9907f642b915e83f31f541df87d882a30544449841d106e0b7400a84c309ea155c218854111de150c9818f210b861b6c28e856110fa21fc8c187b903f22dd40fe86650c461e4443593d128ea218414e826f0eba25d452088c090d71ea44ff8053116507f600a84c30a3a150447785430ac221fc3dc887d23063c8436d81fd27a221ac14e8975123e2db2460c91f177907f63d493030c622fdc7a3891f00960c0431441f985ba0054261851d0a8223bc2a184f50ac221fc3dc887d10ae45249818f210b8618c406b8a53066a3d140fe87a903f2199431187910e22122427c808b07a107e600a84c30a8223bc2a1856110fa45247a2807101ae294c19b833d26063c842e183290c9207e436588270cc6229c9e8886b270e51dc164828311120aa4124828f13d507e608481f90e2a483c4c58148904f505c6b941fd80e20cf49818f210b860ca40848c6112e20a740fc86650c4e188c98a81fd0f2110760a88893106e107441387a316f1209e5ba841d8a3a0b742a48827083a1e8c00a84c301ae1584529887d10fe0b8416b8337066a452440088c1127e30a2460c8c1282e37ea460cf4500e207e45194827883e0b74460801501ae130c2a4831b0a3a1584529887d10fe209c17091491002246ca2281ff197626ac612491b9e8a25243cf94171d4d230628e82dd0aae09cc27a80d7098615242b08a5310fa0cd48a48c611e8a01c40fc897090c30c745e093d32522140c378932326591e2618c886082a3155c09c82dd0aae224c18d8151278622842a08f21142e1e2433f880f042e01b42f485f50bee1b140fb842d293249a4124839d23da0eaa3c4c78911264f0c2ab82dd02ce130c28e8b6116da27e45af478991264f0c2ab82dd02ce14743c48a2512351e2628e891b098f4c0c32688a127860c6c084833d114e19ec4dd83570b1a272c0c28005130d0546449831b0aae0b740b384c30a8a14740a884c72502085c20f8a5109523fb42b08a5310fa0cd48a4941714ad131e26185450a3a155c0428a5f0f1212a415380e514c6131a3c4ca5f0986151428e841f0ac2294c43e83372292174ea0b8c3282a3224c18d855705ba059c19e8a31268219fc40782172336142c281815109521e24948871b0e421d948e7863112f24dac5b18b7911822dba0a8c8930636466c0848277042e203c33f8a610aae0b740b384c3067a1a1c28e8a650e6e1e24948826f0e361c843af87630eca473c986897921721b1485990b720ee171420785d30bfa4294529888d066a05446324a65842e19fc26185450a3a107c2b0887d22923d14038882905a128c653088930636155c16e81670986151428e8a310952126c07284c7010a298e261854510fa460c5b68b610a3a51cc4fc80790cda3fa45af87910eca2182518c8930aae0b740b3851d1462126c48dc41f0d97130c2a2856110fa452448d449b86360cf439292910592076c36592930cee19ec4dd849b051e038c0649383024528c626185450a3a107c2b0887d229228c2530c55705ba059c06c80d714be19fc528929116c9297e06b80d9019a155c5288b650d970cf4392929117820b2448886770cf61acc35a850b05521c7c3bb849b122e45a436584e30b920ea2528c0d7095123364728e24887b229c33d89bb092e16348ee88cd087a061247ac66914a101fe47a807e94b3350c3cf8d4094af37ec3cf8df894ab036406b8bb694a3137c3b742a7845a0d04392929123c20b1c40786770cf6126c27182a6949f0c749a0850304e929364b188292a290efe42f8105077d2926371946884eb228413a864d0f19291ea1694b4948b19fc948910c9487083467645f3810e1a142f98360948303648564a3fa756168a51cc2c5207928d61ed813294633dfc5188a33a82e35d248dcf7f282e246a13bc2770e2928c67bf8f4500ee) (ReplayFast.packedGroup 6 0x471a094c33d062e14f42d9932d0be622c43c8407b9dc61f943e887e3007a075c38884790aae181c9a782af0db61dc43b9861309c50006000807b106e0d5c004400182e20004067c3bd02a10006015883700f6033c004800107a62522000d227293614f4a1d86db002a04a40ef85210aae0b7c2a4812b00023ab2095c7e9051104a65aa8b050fd22d22067c317180a00540048ae1041205c45c3897f0b6a4fac5f3407b894a0692000c31102f20cdc08380af1dee1f543ec914910be04ac094921d08a601ec06784fb087205a411581410001129641b802b094a00ac16e85570a6e155490684fd138d14de16e94b7024254042aa920d0cda0cdc2a493a500ea1f9c8a488070f8621f425587fb1426202c27882e68957080c93f44a585ba1554482950102420cdc2a48a2326524e9403a8179040646c20d2c8372a0220dc0d2802b02420b74a5b8557067a15ec8d2866d138e13f47918b5f094a12aa27ec5370e060dcc8c780bf026512ae5fc8809178d06964c081a48943146c25043ff89561c8c46c85930cee2634033860d0edd0a5e28f851b180109ce4e28bc111d221842878296805700ac5c7827309fa34cc1ff8d350a3e54046978d2b082f130c31443ff87fe00ac27e8d3304e62e3ca3a8d2d296e34c4a808d2f05c634aa1ffc02b02a234a2171c43701ae132428d8549020e105c2b08a5310fa21fc171914910ae1c5c1ff8f4489fb09cc015879f0f5234d46988357a96e01fa139c02b1a4a1ebc3d687a71a6234cc69a86ff02cd00ae139883709fa2d841ab851f068a155ca8082a70056130c2e98d3b0c531f84a0b45d391ee452443e82e7186513f613983d3187d0d5e1e9855706ae13f428f87a30266540418b81090c52174c63046299b02035c26183351036294a27ec3d306ae54042ab8d850986035c09995011b0a363419e85e105960c5c084842309fa0cd46a185d390c2227227eca5309de23ec77286fb217e02fc388877121b209aa1abcb9f0f462e8a153c57b054d09ce46b835700fe52dc27e85490ba6363c6b9851f083201dc13987e322921f5c43e856113ba130c508893d285205c405f86d684e701fca5b855711ee3d146a0857b04e5174e2a4807f296e1e7c2668d750832174c2b094b71265174e03f94b70aae21f48a488f70ba6350a1abc62902a20d5a314c9b9244e284431485570a7a2384099801501ae261c3d48d7b1ae6209c28d87e0930f15246bc89711ae2146c09387e18fc20b9a2e9c57b0ba609ca47dc51f0a3635f20b7c16f22a9235e46b89fb13e5235e0b393db11ae1eb447d497d8596506249ec4cd0986360a36bcb1726b63322102c2051279107e0a88db0846f1b5c11b4407883e101a37ac4230de925d6104820319a5257620c8da483fb07f491a40c1818240f248dcc9f0f3e3272405c41900f21022404c3330a8d15a621385688ff734343cf8d0e8be717cc31589768a8f080c0bc854700f2106493f880b101213c43fd82e68bff17fc63943ff87fe2742484d1fb0eed23ee3d38d8e908b1e945ac417d82fa211240dc423083235c237ac4191b7516d60bc85b487a71bd47908892838f3d6c27141c3820e03541e98125038e070c40d48f5a8ae45da479c33112110fde114833328ca0fda478c33725ad19a639292910ee219dc33d866891df25e40fa46c18bb249ec2e186c0893f0fc48ed8373093d238e91694aa91a748ac1ca870c919f026c92347f59c9203ec07a902c8b67142428787f50b65231619a94b8893746bc24d47c585be13149bf41f7901e19fc43585f703ed1c9e12f82488dff14f432987870dca4ed4175943911421674a0780668dfb504445346ed8c8219342c68727088104b6450851d0259185e626822918bd0d86162822d25ea185c7ee85e906c11bae1b683a68cb3035415d88c482cb059447886470cb21bac08e88a687f70c8c1a186ff07f505967b988f102ca1bf434188a68017002c32386590f8a20e437688e2801714f4a198f7300161bfc34188ce8c8b4c2493f43fb8dda191408e91d9200e05b41fd48c18d021a0c24b448f8a9a123a322c53d1032401c2d142ed868650e4460864505da234c08e900700cd234e37291fc9183163c34189729163191c32c85a2855b0b0c46941eb85fe07ac15644f7905613dc83943bf857a45941df47f590321e5a011c3290a821fd4011486b9142203c9a0850300d904b64508165025a1934435858c910312cc2dc88410f1921be1a1895d0a064c643cb868112f914e621d853880330c9c00c8649092d21ae2d18fac90d310dc25e8a708a0310dc28047fd8a964d0a3f7c3230fdd1d7633f880f0e42473a373d21107661b2e2a7866d15411aee2d180e88cab1bb42c645eb876601e420a854b10150f5633d83d48b8323ec54844c7a41e474c2634277863209da2d6c17b0676086418c8f970caa543428489d31f1116ae4e3932880ab14ac31b80551e7a4a9497e44c7a93225aa24dd1ff037511361d785eb074d092e295824a887b170413643c182120c9438a437b8e4602aa1abcd670f52359213ac9330ac1091e0a8816711dd06be981864d27861504450832902120d0443582750879059e41b807f9126054416e855702ce130c22688a1146a15049818f21142e1b6c24d80e5116606bc913807f1406009433d90a50f2242dc2fb85e920fe42cc2d5837b2112)))) (q (q (ReplayFast.packedGroup 6 0x115641b80852a020024123844d8432155c0de80630986138c7c9444185de13c420b4439842a45d2202c303114907b69a382f303da0bac3918593110216e4378878a87f723649a382f305d607b4376948f120d0a261448bc487ef2d643f48b0887d72b943d48ae287c3314c3d18c4e830731443cf8c5280174c0400581830eb90f4e35887630f210ef61a088a10f321bf445385030c9a1e1a1cdd0d30e3e1c3425a85c9133d0e1e33d86c486ff033c5f440e781ce1a043ca4377866a0cc46ef436186ee126a189c31706c10bee292850085df153c550401b864a006a171c42112d10b7ea8785c0856b149c94542a78c9e15a214cce090f890a162928a4884df395c71b426b863a466a132c2f10b65094e2a4848e846f163c28e41ed8e3a11020bec58503d90296052823680b7016c0be419383261e32115c2f9124507ee4b680c683ef0c3c4f7401b8212006a0efc59f0f2507461b792b8833b0ca49818647092d059e2f18ea8801719fc918800b0b7625ca0aec96305de07da0a1c3330452151415a84c10e260fdc13f84fb103d04a6124812903ed02d602f8122801719fc3614001906e002c11c80010aae0cec50480b5048e124c44940b59412084c0a181328017002c05a81668253526493440b5801608e400080b509864f6c41f8008816b002c11c80010aae02d49408138816b002c11c80010aae224c1908805025204e485f80bf0676085c8cd8fed107e19fc9a0880f23a6142c8dc82f902ba02d413641299126155c09c8805064204a42a4800b27b608e4000821723363fb4157883f101e005438891b9231a05740ce8a5718ca071e28f8416833b035c19a92df27c62b02094c00b27b612a205ac6ef253600742f484e901961b141f09194801702d41238557027206743d18893001602d4a8080150252155c0e3851f01ae130c19a812b14a5067605a819d1975071e0ef8c60833b002c44995010596155c0e380bf1e223d6407284230339071e449800b016a540400a81290aae077c21181c71bf60b8c6ff41c7838e32a205ac3d30017002c123800b0472000419180b5045a0d0c2d9931511a2224a05ac00b05ba08e4000889311a22264523400b935e155c09c853d06461e2c11c800104ca489c0e8855706760d4c099939b03f613ac005801507f602d2100c55b14a507ee1919205047200042ab81d102660d4c19d82650c8e14f4501878b244e002c272801503f60d840b691d90bea4c120fdc55702664e6c05ac0e50456426c07c90330232094c92a80b4801708e4005800083a308e400082010aae0994429831706760d5426184cd099226c40fd81d108aa3b0a132d22700163822100c201135d07ee0fd879f0a09080619192050c8e14f450185d10f1609ac2ab922709d60ef411c8001027204cc19d83551fda080430e826504be146400a80e504561fd485690a521661a9c142426b84d6489c4d7426b8aae04cc09c83170472000419d835504d614fc2ab89af240a3c843238a1904be280c272824907d61132135c9af04cb481479083e50e4d093e2a288e683a34d6412f9428838f0cd425041a58c664bf20cec43320a906563f980c48323521c4f493e4828705ec496414184163092095c42329a902e674980af169502d67f4808b1f550166381824f13050076213867d096a15a414c4001906e0074000855703bd000641b801d0056000423c80e507a6091c16584c30a8a155c19e80b5034a02149f381330a7e04ac38880b9066e035c7718ee50fca10d4277886d14a61234207837f00b21bec05f926704d5016609583d3048e201429f82cb0aae050402c82fb0072282a05cc12b067a4f9c042847901ca2d9419980d9017104ae19e85e125e20b2c3c886770cf61acc94680668173155c09983d3048e11e409580b9217e3d6402f92bf007104ae19e92f107a6091c39084b50e22155c2f081330a7e06940ff82cb098611e45bc8b5f02f20c4c09581410096046417d82f927ae167430686f90d7e09ac336814b0a8e06545f7826f0ffd050619e92f10e4212d42f082cb25d60fc41f9920d1e5e0ed4359859d0286071c3e6412b884e1ad42718140816b04ac23c80e507a6091c2ab8133100a0cdc77187e510da035c19e85e1098615140ce947f00c64f9c05a808508be00e41bf848d090e1c442778791298e294c0c8840f25d5067619e897c82833fa483f81d1216d04ae1e9812996f21e8c5ba401d800220dc0158265066e04ac0948247062e0b1419c822d01ae130c23c8557003a1c44398872d1dca13bc529840f13be12d43c491e702664a1c29f82fb07e500767f682c5045a0ce418b8797003a1014287828f028104a61ab92271fda04a4449819d144904ae000802b106e0b7c2ab8247135e099421c847901ca035c261939b010a0a9c274813306da02e419e90bf017e017c2528427062e0d4c2bc8387073604ac36344a581ae01d49fe443988f2039406b84c30aae139415342df800211e4072802b106e09942ab922709ca000406b84c300560a9e04280751fd109961538265095252dc094426589520a9c9138264854f059c0a8c1511385099623c855709ca0394a5b826485131ea45e1427396ee1ea45ba4265898602141158fe911be1ea44b8422b81b20e5c3d48c6083bf0c5c1538272834b08642ac82f51efa04ca0a0c26503324e82095c4b520ea) (ReplayFast.packedGroup 6 0x59606b8fde82a308241068c12826f02144b880d9293d01a6449801b00b601a414e834e80d3155c00d8893122207fc5e0850d0a060c6c39292910592540400a854502120cf402d823911ea01a421188c9043e3d7c0ec868103c6477403382a9019a0a3c0b289eb0246012c64f819d16f101a600d929100b61c9416488f50aae224c48881ff17821434281831b2a0200542a28109067a08e40a881d903c60bfc09b82a90466033414780e3001a05944f58123009601a40de840f03a21e0a0decc9b16ea067603b8099252a049a0b2c5570c0a05243b884df0b7e10cc95c824682a3155c10f891082931a04302892f0ee50116a80833d28ee0b2415281ad055208cc124828f1289006e41b81f7008a20f419e805b0472224c79093030cb6006c0a88165042605ec1e083010292474a0b2c1f71126021402281210036039402d8557107a10c427a810f02e205940a1895a803707dc02288932606192432d833d114e06740bd8683003506760fb805b008a224ca4493030cc6155c41e843109ea099c042805b0f5225c480d873f2041050e03b80751ae501160fb805b112a01140a181bd07d627fc14490a71e42286436d801501ca033c15980d9128207ac3d4820d17d62ffc0ce86830f2217a4100868f211e15d48504201a13a0d4c84541eb80b62dd20dec143008a22540fb831d0a9205940de889303d637e41ac88ab0e220a5c74a41eb8846286400a8549063a07ac100835911561c4414b8d1483d707ac0678dee840308341858f210db608a47b793110fc6012c40982490152430a0f5c0771e421b6c2618941082e37f4277819d24161a0c33a41bd82ca016c65c416580b61ea463093ed03d62d5451088e126524d8c29e866d0fce10445144143808a22540fb805b02ca0fac4ff82891432005407284c301b2050c6068bf7174206263388808828702143d48b9f12e23ba40a14165808a22540fb805b0472041c0b2820107ee008c50c8085002a03940c48df91ae6343411483351ede036c03a81bd0fc506262118189088233220c4c077020e0c2c10687e91a8208a419a8f6f01b64c443f18eed1fb606243644201820e016c68f8d8b1c162d6457b8337045228643f18ea5002a5194279841682cb016c3d48c6127da05940f5ca19002905963de8b55160e2384121853d1451011644a81f700b615ec100804507d6429c79080150db625040f587a904ce05945ff41eb86fe05945fe4045840215ec0fb831d067a016c11c826503d6108c4498f21002a1b6c1338165008a01dc4a08e9484cf033c64840458af6155c0b28e09008907ae1328201112a016c75281eb16b10996100857b03ee016c3d48893002a22fc0f580cf01ae0b04738816504ce3a4a0f5c05b0af622fc0fb8239067a0c742ab841900ee01140678c8e808b3c8498185c30af609940b2864711621c2c27288a7046a47740f58045051e49b480c915104910806100805b04e508062bd824f112a07dc02d82e707360fdc79093030b860054211820119923434220c6710881080621184531ae6035c26183370401114e21187e900ee033c20b94171ace13c43f386470f8624c445343f794420fdc3de439b9d4a347c6c58b5902f2090c1018f2126063a2c92985c30c8e25ea173c57b049e22540fb805b0f5225c4173801516a90b9e3d4833d04ca0c7402d82e70cda48343c885030e624cb4036862724f2087c12042e78736342c86682e687370e6c20c82e6873735c47a2833704061912173c41709e2102442c87eb282d0b767b78df8852f23043c842678a362804058826683ef26bc02dc83706ae016a0eacd3910aa34ea0deceed28c9016e02d889282e71ddc3bc85cb0b39016e41b831b00b605cc407867f107e23ac10b919b0e2200240de88290e5a01c4254807f0986482c7a2801d09de45244f092e4837b08e4168919a82e7016c0b9857b001207dc2544173906e0cf40de85550f2e1c4416e853f265219b40b9805b0636042411c82d1282607fc254854903aa0d6452c41d58a924e9419b80750fce201c0ea927f02ee1fec418841907620bba0dec17300b6039400481bd03ef246c4998416837b06f45b04173906e021402d878900f7086409081710aae01fc261806328fe15fc8df82a709d23e4a02dc83706360cf40be807b0a7605cc02d880f0cfe4d0410b919b0e361d8c065850b0eba1d944f6405b906e540418d807b02e60394004805b03ee2d842ad8417186507de04281bd00ea130c06b8fe90ab6137c20b8c78837b02145b284c304520ccc06c8b7916da24cc5af877b061e01e417381791dd24e520b9d29105925114359866880b720dc042807b2a020cf40be81db01ca4f9c123803980b606f4a3f818f071200e203dc837063605f403d880f0cfe466c38d8763019612d4123407b906e5404004831b00f6130c47d88372a0200242ab824702e607dc1738b971a7622ac6b541f791f621f443f9149007a07dc7b7841718b507de5d18285173101ee22a88372a02093c004831b0aae091c29f817309860a5c2ae841903ee0cdc64a80b100f507de5fc8bbd17de2e14199817903ed05ce19e817d2a024a445e082c90e4a511433b86b50d66142c48b87770736138c253817322a61d3a14bc2971266254214bc2970ac221fc441803d0f962db45b7843716be080c301804b024602a422986e316f1)) (q (ReplayFast.packedGroup 6 0xc2e18887ec86030adc06a8331040e01d444d42fb8e22093a174d33b10a50b9e26d84728307060c6d042bf8f4a31ca14bc2970f42211214bcb5d0f562d6a144c17b28be45c2089c0af0a4e12fc21b854d020e044a13ac1d708021cf420542738996289a133c7a51ce9036e3058611048e1d14309826701b609940758275044a373c0358785010a3e340eac28915dd036e308824701b62d8406d81d504ce18441238745185a484409795010cda00246188c3f04e60a4603b8c3284e715348e187e30fce1f5c3e186e928862c4206dc2670e8a184c06d8b75191e326c63884150dcd036e133874504e6036c5b392112a0219b40048ad516da2dac5bc852d00a201e42a591590c6621e206dc27303aa099c3a2807506660a449088acd2a0219b438880090a9a470c06d87e70fca1f0c4368297190e2bcc649841b286a4c5c27c80fb09110a5e03a915905c62bd2148cc6918ea31ac57783150ce22152139c2670e8a04bc6348c6b06ba2d9a0eac26714fa07540978c5483ab1844309874504ce0a441238a7d04e634dc6a18b0d24220c5433681d517210a4653e8c6084e7099c3a285fb041229f41398de716462ef46fd84210c66092a139ca7d04e60cf462a427394fa4d1c004854b18b201e4338841b041245648c188a30d5218cc59482e3178d099e148827304ce1e943a28c9316f20d7464f42918c260d14305874504ea04c2144c04f271d09ce308824704ce1e9430987450c1609cc61f82758aa60994790889929c909ce308824704ce1e943a2860b187e09946188c1315d2015461942678c22091c53e87450aa6184c6478c6104ce103c61d8c9b00f2134c5ba88af0e220f9a133c6130c22091c61d8745191e134c270884b133a14d465d8afb0dd201443ed87cb2816326a123c247049d09962998814849f0d0c9284247928e4cea121c3b324864562120c343261508f63d08be0847708ec5d686dd176908ee36f89a482e305c45218e3a840b000491241f7a1de02547d741eb811e3fe20f4c00116e507660008c6e83a34d140fc41c7812e26520dec1bd19521b7c62441bd8dba1b84629419f8d5626220c4c2bf1821060e6e987a51ba105f60be87a113c505f665d87ab18e905c6107820b1a3d056629487e30fce22f43e19463285e510a053c001014d04de083830f0ef608a417491c28257000462f412182f20c3c3bd88010479033e25e82fa8197081c19791a71efd01fe400823a80f700040cf405b83d24772002c43900b6474c0b5816d000a0d6c49590d080b708540bd833f23ba10e40b684030b3606d200dc01b15ad0116107820b1a2500e652a8174805705ec109831922fe4f2c493402382f6084c263401b80f22b7a005c6b700f201d45fc4001906e000400d800b004600e441e8407024201142ab805b28ea21bc1a6802b010a2eac127843117622eb45d78ba900f20ecc48f84371df63bfc92140238072016c011805b2a0200e4a3a80450016006c0158bb1175a2df45d784bb069e2eac0c48ba4808b01ec0b8803900b6524441e94750016006c2ab886f0056021437a843100ea224c2a09303102a4e1c20f872104121e447fd8841139e22240e8804510b501ee03d80390046016a03dc03911263c8436d801b00562bdc3f38807001625d403a833700b651d439b9501002a1bd449b804b049202a4230872f199e08146da405b8016006c62787a918a100e6005801b07c1002e00083570036002c02d9501001201ec5be807f148a00e203dc05b2a020024005801b00f6032c522802a8197006c005805b2a02002403d81bf0072091a03dccd7038e333201cc08511260cf40be950103b6113407293e70071016e0058893019e01fc3c4857d00f5002e00d8b6311260c6c19e801b026e05f402d802b101e19fc10b93010016466c38d91cf07a625e4065864f048d016e09b824711260c6c0c38203037a19b4906850300b61e4438d81bf010a01d40be95010036155c25a812b1286103ca13895c825712d428685030636012c7f9812302564bac1fa83530d7a213c3bc846509c504de00d8182825712d421383f2819f006c50e40698562101202dd28f02b2048a011c29d1125006e41b801b2a02224c00a805b0aae008c0348423119204ac072813728ea0a742a08f21260620f4a489387010a1b6c32484310b3a1e4442081d1019e250450a80791ac507468108fe70906405a09bc01b2a02224c0ec812b80d2006c01195011126005402d82c925221c944e4922b0256155c4648b79084615144ac84c31e8a452443e827480d3006c01195011126005402d855700d2039463081d1053a20f44b8808509ea10c4148837e80d3006c01195011126005402d82c925221c944e4922b00d204ae790930305060112034c05b16ea016c2618933187604ac4a840238036540444980150636016c03481eb053a15047909303026e008a0a8c957173104de37286f12a02039410f815104824e743af87911082130c1c140238036224c79086e50de20a74042823900464c0c2a0877d2a02039400a831b067a0d1439b805b18c225c43d9813711964e743af8769111e4f9c3c8931d108217441cf85fd205624847f541eb80d2006ca80889303b300542ab81d111922de42118c6501b60cd4261893314a5074602d8b7500b6224c00d9501002a24cc20b8c9a837b2bdc03a83370c89) (q (ReplayFast.packedGroup 6 0x1e94627450397c21e945ef44b581d604c224dcfe901fe3f82246d17b0bc10fee2bd8c5687d315ec1afc30118ad0cbe193848a85df0ecc177429586be10620b7c22d067205ba12cc68700f5016612c86ef00b109ae18b8a38832f53c408b41898806107c1cf819707ed060e018887a82cf06240c184c904d60a54371812f16ba0c3491a87d52292059c8d08d8e852b09ac2648295025e2d4a18ec57b1c1909ae30a818309920cbc75c826b11f20c748d08d7a865f060c3718cbc863b081c034857b1bf90a5626481831d7214b47a187d5229246846bd8e950bc60622135c4c903063ae418791a11af60a54384812f04d50a5626491a11af63ae4296818329f20182135c61500c20af4065418383060a5430a41838306374c2648553234209ac69981891b8e0c046cb857b01d2246447c42959b7a374c3c08dc7052a2c7c91a80610faa153c8a4884d282e0c720c1cdd300c2060c58f83151b8e48d43ea91491b7a505c9b1831d91f215ec6cb418383060a5609784c884d70cbc9a08d32840b313c2be8ecb0dc63ad20ecc503096a01e41ad4047808e0bfa0c7c20503b10576082804f02f20fa2094c1e900f604e420883fb01a304cc981864d1e4209ac10b833b0b5a52dc18e8507107e19fc407815d10d604a436680d10bd20a548f6825f03ea1b143858181085a47440c743fb87f6166c39b812b05760214053850305a23f840998a1901c90fee24d80d509860fec246449b8a06126c095450380ea01dc1cd449b866a029c09287e70fca1f0c40e841f067a52dc4d38711073e1e443cb854f0cda19ec2819443265a50ec24d86e50b19166e48184c282d30cd4083816902ee50aa2bac343023a23ba0dec1bd0aea32f22c7c0d701b22ef2287c50f116637aa2bfcafd0f3a2bea2bec6df0dc23ada2bcc41f05820f9a2bac77d037a329c3718c508ad315a42ba94bd192515d631a8633183515a66478c250c7232ea2b0c1870a8e013c59a455d9f7203d47d243d19f663e640788fa2879f14ac0288f530fb61f741e783d106ce18c42e74423989e02b4211455b8ab642a407991108ab703fc07a90968ab315642ee85df20f643a407b90de8ab315642f2908121c203dc8764559a25e42ac07b91128aaf133c1509485259d15261928cfe8a8f01440298ae68a8b080c20b4509865e14222a1c35d169914f6344853d224e1a6c891453d8d1214f434891208a83039443980c28a7b1a3434442bfa13203d488b417d82fa0afc65e407d9c96357403e8bde8a6f13841d645218cba148227ec4fd18e114861b792888a3f150c2a7801307a514761ca88b50a37036c9554519a6ce0ae2286c50d0bfd145623288ce82ab24a488a40c1863e055406043c5a21e446c1e28fbc8a1f22cc06a8be68a1b0b0c15b8c628a130cc45b045058cc21c0c2e284728a030d7470844fd99761e8465c437f86fe30343d28c1089ef2f443ce8bd286ff1eac3d08c0e85b301f496088f08417283c8af41cf86fe13dc74081cf1aca0cbc1058e8b05862fa4a5480cb0fca0b641828309103a26cc6808e8d028e37b2105c1cf1aca0dfc53e84fd17d1073e27b8e8114ee2d14084837f068628f474683090f42093c745871114fa37b45f482b725be18bc4798227189e082c8ab81ce89ef29dc5a2837f0a0235949a483431d1628f427b450186fe2fa42bd84fd860237b227bc7a11d1905fe2a982f502f605fc387925088930e2495f85f10155108e62780b116a10fb63888acc87c710ec22180c885fb070c03442f18a662ad2151c7a50f5639a211dcd772761073e21181cf025e33aa0e7cd1706623b8c3f387c30a9a108c53e8ce10602331c99d8d0b0cda01dca218cf50e8a3402034c0d500d213dc0e742118a9e43d20f3c419042e01ea0adc0a505fd055e097926a827f15bc061c0c301fe2432061c2a3213502066068c110c662faa030c23b031100fe06b80d9178500be21486c6805b079c178833b06aa079c044863105fa042c178833b037e0d14040818708924f2c0da80611d7e056c01f802d005e00c4061827902ae096c09f8f0b1e1a3c4c94187f9101a0844343869d247a3c6209fc25b1d7e0224318813f07c60fb436380890c621424178878f01da3cc494b8f2c89f7022464086a11e9a1a6c7a843ed8a1e4d0491e413f811218c428a850907da144ca8881092736109463d80af15e1030e9e58061011218c417e82f1036a042c0848513037e4fe4867815f018654442d283a301123c2c7868f190d3a04fa040c10d0102079c08494671225079e9cd81e7242113d61e982b306ad13be2bd817489d3035c0f444e38b7e171436344cd80ea0cdc9ab9375095500060008616899300044a744c78002534a261c0011c0113060008dc2897700047f744b580022e72254c0011b11129e0008ec8894b000474444a1800239ba24dc0011d0d124e00087b0891f00043da448d8002381a244c0011cf1121e0008eb288c3000471c445f8002385222ac0011b5d114e0008cde889b000468e444180022e22219c0011a11108e0008d1a883f00046264419800230e220bc001184510460008cb6880f00045a144058002328a201c00115f10fde0008c8c87d7000463f43e7800232d21f0c0011d450f4e0008df4873f000464c439b800235ba1bfc0011d090d6e0008bf286af00046dc434f8002302a1a6c0011cc5) (ReplayFast.packedGroup 6 0x397c26289a101ae2f82043c57b1cbd01f6028943c80e70cd49df4017839e01f422f855310c61e6403e8bc900fa218c22f92510bde1c447088147021201dc00b91a1010e339419280630e2a01cc36a8581093e0fc40698f56810f01f422f91a11c2e38442a780cb1c3208343ce8c83269229f400a8c57066a0d6498881d71b32012c85f8e1280e7468403e886324a217bc0a38109064a018c0bd87150ade1b5408e858104a224ac53e927922f653249398c82802f01f470880770a9e218c22f92510bde19b40658553028e14fc0848d45066e04943f388070f8612ac672832500c651fc00b840f0852102498e817f07620fd40dd807301a5005e33685530ae20fbc1da80870cae0fc42328029049a1d5c0178177002d051e1f5807d039e383c0a38d451c2210541d9855310c61e643658bc8828f073c1f5807d028e468470b41cf825e0faa0a3c14704b1032e03e80ca828f01f40978e0f179211ec03e812f1c1e2f2499d866d1c2201dc2a7915910b21fac90e941705d9032e4318a3c80fb01f42d780cb0f56320c3d28345028e137426b82fb02e9051e06587ab19061a1c2d781ed0fed01f606587ab19061a1c2d7807d013e12d203ec5af01961eac6418a7d18ae051c343834509ae1dac0ba8301056e036403e8bd701ca10bc210909880fb16bc06587ab190629f462b92fb0ed60adc26e81cf041e1a1c1a2883d00fa0884063890b208d051e0e78b9501961a1c0e785af068a1e943d58d610422320a065c1cf05b2320c0a387f701963574a8782a281970b6464187a10b5e1fdc0658e67147a0d042cd40cb868a16bc16c87f7028e320ca8782c317c20fa40658174828f051c5ef82d9190629dc578814705862f5c11e81cf172a081c2d792c926062e04318830502f2014c46181f8828f0b6464183450b5e29dc57882c3039e0cc40a3838902ea1e84a54914910563be422480cba9521f9c40385af0aa60cc410380750602032c62b82db2772004a1c4c3891905051e16c8147191d0e260e785af05be0fa415142ed89de315a16cc7f70b5e073c1768d5d054a01f416c8d6085db16bc03e85af14fa315c2cf82a505b20c045f042d98b5e14d453e8553068a0f5c2b8838907ca21ca151c7a11ac108ee8d08e4a839f073c2d791a107f6061c8b682ed06620c141a282a302ea08ec62b85111edd08ee2d78a7d04750a8e0e7934904771e8464141cf8476073c1a185af0fee28f403e82a2847716bc8d08343068a399c51e8130839f0d0c2d791a105da0cc41fd83050476073c6478e67147a0b620e7c2ed039e08ec2d791a107f6061c8b6834305da0cc47228a3d069a4f1c720423b8b5e468411d85290f4a323a11dc5af23420bb41fd87a5191e014c31c823b1c950bb61a185af23420fec5ef8bd90f561e946418be105da28f45eb805515e10fee2d7850123420d0c1fd45018b5e468464083430b5e14041e687a51909140619885af234233d48b68cf10f561e949e38c8319ee0bb414e834c87f716bc5c08bdf079a15f2017c657005d049603a83371efe049400480d507f511ee2808d448553154449242a592021df409482a502620f542ca42a58efa2404075812881c703d481a40a1a2d20aa415280350142038a1fcc07500ee355a1afc8e3075d0d362b08b00860f4c0c339888502750b6616c8af0839f1a1c0a3830704b20cc43d28687039e2bc459d83f8860f09641838687068a29f462b8301042304c453e8c5725f64d5414e81ed1ab2349c6ab84b904210c1e3438147828e1e843d5807b1cce0c1c5788a3d06860d041af8d5c860f051c3d58331060e0b669df8e4a828f0cc4721814715e20c1c9df8e4c828f11ec721834d068a051c6af8553002615ec33681751c9a153406b83b3082a0b620a3ce43069a0cc42a991a1049e4c647328e4d0e621a04151820f278e19e40a3854688f711ec6af834d0a06399415183431479140e23d8d5f23420d3223dcc5706020d32224ccc3259235821fcce4517c24efc727438987aa154c9a08a7d18ae0d1429a859510960f941c48be1060235821c4ca7d01ca0e221f2c7230b260ffc35882cd0eed0e2618494e30aa64d0453e8c57056e0cb400a844907122f5c0658d5487130c243bd80850a520e245ca8bd9040e0ecc2a58079068e3fa47f28ee908f620aa1c4c34507110f5e3be81cf0aa64d0426b801514fa0c2462b82b7068a2da41c4cc2f11e501f603e87a500fa1a1c53e8c5707ca135c00a80d909ba0adc1a280e505f60a743b5883d041e0884841407d94fa315c1f284d7002a036426e82b701ca0e2417d8a3d053a1daca87869300fa3f821c4c3090ef60f9426b801509ba29f462b82b7065a154c072887307ae2f7c5ed934107aa10a42928b9507122f64042820700f20d1c7f38fe51dd220ac1fc87fc87cb538c0f643d794fa315c15b834511e630bc0ff91a1048e45b4031817b064a24aa0e7c1ed09ae005426e82fb0ef61e940e78bdf1caa379472542fb94fa315c1968be11cb20c040eb82fb1ac107b629a884b085e027c2d68a7d18ae0adc0f69349048e00541f2876d07ad0f9615b865d07af459c8b688f30a0507b66b087a51ab9027e29a884b021229f42a992fb1e424d5498186e5085e0f5c1f285170492027c131844501c207b22d6c59f0afa29f41af459f94fa166e62b830117bd15f63d28be08a0f))))) (q (q (q (ReplayFast.packedGroup 6 0xcdc29286e308021ca400a42df893207e202fc0a902660adc11c818903ce085c05b8017084e176c2bc835303d20cdc02f801508160f9a02fc36d09a20e9c042838500be07e215bc0a7083d0a8e0c494b70821062610c82df00d60adc10b8085054648440f380a703d20cdc0c442a3839e151c33686af0d6a3e547c883c70546105457a8b6d099a307216fc2b7043207fc09781e7073e07a403c8415066e153c51d82d980a6105a15bcc87056e08640ff8c1b16d60fdc6509502857f154c4eb42b7842e30c2151cc31082a30ca0abc219042e055a150d26510950a462af879884ff0c7c7ab426d945e44f2134cc71041230b20cec54f033907ae08481ea822b46cc08a416f858a05ba130c6b30a3905f6343817c826f0cd409b41a58a52069212ec4a31275096617880a684a31fbc053424da5f6029a0e1c3330385091618183be84570bcc1154199857a0adc620409f82ea51d4004406982ea03ac004402f8e465404034802f14fa135c1bd9349048a0934a718745033248ac1ca809f0e1a12ba126c02f048a4d1c175934906f6135c128824d1dba4c0c04f863f004a4e341d54251805e155426b82450a6a15c453e950107c90936017934906f6135c0348723002e036c3b7819911a50916a808130833300bc9a382f726920dec2aa8723095a14bc150843b072a1462034c069014d05860cc82be80d31c8c26b80690962036c1bd85e707fe4d24411406980d21d1400b40698e46540426b934907fe4d1c17982eb04460bd41bd92fb048a09343b787770df201a4231914702c1093606d85e70c321be421e4245a68e0bd417582f309ae0ffc1bd92fb048a09b437c8463228e15a482680fb220509169a382eb05e6135c1ff837b0e4601a455d851b0eed01a612e876f01b6179c8fb402b80f638ec12280691d9609345ac852d1c761dec0158c4f00f60c2415b80d5066a0d0c1278ea50e22153c90e87e30fca45243eb881d10564dec13f83470096089c0ff81712796455a126ce3b00d23b2c03d8309056e035419a824d1b16093c75287110a9e48743f29149103a20ac13f8347044e0f040b8424d860201ea015c02b04a2362a034c0690646093471d40699c76313c1288d8b0de601a2128c07b049e1c44a308ea4849b01ec24582458602362a11ec0cb010e1354267837484770e0c23f847d212508c68428383090243da10ec17b06320cec17f42118c5a145a0fbc1f709c224220fbc4e10ef20eac06584250739073e0e789a316c1073e03a82908187030c0e741eb8642098409141c7838e07ac4ca40d381a607da061c0f3018507e610e808f012a3e3a0f6cf210ece14cc4f2856503da07e491e88a90f2507e698186410c121aac33c879283db07b4790876709ce0b7c30e41ed9e424c0c194856508ce11641ef94ba81e33f4c0788fe0839f030c07a89d4834334945d38d9d06ba366a0ccc0ff18cd051649a80fb0289065e2fc85ed010d051683080f5206104961d78016823b313c16082bd1c75045e1e483ca822b46441c081f282231b7c37084111f361012086c0ad015e333a085c66b074606f482c40d3812e024c7db40cb875a005a060c03510f5022e1e28fb507863eda043c3a9002d016e368805a805f540409c402b84520cc415e830305f9005e0158017026100ae1f580eb005e2da409283eb002e2bc40438c8301160c349e48f43022a02b416084f30a5639640888e4500960c2c67b83190182358419d821302f645fc48981b30296068411382451022205c0b487d318ae032c01585512366155a060c125002e2bc404593c91e8614ac72281151cb213b4278808719060b040568b6907d60cdc03a93a508161f9c72f87c3099e154446e8f05081e399ca1a8e4e810f021c045c02f1889021e1f580d3002e2bc40928f4309da2da41f583ed06b100be1f580eb16d200bc00b8af1024a021c7838c7a810f04941f5801715e2396491a80af1dee0b6c16b8cf7010e315c566871103ae397ca808c8304e6153c7274087882635847f681ff0432399ca0a8e4e805f00bc9138c84805f0fac0178fed058a08b419c852f062e049400b8af10b4e23540cb80a90096320c92f826b15761bbc043834d0aee03040cc810d0a26042c00f846f218e257a043c01715e2049446a804b07d62da42a98acd24220da408e8731112e45ec24f856f07f249ca017c01715e2049401780a90b4e315c5b483eb244e035419e9211010e1f947a987d11c8a022c0728e5f135a320c16584dd091a05244ac849a8117489c56692110bde154c2979501099e10ec39594e3092a019c733861f1c9e0da408e936700ee013404286991e0500be62b83eb0a5e154c5669211022e320c017914d11ba133c21d872b0e0611bc41c814513fa127404293670576244c1a98fbb011649ca017cacd0aa614bc18b92c70dde08c4369826d04d211d4238887106a615dc797856f005e073c27d83dc839f2b3490885ef067a0c5c377823104da09a44388353005e4f2c86b41178a5e1bec165811709ba50742a0412587d603ac09241478412210a092cb690faa4524043814719061e740f683eb024a073c11d8d5683db0fac2bd8c57243a153c72581252342355a043cbe11c9e153c90e9417010e315a0e7c7d52292505c004414787d61f548a481cf028e2da20e7d5010011051e7b780d394fa315a065c01715e2) (ReplayFast.packedGroup 6 0xb3416989a924b613840bd8343048e036c86a85c523a103ce0b08195022a04e4900941f02f2005c08a8139085605740a0817b03fe4804a0f8535063e06fc21289a9136e06cc0dc892b217e15bc2b38f2103d6118c33081ef0b2e189428b844508f2066428687790732156c2ac924b108e0e4c04980f325063e820ccc0930ab9065600b8115027210ac0ae814102f607fca4c9201283e058419292d502f315bc0814161822a005c0398138822b04e400b81ff02f206541a1817b02c204540cc80db0a6d06660ca834302f20f348d0817c82c300d400b81ff09aa00bc169850d01a6025c8c28160832b021401a41038232030a07cc02f02e901060cc8c550566310a01ac1ff01f2071c04680971d56112c00b8103290e03ec07a8fd51fce0464974804120fa00d43754103802e07fc07c81c70432040c046809709c2135410b80e5159a01a47f3838b007e1a9480d40f9843207fc755808d012e005c07f80f901e606447ea8fe709b64ba2081c1ff032a029c08181c702560acc20f410383fe06540538239002e1a1c755808d012e0b4439b861320361b1c2b9846b0832223401d8203020506568d08195290e09ac13481ff1d56005c14681b084d307fc755808d012e04bc4b78268836302340d8428d8c26478c09284e3054106560ca827b89c2005a0cac01703fe085c2b2856b1d56112c046809709b613549088acd01d619dc33d80e5228a46e437b8fe7032a0f7c80e877f16f20354632426b811a025ca438f050aa20394134c0f51fcd08e68d0821983fe023404b8eab002e029c10c813302323f5407c80ed038e3f9ca2682d08433521c09981ff1d56025c08c80fb1fa9085e169850d038d06c6a43809702ba373c0d892c90e961d043a8901f2042406c2de87c90c364632039c425085605740a08073041e323c6308afb16ea326c1968a0680e70cbc6358aef16ce31d462a8c69062a01ca103ce2b00ee2f4a0cdc207041e066a103cc6b00ee2d9a0cdcc9b00ee2dd20abc5450831010e0218156832b025c4cc41898caa09620c0c6bb0cee004a0bec17d09f905e60a091a11b9d05be0c0817b00c90576269826882830504106820f182d05060a08c7082af0f641dd40e181ea3e8a020c09b0042162c00f804101c20a3444f412d868a1e843d58c8f02ae129409480a7278615ec0968455080e05d4434848882af1eac64792c90f422fb43d087ab191e46846b482070aa60d1416183011be215ec00981750cda39d447982db24a50556857869f217504de36087908167377406a8bd0815b243c05691110906447a056c47f02a9028636694cf00b501fe0ae805f00fe06242148531026d01fe0c494b7001201fc059805f01ae0284072835106a60d2c05681571fc203fc00b80f91fd2136c7e7802103360652056c2170312017c05994b70012035c05080e5015902860c494b7001202cc7a287e30fae01fc0088219042e02840bc946702de08e20bcc0a1031252dc00480b301ae017c10b80ad885202147f380951f15028619c8189296e00240598f450fc61f5c03f801100be10a42988219042e05e41a988251dbe09ac1f980ad0d72032c8fd80a084d70edc4bb8238815b062402f842900fe0044a5b8219015a462c28a826b04732bac60a8f6118a505e6147946704f5050e06c81430b1d057610b81ce828701e45c840b380be04bc0c4805f085214c4a5b8219042e0cf4a719211159a0d4413086af0cf619dc8f38b5f02860bfc36a806702ba2dbc0598b7882bb154c21488dd13ae0dcc58c8086816702cc56a4143876e231c1f940b39ec202bc00b87d90e8a135442f8b77019e0022056cf2f10ea11ac8c5401186a6085c04280b3031252dc0a18009015a004402f8219042e057461e8c27123a04bc57e415d842e062402f81cf296e050c00480ad00221b7c11c82c12022131400b866b09b6402a0a1c0ad002208e40c4805f085252dc10b88dd025e19ac063808502861b7c0e7815c8287017c0c48429042e52dc008812f010a08e446e80c70cd602cc0b3814302bb3f6407c90108167085c0c494b700be0044056812f010a10a45bb86df15aa08e40ae800911ba19ac5b780c70166073c7ec415d90d22dbc15f8016815b0624a5b8b7900fe062410c805f085214c4a5b8217001602b400481378aa215c4090c4d5002d02b60568f4480ff04bc02f401180be04bc10b8189296e017c03f812116f2004453e8d42802308640c494b700be01fc00880091efe02b63f187d715fe02b41858c288243062402f801100fe52dc10c8217001204840978afe82432de461f8333015a0c3411494f9185213cc0ae407f826e01fc151817902422d9419982292802017c0978ad4826f01fc15181790312017c0088121296e002403a891d026e04bc57642a38312017c008812105460624a5b80090a9a017c10b8c2b09fe04bc57442a3842e2d82090ca7d00bd01fe02f8a7d031252dc02f80110012086410b8121197e2dec2a6807e82430624a5b805f0022002410c812116bd01fe27f807e8243153419b80d7140a01fe0978ae680bf079c0998219056e07a403a8337020e07fc15181890a7e017c18d812300960d4c3bd8217082e02141cf85e30fc601fc0908fd280bf005c15b8239042e017c04180a90432062421382ed06a60b7a176c133056e08e415181e70af20acc0f484050256)) (q (ReplayFast.packedGroup 6 0x73439b86df00f606bc1cf941700ee1f8c3dc8107054e00748488fdf0e0e49ec02d8084803b025c0ab90b11fce028400e41cda88a0f9a095c4b9025e001400b81290012029c0f4841f025615349f690f5098e10120acc0b702323cfc75540238126025c4a58fa8802304bc002801109ca029c094841f08220f9c36f81af00f604a40028009025e07a42a68411014e107c27480170636042403f85a9282609dc1fb839f010a10640ec9417082a05641778fe70b060732008c4b9025e001400b812900120c6c26f80a703d2107c202854d21ea04ac008807a800b04bc011800500f5008e011803189a2005a011c57b025e0504018802281a7005c0a080d3028b000403d40238046064441080d3023203847798985012603d47d440e1812a025c0708fb281a7051404b87f4816b02d4046808f209102d67ea80971fa100c6097807b03de4804410812f014e050418d8201002e00c430982d10af2040c06940318a7e032c092803106da475405a41ef825e05040c881ef0403109c00b41ef825e01ea0c8ceab032204641dc808f012e03ec7e84023804610c20d7c1e700f504a6097807b0efa06bc09441eb888653fa0dcc2cb2422154c37d81530372036c4c941db866a3de20dac1b51379017e450806c800b04e419e807f014e005c000805f0efa0014099831b06aa076c14c84c90cd6139489a80972209076e03f834500021a1c39b8613059248c426180e5010a07640888fea827700c4043405f80be4fa409485af00be00141a7848708c20f8403f8fed0266076c03b84c90cd6042427284a7099609dc042902480bf04a42d7805f054a118403f891080bf079c09485af000a017c1a784870012113423083e1094e10dc03f8fed00ee12f4260866b02762584407413b869e0f8403b84a9010a080c802405f868208dc00288a1077a07ac00b805f0ca619342c685a3046a1e5c28586d909ca0d7a02fc6c72606017c09d41eb8d564f820f3c001002d0016002857b02510016053877d0aaa00bc264866b02720cf403f920d268215ec20c89c70f2e1c440f581e7010a008c30781d9200a407c3638203000a19442208453235a0d620f5c07f0cd6132415381e7810a09bc27581d92049072e1148244838f117444541c5808e08420e1c23b046106e626e8778836b002c3d08784836702ac12783948337066c75b41b1852e2cba0cdceb50f4238b20afc15f1cea18dc68741999d521e9471541959c56132c712418fa0ca03b485941798f422dda0b4c30311e5058e18488f3057a141a0b0c2dd1d39047e2a88477023e53fa0afc6350c6633e208bcc8f1d4e18e46854047808e145a045c3c5022e022a0aec2910f2d04360868ae6829701fc0984011802251120a0c07f00f504de03f88ad03cd04560bd833f08ae2732068c213067605ec18c920f23a600b4a4c9171036609549684023800210b2002c357082a1152000c42b0266109c08a807f1352008c13b811500460f6c21580a70002109c03f8005081e0764042841103d20e7c20c83f7083e0f9c17786df0cda04dc8024023822a10ac05380010af2109c03f8005081e008c0ec80851ff20b4420c81e9066e15ec1298a3b05b20fda011c42b000a0454053831b000215e403f833b0046466c068877d03d220fc33f880f046e107400494cf0d820a4c396857501ae183c10090910e920f9a068c0d10821008e18d94468003109c21580a7022a01fc4d48345000a1a1c39b82a50c26066c18d891102521dec0a0833b2336008c157841f03d2041c000812b061e05a4424414183b202140888ffe8047008c3568160822315cc2478747112100162158005031e055c0a081e90332109c3cd8a4f083a00240388f450fc61ee4083c41707ee0e7c7c18410800b05041388199084e10ac0ff89a9081e001425d83391fda057418c81db07b610640f4819503b2072c083851f274a07141f383f7073e107c20887e3022205643bd830f0d92183c1138a3f0f2100160ff89a902660cfc192817b00090506215812b0856029c20f842b084e0664094811502960acc114830f0ef607a406a9363066a070c3f187e50f7220740a0827d02c60a5420b414b884e10ac159822902520c3c0d8819b022a029c3bd81ff135212841ad8179073614a419d8169102222eca2794631e72052c318843302be06da0d8c42b036a06c41cf41b5885604aa0d8c1b108560ada0d8c115085604a43be8199036200242a581e90cea0d62011c33b004506c621581290dbe1b6c0d8861309b21dbc388946103d106c621583e6833710ac0994199884e10ac207866d0cfe065620c81e907ee0bbc1cf41798ef60f4c1ab84f504520c3c0e14161a2fe057e18d817b00ba08740da815f04561624a49415da32e100a0a0c39f1f060fda08ac42b0271042e41992a500f903ce063810a80e701cc0b082d30272005c27081ff022a10ac0ae814102f603cc0cd81791fae03b41a1930b1fd105e607d80f504823f3a039d35100e505860399351022a005c09c842b028203cc0ae817b03fe15bc12080c280e703cc00b8115027210ac03982cd0082066c4e04073802e045409c842b02ba05040bd81ff063e06cc0cd8073297615bc12d89c101fe3e4a079c017022a04e4215815d028205ec0ff80f3059a0c7c0bc81b304b6111c0b04179822a005c09c842503fe10ac0a0815d01e6) (q (ReplayFast.packedGroup 6 0x301210ac7a5178d084605080e482a3190c0a8419f810a084418c833b005a084c0bd91d30bce08549fc819f1da6036c45c421582f6084c19d8279141222e486a4211810a52644b5821322fe18c419d913f1411080604d807b009107ee45b822283ef022c00b41eb992607ac63441f5993e31ac3d08c9c83e7035c03040bd86de02f20a7c0ab025e48aa01dc14f007507be102842320c507b664784151d4907ae3d08c9083d32f3420d8bd083cb106c647407d80fa212442891490fbe09b20f1c1e3191e106c70d41e38842105471441e186fe13dc5ea41d98b8646320e6c36b0e961d44814418b8b7a062c3b9401d83d600720dcc1b9003906ce0d9801c837f462400e4181830200720ddc1f7003906be0f6801c835321d400e4197a5c200720c8c9db003901a6034801c831b0aa400e418384c200720a9c153003904fe09f801c82ff148400e416d82fe00720b5ca3d0039036e06d801c82d30c0400e4163848e00720acc2e70039055e1ea801c828b1cec00e4141890a007209ec745003902ae055801c8273264400e413389160072095c84b0039048e4eb801c82434cec00e411f888e007208ad4e30039040e566801c81d7267400e40e9a9b2007206fd4bb00390376074801c81a74b2400e40bda512007205bc66f003902b6075801c814b484400e409b8aa20072045c4db003901ee26a801c80cf14bc00e405d8aa6007202dc425003901262b8801c808315b400e40378ad60072019c5350039009e299801c804714c400e401f91ba0072003d2510039000e00e8535064a001400f8003000e008ca5d947f0a920e3c01382330781009e00e92f9059a03942c281030ade065c1bc84db06f9008e0038003003e0014192810924ea009c16a8023006e11dc0208032806f0c940bd80070212007c14f8023000a009c16a800324ea05d48c885630159008e00e8007064a007c0bd810900460cfc14f87f3071e01ec2b280de804f007c0028027059a0c940bd81090515009e0038325003e00140bd8109006e010419f91dd02da009c14f87f3071e01ec0f0804901a606ea024c01d04ca016c0338049017a02da02dc5bb0b861dd2013c01d000a00dc020817b09ba1384045801d003e000c1c6833f064a05ec08481150fe60174013807b037615bc4da8086806f007413d8003000e49d4192800502ea007c0bd81092322026c056403382ea048c0564007800e007c0b58023864a04240994007803a001400f816b059a00cc19294bb00b609ec00b801d0046007ca3f8033000a05ac16683252976016c2b784db004a001a011c01d003e00cc002816b059a0c94a5d805b0ade00dc0848017010e07b4003c023042a078c1744003803a007c0028325000652eca3f800702d600cc166812100b5001e00e8007071e037422192f9023e16142f6856f0479001e23b803701b9000e00e801f000e000c01b803304c60f8c26794fe800f00740038551003e0c94084838f014a01ec06fc83523f102dea40877280f70c940bd807b017a07ea052c17b013717dc14f92f8800f007c1928109000e003c22180b70136029400e85510bee17e425b40a5822a4be202dd3510185007e00e805b000a037c167801f064a0424052812b018504de8d0801c814b007400f805b01ca15441e080a501ca521476a919e81bf00bc02d80e501be007c1928109018604ce00e812b849e048e989871481bf016c00282cc803f00742b780df00b6001400f8107002e008e00e82cf0b4213540ba80e50046036406b8a55072e1e845e340238046420a083c27b0039007e00e827b003d022e00e84e109ba0c94083802900c61d5a00fc01f0116245400e808b042a007c30e800509b6037c192887702f606ec45c82e88117007402d8215003e187426a80e5000a05d402082cd03fe037ca3f812320a9007e00e812b003a001402d8041059a085406f832502f6061c0df8133219e06a40d383f12976022c1318ec7004e323c00f853d03ca1fca099c66b037a431489290e3031a4302097c24f0039037e06f801c825315bc00e405b803a016c06fc3250915016e00e805b000a028416a83252976015c29a85490252037c3994129803a0c9402d94bb0212001405082d50e2a04a4061801d02120c9438a82330aa605ec19f91dd267626fc222812b89b6005a094c01d053603a2091c123082a10846278e2902d22fd2091cc8f083639d45f181631c35041e00e84dd09c20d82073c3ab002d03860fa818303e5034e48a813d0ef1029e8db801680b7016c050ca7d003901ee0bd92d322e1016e002810902f60cfc19291dd26a2016c002817c80b710e42cc865113e100f61a180e6803b04cc00281388023000452d4005825e050409780050022029c02d828f003a028403d803c8143107c1b2840524da02c4825403d800a016c097831b0a76034a00ec00500b604a4004812f03d2153420880a7083e007418d808d024e1f8c01e8285080a14ec05080d3824606bc0ac40a1825e004403dc01700f605140c8407ba30a016e00e8011025e005c069807b023200040708ef301263ea200ec12f000a04a42748008802304bc0028129001213a40958339002204bc002831b0212007409b81cd0e6e139403d81af0a76504c0ac92c5050e048c8f7880f1771007609780050022029c0958339002e04a4004831b021207a420f8411026e) (ReplayFast.packedGroup 6 0x27401d83530ef2021e97780a48077005c01d80db0107000464780b1192500ee0008c8f013a01a4043808f00d20004647808321f61a6487e866725de118c0c391010b4a17142e3803b21e61fc48e0923a810f001435386a10d2e1a9404991372272263c7e1866708c623f40d185c5067a501403d808703e20382024c067009102760f58107028201a6034809d026101a605a809d014200bc05d850f16d62bcc01780690a9a040c38880a1062a07f405e81b9191102f662c81030e220d6462340bb816a2fb40508df1005e01a408187110a9a0cd41ac81d71b6606e473f40b59926079c64780b18f3a324204ec1e7000a323c63487a51925024604886a10d4a42ea048d08d0d32422a021c05d0066079c4b2866708c6188c98e816d064a0f04495804300064d44282822e8113041c04487111936024412682cb058e32ec6388c61061208c4415914926c62dd2048c09101423182048cc4f28c22dd2044c4b3038632b2041c0830d2a1a8c8844083a1f61a3c87f407f84fe0892031c15f022d017e2c78886809307dc024405782d237e2000c001002d00de0528130806b06ac04e863c80374604045845a800f063c07d80e28003004400d800705aa04dc0008085006a1aac35780070022006c2b1805d024600dc0698dcf039e3fe201bc0850ac619ac0e780628003001c008801b0ac600d402e8123026e00043cc82eb006e1ae410d81fb01a607e4079808301bd00de02e879905d6004c05580070022006c2b1812300021b143078609024e00dc03480e50cd601cc84181f321e100de013805e800f00dc00d80350022015c044807f000e11ac99380bb023d022609b808500ba193c32b86530302086c6e7850d05a606d47fc4007800200dc02b80330642042403d801b006a01740918137002201fc10d800701d606bc1c3400780ba4b2c95d8135000e1cd41a08013045a26ec115407f800201ec0348137003600d402e801101a619440c080e50a1a0b4c04281b51fc2402428784150b1d001e06e800705a64fea03ac2bb1bb22edc0eb8dda80af006c0984047872e103460340378002017402491df003700d402e8123000201fc052867b0d56006c0248233024e138c092401b80fe006c7f68317014a19ec33b80350c620224081833d026e0174008807b006e057439a82f90da6011c0e286570309006e09b808502061c4401a863100fe0224002805d0246000402b8091097201ec01b8069003601d45b7920b086a145c1ef8eaa80eb10dc05780b124162b6200dc151015e02c400d80751615024602e8123000a015c0638137010a00d40088103015a076405286ab0cf601fc000811500921994119812709c619441d2806b021a151c8fd83d10406236c0e68151012208fa02bc137010a01740918005018e000403f80b4806b017402b860f0302048c09b8011024e01a40728035055e143403f80ad02062adc3ad8085132e0e5c4de81671fe100d602e80570c1e060409380e5026e00440008687017a00d4169909f213204c401980490742425404b85b10786420c91d86b3043620ec85081870c4100d605e805d00ae183c0c0812701ca04dc000807f010a00d40e78fde824f000410085ab23bd02f602b86090002033405e807b040206343958235031102f602e80570c1e060403480a381b2035c5b24057826e00040bb8057010a07e402b80010d8e055c03d8069097201fc35f866d00ba048c09b80110146060406e8711017a052c06b854d02f21e149058127086e1f9c70e8c031c4905e62a682c329520cc44de87e703ae1f0c73e94431d29052e0a582c316ed052e03f8b66814701fc008850c80af0004363807f026e015c10d4063a01a40443a4816680af05dc00086c702ae01ec03f86bf00ba048c09b801101a6069c0a581090066018c04291f5137e015c0079321088a0374003922f0a1a4fec0da81bd2021015e000806300ae4cf40698011071e028c0f5885d03e9052e000814b0d8d05de0bb80010d8e004409b807f05a6086c06e8f870f6d05de00086c702ae01ec034807f03fe1afc336805d024604dc00882d505a6086c0df818101ba05fc9c0871102ee07ac0fa82370a1208e40bc8b788473075c9298c34846f30b45b383370bd508ae99081c482af0004363807f0283017411540118002041c309805d005e055c0a081530466004411ac07f23bd08ce91685d5075d08c619694208457477c024421d913e031a10cc2190e821c1210cd0270eaa404a0f6d1fb01cd062600086c70d86183c4f341458a5a14ac73a40eb831206fa00fc40f002e007c06781ed004e02b40758145011601ec7528e931d3604c4194813917ea23946fb41ed8842033c5f180cf003e005c20781e5167a0ca401380eb028a04e4045807b1ce6379c73588e51cd907960878113815a04c2067c41503c9007e0478421019e023c20a8017081e3a9c5fa8b4b0ef6007c00481131d26078e033808b0255007e04784151d4e033c5a5831517ea103c017857b1d4a007c6fb86591d25033e0478415019e103c00b800503c63a9c01987a1028a07b2067c421011d02e67538e9301722d2c7528f0725b2033a047c017191e08640f1841b1cea023c3ce8e72811f106c2078005167a023c73580670289023e20d8e75062a2f8c91a87d5229200bc004808f1e890866647841b04cd085e01f8e0301aa)))) (q (q (ReplayFast.packedGroup 6 0x9c06183270c92196c00c87c7036a04cc9c6819700f6049c089407b81ce00c603d8016804f15ec0d4802702e2034c9818329037a068c09981b7015600c44de808502a2124412e8ffd01eb03d47ef40d382e2034c02a8377278e39cc6868e2b1bf22d344bf8f151ae60ac409983231b7901565fb8beb171a015457241a98046005a0cdc0a302cd04160088130817314b43bd8105015e1ff41d880b906ce06a2012d355004900be0178210800300040cd409d80020272036c00100d901be000806e83b300040f0414b8002052a067c001019d075600081e8836300040d841b3800206ca059c001016507160008a1a80bb01740e2402b800200aa0e6c00108450206000808082db00040b6403f800200fa0e3c001052d05c600081708387000414441bf80020ba20dec001113106ee02e88ae8373000432541b780ba077a0dac001057106be00089708357000492041a7800216da0d1c00129c1067e02e8678833b01743df41938002475a0c8c0011c15063e0008666831b0004630418b800238b20c4c0011af106160008eb4830700045e1418180022e7a0bfc00117a105f60008c0c82f300046a74177800238ea0b9c001189d059e02e851682cb0004675415f8002331a0aec0011a41056e0008b8a82af0004597415580022c520a9c00115c505460008220829f0004647411d80023632033c001191e08246a3403180ba10ec033939f0262145c19493030c4a125a00cc05d064e10ec0188027003204742c8819306c50536000814e813b19ac04e414b8cd607ba03fc00100fd029e08380a68287035c0a14149800215fa09bc10702e504d60838148824f00cca6e40638002018a091c00102f904760188538822f009c40c41158c0a0482088c015169104360008e9a81ff00045ba40fd8002329207dc001197103de0008e9281e7000468540f1800237da077c0011ae103ae0008b4a81d3000475340df80023a92061c02712a9028e36781c6813f0004111409180ce11b202fc1070ef1007e19a827280230174083800500be0b2400b8011032200bc00f809128ea027c01d80a30596030c56a805d00be0abc16482cb002e00440838191003e0244a3a802f013e001401d80a301862bac576948301931c4408140c38a56014406180c901be01f40ce86a11975037e6fd88c51b7d03262a686e90faa452490e941718b5030e5ba8b7900a214ac31986e90fb61f747c08b6c8123017c01782c901ca041c002805f0596031c00b83530fea1cdc1a280db000e1a94088405f81420324017805d020e005c0c880e9018602140a981e728ea019c0508005020627dc052833d0e3616741b480db037219b431587790076017c06f8971001602443198351009a056c9b340df80ba019c06f8eeb08ba4d9a02fc00901b2017c06b8adb0a96050c5e38a0d129903a6061810702920292061c05d020e03a43bb8779002e064400280c324120e7407385f5005e464a061c05d020e03a43bb8779002e064405080c3254252ac0f680c281d3036c00b40c9805e0392046c20d05c9022612f825880d3000410b40458002007a014c07702c9007600b8391073a00a4008810706fa17140488045017a47ac00e80c9059601cc044404580520df42e2801701220e741838011020e0114844814d01d101160838045012602347d592b11fd10116014837d0b8a005c048839d060e00ec8ff840f0152004412b84bf1d260ecc1e78b51000a04647168069008903a625f8eb681c742d407d903680ff01fc16640e18a9a035c26280af0a4e09d416b80cb29961cf40fe40b9886e12fc22840b78002326a04dc001017101d67ce80ed1f5101960008e28802701740094021804252bc032406f92e21eac3c24049800201242bd82bb00de02b403a406f85760b0c00080490af6026c39b8ddd0b421e746f0825106862edc69b801700f606446ea835d1bad0126000804900de02b415d807598c21e74632406f8586012439b85a100de094419592270e8601d2037c00105860aec6f0879d1bb901b601385e900da1a1405b404981c201241a0806f02d604c2070c0010e6e01241a0825102f9032e52e82b480df000439b82c3058204743ce8da28093000405680090eaa1d0c024806f0f3a02b45bc840f00ba004c336808f015a327a037c05d0026103c3368b75011e326a024c001055e02b416080e30e9a1d0c3a9804916ea0abc3a987430e9a000405682c101c601243ce8b7880931cdc05680090a9a035c002805d00de2bec0708049194901be00b80eb062603a439c800501d20a3c037808b019503ae1168317015a037439681e31d3d03a602e801301ba1cb493b90bd05060552071cc4f0f3a314a070c20b0569037e06f8fe9201603bc7eb40df81e203f407b8fce81a707543d59140817b05d4074800881770b0c476402380b6008a058c05d0321008e0118200813b108c102904e811f153403b941724161f9c27c92ec810f016c00b4083a4b6067ca334069a53a06da01dc09d00760d4c0348107010501a60418069031600ec000808702c6087a043c069013a00ec1098183014a0272034c03b0002323c04e80690106041c1a98779011e021c08380b10d3e005c89d912101fa03dc83681bb02a902c6083911901fe44c2047c09d007601a4041810706a6000464786990d46023c88d80ff2265023e0008083020e) (q (ReplayFast.packedGroup 6 0xf600180070362071c4a94033800e052457f40018006001c00087ab0f3a38c2017c0030652062c4728139031900ae194832715cd009e00280ad169d002e00b80030382079408180a50bde19b419e800b004e013c024802b021e022c007806b028a018c0c784cd009a3f247de87510e963f2c8648fcd1aea01642ec402b800e000c005810f03ca009c188802f013603dc0868659005500be001800b03ca009c188879d1d2e038432c803c804f000c079879d1a1d003600187ab0f420472005ca7700060034087802700760094017879d02060294388866d006635d400582e304121534777803d801215ec6fd403382da0294081833d063200ca017c0250632003401d810f01d21ba43ea833d020602940b69149005e00ce4e48213038626a447f907d24f23ec2017c0ef035e3dfc0ed8009005715ec0784027804e02b40324027818618c4193800d015a04cc70d81471a91009600381f4801b000c41e8c9f0f3a02da003c737000700340568017000e000c0128c11062a009c23c800d02061c44052833d005e00ac2a5800f00b62dbc78380cb03fa1f543ec8061019a011c42f82c51fda074c4e780b8800f0094003800315c900be01d802b004a001c0018c1115ca020418a810a805700940018bf6804b009c23c800d000e000c2a680d7004a037c7548b4d062a040c38881fd1d2a00bc3ea87db2292200c7718f7f1e8a05841708d7300e200ac01d893f1a1a27241498a1e805f000c013800d000e2d3418a80d70a9a040c38881fd1d2a1ba4739802b801e005a012c027001a035c2a6800300ee505c3f387e50f8621b40128017288600ec058800f0972040c388915f011e106c0c24025801a007633680a4801f022c058400d8262001e0028003001a2fdc0be841b000e009c23c800f03b20ca40998139010a0394023801c801b001c0018005001a05dc01583310322000c01380dd0e22005c0eb808b0309003600680050006048a006c007001a106c013807708f20ca40998139010a039406b801d82523f9a008c329026620f40a881291ff5003600180df000a004471540078066000c002812b000e003406f8bf70023066419481330272015c6b9400d800a00cc09580070006009c23c800f001a07640be8f2106524c0c0b5820f026604e4349804701ca02ec7ef8fe1034e259c124400d801a0ecc002800f004e152c019812b000e103c00184792762035c3f387c3081219b4008868f0026067409080e5024650b4042806d1fd500463368005000600ac0098190801b00cc095800d010e053a006c00d000a00cc0958007041e003c013854b081e0424001847900224ec419887e714761f0c0258087081202d41d88f2103360922008c0330256000c0438bea801f000c4de807703b20d0c0b5400d8cda19c40068033010e04aa006c0030242359a003c003004e081c5e98f450fce1f0c00380871c45001e01380031c56152c0bb835d2886354433681208007005c06d806902421a040018137000e096c0508072800f01a40b18003002e17342e5801102b2001c007939f0019003e034801701b6041c0b180030b9a0104092400d80d204840138479002e036c0b180030b9a3d7c01e81670c7600340534007802e036c034800302c617340978f5f004e11e4990800f014d000e034812f06863d7c050803d0022041c0138479020a00cc14e812b00aa00bc001929b027e0424019802708f2028c234811b00b9000e01e801700d20484082810700f200bc00880a1053a0154019812b02c6036c02f80030b9e001c08c807f0039001e0838105002e036c034805f00060abc0138025007a12fc090807916de00bc00880a1053a0154097871101c6001c34c818d038a4b7c11383c08007041c019812b00d20a740848121068600f4008802708f2010c0c781dd000606b444f811e80f30a74084834302c6036c0508107022a0dc404884730b9e10fc05f811b0372063a039c011059901a60178011013e02840398025010a073c07a4025804a01a40138479018247ec0554069802202840398027020e01a40b18085013e42240a18ffc80d300440508073004e11e401281070b0a0e04034809f039e3ff2034c0250b0e00f401384790b0a464c00683bb001e06cc00b8011020e05041c8939f020e00440a081210142009c23c81930262059c9908115026a4dcc2394025820a00940b1801701b602840088107053a00bc02a90a92166175c2d280e70b8a172430090b52172223c3bf86991196124a02ac02708f201a2012c085020e005c06d80e7014200f4008802708f200bc098802500aa3fa4034ca5501ae036410a806880ab002c3c287a5035d00f609e8016804f009c00880f8804f009c004807b01f602345fb808d000a00f40c381a900a900f6046800515ca3044068808d00f22e845c6821302f600f418c892b009623543ed80170fba008c0d2803a81a3106c08980d2811b044c0688c9d083601dc002808d15ce348c069c71901a502360898c9d000a049c5ae808d066a0c72093c41b000a01dc8b0814881a3044c06881a900760d747548633000a011401d824b0a85034609383190226327461e93111392084c00b804b01a2008c0e141138226049e2bd8c6282272ddc64e869726c601dc2a787e70f864564069c1a9007501ee0918027815a05d4013817d005615ec0c840278352) (ReplayFast.packedGroup 5 0x4c419d802d2402526400b800f018a008ca6780b1001241541a989d9012601d493e925b02de020c41e813b0296004e00d89d2801b0024000810f029e007c33680368013003400e8013004a00ec006800b0836005c0648008804b0794000401f8002002c03b854f10aa510c16b88590fd644f2009c0010016014403e868b0d42219a006c1c1000100160118014800300040028001015a00ca004c00b0162008c25c808f0011000600081310006001c3ce87ab0016106c03b854f001a004c6f093630fce1f0c00b802b00760d748ac8d530cda06fa009c003001615ec06e8013002a1c4433684c5011d0036194813900060ca43d5800b001a20f400f8cd902661fa469b401f9e421b6c001800b26c61f943e0841b0092005c01180b1002a12e4389808f0d1e1d62006c00306521eac00f800d002d007e0058dd502660d7469b400d800e3c84006870101160b3c0018f21001a1c0400593630fca207419487ab00ee05ac09986930342113c10c400d8006002c9b183351e421b6c19487ab0a9e04cc00680671c3a4f1c3e7801e801b000c3f287c10fce1f0c3d5800b0836012403b854f07660d748ac819d1a961a3c38884cb0eb100060068157004e06340059363002e1f9c3e187cb00ee153c000832926063c840128133019e053c0bc944313ea06ec33681650e221b3449c835906c605cc00a9227005d000600380030092009c059800b26c61f9400b881d0fce1f0c3e580770a9e00ac067803b0766510c0ce866d0e2206fc1ac828102f205cc0e4940b0096047c85f80a9003e0002015c0030046003c00a88e50001009e001800b00ee15ec1a080dd002600540b587110cda1314047920b002e011421b800f00010096011800f005e0052006c0030092002c19893b10f4245244158ef9001a0634012800300164ec43f387c300ee153c2bd8341002600540b5866d055a0574a2180a928fe053a012c03d005604e2006c00300920cc400593b1229220ac77c800d007a00ac099816902a9003600180d500920cc400593b1229220ac77c87e5103a1e840b4802502ba00341e0812f044e0ff2012c00302d20124198800b276245244158ef900ee153c19493031e4204cc2e1815f0cbe04b432480cf07660674388883906b200540b988e5244e0622005c00b004e0014012816b06820d0c020818d00ca05a407740418006001c0058027000a00940b5834306820cac02487ab1bae1e146a480d503b608243f387e50f961f4402080451c36026402580530492339c054840b0202044400c81948083000c0058027000a00940b583411bae005c011800f119a0442013c00301d61eac3ce80271655))) (q (ReplayFast.packedGroup 4 0x6bc007c0850062000c98180491ffa402c0a881ad01120922006c323026604e423c803f01ca01140d780851fce04a47f44009801204c2005c00300020ca43d5816b027204cc0c6832b1e3e072a004c007000a3c84981935d0f7606ac49c819f029900160008003000a00245b784cb000220f4194813302a205ac0bf8b7f041a0754349878500223ff2004c001000a070456e400580061eac00081c102a6000400182c3107a0ca40b59303027204cc19586310f56056c0c081831df20744417804b0fa209240548017135a0012000c001021e04c400480170016016c0a7801d003d002e00180170002043c005807700920034007900902620d4c75581e30002043c005807702620d2477e801b1faa00840b6821c801f000c0068049002e0024000810f001601dc0228097012a008c0078131002600947fc802705563f440728fed0399009e000810f0016031c12f92e9005202f2012c001021e04c4005807706960d4c77a801b1fa600d4010401b8012000405780fc80273e341a981f8801b005c000810f240252640068023001e533c06281310036025c04a8013004a45ec05240259f4603b47cc4013800e0214000810f02620cec01692012932005c00780c50162002493e925b02de020c41e82130276004c04e401b800e0214000810f001a) (q (ReplayFast.packedGroup 3 0x2456e800b065205fc002801701160124913816b027204cc5e68693059e2e4c3c286710432045c807400b800e048a004c0030f56001c0018001058600140e0815303b2489c9818f21065205ac09c813302e618c436d832b031a3c7c0c0830300160d1c11480a9105620b412487611002012c4d98865002a00640ad4005800e00040ec8003000204c40048323001a2dbc0bf84cb02662e4c104800500060c8c099806f001d00160008003001a00241918133172604e40028bcb16de148c0bf81750072039421b8bcd00de02142a586711dda3ba4121400d8002000c00287ab02620024191813316de3c7c265800d002a) (ReplayFast.packedGroup 0 0x14056800100062de43ce80fe800b001c00080030382)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35594 : (runProg 6 (evenMask 217) (s35594,get4 s35594 0) p35594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h4 h8 h12 h64 h72 h76 h79 h80 h84 h103 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u3 := (R u12 (R u8 (R u4 Z146 4) 8) 12)
  have u2 := (R u12 (R u8 (R u4 Z152 4) 8) 12)
  have u20 := (R u12 (R u8 (R u4 Z158 4) 8) 12)
  have u36 := (R u12 (R u8 (R u4 Z159 4) 8) 12)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35594 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3528,Z7113,(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1203,(R Z4484 u103 103),Z1203,Z1203⟩,⟨Z1996,(R Z5296 u79 79),Z1996,Z1996⟩,⟨(R (R Z2652 u20 20) u36 36),Z5693,(R (R Z2652 u20 20) u36 36),(R (R Z2652 u20 20) u36 36)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3760,Z7328,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1384,(R Z4627 u103 103),Z1384,Z1384⟩,⟨Z2199,(R (R (R Z5378 u20 20) u36 36) u84 84),Z2199,Z2199⟩,⟨(R u127 Z2828 127),Z5803,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4179,Z7664,(R (R u12 Z588 12) u16 16)⟩,⟨Z1500,(R Z5092 u36 36),Z1500,Z1500⟩,⟨(R u45 Z2312 45),Z5477,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2991,Z6142,Z2991,Z2991⟩⟩,⟨⟨(R u93 Z1082 93),Z4314,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1788 u3 3) u36 36),(R (R Z5212 u36 36) u79 79),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R u49 Z2502 49),Z5573,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u64 Z3171 64),Z6614,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3579,Z7150,(R u65 Z66 65)⟩,⟨(R Z1251 u72 72),(R Z4522 u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u8 Z2046 8),(R (R Z5321 u20 20) u84 84),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u49 Z2682 49),Z5721,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3825,Z7349,(R u65 Z446 65)⟩,⟨Z1406,Z4660,Z1406,Z1406⟩,⟨Z2230,(R (R Z5397 u20 20) u84 84),Z2230,Z2230⟩,⟨(R u64 Z2855 64),(R Z5829 u103 103),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4210 u79 79),Z7718,(R u80 Z712 80)⟩,⟨(R u93 Z1532 93),Z5129,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),Z5504,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u127 Z3030 127),Z6246,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z1128,Z4360,Z1128,Z1128⟩,⟨Z1858,(R Z5232 u79 79),Z1858,Z1858⟩,⟨(R u113 Z2520 113),Z5605,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u64 Z3277 64),Z6919,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3642,Z7216,(R u65 Z226 65)⟩,⟨Z1322,Z4548,Z1322,Z1322⟩,⟨(R u109 Z2121 109),(R (R Z5340 u20 20) u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2762,(R (R Z5753 u36 36) u103 103),Z2762,Z2762⟩⟩,⟨⟨Z505,Z3876,Z7504,Z505⟩,⟨(R u12 Z1429 12),Z4704,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2248,Z5420,Z2248,Z2248⟩,⟨(R Z2888 u128 128),Z5857,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4240 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5159,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2365 109),Z5529,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3058 64),Z6406,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z1149,Z4399,Z1149,Z1149⟩,⟨Z1928,(R Z5253 u79 79),Z1928,Z1928⟩,⟨(R u113 Z2552 113),Z5632,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3333,Z7009,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z292,Z3712,Z7265,Z292⟩,⟨Z1350,(R Z4592 u103 103),Z1350,Z1350⟩,⟨Z2175,(R (R Z5359 u20 20) u84 84),Z2175,Z2175⟩,⟨Z2781,(R Z5779 u36 36),Z2781,Z2781⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4146,Z7584,(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1474 29),(R Z5067 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2285,Z5450,Z2285,Z2285⟩,⟨Z2962,Z6074,Z2962,Z2962⟩⟩,⟨⟨Z934,(R (R (R Z4274 u20 20) u36 36) u84 84),Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5194 u20 20) u79 79) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2457 u16 16),(R Z5549 u36 36),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3086,Z6514,Z3086,Z3086⟩⟩,⟨⟨Z1180,(R Z4439 u103 103),Z1180,Z1180⟩,⟨Z1962,(R (R Z5275 u36 36) u79 79),Z1962,Z1962⟩,⟨(R u49 Z2589 49),Z5661,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3460,Z7057,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3542,Z7120,(R u65 Z22 65)⟩,⟨(R u8 Z1211 8),Z4491,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2001,(R Z5304 u79 79),Z2001,Z2001⟩,⟨Z2660,Z5700,Z2660,Z2660⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3773,Z7336,(R (R Z352 u79 79) u103 103)⟩,⟨Z1390,(R Z4635 u103 103),Z1390,Z1390⟩,⟨Z2212,(R (R Z5383 u20 20) u84 84),Z2212,Z2212⟩,⟨Z2841,Z5809,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4184,Z7674,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),Z5099,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2317 109),(R Z5483 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2995,Z6170,Z2995,Z2995⟩⟩,⟨⟨Z1101,(R Z4331 u36 36),Z1101,Z1101⟩,⟨(R Z1812 u103 103),(R Z5217 u79 79),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2508 113),Z5579,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3206 u125 125) u128 128),Z6678,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,Z7160,(R u65 Z70 65)⟩,⟨(R u29 Z1255 29),Z4527,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2070,(R (R Z5325 u20 20) u84 84),Z2070,Z2070⟩,⟨(R u113 Z2719 113),(R Z5728 u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,Z3850,Z7363,Z459⟩,⟨Z1410,Z4678,Z1410,Z1410⟩,⟨Z2234,(R (R Z5401 u20 20) u84 84),Z2234,Z2234⟩,⟨Z2863,(R Z5835 u103 103),Z2863,Z2863⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4216 u36 36) u79 79),Z7734,(R Z747 u16 16)⟩,⟨(R u93 Z1536 93),Z5136,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2337 45),Z5512,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3035,Z6266,Z3035,Z3035⟩⟩,⟨⟨Z1134,Z4371,Z1134,Z1134⟩,⟨(R Z1867 u68 68),(R Z5238 u79 79),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2524 49),(R Z5617 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u64 Z3281 64),Z6924,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨Z244,Z3671,Z7230,Z244⟩,⟨Z1330,(R (R Z4559 u36 36) u103 103),Z1330,Z1330⟩,⟨Z2150,(R (R Z5345 u20 20) u84 84),Z2150,Z2150⟩,⟨Z2769,(R (R Z5763 u36 36) u103 103),Z2769,Z2769⟩⟩,⟨⟨(R Z509 u76 76),Z3887,Z7531,(R Z509 u76 76)⟩,⟨Z1446,Z4714,Z1446,Z1446⟩,⟨(R u12 Z2255 12),Z5428,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2893,Z5866,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4246 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1638 80),(R Z5166 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2386 45),(R Z5534 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3063 64),Z6454,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z1155,Z4410,Z1155,Z1155⟩,⟨Z1940,(R (R Z5258 u36 36) u79 79),Z1940,Z1940⟩,⟨(R u113 Z2556 113),Z5639,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3393,Z7017,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3718,Z7275,(R Z296 u72 72)⟩,⟨Z1356,Z4603,Z1356,Z1356⟩,⟨Z2180,(R (R Z5364 u20 20) u84 84),Z2180,Z2180⟩,⟨Z2785,(R Z5786 u36 36),Z2785,Z2785⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4152 u36 36),Z7598,(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1483 29),(R (R Z5074 u20 20) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2293 u76 76),Z5458,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2976,Z6105,Z2976,Z2976⟩⟩,⟨⟨(R Z962 u3 3),(R (R (R Z4284 u20 20) u84 84) u103 103),(R Z962 u3 3),(R Z962 u3 3)⟩,⟨(R (R Z1735 u2 2) u36 36),(R (R (R (R Z5198 u20 20) u36 36) u79 79) u84 84),(R (R Z1735 u2 2) u36 36),(R (R Z1735 u2 2) u36 36)⟩,⟨Z2472,Z5557,Z2472,Z2472⟩,⟨Z3093,Z6538,Z3093,Z3093⟩⟩,⟨⟨Z1186,Z4451,Z1186,Z1186⟩,⟨Z1968,(R Z5281 u79 79),Z1968,Z1968⟩,⟨(R u113 Z2603 113),Z5673,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3465,Z7061,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,Z7125,(R u65 Z26 65)⟩,⟨(R Z1223 u20 20),Z4499,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2032,(R Z5310 u79 79),Z2032,Z2032⟩,⟨Z2668,(R (R Z5709 u36 36) u103 103),Z2668,Z2668⟩⟩,⟨⟨(R u8 Z363 8),Z3797,Z7340,(R u8 Z363 8)⟩,⟨Z1394,(R Z4642 u103 103),Z1394,Z1394⟩,⟨Z2218,(R (R Z5387 u20 20) u84 84),Z2218,Z2218⟩,⟨Z2846,(R Z5817 u103 103),Z2846,Z2846⟩⟩,⟨⟨(R Z692 u16 16),(R Z4195 u79 79),Z7698,(R Z692 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5107 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),Z5488,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,Z6194,Z2999,Z2999⟩⟩,⟨⟨Z1111,(R Z4338 u103 103),Z1111,Z1111⟩,⟨Z1845,(R Z5223 u79 79),Z1845,Z1845⟩,⟨(R u113 Z2512 113),Z5587,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u127 Z3254 127),Z6893,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,Z7180,(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),Z4538,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5331 u20 20) u84 84),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2734,Z5736,Z2734,Z2734⟩⟩,⟨⟨(R u12 Z475 12),Z3858,Z7374,(R u12 Z475 12)⟩,⟨Z1414,Z4684,Z1414,Z1414⟩,⟨Z2238,(R (R Z5406 u20 20) u84 84),Z2238,Z2238⟩,⟨Z2872,Z5844,Z2872,Z2872⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z4224 u79 79) u103 103),Z7797,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1556 29),Z5145,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2357 109),Z5517,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u127 Z3043 127),Z6282,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z1140,(R Z4383 u36 36),Z1140,Z1140⟩,⟨Z1871,(R Z5243 u79 79),Z1871,Z1871⟩,⟨(R u49 Z2528 49),Z5621,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u64 (R Z3285 u63 63) 64),Z6974,(R u64 (R Z3285 u63 63) 64),(R u64 (R Z3285 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u8 Z262 8),Z3679,Z7238,(R u8 Z262 8)⟩,⟨Z1341,(R Z4575 u36 36),Z1341,Z1341⟩,⟨Z2158,(R (R Z5349 u20 20) u84 84),Z2158,Z2158⟩,⟨Z2773,(R Z5768 u36 36),Z2773,Z2773⟩⟩,⟨⟨(R u12 Z515 12),(R Z4123 u79 79),Z7540,(R u12 Z515 12)⟩,⟨(R (R Z1463 u76 76) u84 84),Z4723,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2270,Z5437,Z2270,Z2270⟩,⟨(R u113 Z2928 113),Z6034,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z907 u2 2) u20 20),(R (R Z4256 u20 20) u84 84),(R (R Z907 u2 2) u20 20),(R (R Z907 u2 2) u20 20)⟩,⟨(R u80 Z1646 80),Z5174,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2409 109),Z5539,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3069 64),Z6470,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z1167,Z4422,Z1167,Z1167⟩,⟨Z1948,(R Z5264 u79 79),Z1948,Z1948⟩,⟨Z2575,Z5647,Z2575,Z2575⟩,⟨Z3434,Z7041,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z300,Z3733,Z7308,Z300⟩,⟨Z1360,Z4608,Z1360,Z1360⟩,⟨Z2185,(R (R Z5369 u20 20) u84 84),Z2185,Z2185⟩,⟨Z2797,(R Z5792 u103 103),Z2797,Z2797⟩⟩,⟨⟨(R u12 Z569 12),(R Z4159 u103 103),Z7640,(R u12 Z569 12)⟩,⟨(R u93 Z1487 93),(R (R (R Z5078 u20 20) u36 36) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),(R (R Z5465 u36 36) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2983,Z6118,Z2983,Z2983⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4296 u20 20) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1752,(R (R (R Z5202 u20 20) u79 79) u84 84),Z1752,Z1752⟩,⟨(R Z2482 u128 128),(R Z5562 u103 103),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3100 u128 128),Z6554,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1193,Z4462,Z1193,Z1193⟩,⟨Z1973,(R (R Z5286 u79 79) u103 103),Z1973,Z1973⟩,⟨(R u113 Z2613 113),Z5678,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3495,Z7065,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3572,Z7145,(R u65 Z30 65)⟩,⟨Z1242,Z4507,Z1242,Z1242⟩,⟨(R u8 Z2039 8),(R (R (R Z5317 u20 20) u36 36) u84 84),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2677 u84 84),(R Z5715 u36 36),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3813,Z7345,(R (R u8 Z377 8) u16 16)⟩,⟨Z1401,Z4652,Z1401,Z1401⟩,⟨Z2223,(R (R (R Z5392 u20 20) u84 84) u103 103),Z2223,Z2223⟩,⟨(R u64 Z2851 64),(R Z5823 u103 103),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4202 u79 79),Z7706,(R u80 Z708 80)⟩,⟨(R u93 Z1528 93),(R Z5117 u36 36),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,Z5496,Z2329,Z2329⟩,⟨Z3023,Z6210,Z3023,Z3023⟩⟩,⟨⟨Z1122,Z4351,Z1122,Z1122⟩,⟨Z1850,(R Z5228 u79 79),Z1850,Z1850⟩,⟨(R u113 Z2516 113),(R Z5598 u36 36),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6905,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3633,Z7185,(R Z139 u68 68)⟩,⟨Z1307,Z4543,Z1307,Z1307⟩,⟨(R u45 Z2089 45),(R (R Z5335 u20 20) u84 84),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2754,Z5745,Z2754,Z2754⟩⟩,⟨⟨Z495,Z3868,Z7380,Z495⟩,⟨Z1420,Z4695,Z1420,Z1420⟩,⟨Z2242,(R (R Z5412 u20 20) u84 84),Z2242,Z2242⟩,⟨Z2879,Z5850,Z2879,Z2879⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z4231 u79 79),Z7804,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1580 93),(R Z5151 u36 36),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2361 109),Z5523,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3053 64),Z6362,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z1145,(R Z4391 u103 103),Z1145,Z1145⟩,⟨(R u109 Z1917 109),(R (R Z5248 u36 36) u79 79),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2532 49),(R Z5627 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3319,Z6985,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z282,Z3688,Z7245,Z282⟩,⟨Z1346,(R Z4583 u36 36),Z1346,Z1346⟩,⟨Z2165,(R (R Z5354 u20 20) u84 84),Z2165,Z2165⟩,⟨Z2777,(R Z5772 u36 36),Z2777,Z2777⟩⟩,⟨⟨(R u12 Z522 12),Z4135,Z7544,(R u12 Z522 12)⟩,⟨(R u29 Z1469 29),(R Z5060 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2276,Z5443,Z2276,Z2276⟩,⟨(R Z2942 u125 125),Z6054,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4266 u20 20) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5187,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u64 Z2441 64),(R Z5544 u36 36),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3076,Z6486,Z3076,Z3076⟩⟩,⟨⟨Z1175,(R Z4431 u36 36),Z1175,Z1175⟩,⟨Z1954,(R (R (R Z5269 u36 36) u79 79) u103 103),Z1954,Z1954⟩,⟨(R u49 Z2579 49),Z5656,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3454,Z7050,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3741,Z7318,(R u8 Z310 8)⟩,⟨Z1370,(R Z4622 u103 103),Z1370,Z1370⟩,⟨Z2189,(R (R (R (R Z5374 u20 20) u36 36) u84 84) u103 103),Z2189,Z2189⟩,⟨Z2817,Z5797,Z2817,Z2817⟩⟩,⟨⟨(R u12 (R u4 Z579 4) 12),Z4167,Z7660,(R u12 (R u4 Z579 4) 12)⟩,⟨(R u93 Z1493 93),(R (R Z5083 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),(R Z5473 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2987,Z6134,Z2987,Z2987⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4304 u20 20) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1761,(R (R (R Z5206 u20 20) u79 79) u84 84),Z1761,Z1761⟩,⟨(R u49 Z2493 49),Z5568,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3104 u128 128),Z6582,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1198,(R Z4475 u36 36),Z1198,Z1198⟩,⟨Z1978,(R (R Z5290 u79 79) u103 103),Z1978,Z1978⟩,⟨(R u113 Z2617 113),(R Z5684 u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3501,Z7107,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3531,Z7114,(R u65 Z19 65)⟩,⟨(R u8 Z1204 8),Z4486,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1998,(R Z5298 u79 79),Z1998,Z1998⟩,⟨(R (R Z2653 u20 20) u36 36),Z5694,(R (R Z2653 u20 20) u36 36),(R (R Z2653 u20 20) u36 36)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3761,Z7332,(R (R Z349 u72 72) u103 103)⟩,⟨Z1385,(R Z4628 u103 103),Z1385,Z1385⟩,⟨Z2209,(R (R (R Z5379 u20 20) u36 36) u84 84),Z2209,Z2209⟩,⟨(R u127 Z2831 127),Z5804,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z618,Z4180,Z7668,Z618⟩,⟨(R u29 Z1501 29),Z5093,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),Z5478,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2992,Z6146,Z2992,Z2992⟩⟩,⟨⟨(R u93 Z1083 93),Z4316,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1789 u3 3) u36 36),(R Z5213 u79 79),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R u49 Z2505 49),Z5574,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3183,Z6634,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,Z7152,(R u65 Z67 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4523 u103 103),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u8 Z2050 8),(R (R Z5322 u20 20) u84 84),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u113 Z2708 113),Z5722,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3826,Z7351,(R u65 Z447 65)⟩,⟨Z1407,Z4663,Z1407,Z1407⟩,⟨Z2231,(R (R Z5398 u20 20) u84 84),Z2231,Z2231⟩,⟨(R u64 Z2857 64),(R Z5830 u103 103),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z722,(R Z4211 u79 79),Z7719,Z722⟩,⟨(R u93 Z1533 93),(R Z5130 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),Z5506,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u127 Z3031 127),Z6247,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z1131,Z4362,Z1131,Z1131⟩,⟨Z1861,(R Z5233 u79 79),Z1861,Z1861⟩,⟨(R u113 Z2521 113),Z5606,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 Z3278 64),Z6920,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3644,Z7220,(R u65 Z227 65)⟩,⟨Z1327,(R Z4555 u36 36),Z1327,Z1327⟩,⟨(R u109 Z2122 109),(R (R Z5341 u20 20) u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2763,(R Z5758 u36 36),Z2763,Z2763⟩⟩,⟨⟨(R Z506 u76 76),Z3877,Z7514,(R Z506 u76 76)⟩,⟨(R u12 Z1432 12),Z4710,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u12 Z2249 12),(R Z5421 u36 36),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2890 u128 128),Z5860,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4242 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5160,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2382,Z5530,Z2382,Z2382⟩,⟨(R u64 Z3059 64),Z6418,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z1151,Z4403,Z1151,Z1151⟩,⟨Z1936,(R Z5254 u79 79),Z1936,Z1936⟩,⟨(R u113 Z2553 113),Z5633,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3335,Z7010,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z293,Z3713,Z7269,Z293⟩,⟨Z1353,Z4594,Z1353,Z1353⟩,⟨Z2176,(R (R Z5360 u20 20) u84 84),Z2176,Z2176⟩,⟨Z2782,(R Z5780 u36 36),Z2782,Z2782⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4147,Z7585,(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1476 29),(R Z5069 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2290 u76 76),Z5451,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2965,Z6078,Z2965,Z2965⟩⟩,⟨⟨Z936,(R (R (R Z4276 u20 20) u36 36) u84 84),Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5195 u20 20) u79 79) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2466,Z5552,Z2466,Z2466⟩,⟨Z3087,Z6522,Z3087,Z3087⟩⟩,⟨⟨Z1181,Z4442,Z1181,Z1181⟩,⟨Z1963,(R (R Z5277 u79 79) u103 103),Z1963,Z1963⟩,⟨(R u49 Z2590 49),(R Z5666 u36 36),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3462,Z7058,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,Z7121,(R u65 Z23 65)⟩,⟨(R u8 Z1215 8),Z4492,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2002,(R Z5305 u79 79),Z2002,Z2002⟩,⟨Z2662,Z5702,Z2662,Z2662⟩⟩,⟨⟨(R u8 (R u4 Z354 4) 8),Z3793,Z7337,(R u8 (R u4 Z354 4) 8)⟩,⟨Z1391,(R Z4636 u103 103),Z1391,Z1391⟩,⟨Z2213,(R (R Z5384 u20 20) u84 84),Z2213,Z2213⟩,⟨(R u64 Z2842 64),Z5811,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4190 u20 20) u79 79) u84 84),Z7688,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z5102,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),(R Z5484 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2996,Z6182,Z2996,Z2996⟩⟩,⟨⟨Z1105,(R Z4332 u36 36),Z1105,Z1105⟩,⟨(R Z1814 u103 103),(R Z5218 u79 79),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2509 113),Z5581,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3207 u125 125) u128 128),Z6885,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,Z7161,(R u65 Z71 65)⟩,⟨Z1278,Z4530,Z1278,Z1278⟩,⟨Z2073,(R (R Z5328 u20 20) u84 84),Z2073,Z2073⟩,⟨(R u113 Z2720 113),(R Z5729 u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z463 12),Z3854,Z7366,(R u12 Z463 12)⟩,⟨Z1411,Z4679,Z1411,Z1411⟩,⟨Z2235,(R (R Z5403 u20 20) u84 84),Z2235,Z2235⟩,⟨Z2867,Z5838,Z2867,Z2867⟩⟩,⟨⟨(R Z748 u16 16),(R Z4219 u79 79),Z7739,(R Z748 u16 16)⟩,⟨Z1553,(R Z5140 u103 103),Z1553,Z1553⟩,⟨(R u45 Z2338 45),(R Z5513 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u127 Z3037 127),Z6267,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z1135,Z4374,Z1135,Z1135⟩,⟨(R Z1868 u68 68),(R (R Z5239 u79 79) u103 103),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u49 Z2525 49),Z5618,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u64 Z3282 64),Z6925,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨Z247,Z3672,Z7231,Z247⟩,⟨Z1335,(R (R Z4560 u36 36) u103 103),Z1335,Z1335⟩,⟨Z2151,(R (R Z5346 u20 20) u84 84),Z2151,Z2151⟩,⟨Z2770,(R (R Z5764 u36 36) u103 103),Z2770,Z2770⟩⟩,⟨⟨(R Z511 u76 76),Z3889,Z7532,(R Z511 u76 76)⟩,⟨Z1452,Z4715,Z1452,Z1452⟩,⟨(R u12 Z2258 12),Z5434,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u49 Z2895 49),Z5869,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z883,(R Z4247 u79 79),Z883,Z883⟩,⟨(R u80 Z1640 80),(R Z5168 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2393 45),Z5535,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3064 64),Z6458,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z1157,Z4411,Z1157,Z1157⟩,⟨Z1943,(R Z5259 u79 79),Z1943,Z1943⟩,⟨(R u113 Z2557 113),Z5640,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3395,Z7022,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z297 u72 72),Z3719,Z7276,(R Z297 u72 72)⟩,⟨Z1357,Z4604,Z1357,Z1357⟩,⟨Z2182,(R (R (R Z5365 u20 20) u84 84) u103 103),Z2182,Z2182⟩,⟨Z2786,(R Z5789 u103 103),Z2786,Z2786⟩⟩,⟨⟨(R Z564 u79 79),Z4155,Z7605,(R Z564 u79 79)⟩,⟨(R u93 Z1484 93),(R (R Z5075 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2294 u76 76),Z5460,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2978,Z6106,Z2978,Z2978⟩⟩,⟨⟨Z979,(R (R Z4286 u20 20) u84 84),Z979,Z979⟩,⟨(R (R Z1736 u2 2) u36 36),(R (R (R Z5199 u20 20) u79 79) u84 84),(R (R Z1736 u2 2) u36 36),(R (R Z1736 u2 2) u36 36)⟩,⟨(R u80 Z2474 80),(R Z5559 u103 103),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3094,Z6542,Z3094,Z3094⟩⟩,⟨⟨Z1187,Z4454,Z1187,Z1187⟩,⟨Z1969,(R Z5282 u79 79),Z1969,Z1969⟩,⟨(R u113 Z2604 113),Z5674,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3467,Z7062,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,Z7126,(R u65 Z27 65)⟩,⟨Z1229,Z4502,Z1229,Z1229⟩,⟨Z2033,(R (R Z5313 u20 20) u84 84),Z2033,Z2033⟩,⟨Z2671,(R Z5710 u36 36),Z2671,Z2671⟩⟩,⟨⟨(R u8 (R u4 Z365 4) 8),Z3799,Z7341,(R u8 (R u4 Z365 4) 8)⟩,⟨Z1395,(R Z4643 u103 103),Z1395,Z1395⟩,⟨Z2219,(R (R Z5388 u20 20) u84 84),Z2219,Z2219⟩,⟨Z2847,(R Z5819 u103 103),Z2847,Z2847⟩⟩,⟨⟨(R Z693 u16 16),(R Z4196 u79 79),Z7701,(R Z693 u16 16)⟩,⟨(R u29 Z1509 29),Z5109,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2324 109),Z5490,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3009,Z6198,Z3009,Z3009⟩⟩,⟨⟨Z1114,(R Z4340 u103 103),Z1114,Z1114⟩,⟨Z1846,(R Z5224 u79 79),Z1846,Z1846⟩,⟨(R u113 Z2513 113),Z5589,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6894,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,Z7181,(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),Z4539,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R (R Z5332 u20 20) u84 84) u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2748,Z5739,Z2748,Z2748⟩⟩,⟨⟨Z478,Z3860,Z7377,Z478⟩,⟨(R u12 Z1416 12),Z4687,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2239,(R (R Z5408 u20 20) u84 84),Z2239,Z2239⟩,⟨Z2873,Z5845,Z2873,Z2873⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4226 u79 79),Z7798,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1564 29),Z5146,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2358 109),Z5518,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u127 Z3044 127),Z6350,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z1142,(R Z4384 u36 36),Z1142,Z1142⟩,⟨(R u45 Z1873 45),(R Z5244 u79 79),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2529 49),Z5623,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u64 (R Z3286 u63 63) 64),Z6975,(R u64 (R Z3286 u63 63) 64),(R u64 (R Z3286 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u8 Z263 8),Z3680,Z7239,(R u8 Z263 8)⟩,⟨Z1343,(R Z4576 u36 36),Z1343,Z1343⟩,⟨Z2159,(R (R Z5350 u20 20) u84 84),Z2159,Z2159⟩,⟨Z2774,(R Z5769 u36 36),Z2774,Z2774⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4126 u20 20) u84 84),Z7541,(R u12 Z516 12)⟩,⟨(R (R Z1464 u76 76) u84 84),Z4724,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2271,Z5439,Z2271,Z2271⟩,⟨(R u113 Z2933 113),Z6038,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z908 u2 2),(R (R Z4258 u20 20) u84 84),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u80 Z1649 80),Z5175,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z5540,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨(R u64 Z3070 64),Z6474,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z1169,Z4423,Z1169,Z1169⟩,⟨Z1949,(R Z5265 u79 79),Z1949,Z1949⟩,⟨(R u49 Z2576 49),Z5650,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3437,Z7042,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u8 Z303 8),Z3735,Z7311,(R u8 Z303 8)⟩,⟨Z1362,Z4611,Z1362,Z1362⟩,⟨Z2186,(R (R Z5370 u20 20) u84 84),Z2186,Z2186⟩,⟨(R Z2809 u63 63),(R Z5793 u103 103),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u12 (R u4 Z573 4) 12),Z4162,Z7644,(R u12 (R u4 Z573 4) 12)⟩,⟨(R u93 Z1489 93),(R (R Z5079 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2300 45),(R Z5467 u36 36),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2984,Z6122,Z2984,Z2984⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4298 u20 20) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1755,(R (R (R Z5203 u20 20) u79 79) u84 84),Z1755,Z1755⟩,⟨(R u49 Z2490 49),(R Z5563 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3101 u128 128),Z6570,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1195,Z4470,Z1195,Z1195⟩,⟨Z1974,(R (R Z5287 u79 79) u103 103),Z1974,Z1974⟩,⟨(R u113 Z2614 113),(R Z5681 u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3496,Z7083,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3574,Z7146,(R u65 Z31 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4515 u36 36),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u8 Z2040 8),(R (R Z5318 u20 20) u84 84),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R Z2678 u84 84),(R Z5717 u103 103),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3818,Z7346,(R u65 Z434 65)⟩,⟨Z1402,Z4655,Z1402,Z1402⟩,⟨Z2224,(R (R (R Z5393 u20 20) u84 84) u103 103),Z2224,Z2224⟩,⟨Z2852,(R Z5824 u103 103),Z2852,Z2852⟩⟩,⟨⟨(R u80 Z709 80),(R Z4203 u79 79),Z7707,(R u80 Z709 80)⟩,⟨(R u93 Z1529 93),Z5118,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2330 45),Z5499,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u127 Z3026 127),Z6214,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z1124,Z4355,Z1124,Z1124⟩,⟨Z1852,(R Z5229 u79 79),Z1852,Z1852⟩,⟨(R u113 Z2517 113),Z5599,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6906,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z194,Z3635,Z7204,Z194⟩,⟨Z1309,Z4544,Z1309,Z1309⟩,⟨(R u109 Z2110 109),(R (R Z5336 u20 20) u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2755,Z5747,Z2755,Z2755⟩⟩,⟨⟨Z502,Z3873,Z7383,Z502⟩,⟨(R u12 Z1423 12),Z4696,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2243,(R (R Z5413 u20 20) u84 84),Z2243,Z2243⟩,⟨Z2882,Z5853,Z2882,Z2882⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4235 u79 79),Z7818,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1581 93),(R Z5155 u36 36),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2362 109),(R Z5524 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3054,Z6370,Z3054,Z3054⟩⟩,⟨⟨Z1146,Z4394,Z1146,Z1146⟩,⟨(R Z1920 u103 103),(R Z5249 u79 79),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2549 113),(R Z5628 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3320,Z6986,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z283,Z3707,Z7246,Z283⟩,⟨Z1347,(R Z4584 u36 36),Z1347,Z1347⟩,⟨Z2171,(R (R (R Z5355 u20 20) u84 84) u103 103),Z2171,Z2171⟩,⟨Z2778,(R Z5775 u36 36),Z2778,Z2778⟩⟩,⟨⟨Z531,Z4138,Z7550,Z531⟩,⟨(R u29 Z1470 29),(R Z5061 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2279,Z5445,Z2279,Z2279⟩,⟨Z2946,Z6062,Z2946,Z2946⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4268 u20 20) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5188,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u64 Z2447 64),(R Z5545 u36 36),(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3080,Z6494,Z3080,Z3080⟩⟩,⟨⟨Z1177,Z4434,Z1177,Z1177⟩,⟨Z1956,(R (R Z5270 u36 36) u79 79),Z1956,Z1956⟩,⟨(R u49 Z2586 49),Z5657,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3455,Z7054,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z314,Z3756,Z7323,Z314⟩,⟨Z1380,(R Z4623 u103 103),Z1380,Z1380⟩,⟨Z2191,(R (R (R Z5375 u20 20) u36 36) u84 84),Z2191,Z2191⟩,⟨(R u127 Z2818 127),Z5798,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u12 (R u4 Z580 4) 12),Z4171,Z7661,(R u12 (R u4 Z580 4) 12)⟩,⟨(R u93 Z1494 93),(R (R Z5084 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2307 45),Z5474,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2988,Z6137,Z2988,Z2988⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4306 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,(R Z5208 u79 79),Z1762,Z1762⟩,⟨(R u49 Z2494 49),Z5569,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6602,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1199,Z4479,Z1199,Z1199⟩,⟨Z1983,(R Z5292 u79 79),Z1983,Z1983⟩,⟨Z2628,(R Z5685 u103 103),Z2628,Z2628⟩,⟨Z3505,Z7110,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3536,Z7115,(R u65 Z20 65)⟩,⟨Z1205,Z4487,Z1205,Z1205⟩,⟨Z1999,(R Z5299 u79 79),Z1999,Z1999⟩,⟨(R (R Z2654 u20 20) u36 36),Z5695,(R (R Z2654 u20 20) u36 36),(R (R Z2654 u20 20) u36 36)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3762,Z7334,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1388,(R Z4631 u103 103),Z1388,Z1388⟩,⟨Z2210,(R (R (R Z5380 u20 20) u36 36) u84 84),Z2210,Z2210⟩,⟨(R Z2836 u103 103),Z5807,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4182,Z7670,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),Z5096,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),Z5479,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2993,Z6150,Z2993,Z2993⟩⟩,⟨⟨Z1091,Z4318,Z1091,Z1091⟩,⟨Z1800,(R (R Z5214 u79 79) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2506 113),Z5575,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3202,Z6654,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,Z7155,(R u65 Z68 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4524 u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2067,(R (R Z5323 u20 20) u84 84),Z2067,Z2067⟩,⟨(R u113 Z2713 113),(R Z5725 u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3829,Z7355,(R u65 Z452 65)⟩,⟨Z1408,Z4667,Z1408,Z1408⟩,⟨Z2232,(R (R Z5399 u20 20) u84 84),Z2232,Z2232⟩,⟨(R u64 Z2858 64),(R Z5832 u103 103),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4214 u36 36) u79 79),Z7720,(R Z745 u16 16)⟩,⟨(R u93 Z1534 93),Z5132,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2335 45),Z5510,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u127 Z3032 127),Z6250,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z1132,Z4364,Z1132,Z1132⟩,⟨Z1865,(R Z5235 u79 79),Z1865,Z1865⟩,⟨Z2522,(R (R Z5609 u36 36) u103 103),Z2522,Z2522⟩,⟨(R u64 Z3279 64),Z6921,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3649,Z7224,(R u65 Z232 65)⟩,⟨Z1328,(R Z4556 u36 36),Z1328,Z1328⟩,⟨Z2133,(R (R (R Z5342 u20 20) u36 36) u84 84),Z2133,Z2133⟩,⟨Z2764,(R Z5759 u36 36),Z2764,Z2764⟩⟩,⟨⟨(R Z507 u76 76),Z3879,Z7519,(R Z507 u76 76)⟩,⟨Z1440,Z4711,Z1440,Z1440⟩,⟨(R u12 Z2252 12),Z5425,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z2891 u128 128),Z5863,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4243 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5161,Z1606,Z1606⟩,⟨(R u45 Z2383 45),(R Z5532 u36 36),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3060,Z6430,Z3060,Z3060⟩⟩,⟨⟨Z1152,Z4406,Z1152,Z1152⟩,⟨Z1937,(R Z5255 u79 79),Z1937,Z1937⟩,⟨(R u113 Z2554 113),Z5634,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3339,Z7011,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3715,Z7272,(R Z294 u72 72)⟩,⟨Z1354,Z4595,Z1354,Z1354⟩,⟨Z2177,(R (R Z5361 u20 20) u84 84),Z2177,Z2177⟩,⟨Z2783,(R Z5783 u36 36),Z2783,Z2783⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4150 u36 36),Z7588,(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1477 29),(R Z5070 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2291 u76 76),(R Z5454 u36 36),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2973,Z6082,Z2973,Z2973⟩⟩,⟨⟨(R (R Z959 u3 3) u20 20),(R (R Z4280 u20 20) u84 84),(R (R Z959 u3 3) u20 20),(R (R Z959 u3 3) u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5196 u20 20) u79 79) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2468 80),Z5555,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3088,Z6526,Z3088,Z3088⟩⟩,⟨⟨Z1183,Z4446,Z1183,Z1183⟩,⟨Z1966,(R Z5278 u79 79),Z1966,Z1966⟩,⟨(R u49 Z2591 49),(R Z5669 u36 36),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3463,Z7059,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3547,Z7122,(R u65 Z24 65)⟩,⟨(R u8 Z1217 8),Z4495,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2003,(R Z5307 u79 79),Z2003,Z2003⟩,⟨Z2665,Z5705,Z2665,Z2665⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3794,Z7338,(R u8 (R u4 Z359 4) 8)⟩,⟨Z1392,(R Z4639 u103 103),Z1392,Z1392⟩,⟨Z2214,(R (R Z5385 u20 20) u84 84),Z2214,Z2214⟩,⟨Z2843,Z5812,Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4192 u20 20) u79 79) u84 84),Z7689,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),Z5103,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2319 109),(R Z5485 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2997,Z6186,Z2997,Z2997⟩⟩,⟨⟨Z1107,Z4334,Z1107,Z1107⟩,⟨Z1815,(R Z5219 u79 79),Z1815,Z1815⟩,⟨(R u113 Z2510 113),Z5582,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3208 u125 125) u128 128),Z6889,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,Z7176,(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),Z4531,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5329 u20 20) u84 84),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2726 113),Z5734,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3856,Z7370,(R u12 Z471 12)⟩,⟨Z1412,Z4680,Z1412,Z1412⟩,⟨Z2236,(R (R Z5404 u20 20) u84 84),Z2236,Z2236⟩,⟨Z2869,Z5839,Z2869,Z2869⟩⟩,⟨⟨Z750,(R (R Z4222 u79 79) u103 103),Z7741,Z750⟩,⟨(R u29 Z1554 29),Z5142,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2339 45),Z5514,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u127 Z3038 127),Z6270,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z1137,Z4378,Z1137,Z1137⟩,⟨(R Z1869 u68 68),(R Z5240 u79 79),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u49 Z2526 49),Z5619,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u64 Z3283 64),Z6951,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u8 Z250 8),Z3674,Z7233,(R u8 Z250 8)⟩,⟨Z1336,(R Z4563 u36 36),Z1336,Z1336⟩,⟨Z2156,(R (R Z5347 u20 20) u84 84),Z2156,Z2156⟩,⟨Z2771,(R (R Z5765 u36 36) u103 103),Z2771,Z2771⟩⟩,⟨⟨Z512,Z3890,Z7537,Z512⟩,⟨(R (R Z1460 u76 76) u84 84),Z4716,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u12 Z2261 12),(R Z5435 u103 103),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u113 Z2921 113),Z5907,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z904 u2 2) u20 20),(R Z4248 u79 79),(R (R Z904 u2 2) u20 20),(R (R Z904 u2 2) u20 20)⟩,⟨Z1643,(R Z5169 u103 103),Z1643,Z1643⟩,⟨(R u45 Z2395 45),Z5536,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3065 64),Z6462,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z1158,Z4415,Z1158,Z1158⟩,⟨Z1945,(R (R Z5260 u79 79) u103 103),Z1945,Z1945⟩,⟨(R u113 Z2558 113),Z5644,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3432,Z7028,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z298,Z3722,Z7278,Z298⟩,⟨Z1358,Z4606,Z1358,Z1358⟩,⟨Z2183,(R (R Z5367 u20 20) u84 84),Z2183,Z2183⟩,⟨Z2787,(R Z5790 u103 103),Z2787,Z2787⟩⟩,⟨⟨(R u12 (R u4 Z567 4) 12),Z4156,Z7614,(R u12 (R u4 Z567 4) 12)⟩,⟨(R u93 Z1485 93),(R (R Z5076 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),Z5461,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2979,Z6107,Z2979,Z2979⟩⟩,⟨⟨Z980,(R (R Z4294 u20 20) u84 84),Z980,Z980⟩,⟨Z1749,(R (R (R (R Z5200 u20 20) u79 79) u84 84) u103 103),Z1749,Z1749⟩,⟨(R u80 Z2476 80),(R Z5560 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3098,Z6546,Z3098,Z3098⟩⟩,⟨⟨Z1190,Z4455,Z1190,Z1190⟩,⟨Z1971,(R Z5283 u79 79),Z1971,Z1971⟩,⟨(R u113 Z2605 113),Z5676,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3488,Z7063,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,Z7129,(R u65 Z28 65)⟩,⟨Z1231,Z4503,Z1231,Z1231⟩,⟨(R u8 Z2034 8),(R (R Z5314 u20 20) u84 84),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2675,(R Z5712 u36 36),Z2675,Z2675⟩⟩,⟨⟨(R u8 (R u4 Z366 4) 8),Z3800,Z7343,(R u8 (R u4 Z366 4) 8)⟩,⟨Z1396,(R Z4644 u103 103),Z1396,Z1396⟩,⟨Z2221,(R (R (R Z5390 u20 20) u84 84) u103 103),Z2221,Z2221⟩,⟨(R u64 Z2848 64),(R Z5820 u103 103),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4198 u79 79),Z7703,(R Z694 u16 16)⟩,⟨(R u29 Z1510 29),Z5111,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2326 109),Z5491,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3020 u63 63),Z6202,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨Z1116,Z4342,Z1116,Z1116⟩,⟨Z1847,(R (R Z5225 u36 36) u79 79),Z1847,Z1847⟩,⟨(R u113 Z2514 113),Z5592,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6896,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,Z7182,(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),Z4540,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,(R (R Z5333 u20 20) u84 84),Z2083,Z2083⟩,⟨Z2749,Z5743,Z2749,Z2749⟩⟩,⟨⟨Z491,Z3861,Z7378,Z491⟩,⟨Z1417,Z4688,Z1417,Z1417⟩,⟨Z2240,(R (R Z5409 u20 20) u84 84),Z2240,Z2240⟩,⟨Z2876,Z5847,Z2876,Z2876⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z4227 u79 79),Z7800,(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1565 29),(R Z5148 u36 36),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2359 109),Z5519,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3049,Z6354,Z3049,Z3049⟩⟩,⟨⟨Z1143,Z4388,Z1143,Z1143⟩,⟨(R u109 Z1905 109),(R Z5245 u79 79),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2530 49),(R Z5625 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u64 (R Z3289 u63 63) 64),Z6982,(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩⟩,⟨⟨⟨Z267,Z3682,Z7240,Z267⟩,⟨Z1344,(R Z4579 u36 36),Z1344,Z1344⟩,⟨Z2161,(R (R Z5352 u20 20) u84 84),Z2161,Z2161⟩,⟨Z2775,(R Z5770 u36 36),Z2775,Z2775⟩⟩,⟨⟨(R u12 Z518 12),Z4132,Z7542,(R u12 Z518 12)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R (R Z5057 u20 20) u79 79) u84 84),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2273,Z5440,Z2273,Z2273⟩,⟨(R u113 Z2934 113),Z6046,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z926,(R (R Z4260 u20 20) u84 84),Z926,Z926⟩,⟨(R Z1654 u128 128),Z5179,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z5542 u36 36),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨(R u64 Z3071 64),Z6478,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z1172,Z4426,Z1172,Z1172⟩,⟨Z1951,(R Z5266 u79 79),Z1951,Z1951⟩,⟨(R u49 Z2577 49),Z5654,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3451,Z7045,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3737,Z7312,(R u8 Z308 8)⟩,⟨Z1368,Z4615,Z1368,Z1368⟩,⟨Z2187,(R (R Z5371 u20 20) u84 84),Z2187,Z2187⟩,⟨Z2810,(R Z5794 u103 103),Z2810,Z2810⟩⟩,⟨⟨(R u12 (R u4 Z574 4) 12),Z4163,Z7653,(R u12 (R u4 Z574 4) 12)⟩,⟨(R u93 Z1490 93),(R (R (R Z5080 u20 20) u84 84) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),(R Z5469 u36 36),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2985,Z6126,Z2985,Z2985⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4300 u20 20) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1759,(R (R (R Z5204 u20 20) u79 79) u84 84),Z1759,Z1759⟩,⟨(R u49 Z2491 49),(R Z5564 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3102,Z6574,Z3102,Z3102⟩⟩,⟨⟨Z1196,Z4471,Z1196,Z1196⟩,⟨Z1975,(R (R Z5288 u79 79) u103 103),Z1975,Z1975⟩,⟨(R u113 Z2615 113),(R Z5682 u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3498,Z7087,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3575,Z7147,(R u65 Z32 65)⟩,⟨(R Z1249 u84 84),Z4519,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2044,(R (R (R Z5319 u20 20) u84 84) u103 103),Z2044,Z2044⟩,⟨(R Z2679 u84 84),Z5718,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,Z7347,(R u65 Z440 65)⟩,⟨Z1403,Z4658,Z1403,Z1403⟩,⟨Z2225,(R (R (R Z5394 u20 20) u84 84) u103 103),Z2225,Z2225⟩,⟨Z2853,(R Z5825 u103 103),Z2853,Z2853⟩⟩,⟨⟨(R u80 Z710 80),(R Z4206 u79 79),Z7708,(R u80 Z710 80)⟩,⟨(R u93 Z1530 93),Z5121,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2331 45),Z5501,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3028,Z6238,Z3028,Z3028⟩⟩,⟨⟨Z1125,Z4356,Z1125,Z1125⟩,⟨Z1855,(R Z5230 u79 79),Z1855,Z1855⟩,⟨(R u113 Z2518 113),(R Z5600 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u64 Z3275 64),Z6909,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3639,Z7207,(R u1 Z195 1)⟩,⟨Z1315,Z4546,Z1315,Z1315⟩,⟨(R u109 Z2115 109),(R (R Z5337 u20 20) u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2756,Z5748,Z2756,Z2756⟩⟩,⟨⟨Z503,Z3874,Z7385,Z503⟩,⟨(R u12 Z1425 12),Z4699,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2245,(R (R Z5415 u20 20) u84 84),Z2245,Z2245⟩,⟨Z2885,Z5854,Z2885,Z2885⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4238 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5157 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2363 109),Z5526,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3056,Z6382,Z3056,Z3056⟩⟩,⟨⟨Z1147,Z4395,Z1147,Z1147⟩,⟨Z1924,(R (R Z5250 u79 79) u103 103),Z1924,Z1924⟩,⟨(R u113 Z2550 113),(R Z5629 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3325,Z6987,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z290,Z3708,Z7250,Z290⟩,⟨Z1348,(R Z4590 u103 103),Z1348,Z1348⟩,⟨Z2172,(R (R Z5357 u20 20) u84 84),Z2172,Z2172⟩,⟨Z2779,(R Z5776 u36 36),Z2779,Z2779⟩⟩,⟨⟨Z554,Z4142,Z7570,Z554⟩,⟨(R u29 Z1472 29),(R Z5062 u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2280,Z5448,Z2280,Z2280⟩,⟨Z2958,Z6066,Z2958,Z2958⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4270 u20 20) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5190,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u64 Z2449 64),(R Z5547 u36 36),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3081,Z6499,Z3081,Z3081⟩⟩,⟨⟨Z1178,Z4435,Z1178,Z1178⟩,⟨Z1957,(R (R Z5271 u36 36) u79 79),Z1957,Z1957⟩,⟨(R u49 Z2587 49),Z5659,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3456,Z7055,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z320,Z3758,Z7324,Z320⟩,⟨Z1381,(R Z4624 u103 103),Z1381,Z1381⟩,⟨Z2197,(R (R (R Z5376 u20 20) u36 36) u84 84),Z2197,Z2197⟩,⟨Z2820,Z5799,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z581 12),Z4175,Z7662,(R u12 Z581 12)⟩,⟨(R u93 Z1496 93),(R (R Z5085 u20 20) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2308 45),Z5475,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2989,Z6138,Z2989,Z2989⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4307 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,(R Z5209 u79 79),Z1763,Z1763⟩,⟨(R u49 Z2497 49),Z5570,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3158,Z6606,Z3158,Z3158⟩⟩,⟨⟨Z1200,(R Z4482 u103 103),Z1200,Z1200⟩,⟨Z1989,(R Z5294 u79 79),Z1989,Z1989⟩,⟨(R Z2650 u20 20),Z5690,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3506,Z7111,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3540,Z7116,(R u65 Z21 65)⟩,⟨(R u8 Z1209 8),Z4490,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2000,(R Z5300 u79 79),Z2000,Z2000⟩,⟨Z2659,Z5699,Z2659,Z2659⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3763,Z7335,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1389,(R Z4634 u103 103),Z1389,Z1389⟩,⟨Z2211,(R (R (R Z5382 u20 20) u84 84) u103 103),Z2211,Z2211⟩,⟨Z2840,Z5808,Z2840,Z2840⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4183,Z7671,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),Z5098,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),(R Z5482 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2994,Z6154,Z2994,Z2994⟩⟩,⟨⟨Z1095,Z4326,Z1095,Z1095⟩,⟨Z1801,(R Z5216 u79 79),Z1801,Z1801⟩,⟨(R u113 Z2507 113),Z5578,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3205 u125 125) u128 128),Z6674,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,Z7156,(R u65 Z69 65)⟩,⟨Z1254,Z4526,Z1254,Z1254⟩,⟨Z2068,(R (R Z5324 u20 20) u84 84),Z2068,Z2068⟩,⟨(R u113 Z2714 113),(R Z5726 u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,Z3830,Z7362,Z455⟩,⟨Z1409,Z4675,Z1409,Z1409⟩,⟨Z2233,(R (R Z5400 u20 20) u84 84),Z2233,Z2233⟩,⟨(R u64 Z2860 64),(R Z5833 u103 103),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4215 u36 36) u79 79),Z7723,(R Z746 u16 16)⟩,⟨(R u93 Z1535 93),Z5135,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2336 45),(R Z5511 u36 36),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3033,Z6254,Z3033,Z3033⟩⟩,⟨⟨Z1133,Z4370,Z1133,Z1133⟩,⟨(R Z1866 u68 68),(R Z5236 u79 79),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u49 Z2523 49),(R Z5610 u36 36),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u64 Z3280 64),Z6922,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3651,Z7227,(R u65 Z239 65)⟩,⟨Z1329,(R (R Z4558 u36 36) u103 103),Z1329,Z1329⟩,⟨Z2136,(R (R Z5343 u20 20) u84 84),Z2136,Z2136⟩,⟨Z2768,(R (R Z5762 u36 36) u103 103),Z2768,Z2768⟩⟩,⟨⟨(R Z508 u76 76),Z3881,Z7523,(R Z508 u76 76)⟩,⟨Z1443,Z4712,Z1443,Z1443⟩,⟨Z2254,Z5427,Z2254,Z2254⟩,⟨(R Z2892 u128 128),Z5864,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4244 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1627 u16 16),Z5162,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2384 45),Z5533,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3061,Z6450,Z3061,Z3061⟩⟩,⟨⟨Z1154,Z4407,Z1154,Z1154⟩,⟨Z1938,(R Z5256 u79 79),Z1938,Z1938⟩,⟨(R u113 Z2555 113),Z5635,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3392,Z7013,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3716,Z7273,(R Z295 u72 72)⟩,⟨Z1355,Z4599,Z1355,Z1355⟩,⟨Z2178,(R (R (R Z5363 u20 20) u36 36) u84 84),Z2178,Z2178⟩,⟨Z2784,(R Z5784 u36 36),Z2784,Z2784⟩⟩,⟨⟨(R Z562 u76 76),(R Z4151 u36 36),Z7597,(R Z562 u76 76)⟩,⟨(R u29 Z1479 29),(R (R Z5073 u20 20) u84 84),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R Z2292 u76 76),(R Z5456 u103 103),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2975,Z6102,Z2975,Z2975⟩⟩,⟨⟨(R (R Z960 u3 3) u20 20),(R (R (R Z4282 u20 20) u84 84) u103 103),(R (R Z960 u3 3) u20 20),(R (R Z960 u3 3) u20 20)⟩,⟨Z1712,(R (R (R Z5197 u20 20) u79 79) u84 84),Z1712,Z1712⟩,⟨(R u80 Z2470 80),Z5556,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3092,Z6534,Z3092,Z3092⟩⟩,⟨⟨Z1184,Z4447,Z1184,Z1184⟩,⟨Z1967,(R Z5279 u79 79),Z1967,Z1967⟩,⟨(R u113 Z2602 113),(R Z5672 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3464,Z7060,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3560,Z7124,(R u65 Z25 65)⟩,⟨(R u8 Z1221 8),Z4498,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2030,(R Z5308 u79 79),Z2030,Z2030⟩,⟨Z2666,(R Z5708 u36 36),Z2666,Z2666⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3795,Z7339,(R u8 (R u4 Z360 4) 8)⟩,⟨Z1393,(R Z4640 u103 103),Z1393,Z1393⟩,⟨Z2215,(R (R Z5386 u20 20) u84 84),Z2215,Z2215⟩,⟨(R u64 Z2845 64),Z5814,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z671,(R Z4194 u79 79),Z7692,Z671⟩,⟨(R u29 Z1507 29),Z5106,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2321 109),(R Z5486 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2998,Z6190,Z2998,Z2998⟩⟩,⟨⟨Z1108,Z4336,Z1108,Z1108⟩,⟨(R Z1817 u103 103),(R Z5222 u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2511 113),Z5584,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3209 u125 125),Z6890,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,Z7177,(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),Z4535,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R (R Z5330 u20 20) u36 36) u84 84),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2731 u125 125),Z5735,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u12 Z472 12),Z3857,Z7371,(R u12 Z472 12)⟩,⟨Z1413,Z4683,Z1413,Z1413⟩,⟨Z2237,(R (R Z5405 u20 20) u84 84),Z2237,Z2237⟩,⟨Z2870,Z5840,Z2870,Z2870⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4223 u79 79) u103 103),Z7778,(R u80 Z819 80)⟩,⟨(R u29 Z1555 29),Z5144,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2356 109),Z5515,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u127 Z3042 127),Z6274,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z1139,Z4379,Z1139,Z1139⟩,⟨(R Z1870 u68 68),(R Z5241 u79 79),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u49 Z2527 49),Z5620,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u64 Z3284 64),Z6971,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3675,Z7235,(R u8 Z261 8)⟩,⟨Z1337,(R Z4567 u36 36),Z1337,Z1337⟩,⟨Z2157,(R (R Z5348 u20 20) u84 84),Z2157,Z2157⟩,⟨Z2772,(R (R Z5766 u36 36) u103 103),Z2772,Z2772⟩⟩,⟨⟨(R u12 Z513 12),(R Z4122 u79 79),Z7539,(R u12 Z513 12)⟩,⟨(R Z1462 u76 76),Z4722,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2269,Z5436,Z2269,Z2269⟩,⟨(R u113 Z2927 113),Z6030,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z906 u2 2) u20 20),(R (R Z4254 u20 20) u84 84),(R (R Z906 u2 2) u20 20),(R (R Z906 u2 2) u20 20)⟩,⟨(R u80 Z1644 80),(R Z5170 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2397 45),Z5538,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3066,Z6466,Z3066,Z3066⟩⟩,⟨⟨Z1160,Z4416,Z1160,Z1160⟩,⟨Z1946,(R Z5262 u79 79),Z1946,Z1946⟩,⟨Z2574,Z5645,Z2574,Z2574⟩,⟨Z3433,Z7037,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z299 u72 72),Z3724,Z7290,(R Z299 u72 72)⟩,⟨Z1359,Z4607,Z1359,Z1359⟩,⟨Z2184,(R (R Z5368 u20 20) u84 84),Z2184,Z2184⟩,⟨Z2791,(R Z5791 u103 103),Z2791,Z2791⟩⟩,⟨⟨(R u12 Z568 12),(R Z4158 u103 103),Z7635,(R u12 Z568 12)⟩,⟨(R u93 Z1486 93),(R (R Z5077 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),(R Z5464 u36 36),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2982,Z6114,Z2982,Z2982⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4295 u20 20) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1750,(R (R (R Z5201 u20 20) u79 79) u84 84),Z1750,Z1750⟩,⟨(R u80 Z2479 80),(R Z5561 u103 103),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3099 u128 128),Z6550,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1191,Z4459,Z1191,Z1191⟩,⟨Z1972,(R (R Z5285 u79 79) u103 103),Z1972,Z1972⟩,⟨(R u113 Z2612 113),Z5677,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3489,Z7064,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3569,Z7137,(R u65 Z29 65)⟩,⟨Z1236,Z4506,Z1236,Z1236⟩,⟨Z2038,(R (R Z5316 u20 20) u84 84),Z2038,Z2038⟩,⟨(R Z2676 u84 84),(R Z5713 u36 36),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3811,Z7344,(R u8 (R u4 Z372 4) 8)⟩,⟨Z1400,Z4651,Z1400,Z1400⟩,⟨Z2222,(R (R (R Z5391 u20 20) u84 84) u103 103),Z2222,Z2222⟩,⟨(R u64 Z2849 64),(R Z5821 u103 103),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4199 u79 79),Z7705,(R Z695 u16 16)⟩,⟨(R u93 Z1527 93),Z5112,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5495,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R Z3021 u63 63),Z6206,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨Z1119,Z4347,Z1119,Z1119⟩,⟨Z1849,(R (R Z5227 u79 79) u103 103),Z1849,Z1849⟩,⟨(R u113 Z2515 113),Z5595,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6903,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,Z7183,(R u65 Z130 65)⟩,⟨Z1304,Z4542,Z1304,Z1304⟩,⟨(R u45 Z2084 45),(R (R Z5334 u20 20) u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2750,Z5744,Z2750,Z2750⟩⟩,⟨⟨Z492,Z3866,Z7379,Z492⟩,⟨(R u12 Z1419 12),Z4694,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2241,(R (R Z5410 u20 20) u84 84),Z2241,Z2241⟩,⟨Z2878,Z5848,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R Z4230 u79 79),Z7803,(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u29 Z1567 29),(R Z5150 u36 36),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2360 109),Z5521,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3052,Z6358,Z3052,Z3052⟩⟩,⟨⟨Z1144,(R Z4390 u103 103),Z1144,Z1144⟩,⟨(R u109 Z1906 109),(R Z5247 u79 79),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2531 49),(R Z5626 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3317,Z6984,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z281,Z3684,Z7241,Z281⟩,⟨Z1345,(R Z4580 u36 36),Z1345,Z1345⟩,⟨Z2164,(R (R (R Z5353 u20 20) u36 36) u84 84),Z2164,Z2164⟩,⟨Z2776,(R Z5771 u36 36),Z2776,Z2776⟩⟩,⟨⟨(R u12 Z519 12),Z4134,Z7543,(R u12 Z519 12)⟩,⟨(R u29 Z1468 29),(R Z5059 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2274,Z5441,Z2274,Z2274⟩,⟨(R u113 Z2939 113),Z6050,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z927,(R (R Z4262 u20 20) u84 84),Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5180,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2435,(R (R Z5543 u36 36) u103 103),Z2435,Z2435⟩,⟨Z3072,Z6482,Z3072,Z3072⟩⟩,⟨⟨Z1173,(R Z4430 u36 36),Z1173,Z1173⟩,⟨Z1953,(R (R Z5268 u36 36) u79 79),Z1953,Z1953⟩,⟨(R u49 Z2578 49),(R Z5655 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3452,Z7046,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3738,Z7313,(R u8 Z309 8)⟩,⟨Z1369,Z4616,Z1369,Z1369⟩,⟨Z2188,(R (R (R Z5373 u20 20) u36 36) u84 84),Z2188,Z2188⟩,⟨(R u127 Z2815 127),Z5796,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u12 Z575 12),Z4166,Z7658,(R u12 Z575 12)⟩,⟨(R u93 Z1491 93),(R (R Z5081 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2304 45),(R Z5471 u36 36),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2986,Z6130,Z2986,Z2986⟩⟩,⟨⟨Z1042,(R (R Z4302 u20 20) u84 84),Z1042,Z1042⟩,⟨Z1760,(R (R (R Z5205 u20 20) u79 79) u84 84),Z1760,Z1760⟩,⟨(R u49 Z2492 49),Z5567,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3103 u128 128),Z6579,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1197,(R Z4474 u36 36),Z1197,Z1197⟩,⟨Z1976,(R (R Z5289 u79 79) u103 103),Z1976,Z1976⟩,⟨(R u113 Z2616 113),(R Z5683 u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3500,Z7099,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3578,Z7149,(R u65 Z34 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4520,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u8 Z2045 8),(R (R Z5320 u20 20) u84 84),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2680 u84 84),Z5719,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u65 Z441 65),Z3824,Z7348,(R u65 Z441 65)⟩,⟨Z1404,Z4659,Z1404,Z1404⟩,⟨Z2229,(R (R (R Z5395 u20 20) u84 84) u103 103),Z2229,Z2229⟩,⟨(R u64 Z2854 64),(R Z5828 u103 103),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4207 u79 79),Z7716,(R u80 Z711 80)⟩,⟨(R u93 Z1531 93),Z5124,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),Z5503,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3029,Z6245,Z3029,Z3029⟩⟩,⟨⟨Z1127,Z4359,Z1127,Z1127⟩,⟨Z1856,(R Z5231 u79 79),Z1856,Z1856⟩,⟨(R u113 Z2519 113),Z5601,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u64 Z3276 64),Z6910,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3641,Z7208,(R u65 Z221 65)⟩,⟨Z1321,Z4547,Z1321,Z1321⟩,⟨(R u109 Z2116 109),(R (R Z5338 u20 20) u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2757,Z5750,Z2757,Z2757⟩⟩,⟨⟨Z504,Z3875,Z7493,Z504⟩,⟨Z1426,Z4703,Z1426,Z1426⟩,⟨(R u12 Z2246 12),Z5419,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2887 u128 128),Z5855,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4239 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5158,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2364 109),Z5527,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3057 64),Z6402,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z1148,Z4398,Z1148,Z1148⟩,⟨Z1925,(R Z5252 u79 79),Z1925,Z1925⟩,⟨(R u113 Z2551 113),(R Z5630 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3328,Z6993,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z291,Z3710,Z7258,Z291⟩,⟨Z1349,(R Z4591 u103 103),Z1349,Z1349⟩,⟨Z2174,(R (R Z5358 u20 20) u84 84),Z2174,Z2174⟩,⟨Z2780,(R Z5777 u36 36),Z2780,Z2780⟩⟩,⟨⟨Z558,Z4143,Z7579,Z558⟩,⟨(R u29 Z1473 29),(R (R Z5065 u79 79) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2282,Z5449,Z2282,Z2282⟩,⟨Z2959,Z6070,Z2959,Z2959⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4272 u20 20) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5193 u20 20) u79 79) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u64 Z2452 64),(R Z5548 u36 36),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3082,Z6506,Z3082,Z3082⟩⟩,⟨⟨Z1179,(R Z4438 u103 103),Z1179,Z1179⟩,⟨Z1960,(R (R Z5273 u36 36) u79 79),Z1960,Z1960⟩,⟨(R u49 Z2588 49),Z5660,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3458,Z7056,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z347 u72 72) u79 79),Z3759,Z7325,(R (R Z347 u72 72) u79 79)⟩,⟨Z1383,(R Z4626 u103 103),Z1383,Z1383⟩,⟨Z2198,(R (R (R Z5377 u20 20) u36 36) u84 84),Z2198,Z2198⟩,⟨(R u127 Z2822 127),Z5800,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u12 (R u4 Z585 4) 12),Z4176,Z7663,(R u12 (R u4 Z585 4) 12)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5086 u20 20) u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2309 45),Z5476,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2990,Z6139,Z2990,Z2990⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4308 u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,(R Z5211 u79 79),Z1765,Z1765⟩,⟨(R u49 Z2500 49),Z5572,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u64 Z3169 64),Z6610,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z1201,(R Z4483 u103 103),Z1201,Z1201⟩,⟨Z1990,(R Z5295 u79 79),Z1990,Z1990⟩,⟨(R (R Z2651 u20 20) u36 36),Z5691,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,⟨Z3527,Z7112,Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35594 ok35594)
