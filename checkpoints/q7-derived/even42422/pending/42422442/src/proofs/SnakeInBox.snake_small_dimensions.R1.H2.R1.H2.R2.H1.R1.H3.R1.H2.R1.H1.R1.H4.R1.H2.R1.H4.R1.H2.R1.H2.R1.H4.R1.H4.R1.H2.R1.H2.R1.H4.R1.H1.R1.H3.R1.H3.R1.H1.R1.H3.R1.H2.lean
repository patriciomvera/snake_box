import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s40371 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16712081601) (lf 972867689397911572) (lf 57349)) (node (lf 15772000427) (lf 1135014320159031342) (lf 15772000427) (lf 15772000427)) (node (lf 12027664485213765386246) (lf 7896026214343152943150) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781959) (lf 90170356006948) (lf 16577781959) (lf 16577781959))) (node (node (lf 1122313) (lf 3375413) (lf 7305658340891777351716) (lf 1122313)) (node (lf 11879702701) (lf 95668115193886) (lf 11879702701) (lf 11879702701)) (node (lf 8707854107422429315212) (lf 9372080996614564446262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167084) (lf 127555698122856) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013707411) (lf 3195235) (lf 1062946276331094064) (lf 12013707411)) (node (lf 101717107859607) (lf 131954281152576) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930377) (lf 738675560167014408) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528306159669) (lf 1099005862830047336) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1466531) (lf 13423370312) (lf 1071984269159415912) (lf 1466531)) (node (lf 16980091053) (lf 7896071241543333707806) (lf 16980091053) (lf 16980091053)) (node (lf 15101305049) (lf 1130500273023090702) (lf 15101305049) (lf 15101305049)) (node (lf 136905775554745) (lf 972859992279531532) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1204363) (lf 3416479) (lf 7305793440084505690132) (lf 1204363)) (node (lf 97318390243469) (lf 918834384642424867) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 9150503890549486485550) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803301) (lf 101166211096614) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155085) (lf 3473729) (lf 101166076264484) (lf 1155085)) (node (lf 16174817457) (lf 105564659515436) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192781) (lf 8855401031261475225664) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 1044942876092203076) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3691241495) (lf 3244399) (lf 118760544862278) (lf 3691241495)) (node (lf 12416639157) (lf 138552156323916) (lf 12416639157) (lf 12416639157)) (node (lf 2056413) (lf 118756382826504) (lf 2056413) (lf 2056413)) (node (lf 1135043461982863588) (lf 972854494452875272) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 125905692565637) (lf 16107724912) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114341567) (lf 1134993975838146590) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 698140415546802196) (lf 1892547) (lf 1892547)) (node (lf 9187586568371679461560) (lf 891789697402585100) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 9463472261) (lf 3424537) (lf 6125057705276382412822) (lf 9463472261)) (node (lf 25841409253391) (lf 1144019869408149568) (lf 25841409253391) (lf 25841409253391)) (node (lf 119310502109321) (lf 8265006135112823734324) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 1098969578946330662) (lf 16040943819) (lf 16040943819))) (node (node (lf 1215988393071165446) (lf 3293515) (lf 1107975676206120996) (lf 1215988393071165446)) (node (lf 11363716799950764785684) (lf 117659421818926) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12544308438262509879316) (lf 9298276015816687157320) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129856913489) (lf 1130531063107223622) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963870385950048390) (lf 3187075) (lf 972886384317087812) (lf 963870385950048390)) (node (lf 516139) (lf 139653010145376) (lf 516139) (lf 516139)) (node (lf 6241820749) (lf 738675560435449868) (lf 6241820749) (lf 6241820749)) (node (lf 113038991888536552793096246) (lf 792708306576998408) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12416508069) (lf 878307491057238046) (lf 12416508069) (lf 12416508069)) (node (lf 1581247) (lf 9297969755648862617644) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 1062934734143586324) (lf 7852564549) (lf 7852564549)) (node (lf 16980549853) (lf 6125057700878335901710) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1543626759) (lf 3227943) (lf 1071957876451164182) (lf 1543626759)) (node (lf 131403384971407) (lf 112155823800387) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 9372080995515052818484) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 1062946279485440048) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11745222791) (lf 3490135) (lf 1071947978161913894) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 139650057355316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 9298240000213807661152) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175194289) (lf 138004682096720) (lf 16175194289) (lf 16175194289))) (node (node (lf 10551960982613777399830) (lf 10603749406) (lf 1107994367903793222) (lf 10551960982613777399830)) (node (lf 2056371) (lf 7527055295275178770462) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 1044920335097200652) (lf 17114603743) (lf 17114603743)) (node (lf 135805189939383) (lf 1062924286098538504) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15637881009) (lf 900814488306475052) (lf 15637881009) (lf 15637881009)) (node (lf 46734412128261) (lf 9150503889449974857772) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986815079) (lf 1044920335768289302) (lf 7986815079) (lf 7986815079)) (node (lf 17114833137) (lf 972874286065123342) (lf 17114833137) (lf 17114833137))))) (node (node (node (node (lf 548871) (lf 1144052860462170304) (lf 972868788909555732) (lf 548871)) (node (lf 1417261) (lf 864790095440904244) (lf 1417261) (lf 1417261)) (node (lf 14430052551) (lf 9371765740242601426990) (lf 14430052551) (lf 14430052551)) (node (lf 1908841) (lf 1044925283906158628) (lf 1908841) (lf 1908841))) (node (node (lf 1122439) (lf 3359031) (lf 9076545771971115532324) (lf 1122439)) (node (lf 12953460911) (lf 109961766567966) (lf 12953460911) (lf 12953460911)) (node (lf 16040681615) (lf 9298059838636526469184) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007367613317292) (lf 130854233006190) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7748434236364146507923) (lf 3342691) (lf 1044953872617766960) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 112163608428616) (lf 135801968418983) (lf 135801968418983)) (node (lf 1117015867454570696) (lf 792718755695558664) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727597867061) (lf 1071986464089030764) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10773348927599370608674) (lf 1335380) (lf 1108015265201700972) (lf 10773348927599370608674)) (node (lf 4362592303) (lf 8265042151815214858270) (lf 4362592303) (lf 4362592303)) (node (lf 876645) (lf 891797947900542990) (lf 876645) (lf 876645)) (node (lf 136905775456473) (lf 7231862344203410636812) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 8781532965983954173972) (lf 7158066364012550996100)) (node (lf 6936768500368374268044) (lf 1144021519950659638) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874309) (lf 9150548926545760272430) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 891803996086911014) (lf 15638241481) (lf 15638241481))) (node (node (lf 1207006484530044938) (lf 3178821) (lf 7305793448880598712356) (lf 1207006484530044938)) (node (lf 12282405043) (lf 117659287601196) (lf 12282405043) (lf 12282405043)) (node (lf 1513271053890756684) (lf 9372026958916594040896) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 17114718443) (lf 1071964473856475204) (lf 17114718443) (lf 17114718443))) (node (node (lf 30238650327059) (lf 3375473) (lf 130854232637520) (lf 30238650327059)) (node (lf 16711622839) (lf 16107044948) (lf 16711622839) (lf 16711622839)) (node (lf 2056415) (lf 1130531058946473992) (lf 2056415) (lf 2056415)) (node (lf 1135041812513980596) (lf 7305577260705321746440) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10847144912193109418018) (lf 16912769148) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819226783) (lf 9371909846634584522782) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 1130494775867523092) (lf 1925283) (lf 1925283)) (node (lf 1007723) (lf 1071933684510752780) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10000375941) (lf 3408159) (lf 7305649325995941199894) (lf 10000375941)) (node (lf 61026049777679) (lf 109956800512067) (lf 61026049777679) (lf 61026049777679)) (node (lf 972888033719779464) (lf 8855337974269622157364) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129722712141) (lf 101166882185264) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11745222795) (lf 3178833) (lf 1108004266595762212) (lf 11745222795)) (node (lf 99517816152213) (lf 138550143057966) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 9371909871923351961676) (lf 1761367) (lf 1761367)) (node (lf 62129722695729) (lf 1130534361642156102) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 153933104447496) (lf 3416479) (lf 1044942872669454404) (lf 153933104447496)) (node (lf 94905178124558540946620442) (lf 138555109113976) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980386013) (lf 792718755963994124) (lf 16980386013) (lf 16980386013)) (node (lf 140204444672231) (lf 1062950676256882696) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 11879637129) (lf 963877533244899358) (lf 11879637129) (lf 11879637129)) (node (lf 1581241) (lf 8264961094718503436332) (lf 1581241) (lf 1581241)) (node (lf 16443580645) (lf 1107970730417373204) (lf 16443580645) (lf 16443580645)) (node (lf 69826975227967) (lf 7305649321597894688782) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 4764917767) (lf 3375405) (lf 8560181045397803286550) (lf 4764917767)) (node (lf 8781442908838841073806) (lf 1135019269370642508) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162573) (lf 8265006136212335362102) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 1098975076504469552) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11879440525) (lf 3440987) (lf 9076861025044543668262) (lf 11879440525)) (node (lf 65424633258023) (lf 12214501430) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653068487) (lf 9372081028500401651824) (lf 135804653068487) (lf 135804653068487)) (node (lf 1085498367919587504) (lf 127557845606504) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8191210140077751713934) (lf 13087637548) (lf 9076861042636729712710) (lf 8191210140077751713934)) (node (lf 9224227824150015983770) (lf 9371729702649489375262) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2089183) (lf 1071941932861472780) (lf 2089183) (lf 2089183)) (node (lf 9150697582724241866934) (lf 1062968268442927112) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1044936280432230564) (lf 1080958479508570156) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125907840344261) (lf 8855446056262632734764) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927751) (lf 1130534358420930582) (lf 7449927751) (lf 7449927751)) (node (lf 17114800353) (lf 118756785913870) (lf 17114800353) (lf 17114800353))))) (node (node (node (node (lf 1138821) (lf 1135043461647171776) (lf 972874286467776532) (lf 1138821)) (node (lf 59926672416781) (lf 1008905283517022260) (lf 59926672416781) (lf 59926672416781)) (node (lf 118210990497927) (lf 8265006131814288850990) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196222757368004680) (lf 1071946881670430756) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1646729) (lf 3359035) (lf 792723699739787300) (lf 1646729)) (node (lf 132504104607919) (lf 123155906297886) (lf 132504104607919) (lf 132504104607919)) (node (lf 130856783528134) (lf 9150503900445091135552) (lf 130856783528134) (lf 130856783528134)) (node (lf 69826572574767) (lf 891820483057057819) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 98966046916740) (lf 3309929) (lf 8707908134668730171440) (lf 98966046916740)) (node (lf 135801968320663) (lf 136352864600136) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007709) (lf 882780298318929928) (lf 1007709) (lf 1007709)) (node (lf 112434676557187077582389332) (lf 1108015261108060268) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12148121765) (lf 14362632278) (lf 9076870070726705397868) (lf 12148121765)) (node (lf 4228309023) (lf 9371846796239801221150) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 118757658837006) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16712114393) (lf 8560027917512914272268) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 2483101701) (lf 3293449) (lf 1062930883168305172) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 105564055699520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12101532530700077023300) (lf 9372080992216517935150) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16712016073) (lf 118758397141030) (lf 16712016073) (lf 16712016073))) (node (node (lf 11610988677) (lf 3342661) (lf 891802891542118436) (lf 11610988677)) (node (lf 16308953267) (lf 138550008840236) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 9150503904843137646664) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 1107993270875504708) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782145171) (lf 3252619) (lf 135254427238518) (lf 118209782145171)) (node (lf 16711688377) (lf 123159664394326) (lf 16711688377) (lf 16711688377)) (node (lf 1728667) (lf 1130534357481406472) (lf 1728667) (lf 1728667)) (node (lf 66528440377399) (lf 8781316786604770230280) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 11745419399) (lf 17046683715) (lf 11745419399) (lf 11745419399)) (node (lf 1581121) (lf 9372026940224896368670) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 101165002874900) (lf 1876069) (lf 1876069)) (node (lf 2056427) (lf 8781713105571002810380) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 8781388851895389683734) (lf 13221666949)) (node (lf 91277957943850287122137102) (lf 1080973869248479299) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1663051) (lf 1008905279020630068) (lf 1663051) (lf 1663051)) (node (lf 62129722662957) (lf 891809493645049904) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11745353871) (lf 3375445) (lf 828759099599880230) (lf 11745353871)) (node (lf 101716973625493) (lf 109963242962996) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 9372081008709192351820) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13577312605488510992432) (lf 1130538759688732742) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1269787) (lf 3359103) (lf 1062968272469459012) (lf 1269787)) (node (lf 1548443) (lf 7084324430306089467934) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 882790748511567884) (lf 6510338135) (lf 6510338135)) (node (lf 136905775440055) (lf 8560172030501967134728) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15637733513) (lf 1144003926154002462) (lf 15637733513) (lf 15637733513)) (node (lf 614467) (lf 8855301941074556616748) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 1130494776001740822) (lf 15906676933) (lf 15906676933)) (node (lf 14093884496544365527102) (lf 8707601871202370748430) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208302727) (lf 3457327) (lf 1044953870872936470) (lf 11208302727)) (node (lf 1450033) (lf 139646433132611) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 8855337975369133785142) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 107764488822852) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1155209) (lf 3375457) (lf 1098979475960266800) (lf 1155209)) (node (lf 11437260579116744491030) (lf 136351656640566) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8191327264458147414166) (lf 138005084799003) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577896691) (lf 130856380489838) (lf 16577896691) (lf 16577896691))) (node (node (lf 15033958558) (lf 12080930868) (lf 134154915053648) (lf 15033958558)) (node (lf 8389140541) (lf 8264952079822667284510) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348688) (lf 1107970729880502284) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440393833) (lf 9076861008551869251592) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1044936280432214152) (lf 864786796906020910) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1026932878649893058) (lf 9372080991117006307372) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6912794663) (lf 792723704772952100) (lf 6912794663) (lf 6912794663)) (node (lf 17114603713) (lf 1071975468100337678) (lf 17114603713) (lf 17114603713))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 101165002522644) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 864791194952532022) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8486466154191170060422) (lf 900815588623450158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145191) (lf 1107975678689460260) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476770955) (lf 3350935) (lf 8781442902787499622436) (lf 11476770955)) (node (lf 12953460909) (lf 139648580960286) (lf 12953460909) (lf 12953460909)) (node (lf 130856783495310) (lf 1116998268757901376) (lf 130856783495310) (lf 130856783495310)) (node (lf 13503584176538450182190) (lf 138001863278660) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 98966046916740) (lf 3195245) (lf 9076870037741356564528) (lf 98966046916740)) (node (lf 9076626847213796245654) (lf 117661435084876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608356753915930) (lf 891797947497889800) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664576181) (lf 1130537662861443182) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15369412773) (lf 15033172035) (lf 15369412773) (lf 15369412773)) (node (lf 8523341855) (lf 9298077834343338311710) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 1071941932995690510) (lf 1876163) (lf 1876163)) (node (lf 16712016089) (lf 882806691430170636) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 4630618117) (lf 3162383) (lf 1071975468502990868) (lf 4630618117)) (node (lf 26941189349391) (lf 1080971125838446656) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668906183) (lf 9150404814656219037748) (lf 128107668906183) (lf 128107668906183)) (node (lf 109412288176133265261412394) (lf 1062940781927301158) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 918828891447050372) (lf 3293511) (lf 1044925280483409956) (lf 918828891447050372)) (node (lf 64324987412517) (lf 105564793733166) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089988771729391762) (lf 9371954905720602493000) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1974385) (lf 118760543928347) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145159) (lf 3408249) (lf 1108013064030961768) (lf 118209782145159)) (node (lf 499755) (lf 139652339056726) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 1130538755527983112) (lf 1810525) (lf 1810525)) (node (lf 66528440148023) (lf 738665111048454152) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 100617059360903) (lf 878297595452440606) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047702576) (lf 7527055302971760164908) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258149) (lf 1130512368053829652) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050675216444) (lf 972858892902105102) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 828759098526138390) (lf 1006706695)) (node (lf 131403519221927) (lf 1135017065582231619) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772262603) (lf 9150593965840568942644) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429613) (lf 118759068229680) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671480971) (lf 3539285) (lf 972885282792177702) (lf 10671480971)) (node (lf 134702322458773) (lf 123157382692916) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 1135030259721961556) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192107241) (lf 138004279394384) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269899) (lf 3473791) (lf 118760544010310) (lf 1269899)) (node (lf 1564827) (lf 8855211861385427648542) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 85221547048972) (lf 6376054815) (lf 6376054815)) (node (lf 135805995245751) (lf 8560181037701221892104) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12416491657) (lf 810742501865848876) (lf 12416491657) (lf 12416491657)) (node (lf 1663171) (lf 9298059827641410191404) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 882790749182656534) (lf 15369543845) (lf 15369543845)) (node (lf 17114718431) (lf 747675608838094862) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 13355835527) (lf 3211569) (lf 9076861016248450646038) (lf 13355835527)) (node (lf 62126769446957) (lf 1135043453861691459) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062970472097464516) (lf 8265105215404137693238) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127590573) (lf 12349300816) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96766553849992) (lf 3490145) (lf 891809488611885104) (lf 96766553849992)) (node (lf 101717107957911) (lf 112163071557696) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 1130481580922486792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880243) (lf 1062977065811017832) (lf 16577880243) (lf 16577880243))) (node (node (lf 417827) (lf 12886237248) (lf 1071986461069115472) (lf 417827)) (node (lf 12953559221) (lf 7527091324072197799966) (lf 12953559221) (lf 12953559221)) (node (lf 193520556802128) (lf 738675560569667598) (lf 193520556802128) (lf 193520556802128)) (node (lf 206716307144808) (lf 7231790286609372577804) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 3154468875) (lf 918841538044854318) (lf 3154468875) (lf 3154468875)) (node (lf 1026932878448541828) (lf 9371756733043346669614) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257831) (lf 882795697320525860) (lf 15638257831) (lf 15638257831)) (node (lf 16980517089) (lf 6493992585651732906004) (lf 16980517089) (lf 16980517089)))))) (node (node (node (node (node (lf 90117) (lf 16711950529) (lf 8781388850795878055956) (lf 90117)) (node (lf 11745452171) (lf 1144009973803499566) (lf 11745452171) (lf 11745452171)) (node (lf 12027736542807803314182) (lf 8264961095818015064110) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 137999715794980) (lf 16577781927) (lf 16577781927))) (node (node (lf 4899020807) (lf 3391797) (lf 747687703466000420) (lf 4899020807)) (node (lf 106114751783085) (lf 98966650126366) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062970472097415308) (lf 900825484228100160) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8855504637150434525356) (lf 138004280049768) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161191059) (lf 3228003) (lf 1071953475720052784) (lf 14161191059)) (node (lf 135802102669479) (lf 136352327729216) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687688) (lf 1130493675550572552) (lf 123159866687688) (lf 123159866687688)) (node (lf 68727329415253) (lf 1130537662458789992) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1351717) (lf 13691543628) (lf 1099005866923688040) (lf 1351717)) (node (lf 1135012671898681516) (lf 8265006123018195828766) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1843421) (lf 138001058480142) (lf 1843421) (lf 1843421)) (node (lf 16712130793) (lf 6125057699778824273932) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1335435) (lf 3449251) (lf 882786896194338836) (lf 1335435)) (node (lf 130304007577765) (lf 963877534855512118) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874311) (lf 9298077843139431333934) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175145189) (lf 138001058676774) (lf 16175145189) (lf 16175145189))) (node (node (lf 1206988890263601156) (lf 3506497) (lf 118759605174308) (lf 1206988890263601156)) (node (lf 1466419) (lf 109962706092076) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 9371909865326282195008) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114734831) (lf 1130531062973005892) (lf 17114734831) (lf 17114734831))) (node (node (lf 5838725143) (lf 3260783) (lf 14497022032) (lf 5838725143)) (node (lf 136901614297269) (lf 139651667968076) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810587) (lf 118757658787848) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513076) (lf 972855593964519432) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8412526040113556504708) (lf 16644333688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 8265105202209998159902) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 738675560972320788) (lf 1892515) (lf 1892515)) (node (lf 2056315) (lf 972886380558991372) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000343173) (lf 3490073) (lf 6493992586751244533782) (lf 10000343173)) (node (lf 61026049810471) (lf 1144019866924638272) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 9150449850652492824628) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 1130537658029604902) (lf 16040943787) (lf 16040943787))) (node (node (lf 1215997189164187654) (lf 3375437) (lf 1044953871812460580) (lf 1215997189164187654)) (node (lf 11363716799950764670996) (lf 123156980039726) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 12544308434414017740820) (lf 9372062992111659581512) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 62129856913457) (lf 1062958374113345606) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 963870386419851398) (lf 3219847) (lf 8560181070686570725444) (lf 963870386419851398)) (node (lf 516123) (lf 136355548954736) (lf 516123) (lf 516123)) (node (lf 8389369941) (lf 1130493675819008012) (lf 8389369941) (lf 8389369941)) (node (lf 140204444672243) (lf 972874285662470152) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11208532105) (lf 900809546275553310) (lf 11208532105) (lf 11208532105)) (node (lf 1581245) (lf 9371756731943835041836) (lf 1581245) (lf 1581245)) (node (lf 7852564517) (lf 1071941933398343700) (lf 7852564517) (lf 7852564517)) (node (lf 16980484285) (lf 6493992582353198022670) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 2617368583) (lf 3260711) (lf 972885281718435862) (lf 2617368583)) (node (lf 131403384938639) (lf 112163272949836) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551710789) (lf 7379562420672666271798) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873069) (lf 1130533260654116912) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745353871) (lf 3539287) (lf 1044953871946678310) (lf 11745353871)) (node (lf 9002857884217955877012) (lf 105565330604086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164807) (lf 9298276029010826690656) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175177961) (lf 134150821412944) (lf 16175177961) (lf 16175177961))) (node (node (lf 10551960982613777399822) (lf 13087522846) (lf 1044953874094161990) (lf 10551960982613777399822)) (node (lf 1400987) (lf 8264925058224903012382) (lf 1400987) (lf 1400987)) (node (lf 1827031) (lf 1130531059214909452) (lf 1827031) (lf 1827031)) (node (lf 9372063017957968363734) (lf 1098953083654373384) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 15637815433) (lf 900827139401121836) (lf 15637815433) (lf 15637815433)) (node (lf 97926681079912863791333380) (lf 9298077842039919706156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 1130531059885998102) (lf 7047274567) (lf 7047274567)) (node (lf 17114833121) (lf 101164599869454) (lf 17114833121) (lf 17114833121))))) (node (node (node (node (lf 155659) (lf 1144052860462039232) (lf 8707610881700160389140) (lf 155659)) (node (lf 26941055131685) (lf 864790088998453300) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503794375) (lf 7527136368864564609070) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642313) (lf 1130531060825522212) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1122437) (lf 3408183) (lf 828759099465662500) (lf 1122437)) (node (lf 1450159) (lf 112160789856286) (lf 1450159) (lf 1450159)) (node (lf 16040845511) (lf 9371846814931498893376) (lf 16040845511) (lf 16040845511)) (node (lf 1957999) (lf 138004682702958) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 3178857) (lf 1062968271127281712) (lf 1220629)) (node (lf 105015642742935) (lf 13422461000) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354476007624) (lf 1130500272620437512) (lf 136354476007624) (lf 136354476007624)) (node (lf 66528306044981) (lf 1130534364192292972) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10773348923200854310916) (lf 688195) (lf 1099009165458571374) (lf 10773348923200854310916)) (node (lf 4362592287) (lf 8855337962174994251806) (lf 4362592287) (lf 4362592287)) (node (lf 942181) (lf 1130512367651176462) (lf 942181) (lf 942181)) (node (lf 136905775456441) (lf 7305649320498383061004) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1089541) (lf 3178761) (lf 891794095449096212) (lf 1089541)) (node (lf 8707709976289488486564) (lf 900825489529700416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120437257) (lf 9298122879135705120814) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803273) (lf 1130512369261789222) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1207006484530044932) (lf 3195205) (lf 882795692287361060) (lf 1207006484530044932)) (node (lf 12148170899) (lf 123156845821996) (lf 12148170899) (lf 12148170899)) (node (lf 1513271053890756680) (lf 9298276011418640646208) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203773485231) (lf 1130534361507938372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47832447049751) (lf 3457393) (lf 127557845844072) (lf 47832447049751)) (node (lf 12953526453) (lf 16643981396) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 1062934733338279944) (lf 1826971) (lf 1826971)) (node (lf 1135043461982748852) (lf 666607517010395144) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10847144907794593103878) (lf 16912449603) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114325167) (lf 8855446048566051340318) (lf 17114325167) (lf 17114325167)) (node (lf 1990851) (lf 792718756500865044) (lf 1990851) (lf 1990851)) (node (lf 2072827) (lf 1107962482066587660) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074117765) (lf 3440927) (lf 738672807629848598) (lf 11074117765)) (node (lf 91277957943850287122169894) (lf 109964249694280) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044945627757707400) (lf 9150485879449511854132) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722712109) (lf 138001058758704) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1171595) (lf 3211601) (lf 8707908128071660404772) (lf 1171595)) (node (lf 103916265447589) (lf 139649654702126) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 8855446073854818779212) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722499121) (lf 1098987171132375110) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 18790662164) (lf 3441021) (lf 1098986069003206724) (lf 18790662164)) (node (lf 1564861) (lf 139654620758136) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 1130500272888872972) (lf 16980353229) (lf 16980353229)) (node (lf 140204444672215) (lf 7305793433487435923464) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15637815463) (lf 1080971123556745246) (lf 15637815463) (lf 15637815463)) (node (lf 1581233) (lf 7527136367765052981292) (lf 1581233) (lf 1581233)) (node (lf 15638241477) (lf 1130538756333289492) (lf 15638241477) (lf 15638241477)) (node (lf 14093884496544902529118) (lf 738668409583337486) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 118757322784790) (lf 4765048839)) (node (lf 8781505959783715651726) (lf 136350381572180) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 8855301946572114755638) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 1130537658700693552) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1171593) (lf 3490139) (lf 118759605272624) (lf 1171593)) (node (lf 65424633258007) (lf 117659958689846) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609976533143) (lf 137997836312584) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986913395) (lf 138004280311912) (lf 7986913395) (lf 7986913395))) (node (node (lf 1581215) (lf 11678277678) (lf 127557845188688) (lf 1581215)) (node (lf 1548349) (lf 7084360459103108497438) (lf 1548349) (lf 1548349)) (node (lf 1826975) (lf 1130534357749841932) (lf 1826975) (lf 1826975)) (node (lf 9372063017957162926262) (lf 1071975467697684488) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1044931881714614408) (lf 1080971124496269356) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 112713432342661) (lf 9298167914032467279916) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 1130538756467507222) (lf 7449927719) (lf 7449927719)) (node (lf 17114800321) (lf 1071934784022380558) (lf 17114800321) (lf 17114800321))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 9002803822876323872788) (lf 1204357)) (node (lf 59926403915789) (lf 1116991674574110772) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503909063) (lf 9150449847353957941294) (lf 15503909063) (lf 15503909063)) (node (lf 13282196226605860044872) (lf 1130534359360454692) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1006739467) (lf 3391803) (lf 972874287541518372) (lf 1006739467)) (node (lf 16174686383) (lf 131951999451166) (lf 16174686383) (lf 16174686383)) (node (lf 122059348295822) (lf 9298077853035035983936) (lf 122059348295822) (lf 122059348295822)) (node (lf 69826438324271) (lf 891820488761327684) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10000416900) (lf 3342697) (lf 8781695110963702595632) (lf 10000416900)) (node (lf 7010591510958326464662) (lf 138551887888456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 882790748243132424) (lf 761883) (lf 761883)) (node (lf 112434528969722038816768052) (lf 1108015258960576620) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11611185285) (lf 14362001475) (lf 9076897092324469669996) (lf 11611185285)) (node (lf 8523341879) (lf 7896125284738862252062) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 1044920335231418382) (lf 1892581) (lf 1892581)) (node (lf 16712114361) (lf 828759097855049740) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 4630585349) (lf 3326217) (lf 1071938082557263892) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 105558753960000) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119310502125765) (lf 7084369478396991160372) (lf 119310502125765) (lf 119310502125765)) (node (lf 9150666052579048063176) (lf 138003206160422) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13758472325) (lf 3162439) (lf 972886382169604132) (lf 13758472325)) (node (lf 16308920467) (lf 139649520484396) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 1080973869248577608) (lf 16309215443) (lf 16309215443)) (node (lf 16040911023) (lf 1130538759554515012) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985488007) (lf 3277175) (lf 1062977067757174888) (lf 100615985488007)) (node (lf 1116998273120780468) (lf 131955757547606) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056395) (lf 1098963530357309448) (lf 2056395) (lf 2056395)) (node (lf 69827109511271) (lf 972859992011096072) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 15503581351) (lf 17047249022) (lf 15503581351) (lf 15503581351)) (node (lf 1441187619047702576) (lf 9298275992726942973982) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315726437) (lf 138001058529300) (lf 7315726437) (lf 7315726437)) (node (lf 2072701) (lf 9076861010750892507148) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221798021) (lf 3195173) (lf 9002749780780306956310) (lf 13221798021)) (node (lf 91277957943849737030778894) (lf 1080973874818842696) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7181279307) (lf 1135006070466052148) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930637) (lf 1130512369932877872) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1302671) (lf 3391829) (lf 792724799251415078) (lf 1302671)) (node (lf 134702591025317) (lf 112162266251316) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419007622332438) (lf 1117010363385823316) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13577312605488510795824) (lf 14496784464) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 253979) (lf 3383707) (lf 1071975471724216388) (lf 253979)) (node (lf 2056381) (lf 7379472335485979164702) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 1130511268005314572) (lf 8523620447) (lf 8523620447)) (node (lf 136905775308983) (lf 9002893888271801679880) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12416589989) (lf 1144021518340046878) (lf 12416589989) (lf 12416589989)) (node (lf 680003) (lf 7527172396562072010796) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 792718756635082774) (lf 15906676901) (lf 15906676901)) (node (lf 115457101795695841518534718) (lf 8781388847497343172622) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355786375) (lf 3506479) (lf 1062968269382451222) (lf 13355786375)) (node (lf 35737416622125) (lf 1144031966183538774) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629957) (lf 9298059833138968330294) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091565) (lf 138001864130628) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11879424137) (lf 3408225) (lf 1107986675215024176) (lf 11879424137)) (node (lf 11437512784544503578646) (lf 138550679928886) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002144061571222) (lf 698134917183275016) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662547) (lf 138004682965102) (lf 16443662547) (lf 16443662547))) (node (node (lf 303139) (lf 12080144436) (lf 135254426697808) (lf 303139)) (node (lf 4094074925) (lf 9150395795362336374814) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818524) (lf 1130538755796418572) (lf 193520556818524) (lf 193520556818524)) (node (lf 1693419988264583272) (lf 6051171644292049518604) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1400875) (lf 878307492130979886) (lf 1400875) (lf 1400875)) (node (lf 918844288368394372) (lf 7527082325669036064814) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040927463) (lf 1130500274499485732) (lf 16040927463) (lf 16040927463)) (node (lf 16980582641) (lf 9076861011850404134926) (lf 16980582641) (lf 16980582641))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 118759605043220) (lf 1204359)) (node (lf 130304007577771) (lf 864791188510081078) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 8855337970971087274030) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 1130538757407031332) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476787339) (lf 3375425) (lf 9002803831672416895012) (lf 11476787339)) (node (lf 16174686381) (lf 95669054717996) (lf 16174686381) (lf 16174686381)) (node (lf 1071978770662473870) (lf 1135012667535818816) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194347) (lf 118760409694235) (lf 16175194347) (lf 16175194347))) (node (node (lf 12080816260) (lf 3244397) (lf 107764488208452) (lf 12080816260)) (node (lf 9076653869361651826838) (lf 123158993305676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 1130512367248523272) (lf 1827037) (lf 1827037)) (node (lf 139104933028021) (lf 1108016360619688046) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15369281669) (lf 15033983072) (lf 15369281669) (lf 15369281669)) (node (lf 12953575607) (lf 9371864810638310735902) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 1130534357884059662) (lf 1876131) (lf 1876131)) (node (lf 16712016057) (lf 101164465651724) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 2483200005) (lf 3211535) (lf 1098997066267262996) (lf 2483200005)) (node (lf 26941189316623) (lf 1116998271643877440) (lf 26941189316623) (lf 26941189316623)) (node (lf 119310502125705) (lf 7379562419573154644020) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960235) (lf 1130533259983028262) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3342663) (lf 1062939679261327396) (lf 1171471)) (node (lf 64324987297813) (lf 109962840309806) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 9150666034429723279432) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 118760544624710) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 819742003734659206) (lf 3424633) (lf 1071986466035187820) (lf 819742003734659206)) (node (lf 499739) (lf 131956428636256) (lf 499739) (lf 499739)) (node (lf 6510321749) (lf 698136016963354636) (lf 6510321749) (lf 6510321749)) (node (lf 69826975260727) (lf 972867688592605192) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 127005875364007) (lf 810737553727979550) (lf 127005875364007) (lf 127005875364007)) (node (lf 175926223028272) (lf 8264925065921484406828) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852630117) (lf 85222083919892) (lf 7852630117) (lf 7852630117)) (node (lf 14020088513050138345532) (lf 8707529813608332689422) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 972874286601994262) (lf 1543577607)) (node (lf 131404458762415) (lf 1144024267454660680) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758980235) (lf 9298167918430513791028) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 138003206242352) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222795) (lf 3359063) (lf 891803991053746214) (lf 11745222795)) (node (lf 6936804533563976614036) (lf 131953475846196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653084887) (lf 1117024657037197396) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175194349) (lf 129752774836304) (lf 16175194349) (lf 16175194349))) (node (node (lf 1302559) (lf 3506559) (lf 1044943972181082182) (lf 1302559)) (node (lf 2056383) (lf 9150359766565317345310) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 137998105182220) (lf 8523603999) (lf 8523603999)) (node (lf 140204310323415) (lf 9002902895471056437256) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15637880997) (lf 864785697394393132) (lf 15637880997) (lf 15637880997)) (node (lf 1728707) (lf 9371846803936382615596) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 891797948437413910) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17114718399) (lf 972868788506902542) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 11208417415) (lf 3244337) (lf 6494001601647080685604) (lf 11208417415)) (node (lf 1369155862660497452) (lf 1144050655733727352) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 990904631520952460) (lf 9298122883533751631926) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 130307497500845) (lf 16845832272) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1204243) (lf 3514795) (lf 972886382974910512) (lf 1204243)) (node (lf 135802102669491) (lf 12885590080) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709622509769) (lf 698139315229851656) (lf 123709622509769) (lf 123709622509769)) (node (lf 9224480056519836713138) (lf 1130533264412213352) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351843) (lf 12885450816) (lf 1108015258624950352) (lf 1351843)) (node (lf 12953559213) (lf 819741999237611550) (lf 12953559213) (lf 12953559213)) (node (lf 15101321433) (lf 747682759824424974) (lf 15101321433) (lf 15101321433)) (node (lf 16712130805) (lf 972858892767887372) (lf 16712130805) (lf 16712130805))) (node (node (lf 7181033515) (lf 1080959579020197934) (lf 7181033515) (lf 7181033515)) (node (lf 1630279) (lf 7084369475098456277038) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1130511269615927332) (lf 16577847527) (lf 16577847527)) (node (lf 16980517057) (lf 828752501322055700) (lf 16980517057) (lf 16980517057)))))) (node (node (node (node (node (lf 548869) (lf 16175079617) (lf 828753600833699860) (lf 548869)) (node (lf 15772016811) (lf 1144021519413788718) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 8855256906177794457646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 118758262923300) (lf 15503777959) (lf 15503777959))) (node (node (lf 4899020805) (lf 3424565) (lf 972868789983297572) (lf 4899020805)) (node (lf 11879702701) (lf 100066161770526) (lf 11879702701) (lf 11879702701)) (node (lf 16040681671) (lf 8855337980866691924032) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007368015970476) (lf 129754721378412) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12013723795) (lf 3260771) (lf 1098975073886928944) (lf 12013723795)) (node (lf 135802102669463) (lf 138551351017536) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354476007638) (lf 747682759421771784) (lf 136354476007638) (lf 136354476007638)) (node (lf 68727329415221) (lf 1108013062084804712) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 55528894341157) (lf 13690830915) (lf 1108013066178445416) (lf 55528894341157)) (node (lf 1564735) (lf 8855301933377975222302) (lf 1564735) (lf 1564735)) (node (lf 1843417) (lf 882790748645785614) (lf 1843417) (lf 1843417)) (node (lf 16712130777) (lf 6493992581253686394892) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1597579) (lf 3482023) (lf 972885281584218132) (lf 1597579)) (node (lf 130304812884133) (lf 1116992774085738550) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120453641) (lf 9371864819434403758126) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835899593) (lf 882796796832153638) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1207006482449645572) (lf 3522881) (lf 1044936279626416164) (lf 1207006482449645572)) (node (lf 3691421747) (lf 112161729380396) (lf 3691421747) (lf 3691421747)) (node (lf 1513262256791060552) (lf 9371954901322555981888) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140203907735727) (lf 1062957274601717828) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3691175943) (lf 3285391) (lf 127555697705040) (lf 3691175943)) (node (lf 12953526455) (lf 14362001492) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 138003205914632) (lf 1827027) (lf 1827027)) (node (lf 1135043461982863540) (lf 828743704423596040) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1368103) (lf 16643981379) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 8855401012569777553438) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 1130493676355878932) (lf 1990891) (lf 1990891)) (node (lf 1024123) (lf 118756651696140) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11074084997) (lf 3522841) (lf 828752501456273430) (lf 11074084997)) (node (lf 61026049810447) (lf 918844286085726280) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668906121) (lf 9298023803242437673012) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 1107976778201088038) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1215997190170861574) (lf 3391821) (lf 1062968270321975332) (lf 1215997190170861574)) (node (lf 101716973740197) (lf 131953073193006) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726246480931749908) (lf 9372081006510169096264) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856716849) (lf 1130533262130511942) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7896026205551422750854) (lf 3375485) (lf 9002902928456405270596) (lf 7896026205551422750854)) (node (lf 1007679) (lf 138554572243056) (lf 1007679) (lf 1007679)) (node (lf 8389369933) (lf 747682759690207244) (lf 8389369933) (lf 8389369933)) (node (lf 136905775538391) (lf 101164197216264) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 15637733541) (lf 900827138461597726) (lf 15637733541) (lf 15637733541)) (node (lf 12953526449) (lf 7379517379178834346028) (lf 12953526449) (lf 12953526449)) (node (lf 6778560549) (lf 1130534358286712852) (lf 6778560549) (lf 6778560549)) (node (lf 9335178535360133824700) (lf 828752500919402510) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764852231) (lf 3309863) (lf 8707745990788493377558) (lf 4764852231)) (node (lf 7010555477762724118670) (lf 963882483530252364) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162629) (lf 7527136373262611120182) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 1071953478740197424) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9597722761) (lf 3359067) (lf 1071975469710950438) (lf 9597722761)) (node (lf 9002857885867424645268) (lf 109963377180726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 9372063005305799114848) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175177905) (lf 138005084799056) (lf 16175177905) (lf 16175177905))) (node (node (lf 10671546511) (lf 11544059948) (lf 1062968272603676742) (lf 10671546511)) (node (lf 2056363) (lf 8855220868584682405918) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 1062934733606715404) (lf 17114587351) (lf 17114587351)) (node (lf 9372063017957968363702) (lf 1107960283043332104) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15637880969) (lf 918828892922937388) (lf 15637880969) (lf 15637880969)) (node (lf 97926681115941660810297348) (lf 9371864818334892130348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 1062934734277804054) (lf 7047274535) (lf 7047274535)) (node (lf 17114833089) (lf 972885281181564942) (lf 17114833089) (lf 17114833089))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144052859925168320) (lf 8781397857995132813332) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 900818886352986164) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512007) (lf 864786791604420654) (lf 13490512007) (lf 13490512007)) (node (lf 13282196226605860044900) (lf 1062939682415673380) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13490004101) (lf 3424567) (lf 7231916400593078714404) (lf 13490004101)) (node (lf 16174686383) (lf 10603888670) (lf 16174686383) (lf 16174686383)) (node (lf 14966907023) (lf 918839882737614912) (lf 14966907023) (lf 14966907023)) (node (lf 62129856929839) (lf 138005085356148) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3556941829) (lf 3211625) (lf 1071975470382039088) (lf 3556941829)) (node (lf 135802505322663) (lf 123158724870216) (lf 135802505322663) (lf 135802505322663)) (node (lf 778333) (lf 101165472743432) (lf 778333) (lf 778333)) (node (lf 66528305913909) (lf 1130537662727225452) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10773348927598900822020) (lf 1597524) (lf 8781713156148537688168) (lf 10773348927598900822020)) (node (lf 8523358271) (lf 9150485867354883948574) (lf 8523358271) (lf 8523358271)) (node (lf 876647) (lf 85221681266702) (lf 876647) (lf 876647)) (node (lf 136905775325369) (lf 738667310071709708) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 872488965) (lf 3211529) (lf 118757188567060) (lf 872488965)) (node (lf 8707655931444491223180) (lf 900827140743299136) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259970569) (lf 9150593962542034059310) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712081641) (lf 91269867634726) (lf 16712081641) (lf 16712081641))) (node (node (lf 11610988683) (lf 3227973) (lf 972885282657959972) (lf 11610988683)) (node (lf 16308936883) (lf 131952938975276) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078755400) (lf 9372081002112122585152) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040943791) (lf 1098986071620747332) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985488019) (lf 3482023) (lf 129756869099628) (lf 100615985488019)) (node (lf 136902151184565) (lf 16912449620) (lf 136902151184565) (lf 136902151184565)) (node (lf 1728715) (lf 1130533257969762312) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 972858892499451912) (lf 2023543) (lf 2023543))) (node (node (lf 10847144912192639614982) (lf 16913031292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114325151) (lf 9371954882630858309662) (lf 17114325151) (lf 17114325151)) (node (lf 1990819) (lf 101165002088468) (lf 1990819) (lf 1990819)) (node (lf 2089211) (lf 1044953870201847820) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221601413) (lf 3490079) (lf 972867689532129302) (lf 13221601413)) (node (lf 91277957880799342247591950) (lf 963880284506996808) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044953874296258696) (lf 9298059832039456702516) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792478797) (lf 882802294390292528) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11745222791) (lf 3244369) (lf 8781695104366632828964) (lf 11745222791)) (node (lf 103916265447573) (lf 100067638165556) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672326) (lf 9298167931624653324364) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 62129454063665) (lf 1130537660177088582) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18790662152) (lf 3506557) (lf 1107993268392165444) (lf 18790662152)) (node (lf 1548467) (lf 139654889193596) (lf 1548467) (lf 1548467)) (node (lf 138553499295948) (lf 101165472776204) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204444672183) (lf 882780299124572168) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12416508041) (lf 1116982328389730334) (lf 12416508041) (lf 12416508041)) (node (lf 565315) (lf 7896071249239915102252) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 738675561106538518) (lf 15638241445) (lf 15638241445)) (node (lf 14093884496544902529086) (lf 972867688995258382) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 9597689991) (lf 3457325) (lf 1062931982679932950) (lf 9597689991)) (node (lf 8781505959783715618958) (lf 138549404860500) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947140) (lf 9371810780636921724982) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823949) (lf 1107982275759226928) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11879440521) (lf 3539291) (lf 1062950678941237296) (lf 11879440521)) (node (lf 65425170161703) (lf 123157516910646) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116066455) (lf 96767426125872) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852679219) (lf 129756868862060) (lf 7852679219) (lf 7852679219))) (node (node (lf 1843359) (lf 11677491246) (lf 129756868477008) (lf 1843359)) (node (lf 4362575925) (lf 7379508364282998194206) (lf 4362575925) (lf 4362575925)) (node (lf 17114587295) (lf 1098963530625744908) (lf 17114587295) (lf 17114587295)) (node (lf 9372058511608756486326) (lf 1098997065461956616) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1044936279761125512) (lf 1135014320024813612) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 125907571875973) (lf 9150666019036560490540) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986798663) (lf 747687708499165220) (lf 7986798663) (lf 7986798663)) (node (lf 17114734817) (lf 1044953870336065550) (lf 17114734817) (lf 17114734817))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 882806691967041556) (lf 1335429)) (node (lf 90671650296583557193433100) (lf 1135006073083625524) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430036103) (lf 9298023799943902789678) (lf 14430036103) (lf 14430036103)) (node (lf 13282196226605860028488) (lf 1098968479434702884) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 5033287691) (lf 3473723) (lf 8560081973902582349860) (lf 5033287691)) (node (lf 1450157) (lf 136350046027806) (lf 1450157) (lf 1450157)) (node (lf 130855441318030) (lf 9371864829330008408128) (lf 130855441318030) (lf 130855441318030)) (node (lf 110621361578709332567834670) (lf 1130512371275055172) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12080816274) (lf 3359083) (lf 8781713125362212110384) (lf 12080816274)) (node (lf 9076653869361651925158) (lf 139651399532616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778323) (lf 1130511267736879112) (lf 778323) (lf 778323)) (node (lf 139104933028083) (lf 1130538762238869612) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15369347237) (lf 14362894422) (lf 15369347237) (lf 15369347237)) (node (lf 4228243487) (lf 8855355976573503766558) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 1130531059349127182) (lf 1925349) (lf 1925349)) (node (lf 136905641238745) (lf 792710505600253964) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1409392645) (lf 3195149) (lf 1044953870738718740) (lf 1409392645)) (node (lf 1433647) (lf 963875879145463872) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 7379517383576880857140) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 1044926383417786406) (lf 1925227) (lf 1925227))) (node (node (lf 13758734477) (lf 3211591) (lf 8560181053094384680996) (lf 13758734477)) (node (lf 1482805) (lf 98967723868206) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1135017065582329928) (lf 14430134419) (lf 14430134419)) (node (lf 17114718383) (lf 108862053679174) (lf 17114718383) (lf 17114718383))) (node (node (lf 118208171532423) (lf 3342711) (lf 1071984267011932264) (lf 118208171532423)) (node (lf 516157) (lf 136353804124246) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 1130537656016338952) (lf 1663131) (lf 1663131)) (node (lf 69827109511255) (lf 8707538817509052563464) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12282290311) (lf 878296495940796446) (lf 12282290311) (lf 12282290311)) (node (lf 1441187619047702576) (lf 9372062969021915398174) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 882790749048438804) (lf 7852597349) (lf 7852597349)) (node (lf 14020088513050675347548) (lf 6051198666989325418510) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7231862348606289805445) (lf 3227941) (lf 9076536757075279380502) (lf 7231862348606289805445)) (node (lf 97318524510351) (lf 1117002669690388552) (lf 97318524510351) (lf 97318524510351)) (node (lf 12175328511995280900106) (lf 8265105214304626065460) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68727060930605) (lf 96767425773616) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1433743) (lf 3424597) (lf 972874287675736102) (lf 1433743)) (node (lf 134702591025301) (lf 12080283700) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856248573974) (lf 1144031961552699476) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13577312605488242360368) (lf 16846094416) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1302683) (lf 3408255) (lf 1098997069488488516) (lf 1302683)) (node (lf 1564851) (lf 7527046288075924013086) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 891797947766325260) (lf 6510338079) (lf 6510338079)) (node (lf 140204310421719) (lf 891787498379329544) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11879620745) (lf 783720904101576748) (lf 11879620745) (lf 11879620745)) (node (lf 1614019) (lf 8855337969871575646252) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1130500273559961622) (lf 16443547845) (lf 16443547845)) (node (lf 17114783983) (lf 9002749776382260445198) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 10134610055) (lf 3522863) (lf 1071975468637208598) (lf 10134610055)) (node (lf 62125695688749) (lf 1135039060579942512) (lf 62125695688749) (lf 62125695688749)) (node (lf 121509793800333) (lf 7896125297933001785398) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 108864000450630) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1450125) (lf 3440993) (lf 882802289357127728) (lf 1450125)) (node (lf 11437512780695877238806) (lf 139650191573046) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076770979996205891734) (lf 1130480481410842632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443662515) (lf 138005085618292) (lf 16443662515) (lf 16443662515))) (node (node (lf 319523) (lf 12215148598) (lf 1062977062656868432) (lf 319523)) (node (lf 8389107765) (lf 9297969747952281223198) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 698139315632504846) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 206716307161204) (lf 972855594232954892) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3154485291) (lf 900815593925050414) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 8264952088618760306734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 101166076878884) (lf 16577798375) (lf 16577798375)) (node (lf 16980582625) (lf 972859992816402452) (lf 16980582625) (lf 16980582625))))) (node (node (node (node (lf 1335431) (lf 3326211) (lf 1062950677062189076) (lf 1335431)) (node (lf 130303739125925) (lf 900819991971561526) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453701) (lf 9298059828740921819182) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016103) (lf 792724804284579878) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624270987) (lf 3408193) (lf 9076590807967389319204) (lf 13624270987)) (node (lf 1581233) (lf 98967589650476) (lf 1581233) (lf 1581233)) (node (lf 53331750395977) (lf 1144019866924777536) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090799) (lf 118760410406980) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 3162479) (lf 118760410644548) (lf 1237015)) (node (lf 9076653868811560468630) (lf 131955086458956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 85221278613512) (lf 1810643) (lf 1810643)) (node (lf 136905641205941) (lf 1130538762373087342) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99517413499013) (lf 16107462768) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 1080950779504394270) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1107970730014720014) (lf 1925351) (lf 1925351)) (node (lf 16711884985) (lf 1062950676525318156) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 4630683653) (lf 3244303) (lf 8781713109969049321492) (lf 4630683653)) (node (lf 61026184060967) (lf 1116998268757762112) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147913) (lf 864790090139303988) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 1071947981182058534) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603750411) (lf 3375433) (lf 1071946878650286116) (lf 25840603750411)) (node (lf 11363464594523139899412) (lf 112161863598126) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12544308438262509879364) (lf 9298239987019668127816) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856946257) (lf 138003206422598) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963857191810515078) (lf 3449251) (lf 1108015263054217324) (lf 963857191810515078)) (node (lf 1007677) (lf 136354475212896) (lf 1007677) (lf 1007677)) (node (lf 6510321741) (lf 698139315498287116) (lf 6510321741) (lf 6510321741)) (node (lf 69826975162423) (lf 747672310303211528) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 8486322024707295297670) (lf 819744752982736926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 175926223011888) (lf 810742496564248620) (lf 175926223011888) (lf 175926223011888)) (node (lf 7315693637) (lf 1044920335634071572) (lf 7315693637) (lf 7315693637)) (node (lf 114852565098911132447113276) (lf 6051207674188580175886) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 101165136740374) (lf 2617319431)) (node (lf 96218744414351) (lf 1144024264971190339) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925323) (lf 9371954894725486215220) (lf 1925323) (lf 1925323)) (node (lf 110016382146554406048989228) (lf 1044931880975925296) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96217938911367) (lf 3408215) (lf 972886382303821862) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 136351522422836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 1135039055815114836) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192107185) (lf 138004547862608) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10551816850382935736334) (lf 3539327) (lf 1062958370958999622) (lf 10551816850382935736334)) (node (lf 1466539) (lf 7084333437505344225310) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 118757658820620) (lf 15101321431) (lf 15101321431)) (node (lf 140204310323383) (lf 118756383260680) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15637717129) (lf 878307491996762156) (lf 15637717129) (lf 15637717129)) (node (lf 1613893) (lf 8265060173910305767468) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1130512368188047382) (lf 1892455) (lf 1892455)) (node (lf 9408965512754617893054) (lf 828759097989267470) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355901063) (lf 3195187) (lf 828753601907441700) (lf 13355901063)) (node (lf 1369155863667154990) (lf 1144050653250650179) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1062962225558880396) (lf 9371909859828724056118) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127393965) (lf 14497022107) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3422740499) (lf 3539297) (lf 118759067615280) (lf 3422740499)) (node (lf 105015777091735) (lf 117660629778496) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930391) (lf 698140414741495816) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007157) (lf 1071984265065775208) (lf 2007157) (lf 2007157))) (node (node (lf 1368227) (lf 13087801408) (lf 1108016358136594512) (lf 1368227)) (node (lf 12685058221) (lf 8264961087021922041886) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 1130494775464869902) (lf 1843423) (lf 1843423)) (node (lf 136905775554793) (lf 8781316788803793485836) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745468587) (lf 1080971124630487086) (lf 11745468587) (lf 11745468587)) (node (lf 56630687899719) (lf 7379517380278345973806) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911047) (lf 891802896575283236) (lf 16040911047) (lf 16040911047)) (node (lf 16980385985) (lf 7305649324896429572116) (lf 16980385985) (lf 16980385985)))))) (node (node (node (node (node (lf 90119) (lf 1144052860462170336) (lf 747678907372978196) (lf 90119)) (node (lf 8633859947400709554314) (lf 819754099167117364) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736550504384708614) (lf 9297978763947629002798) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 138003206144036) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1188989884648439812) (lf 3522869) (lf 8560036937906308562980) (lf 1188989884648439812)) (node (lf 132503030849709) (lf 105563719991326) (lf 132503030849709) (lf 132503030849709)) (node (lf 13624729743) (lf 9150485886046581620800) (lf 13624729743) (lf 13624729743)) (node (lf 9298226494919463764140) (lf 138004548485228) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161207443) (lf 3309923) (lf 1107982273275887664) (lf 14161207443)) (node (lf 100617327796375) (lf 139650862661696) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354006221000) (lf 1130494775062216712) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727597867093) (lf 1130538761970434152) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10773132750418740527108) (lf 13691805772) (lf 1071986468182671468) (lf 10773132750418740527108)) (node (lf 4362592311) (lf 7527172388865490616350) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 1130511268139532302) (lf 843877) (lf 843877)) (node (lf 16712130745) (lf 828752500785184780) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1335443) (lf 3547567) (lf 8560172037099036901396) (lf 1335443)) (node (lf 130303739076749) (lf 1116999922186387510) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 1135002771931168814) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016101) (lf 1130511269750145062) (lf 16712016101) (lf 16712016101))) (node (node (lf 9887797121270128132100) (lf 3547567) (lf 1062950678135930916) (lf 9887797121270128132100)) (node (lf 92487031301390908245950482) (lf 11543412780) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1513271052884082760) (lf 9150666030031676768320) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16175194287) (lf 1130533261996294212) (lf 16175194287) (lf 16175194287))) (node (node (lf 5838921751) (lf 3342703) (lf 129754720993360) (lf 5838921751)) (node (lf 136902151184567) (lf 15033172052) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827019) (lf 1044920334828765192) (lf 1827019) (lf 1827019)) (node (lf 1117027414004498612) (lf 7231790284410349322248) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10846928735012479320070) (lf 16644595832) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 17114325175) (lf 9298122870339612098590) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 747682760227078164) (lf 1925315) (lf 1925315)) (node (lf 1040507) (lf 1062926485121794060) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 7231862349700968775702) (lf 13221568645)) (node (lf 34637770711055) (lf 918844288233209928) (lf 34637770711055) (lf 34637770711055)) (node (lf 1044953874296258756) (lf 8265042163909842763828) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941613) (lf 1130538757541249062) (lf 1941613) (lf 1941613))) (node (node (lf 10671480971) (lf 3490125) (lf 1071975469576732708) (lf 10671480971)) (node (lf 101716973740181) (lf 136351119769646) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262509764628) (lf 1135019264605585484) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 62129722695761) (lf 1071965573368102982) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675913) (lf 3391869) (lf 118760409792580) (lf 1543675913)) (node (lf 417835) (lf 139654083887216) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 1130494775330652172) (lf 15101305037) (lf 15101305037)) (node (lf 136905775538359) (lf 118759604944904) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12416589991) (lf 918841536971112478) (lf 12416589991) (lf 12416589991)) (node (lf 12953526449) (lf 7527091331768779194412) (lf 12953526449) (lf 12953526449)) (node (lf 15906709733) (lf 1098963531162615828) (lf 15906709733) (lf 15906709733)) (node (lf 2089087) (lf 7231862345302922264590) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617434119) (lf 3326247) (lf 972886381230080022) (lf 2617434119)) (node (lf 8781505959783715651750) (lf 1080976073842098252) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 7896071254737473241142) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 1130534360165761072) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171597) (lf 3391835) (lf 1108004266729979942) (lf 1171597)) (node (lf 1499191) (lf 112162400469046) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 9298276037806919712880) (lf 135804116164759) (lf 135804116164759)) (node (lf 16175145137) (lf 138005219033168) (lf 16175145137) (lf 16175145137))) (node (node (lf 12819095703) (lf 11543273516) (lf 1071975471858434118) (lf 12819095703)) (node (lf 2056347) (lf 9150368773764572102686) (lf 2056347) (lf 2056347)) (node (lf 14967038111) (lf 1130533258238197772) (lf 14967038111) (lf 14967038111)) (node (lf 9372063017957968232630) (lf 1044953869933412360) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 828759099600830600) (lf 918841537910636588) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 97926681115943859833552900) (lf 8265105209906579554348) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986864231) (lf 1071941933532561430) (lf 7986864231) (lf 7986864231)) (node (lf 17114800369) (lf 891790796914212878) (lf 17114800369) (lf 17114800369))))) (node (node (node (node (lf 1106053) (lf 1144050660901912768) (lf 828759098391920660) (lf 1106053)) (node (lf 59926672416805) (lf 98966985932852) (lf 59926672416805) (lf 59926672416805)) (node (lf 127008023060679) (lf 7896071250339426730030) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960349040712) (lf 1130533259848810532) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13490004101) (lf 3506487) (lf 7305703376888051138596) (lf 13490004101)) (node (lf 12953460911) (lf 117658348077086) (lf 12953460911) (lf 12953460911)) (node (lf 16040648847) (lf 8855355995265201438784) (lf 16040648847) (lf 16040648847)) (node (lf 69826572574823) (lf 138005219573878) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5704687637) (lf 3228009) (lf 1098997068146311216) (lf 5704687637)) (node (lf 135802505322647) (lf 131954818023496) (lf 135802505322647) (lf 135802505322647)) (node (lf 761939) (lf 138001058430984) (lf 761939) (lf 761939)) (node (lf 68727329169461) (lf 1108015258624950299) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88255274414894044026257412) (lf 14362001443) (lf 9076861061328427384936) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 9298059819944828796958) (lf 4228309039) (lf 4228309039)) (node (lf 843843) (lf 137998239399950) (lf 843843) (lf 843843)) (node (lf 16712114409) (lf 972867688861040652) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1409359877) (lf 3227913) (lf 1044916484390387732) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 918841539252813888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874249) (lf 9372062977818008420398) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145161) (lf 137999850012710) (lf 16175145161) (lf 16175145161))) (node (node (lf 13758472331) (lf 3293509) (lf 8560172045895129923620) (lf 13758472331)) (node (lf 12282388627) (lf 136350985551916) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 8855355999663247949896) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 1130537660042870852) (lf 17114718439) (lf 17114718439))) (node (node (lf 118208171532435) (lf 3277173) (lf 134154915610740) (lf 118208171532435)) (node (lf 16711622837) (lf 17046683732) (lf 16711622837) (lf 16711622837)) (node (lf 2056403) (lf 1071941932593037320) (lf 2056403) (lf 2056403)) (node (lf 69827109511283) (lf 8559955857719852957704) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 12282355879) (lf 17046986878) (lf 12282355879) (lf 12282355879)) (node (lf 9371810785588483047582) (lf 9150666011339979096094) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8929278100447367282850) (lf 101165472841748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056435) (lf 1062968268711362572) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074183301) (lf 3522847) (lf 8560027923010472411158) (lf 11074183301)) (node (lf 91277957943850287122169870) (lf 1080973872671359048) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044953874296242312) (lf 9371846808334429126708) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68726792478765) (lf 1130511270421233712) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1171591) (lf 3342673) (lf 9076861023945032040484) (lf 1171591)) (node (lf 134702859493557) (lf 105565196386356) (lf 134702859493557) (lf 134702859493557)) (node (lf 12617996332616565440534) (lf 9372026965513663807564) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13577312605488510992464) (lf 1107994370387132486) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 18790645768) (lf 3539325) (lf 1044953873959944260) (lf 18790645768)) (node (lf 1548459) (lf 6420241643651337650206) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 138001058463756) (lf 1826911) (lf 1826911)) (node (lf 136905775440087) (lf 972885280778911752) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 15637880999) (lf 1135014319085289502) (lf 15637880999) (lf 15637880999)) (node (lf 581699) (lf 8265006130714777223212) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 747682760361295894) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544902398014) (lf 8560027918612425900046) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10134560903) (lf 3359023) (lf 1098960780235767830) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 138551552344148) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 8265042165009354391606) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 1130538758212337712) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1450127) (lf 3318163) (lf 1071957878195994672) (lf 1450127)) (node (lf 65424633159703) (lf 131953610063926) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 138004682096667) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986896947) (lf 138004548747372) (lf 7986896947) (lf 7986896947))) (node (node (lf 1843393) (lf 13087653934) (lf 130856380121168) (lf 1843393)) (node (lf 4362575917) (lf 810734799982854174) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1130537656284774412) (lf 1843297) (lf 1843297)) (node (lf 2039929) (lf 1108004264716713992) (lf 2039929) (lf 2039929))) (node (node (lf 1044936280432230536) (lf 819750800632234030) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 125907840311429) (lf 9372026947921477763116) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986798631) (lf 1130494776941264932) (lf 7986798631) (lf 7986798631)) (node (lf 17114734785) (lf 1062968268845580302) (lf 17114734785) (lf 17114734785))))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 891813891221798932) (lf 1597573)) (node (lf 90673421238059478307651620) (lf 1144013272338382900) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15503777927) (lf 9371810776238875213870) (lf 15503777927) (lf 15503777927)) (node (lf 136905372803303) (lf 1130537657895387172) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9597722763) (lf 3506491) (lf 8707655926492527198244) (lf 9597722763)) (node (lf 16174686381) (lf 138549069316126) (lf 16174686381) (lf 16174686381)) (node (lf 130856783528078) (lf 963875879145603136) (lf 130856783528078) (lf 130856783528078)) (node (lf 13503521126143666995246) (lf 107762542051396) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 98966046916740) (lf 3391851) (lf 9076861030542101807152) (lf 98966046916740)) (node (lf 9076653869361651925142) (lf 13690896460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778267) (lf 891787497707888648) (lf 778267) (lf 778267)) (node (lf 136905641320629) (lf 1099009161364930670) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12148056197) (lf 15033720928) (lf 12148056197) (lf 12148056197)) (node (lf 8523341871) (lf 9150503881753393463326) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 1062934733740933134) (lf 1990885) (lf 1990885)) (node (lf 136905641107641) (lf 972874285930905612) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 2483134469) (lf 3244301) (lf 1062968269248233492) (lf 2483134469)) (node (lf 26941189349415) (lf 1080969474624847936) (lf 26941189349415) (lf 26941189349415)) (node (lf 110514274869385) (lf 8264961099116549947444) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 1130531060959739942) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835717) (lf 3227975) (lf 118758262308900) (lf 112711552835717)) (node (lf 29140480991253) (lf 100067235512366) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309182611) (lf 9150593976835685220424) (lf 16309182611) (lf 16309182611)) (node (lf 9372026984762366017710) (lf 138001997496390) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118209782210711) (lf 3375481) (lf 1099005864776204392) (lf 118209782210711)) (node (lf 499763) (lf 138552827412566) (lf 499763) (lf 499763)) (node (lf 9224371956932425629850) (lf 1107970729612066824) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69827109511223) (lf 6493992579054663139336) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15503646887) (lf 783715955963707422) (lf 15503646887) (lf 15503646887)) (node (lf 175926223028284) (lf 9372080983420424912926) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258181) (lf 891797948303196180) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675347516) (lf 828743704826249230) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1105927) (lf 3260709) (lf 972868789043773462) (lf 1105927)) (node (lf 97318524477583) (lf 1117002666804314179) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679563) (lf 8855446060660679245876) (lf 1679563) (lf 1679563)) (node (lf 62129722466349) (lf 138000521101360) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911371) (lf 3490133) (lf 118759605190694) (lf 96217938911371)) (node (lf 103915996881045) (lf 117659824472116) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 1117015860944044116) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577312604388730732592) (lf 127553751547984) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1269907) (lf 3441023) (lf 9076861041537218084932) (lf 1269907)) (node (lf 1564843) (lf 8264916051025648255006) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 1130512367516958732) (lf 8523604055) (lf 8523604055)) (node (lf 140204310421687) (lf 972886380290555912) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15637815461) (lf 878297596391964716) (lf 15637815461) (lf 15637815461)) (node (lf 1630403) (lf 9150485875051465343020) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 138001058545686) (lf 16443547813) (lf 16443547813)) (node (lf 17114783935) (lf 9076536752677232869390) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 11208351879) (lf 3178801) (lf 1108004265656238102) (lf 11208351879)) (node (lf 62126769446959) (lf 1135043456478969976) (lf 62126769446959) (lf 62126769446959)) (node (lf 130305886822541) (lf 9298077847537477845046) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 138001998348358) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1450121) (lf 3473761) (lf 972885283463266352) (lf 1450121)) (node (lf 11437512784544503480342) (lf 109964048269376) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798002144061472918) (lf 698136016694919176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880275) (lf 138005219836022) (lf 16577880275) (lf 16577880275))) (node (node (lf 352291) (lf 12214362166) (lf 1071984262045827152) (lf 352291)) (node (lf 8389107757) (lf 7379517371482252951582) (lf 8389107757) (lf 8389107757)) (node (lf 193520556818512) (lf 698140415144149006) (lf 193520556818512) (lf 193520556818512)) (node (lf 206716307161192) (lf 6124985642184786214924) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7181017131) (lf 900827139535339566) (lf 7181017131) (lf 7181017131)) (node (lf 1026930679425286276) (lf 9150395804158429397038) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257863) (lf 138001058660388) (lf 15638257863) (lf 15638257863)) (node (lf 16980582593) (lf 6125057704176870785044) (lf 16980582593) (lf 16980582593))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1098979474081218580) (lf 1597575)) (node (lf 130303739125901) (lf 900827140072210486) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259987013) (lf 9371846805035894243374) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 1130500274633703462) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 3440961) (lf 891813892295540772) (lf 7453250302387237781643)) (node (lf 1974449) (lf 100067101294636) (lf 1974449) (lf 1974449)) (node (lf 62127843418185) (lf 8265105220901695832128) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194343) (lf 138003206406212) (lf 16175194343) (lf 16175194343))) (node (node (lf 2080563219) (lf 3211631) (lf 1062957276547874884) (lf 2080563219)) (node (lf 106115288719541) (lf 136353133035596) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 137997836746760) (lf 1810635) (lf 1810635)) (node (lf 139104664461493) (lf 630578719991365640) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125906229502117) (lf 16107044931) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575583) (lf 1116979577060229150) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 1130538755930636302) (lf 1990887) (lf 1990887)) (node (lf 136904835801273) (lf 972885281047347212) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 4630814725) (lf 3326223) (lf 9076861015148939018260) (lf 4630814725)) (node (lf 61026184060943) (lf 1135012670153392192) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906181) (lf 7896071253637961613364) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 1130534359494672422) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961448981879698046982) (lf 3457353) (lf 1098968476817162276) (lf 9961448981879698046982)) (node (lf 11363716799950764785700) (lf 11677630510) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12544200348022960848916) (lf 9372026963314640552008) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129856946225) (lf 1044943975603830854) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 963870386419851410) (lf 3539321) (lf 891820483728162884) (lf 963870386419851410)) (node (lf 516147) (lf 138553498501216) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 698140415009931276) (lf 8389402717) (lf 8389402717)) (node (lf 69826975031351) (lf 972868788104249352) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11879637157) (lf 864780749256523806) (lf 11879637157) (lf 11879637157)) (node (lf 12953575609) (lf 9150395803058917769260) (lf 12953575609) (lf 12953575609)) (node (lf 7315693605) (lf 1130531059751780372) (lf 7315693605) (lf 7315693605)) (node (lf 16980549869) (lf 972859992413749262) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 118759605059606) (lf 4764803079)) (node (lf 131403384971431) (lf 1144024269602144328) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663115) (lf 9150666023434607001652) (lf 1663115) (lf 1663115)) (node (lf 139104396091627) (lf 1130531061630828592) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671480967) (lf 3424599) (lf 118758396526630) (lf 10671480967)) (node (lf 9002857885867424759956) (lf 138550545711156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 9298239994716249522262) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175194345) (lf 130852286480464) (lf 16175194345) (lf 16175194345))) (node (node (lf 10551960965571011592206) (lf 10940039198) (lf 1098987168514834502) (lf 10551960965571011592206)) (node (lf 1466523) (lf 7379481342685233922078) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 138003205947404) (lf 1843423) (lf 1843423)) (node (lf 140204310192311) (lf 1044909887320621064) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12416589961) (lf 900814494413422636) (lf 12416589961) (lf 12416589961)) (node (lf 46734412161093) (lf 8855355984270085161004) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 85222218137622) (lf 7449944167) (lf 7449944167)) (node (lf 17114833145) (lf 792711605111881742) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 13356032135) (lf 3277107) (lf 7231871364596804927524) (lf 13356032135)) (node (lf 1369155863667154988) (lf 94568603549726) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1062970472097464460) (lf 9371954895824997842998) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368016167116) (lf 16846094520) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10134659219) (lf 3162467) (lf 1044931877553176624) (lf 10134659219)) (node (lf 135802505339063) (lf 123158187999296) (lf 135802505339063) (lf 135802505339063)) (node (lf 136903762043081) (lf 1130485978969063432) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528306159701) (lf 1130534363923857512) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1400995) (lf 13422362691) (lf 1062977069904658536) (lf 1400995)) (node (lf 16980091061) (lf 7379562407478526738462) (lf 16980091061) (lf 16980091061)) (node (lf 15101305049) (lf 792718756098211854) (lf 15101305049) (lf 15101305049)) (node (lf 136905775554777) (lf 828744804203675660) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11611234443) (lf 1116988376039227438) (lf 11611234443) (lf 11611234443)) (node (lf 12027736550504451858498) (lf 7527091332868290822190) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911015) (lf 1130512369127571492) (lf 16040911015) (lf 16040911015)) (node (lf 16712081633) (lf 738671708118220820) (lf 16712081633) (lf 16712081633)))))))
set_option maxRecDepth 524288 in
private def p40371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c060ba85ef05de06b20ded0bb216242dc0de90b88d2b014498445ed82ea17c40d644018faa42f20ded30b037a43040e5c5ed24d906f6980908300be4c2c04388331132249c45d8789037a0c0c85041bd8bf205f41e781bd039608d484886950bd242f43ea87670992100234ac3cf080a13243b387c70faa42f431b86bf0d294c0602f930b2602021a986c087261700ac01990ab07aa172c984c43f07ed4c1e017926ca60b08ec0d5530391724ba40d553019066226445d9282a5ff073c85052fd809248fa963d2c710cd4bee2c28504a5f342dc97bc5850a154bd63b784e125e7161428452f1a3d622d2977c00f00364bb616a8116a5d7003c00d8112a5d323bc43252e782ea06b496481ab05ce430411a92e58bf61f5494692e38b4a1ada970c5b30c214b7e30892dd88064b6e926890aa5b308f40d552d78d024b562d28720a5a720cc968c8991176100a92ec3cf080113de1eb843724b913d627a852509ed4b3e28584090a094b362ea925ea5970f548d552c985de4aba963c89912261832962c41b086618442db90aaa58700c40168f8ca58317b42658404a57f23bc418431b8c0201cc20c431986320d5418d52bd8e420ab434452af82ea4aba95dc0d3027d4ae643092b7926220f295ac4df08314ace009800f02754ac6007813ca55f179403381ac85cb1bc43c0876885c30b941a682e09783158c20484ee82870dc41b6836f178104fe0a1801b027d1cae1c5855524691c9622b84928d131cac2cb87248d0b1a242ca868490db24b44364c9b8e121c3464d52ad8bc61842955c1f5049d4aa62ec81a2a54f0c4418281e8a54b0e941d481bca5470e8c18952a18b5a00a294fc0ff027944a62c985950d6d449689291290d76449a8d1c24f0f4e468a94ec89912254a6e2e891daa53325044598402831705cc01b821303154a5e07f8116a52b1eb43d5880a8ed71bc439347678ece167c3b550ffa202440c35d90fea52705f4948c603037948c61ce9230a51f0f542a383f8927b0bcc4ab888d927a2232946c5fb0faa1d92945c3d50bb20fe2944c17f03fe00a2943c7d50d6d49b602f926ca50b00742d752838be2100e1e7840284b7096c3ed86b6a4f300c493c5281879e01ac202485790ae24be492892ea4ff0144089527d82fa17fc2d7527ba34e20aa93cc173084a01740c58853810e214c93bc943105921ee498887aa4eb183c0d59273a34e242a938c94110ed49be92688c8a4db0f3c201926b810e22cc934c9411055499e21784231a3549960fe8264a4c712f4930c94b11ab24f446a525f87aa110492ec04707ed496e2d787af0dee14da92cc3cf02ea217445981ad0e72101292bc43f0c6549561a4889b12a622424a3c3890769094e05d82529043251c410925391e615ca49dc94b0eea208e411893aa4a30dc43db48758a7e1ed2129c94f10ea094a927c3cd07c53de601b803f1ef10ffe1e783fea49b2504459524b8a4614d423d524982e6062a3dbc7a50f6d1ed63d287b4a48f1e941ba87b6a4831ebc9205245879a16dc21483e2a48720dc42a52418de614da91fc0ff022548d691a8572a47b054c1c8812102c148761c4921ca4771e9c39a87caa4730ddc32d87baa46f15d491ac3b9246723e447d88a2a46307f4141826aa45f134446f884a822b0454009811a903301441f94817801a206440b522d8aea1f44915c95111e1210649e8840a4530eac3ee52278b960fc2912c5b90315488e26e84188b171d042c58610a4430ac41b4521f85520c5290ec3710771486e07f81408fbb1eb43ee521987aa05ec0298028a42f174423983f0923b250448e4d999b36366429b5215a4222432909c5d900a60fd2457c8ef115d48464a1885290b70ad4199481f903e216a04fc159013d483e2a3920d88ae11ea8fbc1930051211e8fb8846a4171a2c1355209a3fe0da2414c847105223c42ba52078ba61a0a902c3c920b1480e3d681bd0bfe180c3ee520182fa06f28ffc105027547f607f813aa3f707f4140826aa3f3038c13551f792a623c28fac1fd04d547ce8f48574a3e305f430281bc906f24c441b491b9262246a8f7c6f10e4147b62a3847a910f1f9433e8bce904f209c44351eb928622aa46dc95311b521ae4a4886aa3d3467c47948e191f6238246fc82311bd479e45788ef10b147961bd91caa3c718c422751e183fa470a8efc8ab128624328eec70906ea1ee28edc63b0d012216442893d129547660fe8266a3af17d431951d58b261d928e9c5fb0ec924ae1cc8b76904b209449551d192a225128e7c31d06ba09ba8e6c17f03020da28e5c1fd045d47263d583810cfa1f128e3d1b3076d47168d983b4a38706441be8228a3830dc41b78bd89107252444151bf87b20f6c29b51bd896213428ddc2a9236d46e61b88b12a36f07f41be8368a36b042c0a551b3a33e22728d8c4b90a6d46be41488db09a12ff61c4838717f946b615282f2a35717541fb51a990a2469e4a0885c91ff15e41dd48a5904e229243ac82710e9205640a88ff0b21468e8d187d0a34b093c8d1c95910e324b4438486f92a621ba8d0c0ff0051467e4a48946a33b226c8cdc953108d3ea64ad884d91f621324a8c95312a13e9e1be822a9f2b0ee42bcc95112a6226a1decfa71f2a1afc7d443bb877a0cd41dd45778af214342bb5199870e0eea8cbc64506c614da8cac45d0921) (ReplayFast.packedGroup 6 0x4c7485f83c7038e420c0ba81ad05ce0ccc16a92d1a6a23ffa10dcf392162017c850811b2122412c10d90c126661f5e0e390828437412c3b78f392162017c85081bd0bc60f3c99a84c9080a22e4477891110ca046c8488e031c024c0c8418175035a0b9c0a38fff078a0ccc16a82c7059a42fc2da860f0d721614973880f217a1f5c96886bb239a0da47e590bb0c7e086a99ad0b126f24dec84193731e72017c99a88b911de24449be8838a66b4cd479c537d837a4ab42db90ab268301349a05373a6e642c29bdd0a12607046c0e39090a5a305d4968824926054bee850878d25f54de63b792faa6ef178c96953758faa1d8a948c07b02fa0c44948534187aa06f42f192ad25c216c49a090baa6e73ce402f883311324dc645d81bd126b178c201458b922624d42c5536f8b12183a9b6c0db00514d9630285fd210642f496cc17525b146c62a384190036115c2af91b0a6c31794982535f8b6e177c361860e8237046c85b531d8b6a1dc495652c38bc64b72934c6f10baa4c7241cd2c3010d046e0de82710c1207c43ce8271037a18240f881eb1e72046c825807b06024d7c1eb860509be47c420c813f046a038c20d843302b63f2c855805900660314043926910714d7e13881bd0c1207c408d904b03d63ce485883cf0bc6109c02f92f708964d84264840511662504415935f1ffe014491f5361860204fc0b68504a6bf017c0de842726a300bc04352f5a5ea430208dc11b09b71614967411b9e72051c7ff805b023a09c40de860903e207ac85883cf0bc6109c97b844b00a24bec26484fb080a22cc4a0882b09b6046c089832b020605c42b384f889b701440be8e010c06136c04392c325d6046c195817101ce4a940b453298b9e18ec98cc7bf0cfd4a76419929d0c1d4c4e94e8832a56b1ad491450b98d92183a0ded0b921421e6c85c90a126ca42e498981bd209601f495a90b6837b06f498c82ef26be4302274c4e92651249e03e92b4837b06f485c90a103c2424485b93130836249c20a8506924f06f485c89270b9642ac85b83cd0b8e42ec2e490bf0b624c6402e8175262617dc1eb841b1c06380420c92230ac6135c86085ef0dd606b442f89431202164499c86370a6e121485e4927924e42da977c48d0a6d249e98c817500ba4d7c86085ef035a217c4a18901037a106c85c93130bee18cc850892700fa412c0a38fff25de1a5485f90ab0dd617041e69360924f4c640ba805d26be43042f781ad10ce226449381bd083642e498985f70c661ae41eb8e031c0210642b184d7267214dc24384851f9642f411d9350a6bf4d7c85b536b87ae01f42768418a6bf4c4c0de841b09ba141a98cd3192105247e34b8591123e250c480530d80a20fda34cc1750bd6092431b81ad261a1a62491c933124a248a916c55324594d469af8696a62742e498993511e714d862c8935f8dbe1b8c9af5313a6c2003c00f90b1037a106c85c8421262642aa48cc9431231126622b8536892b12542938498a6c342c48509361216d4d960f28f38a6c34d949b05369928220e29b2c1e1217124864988920a6c342e40f28f3926ca42e40de841b084242ac2e581cf00be4d3c02680f90026420c2f883cf02ca4acc09e82e709924d842f65367a4e209ea9b2d0b9037a1084855869526c73ffc0a3904aa6c3219c44c88bb080d4d260ba9348a6231a5c986c8671132249a7c6c165027920f611d81ab10c224c441e80c301263e32448c569237d21764a98891069106f685c81bd10ba42843cd90a100f23f2c0398f3900fe420c02b90b7262210e40ba85f704764c3441888ef10ca4c140d385ef0bd60b9c86090bd09ba1d9c3b486a30b2e18ca990c6270b5d4c6e2fb932090bb42e485081e510b93e360788f8ca617497c85552ff81ea08c242ed0b9037a42c497f90830be23ce4850930b262201d47e58057260a21744a0882b2636021a9afd0bd0c6e42ea982c17526094c2e79c904b216e4c2c97f90b12106015c04385f1079e20cc418889911de22ec4328405024e17b29aec6f10ec54d6e2e3863b0db21a0a9acc37f05b54c963a0932510cd4d5e3a98318a6ab03dc848535386f608a20dec1bd1e7242e49a8c1e521414d3e1ea83f6a69b14b429384eea69703ac7e548b59156250c03588b4a69306ac13e9271a4e221729a3c34f04c94d162cb8762a687124c29684eea68311dc1fc532d87aa0134996533f88ae125a99ec6370cb94cee16a8114a56b17dc1eb92b4a673160428552b588724ad299bc5a10b4600a299ac05f25054cce1e782ef258217b4974d2e911714cc62c28448a65f0f5c2e3804d086a4cb623b83f4a65711d42388536a643172c990532989c614da911c3d70bea10e491152d18bd2100a12ad2d110cd086e12a821b0136081a186c7430b5d0c26184830d06d14c9e2c3926c85fb0bf41b45325913224d2991c9431202164298ec2d50e4d22d645a92828d2b172c34a5317804202e20ded0b9037a4c7498b90b6a64310d4319531f879a00cc1f253178bee10e498b879f21414c5e2e39316a63b42e498c908321624c5498dd30b216d4c6697f90b8a62f1b8c319469587aa1a5298ac5f124d94c26270921a837b42e40de9309216d4c4e2e583f6a6230784848530f840a0da293bd27711554c262fb83d70872106426f84dd2096430402d930d106223bc43292ff2106)) (q (ReplayFast.packedGroup 6 0x1f8c44349318bca49a2496c053251524960be9202922f1ec48cb491580b24d82484c05d2609241e0359332920b0f3c96049038ee244aa12dc6e104b523ee0b9922491f31e9491c48ef8aae48ea476c5cb24ad05760a9815c82c7054c0b147bd8f4a1ef20c4c1730311063e0b9818e830f05cc0c3418d82e606321f3c3cd07cd05860a9816082bf054c0af41a782ea069a202c3cf080906ae0ba81aa835305d40d447cd8f4e1f323e9c7a70fa51f3e3d387ce8f971e9c3e548a78f4a47723dcc7a50f71101e1e784068f771e943dd47d18f4e1f42427c8a7109d21164538844912b23ec44a48d791f623e2463c8fb11ad226647d88c6908723ec421481d9132207241fc899107d20ce44c883288ab23bc22a481b91de206a45cc8ef117122fe49688be91d7252447548939292224a43ec94910f923164a488c48c73254c31c489792a6225a444c9531111204e4928812919b24c446642a792860a9a41ac943106900364a0800c8c73245431c48eb922e18e22c8c9090b2123a6483859091cf24142c848e59206164228cc8ed0a3123064748518912f239428c489591d61462449c8e70a31115646084548693225c1a4487f912a0d2243ec89306910a9e43e82a6902721fc153400d9026003240dc81b0019207640e800ca3931efc2e792d6a183169434045ed80d617b218dc3d7063542fe0be92a4a17b05ec954418b8b7e062a85dc06b25053de601d8f7890330f5440c50b787aa485a858c3d5244d04260ab81088df71ebc37d420782fe081a0d1c17b03450fce1ea83f287f30f541fc46458f62191220cc3d7083112e61ed84b882d305540b447c58f561f121fac3d507e90fc61ea83f0a15715a495a50918c024daa841c07f23e13f2e1ea921287c7152c8e4423380ca01ac7e041bd86ba0d5c18a411b823606f485883e300ca4d2a0dec11b046606f43b790b7087642e20dec11b2616046c0de843b216d06f684181bd0bca05d41eb811b046601bc85b92dd09be10647e592bb0bfa03b417390bd2156424285cc4df25e5031e0638028a15708f436192c703513f2e08d823300de0f5c20c85fd217a06f42f28fcb01ee018c84886c3258e4d92850c5890d2d20f63e1880c835b17940ba8933035908ce41e90a0845b08b41a78232a097147c24b4fff8d4e1ba241ec11b039a412c08d908301ee42449628fcb037a046c03385e502ea20f2433c0f703d1100604980c287ef10ec1eb84dd06350f8e08d81bd21620fdc43383e30836107c85b90ab259a42fc3b892f487c742dc08d935510ce0fdc85092ed1ffe4b740de90b10bc60f3c08d840121821dc485f92cd215600f4973908324d2496485e89411152242c1f190b90c1e118485d86b926513ce631d867e88034b74850886707ee1dbc0de90b10bc6046c0e684e1060a420c3b392690801219e97d83f70ede219c20d92f890cf412c973908310ce4b7485b4867a16206f41fb876f0bc60f3c9b8889910ce17b40938405117223bc4888f3887ef42dc850879d023603dc1fb48b38ba24cb21fbc1bd2122046c85892df083e42ac02383d508364b742f183cf0a0e13241fb85d121761b24306890b128222cc20352dfa5ba06f485885e325bd46ee1d191baa5cf4b9c850530b839a4282973c1cd02353ce60de85e324d2183c85e86b91e724b9a984c89910cd4bb608d8043037a01bc07f92ed217e1dc4860830526114bee84880f702354b7608d81bd0b6216dc98552d188ae11fa962c0eb023549d62fd9374a4d305d411e86c324e946c6939860ea32b18ec8ca4f39837a380e2f182549c0315949144933a4e61842489d2dd0c1d234e96d860e90c714b427c411f823e03023ebc4570921046e79c81bd043610b485583d5216e109c858841b023642447018e012142234c028881907ee165c2c985d5217e46c426484dd09be430482585e112261dc437587411266249443192af0fad46c68d8850291a7428479c81bd043642dc21390b10836234c26f91ab8f3a4bca469d3631e7122ae47988399292234a3c0c78124d120c61ea930c8437086c85b42e58c060c0c172458ba48214dc08384b88437046c8488f39037a086c41884c909ba137c860904b00b6428445589130b16226441980f51071244e17787d6915706f479c88310436137486084df209642843b890bf028e4cec7ff458b8bc2162a418c11b21223ce4850883100ba1f5a418d0a104363ce40de9341209620c49bc92fb2182178445592d0920305d412481aa915701f40de921b05ce0c048418175035a219c44c8913266920c610d9341209601f485083d71e7206f4416883310624dec4a1889911de420c48088ab122621940ba85e5035a0b9c90d81411ffe004c0179373218246ac30892c50b6216dc1fb90aaa3570f5c0de87310ee242fc98c90ab086646aa98cc1bd079a16dc1f185910c1e118431a86b90c9242ec2e79318a6e701f490d8fff037a18049b582e5086642fc85585b509760f961e683e4a683428410d81bd26f6420c2f292fb21824b24433889912264de499ac611258a16d485f87970a0d4c761668114a60705d40d6421b9e7206f485883cf0bc6017c99a84c9080a22e445988ef12822444415821b255a16dc85593411071086e79c90b100be42840de85e3079e4cd426484051166250441588b911de2444432811b21221dbc10d84e12182) (q (ReplayFast.packedGroup 6 0x56c0b850b58c7e412283ec573112623ca2c4c58920f942a62e890a588ee0fe2851c6cd0d82426284fc2a905b5422610285ae8a4b14942968496a10f42fc8285081a4de100a83fc52b0a6a124a83ec23f0d2d41562ce867ea0a315ac0b4504f8c86412604c82069faf15ec2338fbc9fa71dbc2824fcf81e23e127e4c46107f13f1e0ad8fc58ade05c27e0c46524893ef630a84a69f171e3c8e44f8388ae11e2469c3a706d1205e2e883f885f30be40a04035812200d2119d2b90d9a205a0f1c4030d82234a0e4d24d217503162d986c70c1d00d60628035039a3f1207dc56f08c212b201ac0c503a2046c01a80fb018a078c0308071129207340e4909f2116022c07890a3214a178c366823308061dbc7c5457b80724a0a0f1c1cd208903160f1857b0189078e06280fb01ee078a7b9c6b9094d254e2e083e483c707940f1907d00ca48e484541e3a436079484f40c5818a00d47e080fb1f9e03dc7e181e30235219e093840483c71b342f28fbd011602240f18fc9217622dc92688cd1216129c97a860f08c24cd47e341e38bca019c18d92f31fae3f4c964823d126221842c48952818b078c07d8035023603dc824806103d2022c07888671ee6497445b924d119a242c06290871f0641ec2f192f10d9a41fc7eac4a70c1e118499a40c5a56a04840624f7380c2132c9348f73210e422483d85e30f1a1b342018f8b8a1222dc2b792f89ee74ad409580c490cf42d4840908f1f16179482941e383c646ac43341e3823600d407d807325e610642ee81e310ce077c7ea80f1244e433482790871f0641fc7b992f50072477c922504f80c24c2a820c56b074a05a27eac11b006a03ec03992f3083217740f180610b26011c1fa846101e2489c86684a71192469c982908483c7413c820905100c6092436081ab10c2469c490890b26de1a5a07dc11b01f6078c7e080711292074497441e3806a03ec7de811b242e078c2bdc1e51f89078e9748fcf25ba01cc18d92f30bca4b347eb8fd31faa0bbc3b886c10b6a4b1c95740fb81f6074407d80711292485c08d81e3008e140c2bd83f2a08f172c1fa4f918d4e125207dc0fb2552485a07dc0fb0236411c82a811b006a42a403080f101ee3e4496f90538126414a82ac5e50be242d2823d0810846421a2bdc57b0e493e467c884231f1503ee08d8035242e01cc18d894325e610642ee904700c24c342c981df01e2497c96280fb01264b5c829c23b2449411e823904f2082415482892cd00c61b0412490530b6a1dc496381aaa61b01cc4a18866a42f046c98680711292074490b530d8236428c98681e5242d4c3603984190bba077c078930ca66b16c41fa52db88064b6c30950c989964322824d04100c6412491c9042a6671b7c31953298bea1df49ae531982fa00a297dc587249d411e8278429208d4bc601c85e325064bc42024615919a22b2309c6150b0e184a945c5d125a1486e0398942a39f15b40b4519788b6027a857cdfd1bfe14da854d04f084641227dac3a3239d3e26233924e818b019485d88b7256e0304062809304763e127b9cf8308ce41fa01ac08b006920768ef92f4902f49cc97a41e3a15e42d421490a881f73e442148f8881874bd42db803d121a47ac1f2403580de00d44a181e303a2079483e8fc52116427c2f8823b00c606ac43092b70186024c0788f86806b01bc08d80f701e24a2c98c8035039a3f14852908b213e1b342f180651ee6100c3b788b7119a12ac2b78509214500d640b803525f603ec2b7876f0a1249a201ad07b006a4ad47da82e7243503ee07d8fcf04671b347b940fb8466465c91c8f73210d00d611983cf1f8641ec7c2817521764ad4049803511760b9c40e80fb02814bb68cd8160a44f3f0c83d90991f0a018c913528b80de03c407b811b26524bb497492df102e108c119908725163e42996c45f092d4ca603780f701e24c664a484190bba4c342c28502a61b424c7e6908500c64c2e11d81ab10c24adc06180931f1d4bee97d8fcf1f923f0436692c121754bee8cb84ab1192469c92692fb216a42ec84352fba57242041198934a573018c9b051f18bca06aa8cbd1f10d9a421c2f892b9232e4ad297cc8cd09554bd62db860ea5e717f420c52ed839a4294211909ea5d33f3c2118fc8a5cf1dc430652dfa11e108c84a52dd9f9e10a47e352d7a10e10a483f52c5a12a10a484652c1a4de12aa95cc063047606ac95c80c4a19b1b3436290cca56b42ec97485eca55316143cc8508a54b171c319528b8476024c2f89224902f3f247c580932102423c11d8063102e030c07f92b70282218417381a6a507119c92250af88461074857526984663f3484992392109484e03292389fa3484c85d4f738bc6184c485890f249a233420184a700ca11847b9846708d23f1c7e892598ba20fd2865c6cd0d96432a92bc6270f121e5437d85ae9ffb1494296849290770e8c18a4817a11e3f248408ffd1f1605d411d8063006a024c061883b256e21840d381ab05ce163c0a080fb102d48ee2e5934e9f6b08cc7fc8fb51fee48e685d85f10476484a913c0930492489606192b90355485e85984232185484e45d93090355250628d8940a4071dbc28451f1a11e1b3485a51dd8abe1c928cbc15b05ce04fa4a9c9210d2d25263028418928717dc20c49418a3e124a2c5d1bf0b151a660318698910f) (ReplayFast.packedGroup 6 0x1dbc15b83c506650ade89e8f0f09063dc47f98059014a455c0198087105a484415b82b505a24aa27d9c90921d2120c7b88ff300b23c3c05291570066021c41591a71e264c149c391169e2744f478784831ee23fcc02c80a522ae00cc043882d24220adc48490e90b0e17948c781db219e3c46866818c9e1f02949b19156814b0adc48490e909063dc47f980591e1e3c4c05291890d2a463c78890cf00624b1c123c5b90062179402c882d105648448d388fb031a24548f89303054a0dcc120824710ba21a410c4f11921243a415b8051231202947d98ff30bb24edc9a791690836484c9aa40a5a0f2463c15b80511e22120c7b88ff3012600b402c83f308c2029441692c6814b120c7b8802d106a0292788c90921d2120c7b88ff308364eb4415924d231210cc7885079a71a0ade15b913c9e2b226c1dc42b7a07e0adc8c444d990b6063215bc4831ee2051c7f98f15231e4d0488b84831ee200bc02c890921d2136404385e5260e45a42c48f0f1e2641e403e84df25e610cc8ab85b7056e074c8675341921243a42418f71005e3fcc02c92b910ca4afc963d397010d3c562418f71005e24248748ff300b24d948b485f103c2445c9828865257e4d040434f11a17645a2484c909258e463a08cc049023124269ca916909b2120c7b88ff300b2242488b8f1122ae00cc04392bf122245ec36686130ede20bc46684ab0ade4b3c8c44f118b124e548b4807f0906242478a8f11231210cc4a4848509ae03e423a93b9809a0fca9dbc433269d4e562418f71084e178c7f9805925a64e529dac5d507f14e562418f71010e00c49ca53b38b724cca9cad395219d4ec6967844ea75321ec13d53a78bc6109c018939d8b724a729cdc20706d14e663218206a32300c40434909838e44f22c4d1911212463c9cd93a7219e16242dc85df273116269ce9079273616247d991911212463c2ef84831ee2244495f93a8a75f16e42ef86c325d24cca9d6c02d00b2021a9d3d3ad1056469c8c884831ee24e54874805d25b24e9c88b53ada73a41e49cd85891f664644484918f0bbe120c7b893a9a752015c02e805f21d245a48bd86c1103a455c8c493ab89be10cc4a453a9a736120c7b8858927463eca9ced39b09063dc42c48fb3005a016c043913d273a433c2418f712322016c41591a703a6070488b92d921d14e962ec93a4a74f074c89e53a580a64d3a9cec4831ee2016c9cd85891f664644484918f0b724e748bd53a3805a021a9d0c911273f4afc043539d805a177c360929da53a021a9cdc909231e136624193971ee1135e26c84d70a6d1626484918f09063dc42c49397885e45ea7e4c461249d1626484918f0b12433c2dc91910bbe4e5c7e492bf12224e6630786c122f54e5e2418f7100b2039c7f94fc99f924e3e24180871ee116267e484831ee2039c7f98059010e039c7f991911212463c2ef882b257e4e3c48e8911222e1b0c2c4860ea72b070489e538f89063dc402c8909231e464441591a7037e43a48c9c24923e13f268bd8909231e00ac2418f710062433c0199157005e40fc9c791930b6a3f248b491910bbe1b04307890f119a129c2308fcb086646229c9c0ff27230b44088538f8bb20b641fc80b503453f268c88909231e177c2418f7100be100c93688b7005600c401988cd219e455c2ec917b0d823f2425341e38bbe078a484c4831ee224248b49341232224248b49387222e4e3c92f90e8a71f464448491690bd2120c7b881c5219e4de6018926ca6c30144965490989063dc4484805d25ad24264849378a697083413d4909a2f6120c7b8934b121200ac0188033219e455c2e68435269d4d2e2418f7108564e3a484d387222e46448bd86c509063dc4043882d105e47ac466934b12123eca9a5d34b009e01448678f8922ad4d2e253846108ce455c2e59360a5df121c97752d98bd64b62484c0e7270e445c8c884831ee23fcc89e934b234e24240e790e8a69744f49c584831ee201644158087269645a49b2903f26c64e3e8ab938d8d2a46229b1c48326c63dc29c5c4831ee200c40ed90ce921317ac48453898b921e3c319538783c244f29c2c4612707171492753738bd600b49b94f898b8a3e229c0c5e9005a49b29bfc2a923fd4df622c8644a6f70aa418b5379a6ca40fa9bac5eb00ba4dce124808726e349ec0d5536f8bd249b29b5c8b908054d962418f71028e41e44939188a6c710ac8bd5361886a0fd29aac0f5222d4d2e2418f71268310948bd448381e2120a99dc6cd0846183a241c4831f654cd646684a6890744f407b911703b207940e690cf231e43a42dc820d0bca4ccc42888552422469c43d890d25723fcc8bd86cd0c1e09ec2118482a3bf493c8ef860ea0a7018c8295333806e0834924530d8992101a985c2e725754be605a847ca5d34844486860ea5bf22c440f818ca5bb01ac2f892d8a5af43a4963c1cf22794b162f99332890708f42419168a553063486752838ac64cfa937c56309dd49a6908818c8907123c8c842338bca08ca15bc82d105648448d3818d249206ac9818373056e07d41c7887d11160bca23ec47d0a3e120a92fc5f100d608f47e8525d8cea1ba2913d20d08ae146c2484fd58bc6108c20188b7249a23344858fd4a193098c2ff9200a09b4324826481d903a15ea90bc3a5062d46ae25b86f90211433615a8114a17f)))) (q (q (ReplayFast.packedGroup 6 0x148c0ac9473042251a44eb802907aa1204a3bd46d08d651d6712823b1b0951ce6a28d3b1a8208ec10789d6a8d34dac108835106c608bc9b5929928aa166c29a852b0a4611fc249946d28d2517aa24c3d709254a669b5835106c608bca2a85350a4611fc247815702b25124108946d28be11a41ea92191c5a3ad4014811b0be201ac2cd818b07ea214420d9298a893055c0ac8d590d9651cc6a0820f28da517c1ea80290b5a166c2d185a913d20fd40489448a8e7123c6aa8d5902ae05640bd921900523544a2f841d14ce291c048862f089551c693d8086a8df0e2c1db546d82ae05644f289e70051517ea2f846908ca3542a2fcd5908d63a5a9b5c35106c608bca2a815702b238e49b5802902f6166ca2f8ea528d23b0c2f88d6502f6383401b859b28d60fd420d926d012234aaa35c5350a4611faa34c5350a46519c23f83f4a8cf10dc21a81eaa8bf0d441b1822f02f638346b2820d0a6a148c1ee848128ba27929b5c35106c608bca2a8d650a6a148c1ea84811d4a4daca2f8e0ca6d738e41eb8ec30be20f54752803926d63be40ee8d2b28c31084936536b9c720f5c761806b0be20f54752841f0b6e4dac2f8891126763b6aa2ac53502ae148c0ac817d00520f541eb848128aa35947528ec30072518470681c3038a34ac77c9465885a518e2f1926ca8c30f54752945f841a279ca2ec4671db5515e1ea8ea50b8a00e41eb8ec303a234ac210945693c70f5c76183d51d4a107c47d89e310b2024495f8d2b28b7017c04354558a4614d41ea848128aa514aa2cd2e911f55156291853507aa120410789e728aa35442328d58a8ab0f54a2a545780be40faa29c3d528a608444f3945588d611a474b5453a89a3502a28cd691aca16cc1a88363045e35240ab835902b23514133823d13ae083c6a0817b243200a46a883d71aaa01ac20f893093af055c0ac89d713aa00a2a27c20f1a8151360e08d4ca897048c0af54498c5e07ac0bd8029033616baa23c6610cda16baa22c3db07ae13c2a21c53f238e1eea7c8c40901c63e42a20c38705e20edca1fc88d113d50f63d886410a6d50ee0bf817d04c950e60978135005150de28584f4a83b0b64a0e5435840609aaa19c3d507b211e232fc66b0cbe16baa18c7190e3e16baa17c553219e48ac2b94ca38aa2154c651542d8b3e164c39350cf8726433aa15c52d0a4e13caa14c163284f211c2b95423851a508aa12c95123360e649fd81630d1602ec24d48638ac6218c24d5149873e0eb44074f5fa2923d7c210915aa84706bc1345261819e105424a47bd8a861c3c3de9261283d508693d9302a83f12c4260541d8bae068a136c6b504d309b41ab8268a8370354353829304d550663a590aaa82f19c423c5415835e0c62a09c72d062950460d7940f837a099aa06c5cd0345502e39b8c62a81315e43e74cb58e121c3465a54078a7e229aa02c4b50211500e20a8724a80342444a48314a7ff23544a553fd8d224fee1cc855b0fa14fe615282f0a7ef117c04f52e38b3e4b8a9fac5450f75082e10582bca41702ec90553f3866e0bc2445c87d11160bc29f8c6910f994fbe0d78266a7db0a9415f53eba12212529f4c53b0ae1433e2a990ce843307d413a821891f3151447c53e7867e0b029f2c6a701aa125a9f1c68b0fa1235646a84c0a7c3117c065809ea7bf06e495153dd8cde198c2d753958aae4e529edc38d0f9d4f6631d85cf0cfd4f5e1ba870f0f714f567b884d0a79b02c49e653d383fa0a1406a86b5075609aa9e8c19105b54f3e34887d0a79b02b401453cb852a06440f353c985520b7a9e3c52708fd4f162e8934ea78747143dc513d8ab644f29e0c3b5277f46cc3dd4899913211b2442c375110a1ee29dec88d10954eee4a887d0a72f229449f53958e6a1f3a9c7c19127164e363df822aa717064416e53878e1a1dd29bcc4130b5d4d9603b8028a6c719d405a822ea6ab0b54344534180fa47f2983c3990f9e4b5e7d48162a5a749043934885910a0b02963d19f114d4aa6171921b86ba08aa909c5430e0e1ee28d0c65b1689463e3ba91899046255a8bdc8d5097945a639f87cea2af049c179513d8726433e39b87cea19b0a9442e4f7191c2256a44cc8991299254e08e872d062d16260d7826489071714999443d887a486a1e2c07523410296866895309063dc4052802b006200cc86791570b9a4d3a052d13d0b120294247916909063dc48bd8425078a021a89ec589014a123c8b484831ee245ec212918912a543364a9841b219a10d48b4913d231320ac92690bb25ad44f620d83c509063dc40438953271644f288bc07521d303fc90c48d18be206aa262c89711a21312866c4831ee2455c0198953083602942c4848f22d249b42f892d6a07f214c9994ff38b0e06aa1e2c589014a120c1e28f7092a702942c484831ee2254c1e2c05f0789254e0528589078a120c7b88ff3005e40fc4a990cf227a41e616881149fe7120c7b8918f084e178c969938e9f671dbc3094f1380ee43224a9c4831ee2463c4a99169084e178c9bc4f0f8062214c9d94953814a123c2c4487f8bca01748f89303054a0e3c127887110fd24262f285b90d9a183a1e2c48f22d105960b28144856f12ec4a940a5a27a3c3c2418f711fe6016405291570066021c95f89111056469c48490e91e264c14981911705ce3ecc8c785b70c22) (q (ReplayFast.packedGroup 6 0x370477c842d1b2e4eb441691eb0af63b6a6e0cea51b8238340ed8e849b83120c42c88af1b823e2476d4dc188563b6a1f3cd650056014c0238051289e38346958dc107ce485477681471bca4a6477c88fb10a2469c0ab8155256604f474282e709be0c0476185ed1c714a6601581471bca249c761805f010e109476d5215905a484492485b10a6a148c23f83f087cf011c69580531c1a00ac1f3882d24224ecc77c843f1dd90f9e20d808700be3bb42198ec2817b278c1a88363045e0f9c05e92150a46011c29a848128ba084494c80471d3948564f183e7242a517291cc093014d4856108835106c608bc29a852308fe34742348aa4817b0d441b1822f13c602f41f3945d042200ac29a852328da11fc68e86cb08d22f7c07c94732472344c90a8bd3091e346421186df1a4d48562df843f0866349c68c85e3267648540c55473842211a436585bd28e6106c7de547397a6123c20e8d18a8db517429a8523008e1204023821128be2a92a2ec02b19e6011c0228d51289e3504a2e8d6103ca3532a35c5c90f2a18caa2ec8fb10b222bc7e08d589f7b3ef492743e787ce51746aa8081263202f2a2ec3e713c651742128d58a8bb00ac02f8087105a47ac908946b1a8216fca2e546b8056055c0ac92191aa216f4a2f924ea8bb513c9248d40a8a3017c36485b3084e178c94e4ee388d610b492743e7810202f41f38ee308d24cce75a9319891e03e2771c5350a4611fc1a88363045e4c625f1c42f091e3afa1f3c5350a4611fc1f3821113c60d441b1822f154a017c234945f1dae014c36493a702350f9e10880bd13c600ac1a88363045e0d7ca2881830b7e51741f3805f207e10842128e971dc601441718dbb05762a721f3d45d0be6020407c848f0dbe148c1a887c50b7e4ccc42c88af042200ac1b1822f1d963aec3cc85350a4623b42408e9308d60f9c5f0870717c551762df933310aa20dc108802b28ba029c003903f0836172404080f9091e51a43ca92c4a8d33aec2128ed2a8bb16fc015846928be517420d8435207e017c75a545d88c242c2a28c0bd04220d441b1822f0a6a055c291815928a248640ed8481154a11ac738545184220d441b1822f28a214d4291847f02361b2c36f8bdea8b7493ca2bd277010d513604080f8817b0d8c1ac80bd26d703541355239a472014c0238d00a473344c0228df89f1b37647388dcd86024aca5dcc0511b4624660ab8155028e37d46e68301027502f64f1835106c608bc91c944f017a1afc5dc936b1a0224649388dec923348e45dc936b1f1a34041a88363045e278c05e86bf289e00aca2692011232073c6fa54538aaa50a248cc02b1a0207c470483011b9a016c48c8087085a051c6fc80511b4524662d986bf0c6e20b448c865d28a311a408d544d8bba18142fc8dfd1c12017c2d9842725394dae7c6835106c608bc4f19239017a18dca2786bf0b7e062c42a891b0cba11a443d827b047a38b4a27835106c608bc55686e9039e39e27c6cbb906a20d8c11789e3247202f4a27802b1a8233cc2df924910a2469c7c68d452627017496c4f8d8d7e35042df802b249248444868f8d1ac2073c6a64f8d8bbe183c21684271aa235546ae80512756366669e81471a7d2ee604589e2817b513c7088d69005614d4291818b10aa20dc989804700a234bc6e1847f1dbe11a429a81570a56148c298815517722d5405380bd1b32051c7788de70922137c7c653139ad214d4291848125323aa291cc35106c608bc29a81570a46056490c848124723aa49898d68a633084455252398a4614d40ac8157243212044f1835106c608bc35f804502b2055c90c923904224c4c68993191c4a49c611e85eb00ba09ec93881aaa63305640ab9219038239c2989c211253311ac55252398d7e18dc0228cf3247251346a25239847a17ac02e93110355278e1a88363045e14d40ab83590a46056491c89e302f6060c90c9299005212041eb931926260844a298d691aa235546a2945104ce1afc11e8d6113fa07743178cf3084227da989c3d706c60d646b28f091d4a3b0c98982671c7208f44b753138bd200e40e181c51a563be4210805f010e1b0c98992f4a6330d441b1822f13c605640ab85230a6a4864240946d28ae0d441b1822f0a4614d40ac815713c64864240946d02f600a494c818324720d64a2982672632516a4f1d23906a20d8c117815706b205649b5946b289e51b44f1826702fa00a41ea945f07aa515e6b2945d1d49278ea27946d02ae05644eb945b26323c24706823d006e38e40be802913c6515c77c531993ae51b429a81570a5605642348edf092208f41eb93191c59516e4eb815702b235946b4823d1a8a05f401483d528bd513ea2d944f1ac9516e10682111c195156a2a823f047638f2a2ac5350a56148c2988d7b047a36629b5c35106c608bc29a85231cc24dac6a4523986a20d8c11785350a4648e47308d4925324dae23f8df1042651b42348e54a5333524730853502ae148c0ac817b243200a42408e4d07ae11ac2de80391ca24a64523924f012222c4684883328b54a6620f84211cba0774684523986a20d8c117853502ae0d64291815928aa4dac94c826528d205ec90c802909020f5ca398d451a7635446aa80632472107c2108d6103ba33caa39c21128ee275aa34c35906a20d8c1179455253209949b5853502ae) (ReplayFast.packedGroup 6 0x3c446798d011a3a083401b93b30846215468c8837091e33dc91c8fd788c20fc2788ca4f1df210bc21393329df3293c0ab81591df24864787cf0f085a10bc74b4f0f9a3a10a46894ef9949e023c0aa8ef919e634bc68086c3041a4ecc42a8d2310f609fc1d8858502e13be60ab8159085a10bc2138e971da6356476f811b1d6a0f54361820d2766215443d827b047a38b40be93ab0052377c02881471b75379e6e181471bcd2ee6778935f1d39293e0478f11149e35746ac86cd254251746a085b90062513c95f89110c1e177c98c8d68949f023c788860902ae05640168a4f24322ee4a3b844b0d9a3b4c75a8e970bc6017c2db8585010e20ac95f924d1222291c95684c924052ee698c85350a4605640ab8a4f243211ec0478f111df218245dc86cd1e1e3a742278467195d3c3e0478f11149e2ee43669464977305640ab92191da63b7c74b86c31fad293e0478f11266e3c3c527946128e5293e0478f11266e3c3c1eb8ef90c12055c0ac8e0502361b348648e110bbe20746fc8433149e00a45dc81eaa193023c788933726323c3a77cc08f1e22001c35c8ef9005a51b4a3b94631e1f182429a852b0a4614c48578f0f275e017402c805b1d8e38a46c48ddb21920c040f8547b9d2648546fc5477805a182429a81570a46056490c847b089651dca3cd4631d2551de01694771d6a178c02f93a6a8db3c44003808f1df2182429a81570a460564a368ed328e6381490c8e9d08f6113ca3bc467161151ce78793af00b23bc42478d90a8db001c0478f111df20554a30946d0b0a05c41e48df4a8db001c0478f111df21b6c35c946587ae055c0ac817b243200a40278fd71b6a37666e081471bb13f5e1eb8fd7121a47aca32857b028e37046ef4fd7a6be3f5c76f546582ae05640bd92190052013c6dd857b1b69518678793af00b2016c6e08de7091e35da77cc6b91aba4a84a2e8d410b7200c4a2792bf122251843078d510bbe17842198d691df213749795461a6be1b6c6b4544f810e016ca27545da5420f5c0ab815902f600a40278d3d028e513e6e08d3ea543055c0ac8d552542178c02f92191aa200cc9d3d3a125e94cde0169462a54335046aa921580be4e9a788d2151a5e023c3618f111a2633cc7eb8d1ca53314d42958490a4af01ac4985215800e1b6c7888d1319e6182404785350a46347423d86cd08ce32bc98c844a9e2333cc047800706c6055c1a88159243208a4680820d275e34bc31d86db1e210b9626e82e49e2317441ea815702b21a0c68e86cd17aa27a41f580289df335c470c8f0f275e017c02c8f1b1d9e123c6ce4ec380ba021a523c05f08090f9e31d927c811f0f9c72e8a47011e3b0c684842f1ca93b0e0238e4d085239526e0c15702aa137c09e408f948e352429a85231b82011c7268e5508f6119c0478b089b830f9c72e8a471e1237040158e59000e342476180871df23922784c5b70b7239340298df09df320b490891eb00563be4736878d1e123934788804f1b560adc73486f105a61c9a788c02b1be23c4402a4f098056014c0288df11b56063415a82bb0ed639a277cd2bf1222178430786110d721dbc3b88e690f7e0d8c1a891c90d123b6e0ce82289d87055c0aa805f00ba016c7288e1d1ba6137c0a283011c913706523802b07ce352400385b10ba2174c726808b00aa3974684842d1be2370442c8f109b8322bc6e04a47948e3962752c15702b216ac9504a4787ce05640ab8a47005205ec0be815503d239862c283c902e1291e72a83e71cba3524003853506c60d4429183d507ae16642d38e4d08f610a42338a47089638e435c8683045207647244e398af622b446684670852129a1f3c53502ae148c0ac83e71c7200a41ea8e5508f635241ea8e4d08ce261a71cce5906a20d8c0bd82290b520f9c00385c70a6a148c71c847b0dc61a0a71cc43f269d383607584969b833e2472a4d6582ae056499b44818b3a1a1a1f3ce5907ce393401584810bba17dc728946101163422240c3e71c9a00ac0038d4906c60d442408043009e34241148df11aca39946e08e549bcb207c2c84dc188564e047c48e511162249c4198dd31b2f016c0434d658b8e14d429186d90c7611ec341448187ce001c2e384810db218ec4f18445249601540c98682890336ac1f38e4d1a9239946b280451a1239542159381090239426b2c3e7000e171c02a84451a561b8c00343e7800e171c02380511cb210fc1f386e31a571e6431949e3802a005c2e3835f0a62101e36c863b24ae18ca1f3cdab1a1205542ee85f90bee3874728805d028e374c1f384c925660b9c2f688651172101a1f3c15702aa04f2003c9e3017a39846a483e71c9a39640298df10426011c684802b0316215442c8837257e34ac72e8e5508d210bc0538007010d34ae21f85350a4611fc8584481924e051c6e943e7817a352473089e30b7a11ac1f382131be239640228d090056120492788a9234e013c6d580451a12055c0aa81471ba63924959813d03820b9c26f8e1d0bda3942240c42d1cba076c72443e78a4614d41ee8481017a3524730846b06a20d8c1178aa4817b02f41a88363045e278c1f38ea51b2e34ac022944f0a4614d42408d651db6119c5524d97817a278c1f38ea51aca00ac6e08ef9085a365ca328ec3091e3c2436185df103a3b6a6cbc0bd13c60f9c752802b1aca))) (q (ReplayFast.packedGroup 6 0x3a4c23380eb07ae38a41b1835904ca362411d89f893af18d40ab8159123a3ad41eb89d702f6011401449d79c5a356431a808f06c60d441ac82290236083407582651b1a08ec04589d6923b0fec31a85350a5603ac249471587f64a6231ac91d1a3a18d475a805f1a32023c6ac8a4f1bc214d4295849119e64c5471681c50e2a046a679c635123a34740478a4f1bc2001c20d8d2b28d12476003808f149e18d46f085c70a6a0d8c0ab83510a56056448e846119e6346424886d926b608a490c8ef9038a37d42338e93262a38926facd55262a351268cc15702b2432490c92a099e72474230808f149e18d46f080070a6a0d8c0ab83510a56056467984671a2648641149306923b001c0478a4f0c6a37842e3853502ae148c0ac891d19e634646fa8d01243211ec6898039083a4a6431d86d90cfe1efc69985c1249e22a492690bb038a3412765c0d501f137d648e86350a6a14ac248835106c6060c114808f000e293c31a8de10b8e18ec36c85f326b61a04925934b1a8210fc6914d418c661e6c0f34d2b8b8e34aa48ec007011e293c31a8de10b8e247420d842528d235047638d2b8db234aa6a0c5350a561a2c248491d811e293c31a8de1123a355402f815702b237d46a0921925423544710c087105a47ac993924e9beb017c00385c7011e0d8c1a88183006208a4043882d105620bc8f5924d119a4e0c6a893ab1ad218ec36c935b0d024d2c85d8d44923b023c52786351bc2001c29a836306a2148c0168e21030624741148df508f63a4c9ad93811d5137d66fa8e2106a20d8c0c18229154a0f541a88363030608a40478007149e18d46f085c702ae056493d802902fa16a44ef862f0d0249ac0168e2900ba1efc81f85c31d9549ee1a88363030608a41f58aa2a4d700b402f87149c43023c52786351bc2001c29a836306a214ac29185311c4208a4857805f005a171c9c080871c2220ac31d86d926b649349d74e21811e293c31a8de11c42076c73a4e21805a017c935808f149e18d46f081c503b642ec7104df5811e001c52786351bc2083493d882b249a4cdc6fa53ab8d8a129a6fac5350a56148c29890af1bea073c9d553af8d02492c9a593aba17637b29a5c3d50be6055c1af853102b205f493e802907d650743195337841214d40ab852b0a46056490c847b260f4d6c248527b811e293c31a8de12746017c02e8e29039e39d2850ce1103b63a226f0cd611a4e3b5c75f8de1084a14d40ab852302b24284704921908f6112c58450a180be109401687149bc3017c212802d02ae05642338ea12432382438ad327207d18d652786350e2a349c850815902ae0f5c0be802900a236f40a38de127563ba2850c08f149e1c5469386351d4205640ab83d702fa00a40158d611dae247470481c11d012476215944e8e2b05640ab83d70c6a05f4014800706c60d441af85310b8e247431d86d924fa071411486830d02492c1f5931b12921d1438a86fa9faf3a742158ed29ee708a43424d998ab64c1a43bc60510ee0354900491d8c6a14ac29a849701aa420c0e78e7d10ef0d641af9223124e0c5a31ac08f06c6055c1ac8159266e18d46798d1d1a0a4c641338d2f047a17ac3628d992432340401b820d04f621e443b9211123a42849244d999a0a3474679853506b2148c1af847b1a26119c6919223124e34dc18e8cfd05de2ffa31ac08f266e0f5c29a85230c6a351402e8d991ee611ec95080871056469c96c93af1ad13dce6cc86351a8a0174047815702b2486498c90c91ad2379e043927b25b1366631a8d59266e10ac6a88d5d0d2a249c6cc4635a66e17dc1eb8f730c6a379c7188695124e369c0a38dce9bcf3dcc1eb93370bee18d498c80070b8e3f5c7788695124e379a7ebc05d06a20d8c0ac8157243208a420d808f06b20554345823d0bd64b641338861119a4d2c3629349076205c42b78fd709514d2e0ac81572432046c1068a9a8c6b023c00385350a4611ec9d7946128ca017411e92d910be2184908887b0c6a4d2c215848302354d2e74b8df90d8a4d2a31ac05d25b2218449085eb047a055c0ac817b00521b8c20d85c70c66064c34186350f321a5c3628ed2a8cb38b42158e24a8c33b7c2158ea8a75f001c2e3836302ae0d440ac94609ee7023c99b80070b8e0f5c29a836302ae0d442918159275e11ec7b994618c761b64341822902f647daa0ec7150f061bea7b9c02d0bee0f5c0ab8159283a05ec014804f28c20174043882d105620bc8f591a7119a4b6476f8ea91b86119c15b8f171de210e47b9946aa8c350740ac815707ae05ec014804f28bb369c0a38dcf124e38c2a0ec02d283a38b47128ded289f120c8f38f88a83b00b402e8087105a20ac90891a725b238442418ea8a75f023c99b800706c6055c1a88159243210d41149319275e0174a0e53af82b2055c90c93af283b38b471e8ded0d8a08343718bd4a75f00b4043882b234e05640ab921925b238441068aa2a66f293c0478d611a4e3b5c71a933726323bf299bc05d005a055c0ac86c5047a4b64430886510f64afc13d8087041a10ac70492191d414cce6e68de0a54300b40198d50814f490c05352039d76108474e50c9806200b46a04f11809e507277cc41b1df2108475f8ebb1a5717cc6954ef988363a842f986330f323a72527c0071df2293c20d808f02ae056478785d12432) (q (ReplayFast.packedGroup 6 0x1dbc4848da31b92063415a870d1b8e173c3b54909a5ea17849af92110b6e0f941eb8e85056e35c47088e191c2a091e31d86f10b9e49f20a8c483102e2f8c026804b009237c47268f091b56039c6bf8059010e20b48f592111ae20f92050cbe3001e205c29180a1010e017402d8dcf1b8238c2050c48317c6012c024804d002a205c29180a1257e24446b0824700ba0542123d2bf122220b48f583d71d0a387471293ad1b4e1b3431d85fd056e4bd472085e10b9e391437885ae82a316e44169211031a23ec1b992bf122220ac8d38151121249ac8f88ced0d8207d4123887e9ac337e46f88ded0b6e1b342f2860e97c7205c29183d709063a140ab81591dda358423084771b1236dc043882d105647ac8d38d6d248a37e4712817b122a00a403c8be29b6f055c0ac805700ba00a40bd8dec9b13120c40b8d610a460f5c7768d891d0a11dc230882d257e47ac4888d6d248a24247124d618a460f5c77688170906056405c82091ac223ec42c92bf1b13021c02e805901ce35ea6b0ce8502b202e4113820907ae3bb46f88ded0d9a01742f288af010e384441592bf234e244448a92f51ac1205e29183d709060204742802b006600c40178eed2152205a6b0c48f17c5205e6fc8db50ba6089c0d182d103dd148e2418e8525323584291802b006600c40178d890d9a205c23b947b1b6a174c11381a305a239c240bc159102d362674281591a7e205e05c8227102e37e2291c52328c63ad2291cdb70a4620b4043805f00b2039c6c445239d0a14d429585230a6205648f592111bce51e492284610172082411388fb28c642ba6f3d0a91d0936de742863b016202cc0258049009a05546db882d010e017c02e805b1c52376c6e68e749b6f3a149088db71b6a51ec6fc86b90b72063434182bb0b9e3ab26dbd21123d616dc1f294631b6e37f46b8c10f0319358674281591ca2017c2f18d3d010e20b495f91eb242224446b08d6d017201340248f091c9a36ac30792ad056e1ae43b791c91cd135b623084771caa49147264d619d0a082411388fb1be134f60ac8d3c9a8b082405c4d3f88ee3a5a5f1c1591b0a2f8c6bc4d3d805600cc0188e4d1be22f8e23b822701711e06015926c8907001c6ef941d00ee120ca2787811a8a38a49c08e3c8f03001ca0e80770906377ca278be300ea3584950802d005e35246aa8d3f1ad234f492b85b51a9a1e046b64d618bca001c02b80871056469c8f88d61047a49b47284d619de239847444be3800e015c72e8d611c6a3bf40168de68907001ca0e80771bbe2f8c2418ebf1ac238d401693148907377ca0e8be3000e015c0078d7110ca4afc24180869ae3377ca0e8be31ae23a14003807500ee51d42f1926d005a51cc69f54759bbe50746b88e85000e01d403b8e291bb64b2476794738bf651826b8c0cd000d2f8e5f18ed7084e3ad269fcd611a7e35146b88427120d120e01684831a9951b6a30946b86be14c43df86faa8cb16dc92754618c761f5436d86b6a89f513c21384251dad513e75f842f1d6950766ef907ea75f17ac96c81ab049235fa9d6ce351c7a4d7c7124ddf8102001c6acc07901f100366c68ddf1ab238b49d6802d012608ec00653ad810e4eb424153a9a3e61eea9d3c323027d4e4638b86faa6cf1efc9a5c3c710114cde07a847aa64f1d7c18e530782ae05642d385a900514ba6036907ea4f703c4003400d801a20aa912d1a924913bb60ab815902fa01fc0144e859d0a3bb4730c1551cc1214e2e2803f103b214c924458f8bd61b04094c429103902fe12485eb244900360ba9369234e06ac0d380bf0b1e04a4006526b885e17949ce52398ab6058a5f1c42517c5185630a924e9beb16cc3074de19e1e4e9c74b4d659caa3b7c96c8e2c9aa346741db486d90da228269dc5350a56125a68cc55b227a3ea491e4cf3819e03e24ebc425270124760038635019e33da457c23d26ce4b62203c5c7003a007c1af85310be6101a31ac0bb01f1120e0ab802f21924e4469e408f807e171452784828073179482940078c6a001c01c81cd1cf100e631a800702fa3784047815702b224740e881c3115e275c7508e091d7e119c01c820d0b8a492420e8a4fa3ce493a4ebc5350a56148c29886cd13ae293c2bd881d1162178c40f93b3215d293e7498df90bc64ecc2dc92e893af108c2148e92923b18d400381cd1a9922be1eb8d50910f4ecc41bd3a910a91ef61eb849087eb043c3de400799e624741a883631a3208a44eb8635011e001c1ac82651a76293ca2a8df51df200dc106926b2766215442c8837115e0fd42bd947487eb1744023809107ea118491c8d89008e35946f085d1086e277c36d8886a4d7364c11d8e34910f18ec34086b713d209dc25188869df337b411d8d789beb14d429585c726b6492c27b8492949f0d641b1826512d618d45278de182ae05641ea80470051293e4eb891d0c6a14d40ab852302b211ec5278d51811600a269dc363123a0d4468c822913ae18d404780070a6a055c295852302b235546a28d3b07ae125c6fa8029008e11ec6a88de126b608cc6b04df5800e14ac29a863513ae0d641b18265123a355468c808f1a8a34ec11d849706a208a42cd809113ea13dc6f0c5350a4611ec6a8935b0852358268cc6350a6a055c295815902f6011401483d7092633ce0758634949f0f5c31a808f1aaa) (ReplayFast.packedGroup 6 0x355401680871056469c83f80771c524b64763863b0db217cc33f827d0b5d003602b801f1d6a3bb403e8079001a39e2200c461000e020440b8d59000e015c29881cb01423a146aa8401005a021c41788cd0e85205e9258461000e015c29881cb01423a1421a8d55005a021c415882f234e23343a185f320fe01dc03a8e291bb6205c9808ece8e874eac7634531814214c401687432192076c6a645318a621d0e1fd89148e2b007c942453187f63a1405085c7000e007c00e87150c761b642f985af0a6209f613e87d528d514c60038e8501420fec298871520fe01dc2e3863b0db219fc98a924b087e38c238ac05f0396028493685870bd235a481f90a08a63001c1fd80a11d0a1c54200c01d003e171c31d86d90be616bc319827d05cb0d7c298874327121bea13ec5350a56100435b41cb81423a1413e8e5105ca2ee45f18e651232001c45881ca97c73a145dc827d1ca20b949b74bb9805a34f46a449e3a49e479c924491984fa245629a852b1213039c24941cb839639b2458c5f3102f14d429594610803038424942e5884a395213ece59102e106c13e80791afe0f5c10d8eed1c3a01740508e85080e39949d7824910c24adc17284011a910b9699782e51c99205e13e80791afe0f5c10d8eed1c3a01740508e851cb210e42038e6526e64ebc6a488651a7a4e7a13ec3d704363bb40508e8502ae05640038029265e3934172827d1cb11e062308d4484fb38741ac835f2446249c21c8e6d063a374c1778a1c8437003c003804d0436393413e82e58856395213ec21b014209f40e78e4884fb086c13e8e51001e001c01580a11d0a38741728e6526ea039c6bf42e58bee003c003836306b20b94247826484fb003c003821b1d0a028402f8e49039e387438a85f305ca08d440f421b8056028410d8781102e09f40e78e7526de3a22456c0e7000d205e74280a10f0217e42958535001e001c17282630436124a3c0c7810436003c0038e8501420d8c1ac88170be60b9443bc0d504c9205e0078007009a3894714842100564dbc71e4781801e001c026821b102e480c0d2804b1d0a02842e380810f02112436c85f31a81207e2f88fd0902f0694040800f000e012c73081e68f0300ac02e80871056469c92692d921763b1a3b5c5f313c509f60078007009a09f4210842b1d6909f674984251d2d086e007800701423a1429a852b0bee09f410d843913c6091a10dc5f700920134007821b009a3f5c02e804b00563a14043882d105647ac8d392d90ed6493c7028ef108c2214c104935a8ed7012c74285870b8a06ac708823505cb005400b85c70c761b642d7946d0cfe02dc340427d9d0a028413e82e5039e39f2241c6e31f150b962fb800f0a6a14ac21c89e3039e21dc24b427d8142003c003804928b9091e0738496843736d46ec8e9c8143020474284830142106c4598f0f0142120c742841b11663a842158ed68143028413e8e3505ca3afc10d85f10f01086e050827d1c6a0174241821b1d4200cc0408e85048e021c704882d0ba6089c0d191eb03de0b441698dbd056e3c02172c0a104fa38d402e84831cba086c75080331d0a0564172800f00f2091c6c980871c1220b4415822723d6469c05c930508c24bea172c3d70142120c0ab815905ca3824291c17b009600a2172c48304fa028471a805d04363a840198087105a48448f585c5048e0f940c68049021e36f213ec0a10906055413e83d71dda0b94740805b26650b96050848304363a8413e83d71dda012c70485c5009236f403f8033010e20b48f5921112120f9213ec21b1d4200cc74281591d7e017c13e8e09044e012c05c84611c4109f602f821b1d42091c0248dbd0b8a017c0198e8502aa021c416882b1d0247ac908924d056e06347808ee9056a173c3cb87270de23c144829332848f086c75085c5006605640438853105a08248f58fc90171086e74281518ba2013485240a1890602047428159014205440158033006234fc05c822704350546050852309060544123881f07ae3bb40268e96848f120c291815107ae091c776804d00921daa123c52301420544172815702b2091c90c811b1dbe395471685b904f9091e1238e4c85cb015c03f80791caa205c716415182a2028429182e5103f38b402e8e55091e205e6c6947112290b960a883dd0142091c72a427d80ba24c2123c0811dbe177c3618e2d00ba37820a8c4830a460f5c7768049014236ec29184830b6e02840a8882d23d648441f2807f07ae3bb402585b7121105461eb8eed0092012c2db8919010e05442478edf26be39520a8c0591b1902862918483102e2f8c007804d0092012c05081510d9a091c247876b0b6e24649af92f50c2638446e185e10ede3c6c7448303252608d417288ad116221ec40f827d031a0ec442d42e5a6be0adc78b82e5177124660078155121a24448f59211257e0f94043805b121236846e68dae921335c448c476b82aa36d40a38f8c848f1b34026804b00920f5c742876b1bf236d46c285b900b2021c41692bf242224440c6860f057617842ef8ead1d62091c754476b8d9a003c02580490ed6055445891eb1066243404392f500b2016c2f08d771b3a0c44959476b8d9a1dac416808700b2016c6bb8dc11b211dae2db83e524221dac48892bf010e01646bc8d711ae91dae90885b707ca3a1497a86130bc2))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c16e4b7d98f2048c5be4e618a861eea72ec2ad0df5210e42188a297bb19545ee4e518a8a2c6a726c3ab01c647ea700c74b1c01392622e86449c8b0aac0144e418e0e1dd23abc75d0ead38f629684909c6b116422d82069c6301342274e2da39a42241b44e2987160e1c5be4c038712300a712c11d1c43069417a4e1d908a24fa70cd3bd05e938560c881ea98070e1c6014e11875647d2704c2ad06d138162cb85930ed137f66c982e29bf3246c42a47bd87b21ef26fac07b124937c60cf822c9bdb354491e4de7a33a0eca6f0c04d07f1377e01081409bb7026c1034dd9833a08b2162c2c506d1374e2b683ad0fb91ac635885ae8eaf1d5c2d74dcf84024df26e6c74d215537261c391c69b8f22941db4dc38716058a6e0c3a506d136f614b819111620b6a6ddc2010c8936de095855902c136d61be8191052e4aa26d7c65327e936ae0cc81f09b4f1a2c1254da387d2176a6d0c5af0e8e06ec18a4d9d855235826c9c35d04611d4631f83688e8f1d1c3a885ae9b231a6c34f85ae9b1b0aa490b4d89832207c26c2c563092d1a8620484f48d3b1a7435085ae9aff1e9c91644838846120a05fc063017d35ee37293669af317946fa4d7786e2510a260c53b0981078e21181e29aeb178c99d4d7188464bc26b6c397279d341622b8d048a6316d429843f586ea0fd26b4c5592895359614d93629ac30df49c54d5f80ba464a6aec0371f110be608282f88f53018c98246398f5218e2475c7a911d5204e0bc8812854f05e4153445587a21152695c55b1a5534761c98d1c9ab3157c99f4d558a8e4b426a6c03f2705234603588d0817b09c405e4d498a864f5a15bc03d056d3516037929e920b01449db406980d224126a0d1c5248d34fe8988771225d34362b58d0c88df174c2374d3d8baa1d0a69dc3d71dd9252603f89489a6f014c85e4d338732466c4a8855b1a560584396811d09e534be29e84a10ae934ae1cc87ce9a4f06bc9514d1d8aae45a2689c557071a1cd4a0483ba9a1b0ea407181689a13154c2b94d05a51611ea429c2ab10a534062b483ad01a61f749f5878099fb50644084cfb9abe357429b4cf7826e4102676d22f02c12f8e4a887d10f9a145c174885c97730d5c1a582950455278e2ac812302c124ce13b89469263115c2a5867d08fd24ae1c9892a923b15cc48cd22b0f9d16261d18588922b48cc2ba48b186ba0d340c8822a90a7099c135809726c920be1be921b271520a61b89212903f01dc949481780a24f123a4c82902c50c363a4830c8f030eb48e7446f8096089c0d142f788de11cc29b42f585ee0cfc17a411980924c5c08c476b80ba47c23a1c05107f1148e0ab81590a45170626e87668a6317843b88610890701ac0f1440783a60b7a200d1b1035508ce49981aa828b27dc35a8a5e801b00340a282331a450b9675d8e9d083a3b4a10dc5c5043505160a2823385ca01cc93d41cb816a19fa0a2ce85001a100420d82e50866344c21c8d270b6e0f5c0a28eed005624740248cfb009634040e58d331a1208cc697935f121a48440c68d0d056a1e5c3df86888467003448e82e507ae10040a28eed0166055c03f817d279a3a1420d84331a2610e469385b70056012467d804b1a02072c69985cf0c761b6c34141458866344c21c8d270b6e342468e86cd083634142f2823325ea33dc48591a7091e01e468285e5083634240ab81551a5e24c411e80670352102467e82e702891006006891d01ce003474284011a4e14d42958d2b092d1006006891d1d0a22cc787800d123a0b9474284011a4e039c29a852b080e1dac24b440799ee34241eb853506c6055c295835902b23bb46828265047627d40148407092d10060068e85123a34744598d131a120b941eb86cd08023bb468280e7046633da200c5b7001e1004486935f0c1e34bc2f092f309ba34da172c2e5001a245448e4401a42247ac2db802b0092012c1f28cfb1ae23402172d2e924f509f6035881e843700fc4f141cb856e0aec96f40a181e2079a02bc03f0b8a4922006ce850142003402b9469083634ac94c805784360284742853506c614ac1ac83d71dda015c003807904ca0b9424b405781ce003420d8e85116602842fb85c71a761b6431987991fad003602b89150019015e00680e707ae086c776805700ba01646bd405786b20f5c10d8eed06c609940e5815902ae015c014817b1d4a00340508e85265e09f436c84011b0a38946fc823b006227d404384090c6220ac8d39275260a17bc758440182f60284742932f07ae086c77681cb0066021c416882b23d6469c200848308c24e0c9278ef91fe5120e10d83d71dda0284742932f02f6100401980871056469c2fb81cb0b8e02040ac80b90412350442984091df206ac0d386310bde0b9c3b48e18880305646f684010f02214a02bc00d01423a1499783d704363bb40e5836306b2056402b807904ca0b94a2a827d044e076c05c84611ce200cc043882d105647ac8d384830066493c2c385c103563902172c01d0bee0f5c2e3863b0db21adc2d7840d05ca18ca13ec53104fa3a5c6b2803328e114c60ac8e111d5200c44298087041220b405c91eb270909f60ac86c504fa082405c846108024b6499a8860880337b4712803128ae4e0a13ec8af1bda214c712400d9bbe086c0e58531000e00342008057003a007c74280a10b8e) (q (ReplayFast.packedGroup 6 0x53fe14081fd01c61622a7ec36d29e553ee204844ca9f30dd46d747058e0a4c8aa7bc17b02fa07a2a70c34705465382a7ac5930d6d537609394dca9a7534c44d54f3871a0edaa78c89b12a24e52a77c387071a31fa897c45704b2125a712cd0d1c4a52c2385c3a7225d1c06380870b0b2153b638682c0a9d717dc2d742518dfa0942a74c54b0ce24b42a73c9511ad93ed60d78fb4a94306bc2c4826906ba5282a72c63103dd503e1d181af05120c94a72884d12b634ac9fd872d0d16503aa72c32505120e642ad923902c202ec08e94e3a9c61622744c15f023a505469387d51d11538e1ae8d2684c31a9ca11409b84c2026aa70c31529bf069412554dd87261cfc49e8d1ca9b70e2c1d954d983720992a6bc30704c9535615783689c231ad470854d3a33648e21a0d19b12a23c241ae8efc857f043c593425183060afa126c25106820932a68c5cd04593bf61cc8efc9b6f0e446db46b18096012416d4407880e0b8a355c6ab0d61533e1bf80172862533616f804f05b9532e02181e6a993156c1cc8160a4730e6491c54c7808e11f2a62cf091135210e421814ca9870edc8ce91b0a9831a9c99f4ccb8cb6332aa5fc50f09a152f62b680e32977115c35a8496a973103c22654b78b9a172417054b58812464e2b19192a963038ca584ba3824e04845d154b38d1602ec13454b18d4e09a2a57c5a50b3a1da2a56c5cf0d0152ae7c487d0a9431f54a5053f784064fdaa48c17f02fa099a9efc1b927be01d413440e181c25242a54d0ed2116084c7c953bda77a0bc296bd3fb0732156c96b54a78ba61a02a52c2a90e3a1c5c6d0530f8f624c3aa51c7d506d2528612f8314a93f155c3e8549d8d5a1acc2d7549b92a24dcc3d3839102a6466c4a8923905d602ec42e81f304d55266099812d0051525e03d8264a92b0b7ca49c2dd009e48faa48c269286a06e401442eb8726156c69582eb02c138263d78e08a733012402582e0949f293c0c6409b81364e62a47c3ad0ada1f74a46c78109da1252a45c4570d46125a8abc73922ad522625a8536a90f15e4a42c36f0771369e0d28da6a907212c420814aa9034904390547f8dfa042ca0f5379892e125422e9378a3e30e948f84e718dfa39c2784c55b07323c22a3ec94524253c268cd89511e1151ee16d85d705bd51e639684f8a8ef0e9418a547588ba125aa39c07d02814ebe22b84970d364eba6e0c2a91b8151c68cd8d68a75b115c9d6546d921a1832a34c3772425518e0f481f100e24802a30c2dd05be013ca2ec1030225515e2a586710f8951560108112a89f4e544ad884d13c53b3e1cb886f1d9d512e1c683b8a88701d409d541d8bf24802a0cc56702d150263a68316a3cf0aa48f351a58d220e5c8d28d6ca7eb11946a653f1872e1a441274149810205229f5c60b0dad4f5e38e87171b214f3e2b5933ea78f18043b253b78e7212c409584d0813b14cc04e845d27354ebe24b869f0b5e511c9d6c5d508f14eae2b691bea5e317cc978539f896233b62ac8ceca71707f4140822aa7031aa49c0406d80da01c413250bb871e42ea9c2c11d1a1949ae1be819d24d54e0e2ff86b6a7031abca184f178e5a047478b53758a861ed29b9c68b27f54db62058494a6cf191c3da53658bf207c29b1c4b30e8a1c5c72e533ba7ba392672485ae84df1ad41374f0f8732156c78793fa9eab107c7aa52238732488a999c2a906254cbe36f8494a60b01bc09d52fb8c3216ba978c5f50fb94ba620492df8ac61242950c35d045138f62b18e3ca533044c16d52938bea1d92945c559073234740958f0ea50b0e5c9ca42c985920da293ad16900de0502935c04104511f4e39687d2a4af1a2c9fd895b109a46c2911c1fd04ca476405d868b244648e2417c19f105d493e7d48d6ca497443488486bb2215491e20d8610a48b38740a7522f8f5e16ba916c10b05c5488e7d493faa437155c6b65217850e482e0fe90c8a4070ea48db50c9875243228f8c75323cf04dc18b51cf82420bca8e2c563074e1d7c88d51b18ab648f28c9cffd09e142be1548edf23761ebc8574857870e0eda389c8570e2539a62b683ad1cd145a615580ff05b544c61b887b8a25f1d7c3ee511b8d461f72864c6a723f142f61b78aaa9f171a2c7c550bb8e6e4fc275ac6731d6942be15491bb07461ec46d050a98ac62522322c5350c8942960c8829704594286315844ca11319d41165041881611227f9c2051c9138f671e84f09faf117435486449fa3102422447c18f8246fca184e7183060b72734ce711cd2374a7e4c68b1f1b1cb46e94f8b81764cfa7c4cdc712b93c6e204849490a70d541ae88529e2f34ac787cfa902c13c26695895302c13c162b586a701c64cfa780c1811c893bf69fd920b24713be6235911a9de3146c9e34e4d8d6a3932776c7b104020da276fc37d033e1c7416e4ed78d1602ec9414ecf97c6092a763c68b0dd13afe32a81f5042d037e37e8d60818f037c0634ebb8c5a0a5c0c881e89d6b0a5c4584eb1854621726e6cdcd10213ab68cf87ba81c303849b64ea982ae0aac8db4ea18a4e36ea74bc72105b93a4e39082de9d130d741334de78716379c4f14e81871635444f140c38976030a73ec63b045539e61be835d059208a273ac4b90a6d39c6948892500ee1e02736c4ff0d4139a6789892500f605a2732c35d069e0d8c7164c7986ba) (ReplayFast.packedGroup 6 0x43947ed8ff1047a3f82872d0e52aa24352322c645159557e61bb87b8abe715bcaf995f92aea1b8c3fd8801259e142c282844b25d2115cacc55f98ade1ba43cc862f0a1557ce07c856f2be620043c893992bef05c42b5933f092e57d622f80b8abe712542b792cea8930f64a2455f191f22a8238ac62d1b11105e1eb8e451c12105c38a40198032003c05c55ef8e3a4e6228fc51f0ce61ba2af6c5530aaa15445d455eb8a52124aaf4c38b13c5579e1ab81bd26f6579603d929eabaf252424a4645958e50bc55b451f86fa1b8c997904b0a4a3a84ada83d70bee575c405851f2b0a0d8c32255d78c421e0c3c795d69d4314a429984968a3f1b7c82585f70dc60f5c28f8ea12b09578e2b184f0abc301f420c4847908e15d2aefc6050b5d56662e8892d07f24b54acc55dd83023922aedce091b21567e6c28418a8033a5c24a83d72b3e01f4a0081310052576622f8d849c930d741568e48ab9714dc3e087192b95575638e95d4abaf397499d4dfd9bfa0fcaaeac19f0bb54cee2d78201267556ce11e8fdaab6356c4ad9451f8ce60df437385f7092e56d428f845d0f8156ce7a795b31ecd43262c984189ccb43241b28e64aba70dfc3e24919923215d29ddd3bb11e1574622f8492ab9f0d541a582dcab9b420c67b89488f830dfc3e053ad86fe1a6c34f84570a96515ca3893ad2b0e4d3aae5c02709711f063e087c4ab93154c1c69236ab8f15dcae2d233077556d60bd95b4ab870e346bf55c18a5214cc24855bfa10607baadec42d228d56ee3d886869b8305546e055b9816e37f423e55b1ab62453c2109162ab6f3d748358147205956d60bf822aab67107c7ab55b1884e10b48a055af8a7a14ec64655ad990e318ca178c8a94df14fc29d8a6ea8970dc4a2555aba74a11f2ad4c1ef0dd2120490055a38c8e0032ac4d5a32b1223e45798b4d219e2d22ad3c8f9159156963029446ab4729fc91c8ab2ab433f2c1f888190baa0b82acfc2a926660c5c0e291ef05b95676ab586e8a5ab173c96a8686922b154c48a559b865e0cac405559980a20b82acbc36f155d56561c693c2ab27154459c55918e7241da463c8c71145563e29e853b162d37f60298dfcab1b1cdc5754a638a7a14ec531558b8a7a50baac4cb1f164650bc5735587802a005cac2c37f28621f12aa6c51b2a9924762a9891ca8e3152c23c4e75855639d2917c917245d39d61b082ad1ce931f62aa94530ae60e641c888f128e231f2ac1d29109dd56061ca82caaaff05ec0be81ecaafb0d54171556f82f655baabdc6470dd155e635880b8aaef02cc01444818b261202a13c555284e057aab3c0270b5d5596259875509e5378635185691bc2559c99f53b18a7e14ec5964ef99df2449a6f0cde10d463404ab24de18d46559c24a87e70ade0a7c048862f01f21ba46f093b0aaeb034c0b855738b5e55c6013813aaadf05f40f355498c5e5524227844d210624b419081f0aadb45648b584271eb9517ea2f8e84a5530df4954556b8ba20fc26f0c5d11bc155a615582e2aacf034cab2c56f0fde05c2ab1c36f06e22ac2423c84702c10b2e2aa942702c10b1616582c491a71eb415488d2aac317543904dfd86fa01340288dfcaabf009c00a8112aabb18bc374555b8832167c25c55598e0e21d2271c4e325dd555e03a80772665555629f9130992714fc29e8c929c8b47347228368aaa746cc1dd50e5847e08ec87252bd8d624e6495e85cf0b921ba2aa8c2492219553e2cf85930e413a5e0bd81811d2d553628f8490a7870dc49e14e978b5a166c74b554b86de0eda8e3c82906e2471aaa4c62f03d624b422755479f2e084c8495545872a514a4e7c9c7136a23e44e74cc78a7e14f429d8cc6a85315541c594289d270b7c3788e92aa87416c7a181472021550646b8576a8f709cc8754e93a8f63a4a6efc0191bbd54fe0c891689dfb25448cd81fd050a0e8c77e5533872a054ca9953eb893e4faa7cac38d1f2a4e52a73d4e7043154f67ca8d6c975b0e341c58bacaa770e544f154bfa97e229aa9cc1a5244554de0dd86b304d1539ea738868aa6b048ca4189e2aa370e4ca8d8b3caa67466c444885d02ba090417851d1835e21da8e7d1d10f752e8e13a8ac296fb2e8c5be4cd98722473a62dc5d70e4531466288cd918b531463848c50aa630ca40d781bd0b1154be1828332aa5b123c223552b82a62a42a94cf951a39549e8d98946a31346243bb434187460d02a8bc6552a2d0b061b682c0aa270abca895525826e3432a91c36d077154861b887baaa3f1d1425984eeaa3b08dc178525b8c02496aa0fc10f283d546e8d88737239f212c44691ce98ff0e441cc8c7eaa3307d41b9887caa2f1c243db51cf854a473aa8ac5930ba6518aa89c3291a4d513e1cc944eaa23467c6d74f17874606bc1cc855b1a4e3c5c18a51dba33e1edc666c86b10fa0ae410b4ccb8a261eea5f4d1db0c7653d25eecbdd199a2fac32b8ce097bb2fa43298bdc97d3332c5f4543f90ae50fc17a550f87020da297dc62325f543361c790cc98a31c1c6284cd98e1a33623abc5690b5e1d5c35787dca9870e64a61550d850206bc1d19222a097146c825550b850206bc1d191d8a9570e34a555509896e1beaa20c2a5288150ee1d480e32875541e3d782b306d1541630583df0861540e8cd89511df922163878543021e2212a80c68b0f95))) (q (ReplayFast.packedGroup 6 0xd9c294852102f63abc1eb94010bb2496c9ff54019c4639cc2f2940125e93abe75794251cee39cc2db8d751cf550963d887af02f60f542ec85af0bf64ffaa00c6cd1cf54ffe73f8e8f259a14c47464eaf9cee3a2c92f8e228c2b16dc2da8eae895b11942de8615095946a62f887a92352015a9fbc20f24914fa6031823b08014f5e1078f8ea77f1284329809aa55b16dc20f92aca77717cc2ff81eaa76f179430853ad8d7a18dc109865c8803179420053a986ba535a919cd092466215a9ccc38d0a7e371a19cc38904ee0ee419c824ea71f1a446bf418f86ee195404d403b8076170c0c752818be24a027c4cf8927b54dfe2aa8575245634aa48cc55312314df605a8299045935061b682790caa3502994c12107220b2a95ec2a529b948bea6983baa44f09e4a42520b871a12f42ba4dc786e2342425ecdc711f9118e38385450f4a12c42a893e911e223cc41c919f097a1ee43da833b08c6225a429c2ad293a214a85ac37104f219549df9484a10f1c6cae94ff38da6209447b4ff1876e3aeeaa088a29ccb19949be4e5187324e526d5c36d076d35ee2a885729813352438793fe97c7567c24a4a05872e24724e9c559276d20be1978eba8f831e4c6bd47158a7e394206dc0db27ed0ace15995088d5b1ab47f9435186c600343238351045d19ae018811a8cc70e4c5f146458ab6509228fc37d271d026e29f93a8813302642b787150536198c0738de101361c5404c829b0ade198c0b8851f0dbe02d436d869f0d360cbc1be95b502aa15ac322920b10164a543e081912a922504ae681ea8a3f15bc6f0809b0e2a026414d851f065e202a322c37d0f3a202c94a851f0ce61a7c34d92cf2b6a25043e04099853e026c1978098858b0e4c5fd4099905e034c2b5856f0e2a198c04d8de110164a541bf82c5074a37048288099060252c4103904f28e90b162b787151bc2202c41780d30ad6198c16286df0dc6186424b904b2bee1174ac342c58e2a15bc6f0880b06fe20bc2b580d32892198c16286db0f7e19ac24a95f70092012c17181eb06aa0ab43028e6521050b1638a809b0ade4a546f0880b105e034c2b581550cc63ffc374868b0d3e1a6c82789d3259e420c50281eb05a20b141c281672b1e3924aa18645156609cc583482f8ade05c438ac3c90135105e0ab95068137026c14d84170dbe362220bc09b0536105c2b78de10ff6147c0738662882f026c14d8de10ade105c38a880a8cc755d407c44178136105c33186e301ce4292331c09b0536362220bc80101360a6c1be84951d4203e491883d7078202c405684170dd217dc33195dd0c5e4f2ca0090828cc71724417441786fa191c331866f043e003420b409d8a76392204dc09b0ff615bcaba809b0ff60dfc3d5809d0dc21a6c34f86a70dbe1b6c2b780f902e2413c6e095bf13a5281624286db06fe1eac34d869f275a152ca2b84092b95274e4a095871811026e04e86e10dbe07bc6d58ff10136034c2b781711e260aa406780d301761b8434d86a70db61a2c6f083790736039c00383691c12148493e92d1198e421c502954513a5421e7248399072e26e27f8c09d0d4e1b8407c86df03e2065c6d581ef2afe1a6c34f868b1bc215bc7f8880b02e23024ae683fb07ae01fc841840927ae364484387471cba04749d884af216a564c2b988f111b6133c59c50b59c920e341cb8ab89fe31a9c82786db06f20f047f880b9216a0f5c69d95daa16b250439294330a56576a7f8c02502b2576a724c553277615ca63ec4df2bc130260b8856b0e4a57d42494661a8aa02e204ec29f01391236ae2857281670e341c4838718110276059809d0ade198424649cf871a552a330c3d702e215ac06980f9092e57dc22e8015273250c43df85f70dd1123604e856f091a05c42a6c56b01a64cfa246c56f013a3784405848d02e215ac069849701f21174afb95ef0d0d123631686e8816712540698fc5013b153404e8647001a1b8c05980cf01aa20043fd83792be60f0424686611bb638240f7875187ae05f4ad2448d89021234aa884192b52487c2769332891b12346d595ba8cdb3d3c2148f668a9b570404e8647001a1b8c05980cb019e035440087fb06f2039c1e091cd0a9a19849138ddb07aa3824722944700a2014caa782e08a9b57040f7848d8902191c00692011b560aa43a88686813b557424686e9013a17dc05983d706f2039c374847d2ade188c4188e49274a0b6a246c6e90c5e1ba404e85f70166033c20c848d090e0f5c06588010ff60de42b780e7000e55bc3118e490cda065c01484b50a9a48bc977466d85ba1534a40409d8166553404e85ab81ce4b4204ec0b301ce02cc06780d502d60de4af98007078216ac2b18e3d09224dfc04e45ab8ff6331cae083c106f202cc06780070dd2032c06a80bb02d620046f095ed0ae623cc8cf86190cda079c0cb8ff10b56273c3b1921f18f93fc6af68cc70ae623cc8cf88f112a2466c05d8e451bb616943b181bd2b1119b60e2920105520da416e82db2652579a059c3792be6125475080f907823fc432386e3001a4af422b80af0166198433684771b0a105c227894904d242d295ecff10dc603e440087fb06f257cc95e9551ab32113a95ec0190902125420c8d85257a57d27f8c49507ae03e482583790dd217dc31786232bba1ac49a78f83003255e4aec84189fb7) (q (ReplayFast.packedGroup 6 0x14c473785fb1cce078c72b47298bb21ebc3d5860785a61ca2237d3ff00ba242c926846f1cce17f449a8e5288df357c6c08911257e0174043802d01ce352a0b2c05d0efe179406281db25b2059477086cd08de0b4c1688f191b8a16d401784838906183a237c05d25b24ae46cd85d907aa179498182e70f6214cc1b385290a421eb40bd86071e3a496c764882b274635ac2378f0b1af2242c9269281024e37a403a8a22905720ac95f924d12224a0430984c90ede1d9a303c05d25b24ae46cd93ff0f5e1eac39692c90c0e37a403c8a231ad64e8c95f89110a62184c78c876f18b5288e02e846f012e3c2c90c8d7901fe24446e292bf26a105963bf92b927fe179402e9303018a1ebc3d585fb14464ddc9d181651452287c2988a4d180211bc6ad8bf31add30063d787ab1dba3c345f9c6cd1f66316a526c5d90f621eac16981911e1a35bc23b868694531dfc062805d2586288a0b2c05d27460b9c6cf8ee71ae61b34043802f1b960b4423780a51af2242c92692810992049c0b28dea94474ffc2fd85fd25721ebc3d58d8b1da23adc96486cd1bba288c95f89110a62184c766876f144f0b4c62d4a2380ea01749d180871aae00bc04b90e91b71287e3648d78915f0f2494a48678bfa3b023bfc8670efe03140ed81d51a5238dc02e81d31cbe1ebc3d68ed9115e287c77f848f1d824ad498a82e7006600b401791d31d46358c6df8f07012e0bbc88b8de2943f1eac3d685eb047a4b64362934910c20ec446684ab122715bc40548af818a076c0e98e5f1c6e3b643bf87b106ca14cc3d7852906b614843d5817b04ca36547508493289208ec2fe93ff0b5e3a8c2e985d703323bec7c18f0308ca3084611870917e5219e06281db03aa34a4a2a87891d451dfe06281db0efd1e262158ed88eff1e74775476d8d7e22ba0b2c07501fe059213eca5f1da9088e3d887af07ae53aa0ebc48f1a6103160628e7303ae39dc73f8433274908863d5876f0ee2553c74641d7818a39cc9ff81d71d06187430c8a5f1cfd075e0ea8d0f1c460174304842703de08849618d791d0e1b9450f40c59c4607540628e7703ae07bc74185b703aa343c21085f100ba244c110c6b9143e3a1c3638e7a83af075468780c51cee108471181d71c9608842f982228443392c71182210447497c74542218dbe1ec43d686b7046a09f2062c7b10f5e05ec1eb80c51d061734a7540c59c4605ec06281d51a1e01741108e8f0bde0f5c304842d03de088c2fe8e8b0eda4bd435c86bb143e3a1a3b6c42d0066120e02e93a0844717bc0ea8d0f00661ec43d7817b0b5e174c0cc8e87144624348f58fc11cf508861eb87b10a661ebc1b385290a421eb484884ed0c02496c20d876d0ec616c431382e70ede06b474140c583aa1ebc1ad87ad06c20c4c3c481d71a1e388c7418dd70bca03147478221044639cc3bf84831cee18043b684dd1cfd1dfe2db87af0f5a4bd430886b90ede287c8e98a291d0d120e2f2805d1216469c92688670bd9088e0ea8d0f03ae3a0c110805d0f6214cc1b385290a4205ec1ea85d924b639dc96193ff0bf63a2c294817b07aa14843d8853306ce176492d8e7703aa343c0eb8e83044217943d787ab09063a343bf81910446316c743876f25c1120e2da84831cf51dfe69b83530f560d847888e7f0efe3a4a110c42d084e39cc73b860127fd03160ea8d0f1c46375c3c481d71d064b248d3890b018a088420d842d274a39ca110c5311d1a3c440a38db2818b1e240eb8e831c46375c96491a7121617940ea8d0f04460884743842f0189288e3d787ab0b6e10b430885310ede316c74642218f12075c7418e231bae4b2442f91eb03aa343c11182211d0e353c5138e7328aa16cc7118dd72592469c485872d0bca29343078a2314531aec7454a27805a16cc7714a1f8f621eac50f4a238bfa4ffc74c4a1f8446529a482c5b30d7618323c4c36106b60c4c0ea85290a5e05ec0f785cd0f12287c2f985f709f23a3c1b2835b04ce0d841898e4b1c46375c73b8e8b05de132c4824a1f82f60d841ad831303aa07bc2e687890f621ebc9ff85af1cfe1e64294852f07ae13e41b0835b0626289c50f8a29144634e476884211d65288e3d68a2305de375a514cd071c5610847134a2787ae106c5264a239452288c39a8a2694bf1eac3d68585100d29367118dd71cee241c7474a1f8a5214bc1eb84f906c20d6c18987ad143e293452f873f1d1d1e263d887af0a521eb42fa876d0eca16bc3c4944483ab07646c18eaf1802075295dce9f08523b52600ce7f08360fdc9d28e77083e39ca0eaceaf1b06106c0ea93a528e9075695d8d83083614a4297807303aa13cc97980eb1d41241611e8c0083ab4aec7578d8303b207540e1807307ae01141b2853306c214bc0bd80f101d6027c0148109120a534c7598e271c9e354c6c385e120a5534e2148e7aa903024c05f49058bb2241295dcd83083607640e1835b06c201bca409091062a534c26f92bb25e63a82a69c1d91cfd52067578d8328aa51d6a3a842308523a52a3aceb7083e3a62a2ac41b27493abe0ee81d91d05360e0ec81dd1d0603ac0e181d503b23abc72591a71c464ae46c152bb89be4aea757c1d903aa3abc72554259cce1b0472b54018d82394c2fe8e669d5f242c0ec81c303ba3abc74153ff8f621ebc0bd83d50bb216ba757c7b10a66) (ReplayFast.packedGroup 6 0x15541c888468f7b157c3de42e587ae0f641ea83db0b0a160c2be806905ca14da600d16303ca44825f9c42d1ea92936154837d27a128a60bb817910f9289e13b921c94470a540c8822c943f024422448af87ae0f642b588ae91d71a8c24848b58f5a15848df48af81a6124a432c0411c6120b607b80f1103b3e9408d820d21f919762c9859d0d05163636587a90b1a19723c4c059085e021a3bfc05f006220723b6c5b90c1d1ca61bb86550a7e1eea047c467011d1bfe374822d17a91856108876c8c0f107445a93f48b8316e46ba45878c7653d433f43e5807e0f92241c0eb03c5074e2c281d288df01743b642d18bca1b3424142b78ee234e469280ff1a1d09f63b88ee71cf603fc76a42218f3a20220f1c5332bd50756032893483a71e7445741a98f5e1eb430183030ec9066e3d887ad04b24e0a0b2c3cb1019030e9338d1f084e3ada034ce9f1d7a107476a402f83aa00bc0e2806904fa18149ff80c302ca1e246944165885a1bfa061cd151d4610bc74c4069805e01a40e08e7a80d300bc034817b0186175c0e482208187059401781c1038a05ec0d481d304fa18140e493ff0b62066c0cc80c3056e1b1c307890d23d6078c73942b79d46378c019846500b6516a061d2971d0639cc7468db30d8e030a13ec069005e08860e08e7683c700cc7e041d3805e07040e985d31d0d074e034802f038205ec73b81c98f621ebc1eb95de83530594034802f038206fc0e287b10f5e05ec2ee93ff035207247608efb07ae174c2d741c9805e07140df81c100d205942ee93ff03aa05ec0d481c90f621ebc2ef8e870ba616bc1eb844b1d921b6c52941c980d200bc0df87b10a660d9c294852102f6072436685e11ca639bc73183d70ba6496a0e4c069005e06fc0e287af1cbe3b0477d86c507ae174c1f38efe835306a436586c71cbd06a67398587006611947de4165805e07040ea8d0e80d300bc0e081d51a1e00bc0e2806903823a0a062c6cd0d82399a034c02f00d24ffc30187b10f5e17641ea927d084e178c02f81c1037e392c7458e8f0d86088496d4069884e178c02f802f038206fc7258e730b6e1ca495692f51aea1dbc35c827c805f075406281d30efe059470f8d07005e389c0d48e2b039224348f58068839316dc6ba8e2e80d305943bf81d51a0e00bc713842d018a38cc0e48e4300d224420d4c42d1c66072472180ff1c8e14c4486891123d601a695f806881ff1ebc3d6878d0c2901a601982b71b52013c168811701fe365c6e8402f83aa059468380c503a6387c3bf802f1c5638bc9ff85fd1c7e1b0c29483d502f6176429087b10a660d9c92d8e47085e38cc0e484331c863f2c2988461266a243a017c05303aa059468380c503a6387c3bf81db07f6017c017844d1c5e1b347ea402f9c5e072472185b5084e017c9ff805303c635d471f890b122217ec92692bf1c8e01a40438dd1005e4e4c6d4416582ca075406281a9046f1e7469241a983aa05940d48d2483af1ebc3d693c683531dfc0ea8165018a17940e98d0b046e242c8d392b919f206a42e0924d08de34e49648cff03ae346c035930d2615075e26f848f1a160d941ad87ad04ce34c411e8c2f0e7e30a20d4c1a90bda08f40eb8d1a8b8308dc48591a703aa03140e981651a161dfc3b7882d1a6a1dc469c8d2508df11bc1738305255e33fa237c7af0f5a17048e98d1b25ba34c211bc1d5018a074c0b28d0b0efe17943d8853306ce14a4290817b08de34541ea85d9046e1dbc303882d1a6a16d43b8860f1a72496c9338d1e905b1ebc3d58a26846f05940ea80c503a6342c3bf85e50c0e18342da82371a69181e3668d1e88df075406281d302ca342c3bf85e50b6e11bc69a86070c221bfe2148d1e8c0f34943d787ad0ede1dc469c8607083e346c30ac60109ba1d8a303c7af0f561eb497a935f0d7234c4404832523a511be0b280c503aa08de0e48d2482cb1dfc0b28237084e0174701423782ca469c4858865257e1dfc2f280c503a61ebc3d5823708de176430393ff0bb20f540bd882d0b6a3bd2237c46f0c2908de0b291a71216219495f877f0bca03140e9817b03921bfc1ea85d927fe20b402e85b30b6a08dc7668f0d085e4e8c21988b31add20b6416842f0c1e1b34a00482d8f6214cc1b385290a42395c75b8ee524b617f47738ee10ee21b0c30646ff818a07240b291a71216219495f877f03a6185630a86ff085e20ae2168e988dff179430786ff1c9e1b3474c416580ba1dfc06281d302ca10bc21387979cae4ae496c82d39dc23adc2478d8e846f16d477241c98f5e1eac169879718b50596062846f018a074c3bf8165105608dc48892bf0dfe017406281d30efe0594415890b25b24ae47558d87091e072474a46ff80663b0a11bc61500ba4b642f2930305ce287c30786110d9a1dbc772853111d600cc1e6876b04ee08dc02e92d90bca4c0c0ba8ec3105a4afc8f594650dfe4c7a475c7af0f5a3acc8e98eaa8dff1eac3d6870d0e0e1bfc474845311d6255485d8cad06563182415c5e500ba4c0c17387af0f5a393c2db846f1cd61ca430885310ede39bc72d87650b8220ac729472980664e82237c7af0f56288a0b2c77f018a074c3d885330f5e0d9c29485210f5605ec1ea85d902ca11bc394925b1cde14c47358a2385a61e4c62d472988de4ffc02e8e5310561ca4735482b8b6a)))) (q (q (ReplayFast.packedGroup 6 0x1b7c35b880905120992237c1d30f561eb40f289f713f23bcc0178e071c6634942378eee93fb4dc48c849f983c2396a237c20f08dd27ce3cd87ab0f5a570436f89f293ef1e6c37189f3879220224f6c7af0f5a17d43b149e7807e47ac90883e50e1e063245dc8bb10663b0a4eec5cf0e411ac63d787ad2525025e00b822f0456025c8fb4159802e0e8c0fe82a923763aa40ac83510d6200a4aab94d890c7104c43149cb86ba0d3c16d4887841a221a4e4c6850ba211ea4e3c7ab0f5a1e6440442218f561eb411049c1802e02bcabb49b9802e174c1f349b5802e148c00349b380264ac24d6c9ad13663e942328f9e936711a42359146935b45b47d7846722a1269e068817093431cd49ed499b83fa0f624cac2a91e1125be8cd95e892c70e342a9853f1e1522be06883a923f51ef61b883b685cb1e644054017802e1ef417243d9875247e2172c8af05ca05c21ebd4290e5608fc72442e585ca26841eb8017092a035405d83d9092215a42a7816b12c626cc4b7924f247126061cd8980931b0c7c90f49878aa635b2475c397271d22466c590ce85cb0b944cd87fb11d6005c1eb89b30aa629bc2b988f12336125445780bb1121260618f937a92fb158c27c49698732278a45ac3cb079207c2456c0d504d1224691c89628f9720843dd46d5805e046c1078e568b4f0d9450f45a1884610bc7a542e5802e1ef20a2c5430962043c6044017802e05140b7899a802f25f400b82e48b3300bc11442e5828a266c0b68a670d160b944c084fb13660e342cc895b109a0e344b1855b132a05822ccd3fb0fa2155c4e440178d46005a0a2c8af0b32051400b868b0d4e16844e389b90a7a36a22d0c5990aa6051434583d707b24fec1cc895b109a058c05d84930ac6392429e8a648b33005c47589b28aff09c41dd43db8aa61f2a1eac3931afd0ce62db803f23bd05161ec83d5028a11e400b88eb13661a2c1eb88af1282258c05d92d6828b22bc00b86750c8e360c475868b136626b44b489630a7e0ddc05ed1cf27f5005e4578017028a258a00bc9f7116a266c00b83d707b215a435a8493115e298c05d8987094202f20a2c9f7116a266c3d683d707b20f542b486b50e4a02ec4b7839528a614e48df94331dc611ea05ec9cb2a8a27f2012c0ef1159007e1c59226802f16641ed833913ee051434587d9002e15fc4cd8a011022152c4be896913421b542d340178f5a007c00b80251d1646fc74294330172168405e87e3133615dc47e88a5112228e44ee8657145d22464c388911396195c4da4891871652144b445a784f2292a2ccc9f7067226342d385990d06191c3d6889107b20f5499b498d8b4e16647aa86828dab268432b898687b705ac4fb87f113361f949d887d90faa1fac0a283d707b614144c68577134e258c27c88f3023a467c1658335242626b22d0c9e714ea27b432b8a68867322bc4fb86b513ee22d44cd8a0113421a2c2d0859907ae0f642b48493067218cc0758eaf13010ce64cd8a010ad20ce42bb856907b20f5c24986d501d6388a36ac8f7104a23c48cd80bb07aa1824367864725f2258c2aa8163072a1f944fc433987b20f5c24980bb133615dc47888f72336209419c80eb1c46182436a89c10aaa058c1c589f2867302ec2d085990c663c7419c8a2c916b27dc0a2856107b20f5c249801f01ce160445a80ef000d292e7f9857693ef16842d386b71f7a1a2c1eb83d901aa124c2af899b13ee3af44cd4a1f805e08aa4fbc963136627161cc8e48867323f445288f110de294c19c89f6828b22bc0a24907a2e6456486f890720d505161eb83d5143e1a2c533899b180227142aa8a4b11e2254453993fb072a0512525cc0114ce266c2b9853b149529ce4a8919b14ce266c1eb83d907b615540b0816327f6047405d95e3092615a44f18a729f7b0f5c1ec856b01c6124a7d9c2831a9d29964f18a649eab152c3404ee38c8e03a40064a01915e3b8a4fcc9f90ca6280278ec0eb1d5d3c461b88dae9e170dc491a4f0386da215a77ac551246927ce1ca89f29383272c4dc827713813b8e3f58fc49d9b14fc9944ec9aa22227275ec53b13193abe1eb83d51d5e3d7c20f8427884e3d32757c3d707aa44fc5f9915a9d570ec40b84e9582460b2a725c3ab1c95224600688909d1705547454e8fa58e23ca475c3d707b215a44754e8b8f5a4eaa6c1c54b1b053a1e0a78841113e0eda73dd5e90246520a73bc70921e139ce396937a9c971a941354e31a36651ba6ebc38d1bad388e1eb83d50895380e1b88e809bd71c6c6f4c37f05bd378e15483a72811377638393c29baf0db4a7894f29ba30dc442b4dcb85520c7c6e2c39b062536fe197819105c136e6684838d0979057e05d815e9b530e5c7244995932a048c4b14d9f871a24726cdc8f3233e35226c5d22b0ae1360e1ec83d5282d299e2af8c0107ae0f641ea849301d611244c049eb850647924f3c9e714ce196c4f549e78ca619544f34d4f873a4992617c5bf27ed30061ea8c01185e353c0f2911d083a448a600c3d707aa45046179159085230026bac3a7294135ce078822c9abf08347d74d4f9a9e451c20f916a9a9f108c20e914e9a1f55044a64cffa1ee108487d4cad8aca14da62dc28b01aa54c2617c3d707aa30bc7a78f57083a3d72617c3d707aa30bc212842b228130be1eb83d5228e30a62109158908f) (q (ReplayFast.packedGroup 6 0x384a11bc20d1ac633d490a8d56843709c4017823704fe086c7078efb1d8a1b3490a421b84fe0ce4026802f041e1b2c7058dff00be3f52094c03d08de00bc094821b04fe091c705820f1df509fe0178d03041e34b2123c46f007a04a410d824703a63bba123c271046e10bc366802f041e07ac11b802f0f5605f403f86050392175470b82470ede1dc40d48e1a848f184c48788cd094e196c65e8cc11ffe219a11bc6d51db9086e09483fb04e200bc13f823702363b7468f85b900621b2447d88512422469c486821b1c5e05f40e485d51dca09f430685e1048d08de13f802f04e2023c09482d3046e01e424786e903d63494302822101aa0c94900423784fe09c4047812905a60b444a4860500fe08da168c271005e07aa11bc0171d421ec43d7927d0baa34d415b823705a2480211bc6cd04e23ffc11b8bec85a314a429782d085a71b34138802f0a5214bc2178bd503d61ba403f89490c0a1a9c90082d183a60c0c18084f284ff0b44094802f1c163b6477d8d290d9616fc018924910a221548d3891b10f6233413f827b076208d49dc8461267a3bfc24785fd1b2a16342548e370ade01fc900832925290b460948271011e14cc290847f06720b4476c8efb1ac61b2c2348bdf26321ba2168c12906721484299847f04e2023c01782d105a634b467a846907ca27942ea81c903d50b4e3668271085e0b4a1f2c6cd06721484299847f04e200bc169842f1a5a34d46928469056e1e745f04339805e0ce44f98e0e8673083c1068d6685a74c6437f42d187f609c4017811b1dba347c6ad85bf0d924ecc4438851242208d48d3890d043638bc0be807f0c0a48040e483290baa28b477285e125cd086e02e8796825309c4047802f0f621ebc3d585d10d021a1c3a881ea811f00bc1b28353045222cc2d3403d88de0b4c01e8271005e1ec43d5808f02363a6401f85c502523b842ef86c304360b449af8339121a11849088687031a173c7728cb513ce27dc76a42d184e200bc08d81291dc21b0c2ef8e9928ea4aec216879d1a3e0f949d982d11ab50f96017811b0b8a1ebc3d59211121a183413e89dd1dc9086e361802f02363a6401f820911f62154908887b121a4d7c2168d1f039a38bc11e827a82533a64017811b0f621eac3d686db0252347c216821b04121a145f494ad08c208d47728d4d115247ac8d3890d0ed60f9210dc42d0db600bc08d803f0f621eac3d6821b11f6118442892110b0e19fc8d3890d046a173c3b58ee507cb14c4123ced50f3a28b2094c247005e0d9429983530a421eac1f2408f807a09c401783650a660d4c29087ab0b7a04a404786db048e0f9623d8f72848f0d941ad824701ca073413242478f561eb423c8be8811f10a404780f1143d023e047802f03a6381a047c5df08521b343d887ab011e0ce43b68461121a484402b82090d0e173c12382d181ca3a82123c5b7007e48440c691eb07ca14cc29485210f5614bc6b789e70e1a27dc67d4129807a16f421485b70d9a09c401787b106ca14cc1a985210f56091c23d822909021a1c34285cf0db627e401982d1143e177c9af936f025224346a18d6f1aae351c908807f13c2063250fc02f1c26023c6b549f99a6200bc681803f0b6e1ec43d585df26be0ce4486846123d648441f28057031a082434385cf1a6a279c3868d2513ef1e746604247807a16f421486cd161e1b6c12349e1a3d60f9429985290f56279c3868cc127ca219e1949200848f14cc29482468b7b074c74f44798f561eb405a8586807b09c4237802f06ca14cc1a985210f561eb41158479007a3a646fd8ea31d4e1b340b985bf041e219c2ed879313ee2f645ed8bd313c22f5c32684691aa616f40f58d15035200c475988fb0bc21cbc6f245bd839a16f24fbc9f71d45219e751886713ef074c95d4867802e3a8c0178dfb1d4e083c2df8e990d9a1484299847906ca09c41a9822b0f621ebc5e98bd513be11a437485af2776354c93e85bd81ca389c9f48d86807b1484299847904e211bc01789f70b7a00f42ed8a1f10ce1b24517811b1dca1b5401f89f911f651d4908827d28d928be00b88670d9209c401787b10f5e11942148caf13f229143748e170b5e17ec7038e1b0f3a1dc46584867802e00bc1b2827106a608ac3d887af1c163b6410784650d962f4c5ef89e5083a1ba443385ae943f005c290853308f200bc1b2827106a608ac3d887af0bba16bc50f8e0b1db2083c23289e4943f05f42f085e5143e38bc2328a44807b11bc4fb85210a6611e4017836504e20d4c1158793140200f42f085e5143e28b42328bd3041e386c0d48dee945b3b9c0d48e2e943f10a4a3a92bb01fe3b9a500c46f05a7074c775403d8b7a00bc13886c9007a107c214842d02361b5468f803f11f6214442a91a712360b4c2358d5b01ca363c3d481cd1c5d0b4e13886d5267a073416987a91c5d00f636485bd005e27e408d8465005e1eac8ef803d26aa36924fcc6c90b7a00fc107945893ef00bc3d58edd1c1e3bec366803f0b8a10a44fb879313f24bd44869211031a0ad434449f98bc2179405281a91c7527de00b8efb005e1ec43d785db1e1a27dc2ee85e50b5e05f471d49f7805e383c2e2803f0f564bd44868eef23d648444f3879d07ca06343868cc088df073c23749f38422350a237c79b0f620d941ad87ab0f5a27cc23785f7091e) (ReplayFast.packedGroup 6 0x1bc40386df1c1901be06287b10f5e1eac3d6801700de05bc0b68809027618643119566818b005c03787b10f5e031430e862702da55ca062c7b10f5e1eac3d6801700de18743168627101a16bc0b59570807b00f4061c79925ed00f6000835b06c2030c01e81d10625030e07585290a5e13cc21e81e2811f1874990403d8f061ac2004c0011d0500166ae92772745000601787ad0002280400285b90b6609f46f987c11c1d001601e8001025211bc10d80051402030c00482e7005e023c062890d1216484492683c901d2386c018818d056a0ccc3ce8ef681d300bc3d6878701da1d9c26492811bfe00c426c40c58bca1eac3d6860f276e1ae43b78809078e5092047ca01000204a4237821b000a00f406180090bca023c01787ab0f5a0314486860f276e1ae43b78809078e07aa062c0f301d22804000812908de086c002803d018600242f281752422031499140f3800204a4237821b000a280401e80c300120ba43d587ad14ba296439b8a57065e28344428a4881d30004094846f04360014500803d0186002417482ed0bca1e8c3d587ad0dd61cc439d86111986331448587930662469c6788f1919161dac121837124aa0ed2062c001025211bc10d8005140200f4061800905d20bb4047802f0f461eac3d680c5198a07ac1e38c8b06e20ed444d889d233e03a45ed8281052e307c65f81fb0d1a33bc42e40e983ee193c665885c818b179401787a30e6e18444858911234e4afc3b5869303f63b847098cef0062063447d878906e621fa004c2e7005e1eac3d68def1c5e38fc70f81730b7200c436080ff0bbe0f1c3b6800900be24344878e2b2422233407688fb1c8e082406293230c6e38ec372868501f62032062c7ad0dd61cc439d8e430f26330a061c03d1402001423780010252086c01787ab0f5a030c7338e131c7e0f1c2dc85e500ba06b4981876f234e202448586b90ed9030e01e8a01000a000401787ab0f5a177c061805d01e64c0c06291a71be6046c70d890b078e1b043c38d7910121b9470740c39402177c01e80050252000401787b10a6614843d58def1c5e387c01886c10eda24344889211257e23ec3c4820901d2351c0c580c31c7503a60948d7d000203a470f40ff805e37bc01885df0d824e72079c5df005e1eb402e9303234e242c29880c51be6046c70b86c10f8235e470740c58bbe4c0c8d3890b0f561eb42dc876d035a1ae4360876f2696395a01ec08f1402001423780010252086c0178d0b1a3e341c6988d030bca1b042dc876d121a484401e8cf901d20312076c78703ad03160178d030f6214cc29087ab19ea00dc0c588fb1a5a0824061c6e513921a02047ca01000a11bc0008129043603ac07b802f1c3e395c6f98e671b0203142dc803d8492018c200400588de00040028e5f03a6091a002c129000211bc002803d046e396a01ec76f043600f4076808f0356030c21784291a29030e4158d1e811f030c079842f011d03ce15b8d34807b1dbc72b803d085203fc7278e6f03561dc473540ed8a6614a40768496800b04a4000846f04420014717842f03be341a002c46f000204a411083c7005e1eac3d685e5000a046c2dc81a910121ae4372860d1dba24344859211234e062c6ad80f31a3e01740189303031a0b9c42d400588de00040948221000a06a63ce8236800b11bc0008129044208dc00280ff03be06a2002c46f000204a4110842f000a077c69c400588de00040948221085210bc00281ab03be34520d5c7af0f565582002c46f000204a411087ad078e1eac40486e5043609f40ef8d350dd617940ba802f0f461eac3d68d311a0633ac6968637120a243448592112646469c002800914fa28f453c88fb031a06ac3e48371076a0ae4119d5191139088610d802f1c3e395c6f9803d0bca03142dc860d1cb6242c3ce80ff234e39bc96490b91ba9086e10d87ab0f5a0f1c370880904421dbc3c9878701ee03bc119427d805e16e42da8e16846714cc2948493005e1ec43d685fd0d6e08d4123827d04fe34e46818cf91a0e17842dc8063046509fe13f85b900620b4c48582d1234e1dac71742d3a76e18442f08e4685a3242c48891a7257e1dac3c48d7c84ff00bc6f78e171c361dac939853084fb00bc7058e371e0e36542f7806313fa34a2123ceeb046f03dc0cdcd25085e3b52094c0010252086c370819a8437074c72d4129800211bc09481c7284a397a094c46f0002071cae0802f1be605cc7338e5f0bbe16e472b812902fa1eac0e481cd0eda342c4869211043600c40c68e4f0baa17447358e630dd218dc65e8a510e09086e0178df30eda243490885b90f5600fc8ef84651cc606342e78e6b196a279c4fb8e5a8253071c09441a981863b6469484251d8104a672f8e57085e0734685403d9cbe395c2118e52800300f40008047278a00f400080470a661484078847f07e5023e13e8ee4800309c401e808f08de00bc094821b046e000408d90cb1c16383c6818dff00be51440158fd4800309c401787ad048e030c5ed81eb035224344859211249a23ec0008031126a346a0d4c1a91dba3adc36485e30ed906a636685c10c261db43b7873303523b42123ced91df634a476085bf084a1dfa11bc271011e1ec43d585d10d021b6cae0421b84e2023c01787b10f56086c2e888b30d021ae436d82370236340c6ff8d4313ae))) (q (ReplayFast.packedGroup 6 0xe7c139896b0752099237cc17d063205fc0bd8a25073e09cc45d89ff024209941d489cc862755bc07580f129ee18240be817f03021cb447d858906261be43af8385074a241443f8a7b139a21ec4ff487f86de21fc1db49058e5a182451d8a41137e462469548fb8e5a168c2d6817b0eca1e0447d8a19120a26fa47dc17b11f627345128905824222ea47dc36f116522ee82c9045041a3dfa459c777127e229442b946f137921fe9cb877690f709cca438d2a907755bca7b806f02fa05fc0bd862d0f1e21fc41d80eb10f521fea7b879921d521ee13283a92b9e1d540b848678aaa216e1bb93be907720ec4ea89f104f227ea41dc83b13b609dc4f4483b84e609d451b439fa1e6416417790d080df0e7c037834b030205ec195955f05b50e7e037839d07360e841cf838512ca26bc4b8895f12ea25ac15281530f4e546442491b08eff1c344c4406f90761eac4d4883b10b6219c0b78027002a04440b5859b0b5a1eac39187ad079201bc5098a11142e26ec29f83991a320b2c503811d0efd219e198883b29ee18c4000485b90760d4c0c0817b10b6219c196878f05b9219e41d83530f560cac74b485b865653da42ac59b0b5a1c9a429c7d10d7a15d241dc83b078605fc00e818124f60da241dc3c92add1f263e48a77142a1c3453647c98f92283c3838a129057034413247cba14e43b41068f9c8f931c243878a6a8f8305f400e8027030204f4a3b81408f4705f40c0883a8f2f26a432a89648f170e1c1c489ee8eff05f40c08dc48edb0e2c1c689d08ed7504c9ed4769854a22123adc38d0eaf1c146a447518ea226223aac16f02da26243fa87e90ffe25c44bc895f135226bc4ce8d4906da0e2c2a1870f2b2a530c85a8277128a25d44b28efd12d51d4608789708e8f1d1c3a8902b085640823a8c421084a408a3a3cf291e4e10747954731a09a42ca382c94f114a36aa37fc015004e06040bd92988df3168c0be85ad03020c4c18c83a70ec51b9e44d850d25d914ce3af90aa86cb064c0f343618d4a1f72169d147120e30a47ae426b835e487a110c07500fa2502034c39d06f207f4169806906be14ac29a835105b608841b0890880d301a41ce81fd06f247348db91e104d60d921f2d05d2032051c7a2426b873a0de416991e1044e0b840fe8e090b9e039c10dc26b043609921b2cfa7033e012c1f242d383fa01a41bc839d05a639e41a8836886c301e403f826485a70e7403480491d52044a034c39d06f205bc0b5853306c200bc16e87b106ca1ebc3d5872110021e3c03485a7039608a2034c361005e0b743d887ab295a0b4c03480f103e10b4e3d88965154e29fc55582d30a761b869948a9e8a670d8401782dd0a6614a43d587ad0e3a4f9440346d58ac6102439246b19aa20582355c7a50a86224a34ec2051cc9197e04580f88c3b464c24a811d0d163c3a309c273128d18462e491ee8c1b1ad491845db8aa212a22e0c75b0eaa03ea2dec6b5291a42aa2dac371278116be0fe85ae8b6707f48fd82850b5f09948e589b9045116761ef846c8b1b520c0b0458782464e7a298c6af0d5203ea002c42b000900c6018805d244a4c0a297c21d044a0da2291c5f50df203ea290c5f50c661e2c0f344fd8be222ec52344db9ffa2f020f1c59d06460aa42cf859303c5136631d85fd01f512a629d8572894f156c241c3992336254491c87d101761a2c6ac447986e2484c8d98dd088df12c42a884ce88031bc43bd876887cf15a422e86a9092d0f162ea87c4802f005c1e243e5802e214a1e3c01726750d6e00b95848673005c780430d802e3912176c01729310ba600b875681c3005c07042d3802e5292168c01729390ae600b86aa856f005c9c0427f802e4eba13ec01726f1096600b8d90818f005c0634247802e38b2121c017215d08de00b830c8443005c291421b802e0f9a0fbc01727b9078e00b8da083bf005c34e41d7802e1d1a0eac0172871074e00b865e8393005ca2341ad802e50c20d5c017279906a600b928881f7005c2d74029802e00a2074c29304d1023e21192c103a9000600080e8801314fc2a987ca8003023c0048609000200bc0d481f0811f0004004808f0f5603ec29985290f5a0594370849083530004004808f01f6120a0b2c58502c903fe2a18c0881f705f4304802f06ca0d4c1ad85210f560d8430281c9129231f426e8317210603ec07f86a704b207c40788d0504521a142ed8129808e0fca07fc60512920d841ad8c7d09ba0c5c84184db06ca0d6c3d587ad09fa4dac144828d101903ee1b0894909ba0d6c3028c7d062e420c0be81c90f561eb43c885cf01f603fc144828d101103fe3748a5e81f70d844a484dd06b6181463e831721061a9c52f40e980121824000802f01d207b2079c3711b9244c2076c53f278503a607b8001005e002430481e8807b164c9a74009801200f4373808f0796271a047c0011cfd00f6004803d011d030e00b956f25f5023e3d780010f62030c00b956f011d030e3d580010f5a030c31180c5901205bc40340c3802e00bc3d887af2ade16bc2fc81e680df00bc6fb8e8d057636ca034c02f067237cc6a582131cc500f600481d1000200f4061835b0f5a0d8403783150e5a1e0c84889ed026e031496281e30b9602ec0348a891b322c52062c03d000201bc1b0835b062a4244ae0406f8a6614a43d587ad018a) (q (ReplayFast.packedGroup 6 0xee15d803a86a70d4c2d349c98cd2373a4e3c3731999270e19f94e0937f1e9c76740e1a922038213ec56304f9198e3d38662937b55ac6fe43c784b20f1a1afc35f1ce926ee14591d093530dcca8b49a386da510212bc257225d0ba61d382e89323171ca8a4983802a533a4bac3771d7d090e191824292c700dc81f495f85621bea442c5632981215625e85728dff0e044b143bf816a42220e5c88502fe0604138897506f656d4323800d039626e41df837b04e205fc0bd822901e255ba0e5c95f06f609c4ada8647001a25c40bf817b0452072c37f8855063e1b8c078957e90ab268c0b5885492e305fc0c087ad07420da237fc37b065a1bfa4afc9a904e205fc0bd837b045256d4323897106ea02d44c185450f76253446b816f132e05ac43f895e92eb221413889752b6a0e044c4c16712f125d64ba888512f226444c4896a93731eaca8749918ce6059a4bac975110a05f40bf817b04e225e41bd89911a9d25d6442823502fe0604138943b02ce1eac1c095b50c8e00341b483ab12e926de1d583689323039c11441cb8b52166c0bf817b0452072cada40a7806e029c924497582fa25ac4af89af074603544ba925704d1262613b899c91ff09dc47f4965854a0b024b1c6732b6924d619182dc923714b424284ee921f06040bd93588d4313ec35044db8812136a485c38d0712280a483c96b133a1a444d748ff8ab623fc6b648fb8d223c3a421c167141109ae190826a8f1705b409e41678f1626bc1c681668f1723ec4c8890b0f16241c4ba416782ce210c4d1490b82ce268c4af838b108523ee4d4837111f63a044af48fb82da26a41b889970a7e23ec4c88e811af6257c47e88a507760edc1388389287625aa47dc9a9132e4e644d7837102fa060448389750f160e9c3af895f063a0e2c08e88fa920f059c4d183871085059e4d48167133a1ffc4cb87e7135e0e3429f837102fe05ec6848963001223f413888850c8e22947d38dab12e11e5e1d890be8eab0dc4a3741679352059c3aa8907077622748cf890b0f2e54842a1898892170dc448383bb113a467c6d78983113625448cd817f02f60df405a86ff045208c419182850c8e25d44b595210a1a35b491e89af01d2257a483c88506fa0cbc37f416793520dc40bd8997120e09c413b888512d650ec4af838b0aaa4efc4c180b502ce08b2483c9a9120e25c437c8988920f26a44cb853f06e205fc0bd83bb113a467c6d795211306191c3cb80b506fa08c247dc5550d6123568f48d7a9167042c46a488584e202fa3c9c78f0f2653da41dc4a31d751be63ab833f11090e0e2aa923c817f22cc1c1859b0b5a1dbc05f872081d3055407440bf80de1be405f81710fc620ec1908854917748e4a5993fa90ab257c4ba8d19135d20ee1c1876f10a91be6037897900de02fc1c1816d107650ec4ba8321132e1be445d483b82aa1dbc1738333059e03a44c48387132e26bc29d873712391dfe1b7896487071dfc1c1839f82da265a1c1c383073e0dfc0c0817b2abe0b8a1cfc39f017e01bc199883b0df21dfca1d88bb9176241c47d890981a633da483c53b1311241637c88bb0ada1e2c47d850d0a1e14f44b2896b1322260c13983890766226c46d80d30e4a1e041fd811d099d23ee6bd8990917723f445283b7071225aa3c5c3a502fa060409b9326870715bc3bf8155073e01bc3c5838301d2202a3c5c77f287622cc41d80bf06421e2c42148b3873e268a3bfc95f073e1dfc4d1487f8aaa21ee29f85728eff20ec3bf838b002a009c0c0817b02260b8c1bf88439312471c4d4477f8ea220ec37c838b02fa05eca378e87113e020441181eb0c121de43bf8970907701bc4bc47a3849208fc869439f80de25e41cf80bf065e1d5403781708df30db41b789d8873f25941cf80bf0fbe0cbc3aa83290fe61be23b6c5530fa11be64cb836f287602cc1db889b12a225ac4ce8987135d0e7e05f832f02aa1d54037838301d220340aa806f017e0cbc1c18755132e05f40bf818102f618b40f580f1012200041b4838513520dbc1db889d233e166c00a8d7711f2191c4c1934f08f90c4e3d381f50d223b3a0b3c6471aed03a63d683ad239902feab7806f02ce02fc0488a2a817f0e7c41d8167062655bca7b85a30b3605f40bf809101e203ac3198a55017e09cc4fa80e90f4609943528a1d0752296c68c89c2817f05f40bd90d11f2652a47ee80930db202fc877439f9076059c189956f29ee168c2cd817d02f6024407880eb0c660e7c4fa827321a252a47ee82490db243ba1cfc17d02fe16b407485890d4a474a189d56f0122277a0b3c83b00de2594ab780eb01e20204a7b817d02fe0604189811d12f20dbc1cf816d02ce099437c8315029a210444f83bb04e6215c4f746f9823a168c2cd841b0c6618240be817b0e5a1be4139876d21263e5c7f0821321ca1b64885476d89c2142237cc9ff0eee38740a6439f86de0474ab7801d01d603c404094f702fa05fc0138181027a04ec2c4839f062a13843af876d108651ec37c4843a8f626da1cfc5a30b36106c319817b074e0e7c4db82730dc652a21cfc38506de0e7c13986f99406156c358439f870a0dbc42183b2862755bc07580f129ee0c4c4bc817d0632106c304817b06de1be445d839f10f6168c2cd86330fda05c243dc9750242274439b88b2873f05f418c817f12ea) (ReplayFast.packedGroup 6 0x2694262898a899b0f3c26687f08b371f5c2cd86a10a86262a350c7a502a60f4c1e8889711361d522cdca4302a60f4c1e887c9073225544248d2b02c2278c396811d0d4228d2241c15307a60f44241859b107a21243558a330d630dc434cc38b0d61166e24183b110061c4c4d287a502a65324787944f10921a2c2cd87930a8a0b444c244838dfe051c41483c90dfe051c414812102a6120c50d8a33021e1a6450583231479120e3d2815307a60f441b8946f1136227444b86ab0a8a29c42418a60907b53240b0838b148520a61e683cf2242447421b8f468fe3054c1e983d10ab2224c46e84c68faf1fa43e38713071626948e3898a8f931aac51947c18e962f02262c7a5079a0f4c1e885430e0e13123c9c40913251dfe2a289848ea30f341e987070a86498c414461d88121872266c4cd1ee2394234cc5430d311bfe27d89930ab2131c471884f2bd21bfc389c9b10fe225ea37fc559098e238c42789688d330f341e983d10f4a1c1c8bd88c0898f0f4c1e78123099d130e261850f098d181e0a589530ee900c617780308b8315a488d45b38dfa467caaa45ad8bee1252025c1fd069a0abc11589df009600a22d4c9db1505168e1548de88b370f441e988928a6b0fec8ee44cd8a1e143439a84cc8a63199403340ff9a9203fc4a685150a57235c254452980f2250a26cc5490f89110e6288c5919ae1c3c67143c7808e110c91d43c1850216221cfc3a305120c94a08426787360a246939415035e0d74396950104cd0d6e45188d7113625441c685530a7e214c4f6435987560a148ec42ed81a209a2174c65313e50b462af87d6834f08ec03181a6831b1c4c0c642cd8df61474296847f1259035e2fa87830c65001600280d6857300142d942b7800a276213fc00513ad09f600284d884df00142984259800a17020f1c00503c505660028158812f001404b4243800a270200bc005002d088e0028222846f00141e341f7800a0d6a0efc00505d9075e00282e883ab001416841d3800a0ae20e5c005056d0726002827e835b001413e41ab800a0962063c005018d0606002824282ff001411b417d800a07da0bdc00503bd059e00281d681f700140ea40e9800a074a05fc0050391028600281ac80df00140d54067800a03ea014c0050051009e0339300802b191c763400584de001405f817d02fe06040bd806f002a0decada8647001a25c41e083c9137207a43718806802b09bc0b8806f002a009c0e588111016059c05080e9059a04420e5c15504de001405f817f03021bfc8a489b882cf09bc0b8806f0396001405f859b0b5a202c074837d0e461d443e490128143001405f817d02f607a40f386e31ae501be0bd800500de0054013817f017e02848e1811104520e0442181cb0f261d440b39013147e1c3c51840a1800a05f40bd80f103ce1e6c0f5406f800a05f40bd806f06620282137c005017e09bc1c095b50b0a1efc002817b03960054013818102260b8c3a8901084df05bc4c4425b8e96374a0c5c397234501be002817f02f64d4c03740a783ea4fc200ec093014d00161e580f5000a062c2a5920d25a2115c07b829f0b52168c00e828b04de0d6412d80ef092e14a46ac8be30ad215ac21a880f075e0ca4abf426f8516062c002854b25a2115c14f80ef0f561f0c8e6852b02aa16a42d184970d6e1f8c0b8418b853a2622002c3cb000a2622011c3872169001607780050fc6008c14f89f5132e1f7c41e80f702e21e04074837f031655fc199890512f1062e00a802702220a7c2d1859b02fa05ec0f08633031612543ea87c109b623b43a89017203a401480c8ffb0c0e40520c5c5a30b3618cc00a802702221f1c0be801d124e10240a087c10ea20b9c3ea8fb9206e40e434c9008804703541374005853e27d4002828b04e2008c4bc877f12160ee2011c89b12a226744b589af130e0e7a002c28b053e20f40b88549000a0d2c3e283af0fea166c2d68727002a009c190890e800b16a42d1829f0d6e27d43d58535239a0dfc4fb85a90b460a7c35b8023002a02e407b859b02fa009c0bd80ef0b0a04441fc87511f7200148038ff7201a062c7bb40058b52168c35b8023002a02e40bd8063120e3cc48148f7d2066001480149f78b52168c14f86b7107a05f400a802713ee03bc08887511f7640f4a40900a93ef16a42d186b70046005405c89071f6114d62af853501de125a4fac83d02fe05ec1c092fe907b16a42cd82950d0514a62d485a3092a1c9412d85290ad2157c41e91cc93e715142da426f82fa05fc1d5826e8dcf048437349f186fa234a4f7c11d28f127b629f85b4921f044c48749e98e6a46249ca40dd833a0ce206bc0dd01ae00a4176951293cf18b4146830b83de01140f4430786160c1c1b449e5855e50124f0cc2f041e20da4efc287239524ee29f87091276229a2dfc013001e05020c5c4690b7e062c6fc93ac93bb0ddc13c95530f751b9e1c592270dce42d24edca971a922a324ecc15703560d424ebc2ed1a1916ce1d181fd04ca06e43d583810b6606ac0ab94d48b670e043d583a303fa0d4491085b29237406c0a38f4681c30e8c07045278a4e246a297c02f0a5d27561b68e809343154c4d049d182aa480a4e6c42917e50d561aa93a893770e8c4dd497584ea25d21dfc29b077d148e0c0852286c30eac1b0498d873626322d3c3231bc5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x109c89f4a03871a0b161cb82c48c4b04d407d81a9013d186e30d862500cd03fe08780fe8463080411849df89661bea4dcc495259e1e4a431c4b317811d3e33989de8e070abc4dc464da6c6179c3a7869f10c5179e0be82370c425752263c5e72a4255546e8864d0e06131a500c1fd050e08a24ffc70f0e0e2dca4fec6a51c0124f639b893d219d27ee396950104d127e64e5938d05c127de0c891c3045a1efc63c49f59e1223c245ac609116927ce386877893bb466c1b68f1493b70c843b3490f921e09924ecc10f08d9072622b92410391275e0db8236938f0db456b49c1821e052a4d8c10728e51306386810f09811bde37b8107097126be33c866700cd26ae37e81cb1f1a1dd24d2c3290e3636724cfc53d11d52676386810f0581266629e9236833f189c33d871d033d1a5e2cb90c0898f131c34b48e996661ca4554445588aa23a24cbc53f0aea47a447c4993966a563459c498b86ee241a472c6eb11c924862a1952091cb1a5c49088e493131ebc91048d5871a0e2c5d4470191aa4bca19dc33b0e01239619d88e491d30cec474498586764c8a2c8c33b0b21239e19d88e6902b0cec40a481b8676206a4bfc1ff03bd25ee305877692f335549e2920e92ef48f457544838b8e120a289d16d2ad6451a1d9c37107120ecc44e87a5216a19540fa8d410a26271a4b9cd891c2a0c8473441419d5246ec0a048ed850623b24b6c96d166925c61ba93be923f12a4592464f86760ddc47888f312a2467c9fd8d2b2bf21eec37585e70b76193c48f496d914e2b5a4b5c1af064a35d405d8e8892cf14fc747887e92c32604af2898c809705f402549539092212c43e888d2a39248e66c923c922f0e3413b953c921f041448240158a7e002400a8e4892172084453435b84ee0d6c5134907a42647a4254490580f60502476c32d00d1238e35f95c291c309dc1dd42eb87321e9c0a9919b12a20bac42e48dd85520c8478b48d5803612e2463c35b2895230e0c182c2918304749bd419f833e368a45ec75f130122662e5826e912b1d4c4c047458e9e1d1403348938406077a429c4b31cb9210e22e8667122d20f63af83609053194c13b85b4904f102422b92de87a315a41e840c7896a031a3e7c56701f605a2382c7052a411e4ea158d84898b10243e887cf0d161cb426247418caa2772263c9230e81130e07a87bf0dd112fe97784f888db0db438684c3076d10c63af870b090a13e21e9c3ad0ebe479a1e8c7dd0d4620421e7c36110210f3605d86d4868723e41399526867b3aec6d5433b886226643c9843113320cf42a987a707a60f4419d834302d625ea19dc43113320cf42a9833a86870f344b0433d93620cf44bd834313620cf44bd846d086226641e789610aaa131a236c431133214fc1a1c7e513550cf6218899913620f3c4b0833d133e0d0c3f089aa8687155425f433d936210c44cc83430aee23f445283cf12c210c44cc801f12ce0e2c2aa93d312da09dc1dc833d0f2611b21a1c9b1079e25841a189930862266425084a3130a25fc36a80bb28521e4e29d898a879f0d0c4c98565086226641e78827133e1284251898512fe034c3c98724904f10c46f08998879f10c44cc8343132605ac4bd857711fa22941e78827133d0f3e0b5897b0686264c218899901a633dc2bb897711fa0e1c4529227079e0eea413c7e1238a26ac6e889768fe323d42bb44c78f4a11b225fc15307a20f4c3d2853f112623cc43d446d87a60f441e6c15320f90d0e1e6898a86770f4c1e88573068623c419e833b112d0d1629f88d5114d0d0e1e983d110aa0d0c1a2907c879f09dc23643cd879a10c44cc43cd898e155c2648431079a0f3c29d87f1104e3a6c7488503087612fc6884827898e1fc429d8557099210c41e788270a063ae440184bf1a41209e26387f10a76155c1e78827097f15cc1e683d3079e23c447988db1072133c0a384be904f209c75c84411a2d209e21984371a41200e03990c909ed168e19185a28fe314ec2ab87a707a60f4483e44c7898e10c41e983cf133226c44b085510bb623c446d84cf0faf04743bfc0d30f011876087861c898f10c41e983d102a6156409184c711c6237c4278161068a230429d8998886310c40b7897a8987231c261461d8e1a130a241d2f10c6510c63eb8483086226141c5861d244e36ac3aa896712e626ac3a8c0b50cfa288a30ec61d11362274253919f13621f8c4d583712426262a30ec9a50fd226c421889850fae1ffc4cf84a7113618743fa89aa8c3b007c6e88a270c3910c62188483933e262c3ff89a50ea2120a35dc3f307e2003c86444838ff226aa236c96d27a6259a218c7d708c21dfc4c284310ab626ac3f189b0886310c43f189aa8863054c24183cd07a60f3c1e8897f131626c424f85410f4e225444b895b117a230c9fd846d0d7610c23bfc77f06e2120c1e683d112fe26146d78653093e2262241c4830faf05b44b047c991c2228a389c33722ad1bfe452882727ce0eca355c2a923e11a8620495e31c7a464c25984b50dbe54b40d583ed018d133622f8447089a011c07d448389061f8c26689b085730a1415c461d92ce25b4a868976899b120c3fa86ff0c3a264c3d384cd134918762ad83990b37187405d81631b322134396895b26e61024262d34d25d1120e4d587d70906156c4d844838fae166c401848302a6) (ReplayFast.packedGroup 6 0x5f472e8ace944b17542f3499f8d9e004451246cf908600443f3825b0d162be4367857711ee20945808c1315411b3e069825b19ee39a41d68c510c4a1a2c3f38b050aee2c0432988f311ee467c4128daf0da61b3c51782710c122b3c0458e14908700440698cf71086324c604484381a60044109c56f075a1e041e884e110221a8c06c8d008023210c0088213133e034c67b80b31596154c55e853d19122a6c2ba836f097932260698cf7156e1fcc5628d2f11fa229464491990e3609c419781911ac228f41708c43855602c4089499f908600440698cf715962b1c55e958b156d210e10980111086034c67b87f3133e563c2a987f301a633dc1c488eb2b8615d457788fd114a36ac8cc8adb047e0cbc7f1499f95ea2d1c13b89999d764662421c0d319ee084c1c480111086267c5a58aaf163e154c1b782731331267eae3827315662a9454f853d1121210e0698cf70ace0044109899f0ce6310c5a58b1f0a7a330cae1836d0d162b7482584950a4a210c20981f6988733dc4cf83891fe215dc1b688f111fa25444528caf219e310a657ccf7159a288c0c88bb9016202b43e7499f995e2d2c5a1899f163d32beae38caf04ee14f45a3942f15dd330eae195c90d1608f411f849521063f62008c0110fc2084c65680d319ee1e0408e857711ea23f442088a502963224085819c8023084c3f08011198533361c483b69987330c75d861299872ab461ec2772b8d084e55c821301a633dc66187f31879330e6618af8987b56bc61e4cc38a7a3022109cab90fc2004410980d30f0233dc08e8af90aee0fb647888f711122094571838f16022a845678c131f9246b2109c57704262be2179c5d10d05084e1d680d319ee159c3c08df500221f843ef856f11e223dc47a8889104a21044118b03042603d45808aa104ea304c7ef824921a5084e0698781023a33dc571814b0216053404089ab071e04d41d6837f0fbe1eac0aa8cc3080e0a8c1ae82ad05e64f84396830d1ba6065c137805502360fb42e8850b1f4a45b41098aa09987034c3f8c781023a51340a64011875a1f7c62880d30f0233dc31287f1066600423f8c0d30f0204740ce91b510821fc20cecc51075a034c312819d052a330a008c29501160042661c381045208b41ae87bf05c527b6139865b13d932d665a8b45198337445774cb584ee289c8cc8af299632b246e88ab698870e246d58ae1214a064405880ad1772310a657d5c704ee2c72656cac5153632ae13c95c699132adc7818ab4990757c45824c51875a02c40568c4381ce1f3a61ecb0111d62c1a604cc09160d304e32b8c128c270dbc309434386e20d0a499c8a5126530a62048a58982709d436940d98812034c06c932f088d30265718b031123154c4484bf197de194c5f84c01a6c61c740334bf38d524d6c0fb4be98ac64b4a5f0d08324021a7c24a427da25209f25efcc83191203fc61d404b83fa012a5cfd083173e578a5ecc5f709dd2f5e3458f1a97ab011402189cb24d52f4e02383f89783047445e4ba98d2236a25cfd0832b05298e3a98a629477102483f8a3a9417019c4d78a0a94fb43947f44a3b8812158c78d89411ffa28ea018c5ef00610bee3ac876105f5299653284f494f706a41144a798c7617cc36c86b694ef24b40f549b5840239f2025c1b9009626d41b4404b856206ec0254a318e1a2e8217dc2fb146129d63af898c94e71eb465643db8e5a1a2c1ed4625a0a204bc3e7845f0c4929c62e394d0881f103c2fa84f494df0d7408481a894db0ab44d7470b8aca1c2a535c40920fe10c452f4a6989660bda533c59723a92996259876494c71d7c4034a6194c22b1a1b2c1ff013d004600883652565298656488a71569218e2b1870b0ebe218c137495f8966257a1b2c7cf1cd20d92218c563128212542498ffd09f210c43b08a3a94bf158c24a8ffd25ca13e24a0c409128129762248a5b889a013431483f893cb04c44f24a598ac61254249934d08ba29624afc75912bd29662fd9286832b06540f54a5789ea12cc9464a558c7606b2529c4bb221d29463d7866906a5292e20985f325bd29261ba8ada948f164c82a4a43948643fa522c4170051290e52091750d8645e2520c6bf0d9245da51fc63d1b0928f60c88c79238528eea1e86b69473047444a4a37845e174c1144a35931219a2519c53f0a7a308a518ceed00cd28be1ba8b04945b1a7c0d585e707da1752515c707160528969d88b07160223ac55c4a1f892a25041f386af039607dc42989ae943b1c6ca498dea888f111c023844c94370aa43a983a3064652549bd49bd86fa36f2300c6010bea11322eac3f10baa26f250cc4091c79285e357826f0cd237c250ac54b03ed20f62b2883c942714ec57d44bba02212ec87b4297852e188c37446a186e22d3206cc4090ac61a8407d80d92ba128468cd895124723e2c9fd49c9808e49621f7c48509ad0d8e1b19240816f19a405b848f08fa27241f78066941f055ca444a0d889a11242e583f89417080411749b78f5a07f44db489988124ba47e888990899025e1ae80968e9315543a44a099ffa13e2218c565086127fe4ff8b9e940f04e409880288d571aac6218cab0e1e3262355cc9b188a1c1c61e467b86461aaa334c67b0cd2019a140c1fd050208a23c3d5af17f650bc60942df8ef61e1c16f42c9805e0b22213cf5f139a)) (q (ReplayFast.packedGroup 6 0x23c42938a92927b05ac48cc53d152623ac540480384262b2c109801102d614f454c8757872a26e22eac0a11cb9131e72493fb072e2a02162d10321c208ec7f542138fca004209bcb9509462e1a008c213058a04dc00882f396424e645914011802215bc367817080233f141098011088e004410982c5026e034c67b84c70baa331c78d868b05e517562b7844708123ff43ab8810826f17543f981368f830e4c49e421388c2084a13ed2e304f90b5e3658a40852f19bc14b42c985ae0b22053c275014d1d5e27f87c08e9f0db4517464d87021d3a308c43710050f060fe83c08c0f1df4308426b874609aa034c28300d1078e1d181e282b30df40ac409d8d22027209bc1371f89179e05d85251a6506761c086730f8904de1098b1f058a084c0ce85d50fc229ac2b7850b2b1e2af45918e49140a50bc345872d15ce034c09b87928bab0044109819d088d131e1c4838717fd111e58484a3163906760ce8fc487af0e241c58b60833b084c162819d0fc2563c6288b22833b084c16280d31e361a2c0ce8a6b2b1e0bce7248b22833b034c3c0811d19ee084c1628abd163a2b9c58b82772332227c420814b0216043c0ce8ad28427004416282f3088e179c10987570baa154c24e87e716d21dbc29e84a109920f5c5af8c1d183228b4254919f1c92367c47e88a5098d0f5e24e853d1a1223f445286130c0e2d4c8e083d68c0f34244798e490d1646e41eb89188bab1f9c5b4853d093a331460f82e517b61f9c5c8860728520b2c2ea864c8eaf0b142f382f30022111c3f982128c0f2e4462785551465084e29e84a1093a2fcc5c58c1b0c0e32f41b8821307ae32fa109c49d094214f4659855506e237b463887570596084c624460798361f7c65f942926520f5c72480bb18e20db434586071891179e22382f300220b145d887e70fe632241c687e7191212742a985e7238214f442a45e781a633dc2a985e7186a228c46b84a9161530d66d58c4d1ba230d2644c49d16292ec622380110f0f128424e8b0e888f0bcc00882c50f0e111c5d884ff081202448504bb196d213fc29e84a1147602eca2984ff1762154c262895b11ae12a45ce4a3b9e3628ec2fd84da98c30e241c58b6696d30e241c6838b16d10bce1798fc497fb024404c4bf387120e2c5b242f38022127416282f317e61b3c0698c6119ee2ff424e91b90a7a21542a98b1498c314f46288b4b01a633dc059853d18a22d348e38b2e97e70bcc008849d17e63182640c36f10a931863f080d319ee2c4429e8b15285e2b925f9c2f300220b143f0853d18a22d2c0698f1b0d3e1a6c4a08cf70a7a31443f080b30db62cbc0fb8333022a2b844ec810f08ca4072179c56f10220044250849d161e14f400884a1058a0bcc0698cf71e3602cc3458e49168d0bce29e801109420b140698cf7143e0bcc5a14a1f870e2bba179c40901a63c6c50f8781023a21541db8515113a227c41c88410296042c0ce8b2909822b6a0cec0d30f02158c204849308be03ec0468f1b0d5e0f9c4a0819d17e607dc179844a943f0dbc1b687d5155a287c56d4c51871a034c78d8c298d163922612c53f14f9302e1c5885497af0dc45904a7d86e22152535c389071a3092519c36d10a9193605d811d0c9928b62aa9252858b2be400882c5093a2bda504c52711e10b162b782c502e1111e2b1840909fe547c3a587c11cda4d3426d84b525d201d4354861b088e27b60658028858b0b143c3c4ff01b227b2162caf90ade0b140b845278732149a162c011133e1b3c06982c5192633dc78d868b160e36a43c3499f89422c0225ec3970ade12f23e9c563141112f672494530596281434580bb023a12f2162c2c51f89149e2048563233625440b181610176047478d8ffd0d161f4c27c44cda8a6392405d8bd6858b2be42938011093a0b140698af70ace102427f862b09261334a5a42c58022267c24e853d01a633dcad680d319ee267c29e8f1b0d162c1c1628e488a4f267c00885271f89289608e80bb0861149e2938c0b192a323c2a9898712b6235c2548c8c8a4f159c24e84a10a7a321465480d3081233dc51d8f1b092631ac2fd852709fe50bc65349ed81a630a24dcc2cb28a6047405d8a6a933f1f840088b0109422be24ccc6532a4118761ef861c9233467c14d8a970c5a55eca9049159566269457a4607a6c60dfc38d832305520b740cc81ac8b4f272c37e810b0c0d12f639689b88863102483f8430867b0dc425e42e5871227b2109c11d0b4d00467e282e501a633dc109801114660cf4658891515950cf60698ac90d9e33dc55e837119623b24562421385ca0cf4109891901a633dc1b8853f19862acc1a18b229233084c19e82e501a633dc0088cc72ac6330c5a646cf875a034c367433d85ca0e2419e83711fe10cf6109801105ca24644898cc70712034c67b85e7067a330c1b68ade867b0cf463049198426004466382e501a633dc5a2827711d6266464045e781a64d8c2f384951e36104c51245e7a6c61a7c51685e707e6036627f80d88427004417280d319ee084c3f38ebb1969210e17186471b25084e069821285cb0b9455c46cf8d4652342e042e580221b3c1728791960a2c1c2a98aa1132e2be2172c99f05361b3c0698cf710860044649856f160a2c1c1cb8d7f12321a2c39684950a4a104c8418a7d05ca1e4400a86e9145e) (q (ReplayFast.packedGroup 6 0x282629e857290b7063c42d89b98ff62a5a42dc7ef031e216c4b8c7fb1699216e2aa818f0a7a15cc2aa88f1233648f442d87fb15e5216ea0780108f4703543538f1a836b0ae4073864c831f1e8c0da80110fd60a3c42d8a991526154c25093bf031e29844768a7e90b71fac2aa89711372466c91e8a09064e0d045a3885b15652826577885b153d26e647889451a5e23e455649718aaa1fac1ce81fd11da24f45a3897115c124f62aa853d10cf540c401c8f10ae51f461938f088f4720040da478795061d5e07f8a8c836b00440da8757051e1e1c9e987a3152629fc25080148f471eb41ce853d10fe4ca4479919f11f2501c5568a9f153a194c38582a9063e0de400694a28f0f4f4c5a18a9510ce2aba3abc56f0f66201c0dac7ef0369098606a8260836b004414781b50a4e03543538f1b0cb62a6453f8a890aa612744cb465b8a7a21fc99488f111e6467c47c940715662a7c54e831f068116a60fe839d2a062e2c5708069863e01a20dac0110a4e2d2c0da8aae8a4f0e740fe941a899b195c8d044c58cb633a2150c2a32735084e0d2898c802b343c3944011802a2af400a82130542004425ecb230fca331a150c2a1002a00440b58a8a8543004415087eb0426005459142a1a6520a84008801504262c8c3f28b20854315542b988f32b0200541508ae7233e501c08e8213002a0044591875f13022b4a150c015163d084e109853b002a2c5a109c397002205ac1508015042612f45ca42138542005458e898712b6235c10944bd8d223922150c015157a00443f780151646131400880152b1e05ac25e8a8a842715542b941b586ee196c0044015802a12840da8ac5036a00444018011002a06d4150849d0a7a0e642668aba836b00542508011036a149c3f58213168d149e0da8015002205ac2508a93072a1e1c29e89b8842706d400a801102d60e5c250849d0a7a2a4c2668b0e836b00441098015036a13164008010836b127429e81b5098a1fbc5a644c582d62a5c1cb84cd162506d60da816b048a1fbc54c87ef093a14f42aa857311e6467ca038b1517fa2b82122c7ef169506d624e816b0a7a154c2b988f3233e23c44a88245219e501c2628a85036a2a0a262c5530ae623c48cd83971c921a2c502872d2b0248e408e80bb1e362b944c08ad0848b2c442938a9482b72abc4488a9e802b005412282a10021005600880150fd609140ad816b09fe14f426285750aa62a62262c8f112a22a642a98397098900561228015042600440b5857711e6467c54b8a930ca62a54aac8a8c87872a5c5308daf152509161e180110fd6091429e85550aea23c48cd8015042616a4193839b0a7a15542ba88f10f461d261548f0915950f0e00883cb048a14f42aa857511e2466c1e185a98aaa48f455b43c3848a14f42aa857511e6467c00a815b042600442d485650e1610243a4811d027204c4a1380bb20fe124c22f8029011a03e41e1806f209e234c51747498ebe260451745a98ade201a122c53d0aaa15d4478919b02b60e543a481610176047412284ff296909160ad80150a7a1d5a00ac15b0426004400a824505410056008821302b6091400a816b0fde2a6200ac57711e22544008821302b609142a983970fa21a2c2d480151e36026607580988b5305ac12281b50aee23cc8cf85a890071fbc565424590021fbc122853d0aaa15d44798bfd233e2d2c5a688a715c109162aa853d141215d20adc2450022056c1504245802229040ad87eb1596056c401853d0aaa15d412288f0900714f42aa857511e22544695872d2336532408e8011042629040ad880113021e8e2aa8ac5159225c455a42a182d62a02122d19b23622ada0adc0111482056c12287eb0f450916008815b054224f20adc2a1048a004452087eb0a7a2e2c29e88eb02b6200a3d1c16b15310a860088801148109160088a410fd605ac40087a30022290414e801107361d4c193853d2b02047418b82a326ae26041ca8749017615540a9821310021fac1228b4d062e0abc1ae834d0aee23cc8cf88f905422fbc4b88bc285431f4c03f806f27c208a40c98028848b15dc47887a711d63924122885d14922d1214bc66f1be108de54b88f914fd005600a809782d62a5a00ac53d072e39243458a050e5a15dc479919f054223e40b583c314d6298453f86fd001200549308647052e186411b92010566277c04b82c497174ca457a4b8781d607ba0dac16b0fde2a641cd83250a7a28141cb8e490e5a1a2c4c6937b036a04c45b0c5630132022c075932d0051246603d813a8f47246454c42c5858a1e8c7ef823d1fb129ae3dc8a6186ea2a0a517c53d14c1084e00887fb00221fdc10948038a7a24649948aee898f4ca455b4213900614f4008816b0426131c24e84a1183612f45c544c7900615bc285853d0426154c2b988f112a2466c008816b0ac6131c48c868b26fe28bc91c8d330e5a29aa0d0c06f135e08bc1168201035206840334a6b89ca02ec3c942138426200c535849d094232fa5afd0e52b663f82535c803148315bc28580110792448a4f7d1292589200e40187f31006084c20484ff147603ac318844c900700443fd88028c8b25448cd85630c8a53244f78d2a945f154c2ba88f12336158c322937f299227be29689ee900700444018a2f0aa605ac29e857511e2149c48c4a2f8942154c0b5853d0ae6) (ReplayFast.packedGroup 6 0xe6474a43558a7a00441aa84bd088e05ac583836715f9111e25e84472bda15cc478895109fa513c9428a8089fb1fec57e44bd897a15d21aac53d00220d542bc84bd09fa14ca2bcd5ed0aea15cc47889510af22e2c54c4579a85e2adc9428aea8aeb2b1c59a8181152913f62a9942f0ae623c44a884fd250a05ac5fd44fd82d6319a1b3c36715710d5629e801106aa13f4299c16b160d13f62a984bd0ae623c44a8816b15fa4a1455c44bd82d62c0a1aac53d00220d54223cb391596060454c435586aa2a3c5408a9506cf1cd4502435587323a5459b8afd158221fc502958111e61cb408e919f130225b20c0c3951d2905660c0836702b10c9e251857685e714fc85a4137871a0e2c5cd40d9907a204200ac38b1bd90046179801101b20d5400a83270752034467b9419023a04bc09a8b1d088e14cc55284bd113a467c09b872916461f7c590413781b200441aa832701a233dc00a83a9283204740978135088e14cc25e88a311ae154c09b444795ce07f4142806f04ca06948e189a315a5005606c801515f10d5617987f300220bcc4fe80d9002a2c8cac7855315f20e345eb885485e7004406c8015064e0bcc1aa84fd088d14ce1b78aa4897b215c0c78bc6888f0364591435581a233dc1aa84bc85e70044223856f01b200541798cfd1645063e1db818f07750bce66383270022034467b80d9002a1f1c1798c91285e3192223c0d9088e0c9c3678b22888f004406c8015088e0c9c0688cf7097b2be458f8ae7154a0dbc867857929e5111e0089217064f3f1400ac16b01b2005419387eb16450c9e06c8a8b002203642de828f002a563c19389c50d1613842234327864e563c2a9857511e2466c91e8ae6864f154c193834111e204de2548b16802b004406a864f0b7a036425e8b9517361ad43f2860d09c22e645aa8137002912f632780d9097a4ca40088ae70a662c8a3c8c87f23d21ca2327c01101b22a2ca078b1f1a322b9a2dec80101b216f43f78b228b7b05ac3fd801105221ae406c864f198e08d43e08791198e154c58f8aa51a3216f42b947c1972e50bc5bc479183fa331c2a9839d10cd193e54587fb198e154c2b9889111e116f663b8a210c9d0d561d480d1283204d409781fd050a0d520c7c279143d036606c818f002213f606885bc895f12bc44b449b8ace038c209849a893b0dcc152810f29d9099e0cb81f082b70c9413340d9831e00440688cf701b2056c3c8849d09422d1c29e8aad06de48cc577449d8022063c06c815b0f22034467b896b07520344a0c811d19ee14f42a9838d2b8615d434588f111fa2224452849d15de489c54f449d8f8246640d2827105d90f56a0c812f026a0d560378a6a82b703640c7816b133e063c0b58b070022063c06c815b06aa05ac0688cf70a7a154c2ba88f111ea22244208ae307aa0e4c345849d160a0a2c1d480d1283204740b582ed07b206941ae82f102960a940858acf065e37aa24ec99715410d561d480d1283204d4097816b050a47ec037868b06aa127425080f9012232121aaccf70a7a13f4583415b81b2063c00880d102d633dc1aa8b6102b612845a3853d155a0dbc6dc4b618022063c3c8c3a901a20a143c84a6b870208a40c986248f235064097813500de03e4045862486ab14f460484a118d6329ca178ca881b30d543f98a6b093a1e44008818f06aa485c5b080d916292d860c7956316c253cc44e919f11f203645894b61831e0044ab180d119ee14f491980d9178929ae3c88011031e034467b83a92832485c1498a6b12d72acc1b7896a94d7047429e8553071a570c2ba868b11e223f41768889114a06943e0954b153d1f061c682f1066e53ca3c8c3550f2212743f9818f00220ea40689419026a04bc0b586a701b22d845ef47918022063c0b58355242e1fcc3c8464d812203e227ec3d515c50d560c7801107520344a0c8135025e33dc29e8b910c9a0d540ad849d09fa1f047c88b148f830dbc29e8db889fb0ea40689419023a33dc53584fd066e2a7c3e08aae82b714f40ad836f12d60dbc29e85532415056e0ad8ab286ab00440c780d102d633dc29e835518111936037864c9723063c0b5891294d736e427e4a41871a21524b5cff1127b0e1c57a4355893a1a9c27095ac862b0e34913415f835e505418a811d02be0d52448c3c907960d0242dc329051606bc04894e48fa31d4c62d404b805e012a0c7c18f1f891e8e54f88f915e5056619181588ec30dc454b46458d6a13822b8c4a10aed0abe15781a089c3035478d418f89c2063c008885b051e19143f58571073a24f41ae87f70aaa2d1469788f123361f4491e8af28c8b1fdc54b45718fee2d3227ec7a317b513860c7801110b613845498a95152e0f6c3f28a9887b71284147853d0aa622442b88a8511e2254406a81af064a162413483db0379138642d818f002214f432284e1117e1f945c544e18aaa0a3c4b587e5168e2d2c69788f51082208c0d7832513760d741018205037a1384951876115c204e40988a6a89c313241ae81bd25461cb408e84ed09c21ddc0a5814d2242435c305810d09f925ae2aa839d169a2d1469788f1233625aa45fd32915e519162aa885b00220a3c1ce893d148223c447b919b12a222fc91e9239117602ec12f940f15e22bbc25086451e360fec574950515c929ae4c180289493035415c4a418aaa)))) (q (q (ReplayFast.packedGroup 6 0xaa41be815f074e118c2d381550ae33bb415483a7064215c2231cde10a7a15442b988f3233e0aa41be8191160212845828afb0ca6118c3da8b030dfa24d22d3c53d0b4d15c66b080a10eba06dc90f40df897a15c429e85510ae623cc8cf831f0552057c3f287ef02d61f045498a970ca6037c3da47c18a7a154474a8181066a15d656493bf158915c625e831f02be00443f587ef02d615d450485550ae115d629e8011158215d4ac08a8e8aeb00440af83a7023a4dec39688f510460aa429e857501be1dd225ec4bd27a6057a2bfc0e70f0112f60af8011097a15fc29e85510ae623cc8cf84bd02d61f043ef87e7159e2c04a7c8b048f8312f40b58acf0a7a15442b988f310722c0c57d85a98e1a507a2bfc16b15f912f629e84bd0b4e1fac2bf45a7950e060455c457f8afe14f42a8857311e6467c3f787e5078515fe29e85510ae60604479919f0fca28ba25ec4bd141215545c087ef0ae315c45d244bd91e6467c57e87eb0fca2cdc29e896c86a70aa4190819105b651fc6b0415f897a057c29e801106a615fc59c8af5156615441c38c808aff00440af84bd0a7a0d4c59c85510ae623f44528ab30c262b2c478919b2bd22a641dd827104f206bca588b4686a714f41a9857f167215442b988f111fa466c44488a52bd2169c54c8acb15ea07f41d480d1050a0e1c093826510ae06949f945a78aa215cc47e88a511e222241c485a3066e2bd4093919905e2455c13b81a5169620bc5a345a38ae623f44528ccc8aff2ce42a8893d0afd0d4e29e85a305522ce42a8857311e2466caf485a706a61eac54c89d115950d4e29e85510ae623c48cd95e90b4e23cc8cf82a915322b2c5a6828513a20dc43dd864706a516661be81fd0b3227422d3c57311ea208c42082a906fa0b9c10485a90f562a6448a83a51b8206441908d610b4e2d2a2d4c389184a2d322d1cb390b4614f42a88573159623c48cd95e929fe2a622d1c53d07122ce42a8857f8ae623f44528dab15c112f60af857f097a168c29e8d0911fa22946cf873f0b52273c54f45a98a7a342447e88a51b3e1cb41c687c10b52184c913826b158916a6154853d1b3e1cb41b38847107a1eac1bf85a90e360c8ca668a7f153636344498dc0908f14f468488f112a2261c55647c18a7a342447e88a5139e1f0441ec53d1a1223f4452956329e51f063f985a98a7a367c39a8aae8aff12f40af80110afe228c46b8553123d15fe4e78aa885cb2aa41728b36897b057c008857f0b521f0429e8d9f0e7e34244788951071a3924345883d156e07f414283d9097920f629e8d9f0e6a1cfc684883d11e225444c38aee907b1fcc57847c18a7a1f042a9853d1666128469795c311d623c43458ac123360a144cd8977151d1f063f989931b3d16a62bf85a302be16a41d889a50c1b15bc40745a98ce614f46cf872d03220c8485289bd177202c491f937a8aff057c008860d0afe211c29e87c1071a154c29e85a918f6337c9949199094223ac7248ba704e230ac345899a8b530dc49df8cc08aff057c30680110afe16a22dec97f1b1915fe29e8d0911fa22942de857f0a7a342447e88a5071a39243458367107a219e68488f112a2261c5a245a98a7a16a429e8cdf094223ac615864f83fa26ea306c5a302be0044327860d108f14f46cf873f071a154c53e8af28c1b14f43278d9f0e6a183241ec38d076e0dc4564899b152d1836154853d0b522d241918edf105e18346b0464f8a7a193c3e0c8a311ae342232dc8d7123d193e1c683b706e22cda306c71713ad168e0af80110c1a193c2d1865b0a7a367c39a873f071a39243458d0911fa22943e0872d159a2b6c25088eb18b62ad23e0c38d0a7a317c61c84a111d6489c5fb950b177d196e29e8d9f0e6a1fcc56e464f8aa60e3429e8a328c1b057c29e8d0911fa2294a7e8adf0b7b14f42d4c38d1b8d168e29e89c71b710ca66e083230c7e481c63c400586520a340d789e7000a162444994e28af31c6c2d1444788d23c821edc73f27a906d614581af13f654c20afc1b5160e14f4008816b2bda2ce42b988f12336236c54c8e95024606045c5838515960a3c192815f0e5a46f459741b5836a14f4008856f0aa60f6c0b88afd0ae623c44a88d1d15c614f42a9857311e2254458084a111d62ae42238b03051626ec101827f0652316c0d7808b09fb1e0c0f7444791de1a2c14581af05d90f6e2a9853d02d613f42b988f112a212f429e85530ae623cc8cf8367152612844758a8101aa111c53f8997152e0f6c293c7f71529111e03482b9088e2a5a27ec16b0aa614f45998a8f094234bc47588f11582466c4a8828f247a22ec0d78aea8283525c0a0444794c236ba1aac53d15d6048442384a1166506d629e801106aa06d44008ca3088e15cc479919f242e2a8447c846f8fe62c120dac3550a7a00440da8ca3160e2bf458184470ae650bc06888f115c62544477868b284506d60b582930a7a11bc59c8a99169606d432d8970836b35ec4788b8b052606d42d48345169911beaf682930a7a149c23783670ae629fc479919f11f226e2237ca8f166a196c3fd8b3686ab14f4008835509fa05ac6518b0715fa2ae41cb8a050ae6392439f88f10d162b8c46d83a50ad6034c0b48495023a0fec2378afa8a672bcc4cb8a9e89fb14f44008446897b0d9c68e8a84888f2c1c57e8a8706cf) (q (ReplayFast.packedGroup 6 0x2c741c9958f09190e4e13c8277154a53fc55e433d95a6043c58b42e580d215bc0b8810d8fca08da034c2370f5a01740088cc700d22c646bd88f111e623f48cd919f114a2c8457c95e915160554172810d163a1ca45138aa523762af2086c05d046e00440348b1915f2331c6bd88f1233657a45458b210aa23094246838904e2043455e42e596422b4c37c8b1683af0c8c1548155067a27c41008edf0e2e075a034c16b198e004402e8237163235ec479919f05ca0e4c5908a8b0e520604552806915790b96008805d163208dc02e82e50fd62c7a1c9c7ef163908de11b805d164508de11b805d00222c6402e8ae70593154c1c9873f07b6143c48e423783da0fb411b82c900ba12841d284c706fe0aa41918af92b1e28747398d9e898f0174ac78d7b11fa229457c94fd15a512862a984a10af2042c545812307321632250ca8b15f2275456943ed846e0174ac78d7b11e2254458f89a115f108de0b582368593331c008805d05da2c646bd88f305922c848cf8b1d07da2be2164c16b05910fb61c688c72a421afc72443db9a3a049c1ed4355914a53f2176d58f05da0174008835516322c8c6cf87350fe62c7a1aacbd716322c8c2a88a4085db017411b816b15f10b96590834515a508de0f6805d2b1e08da164c1ed00ba331c11bcd7b11e2466c5458969164507b6008805d1631059e024866081c30a4c35380e082bf0df40aa83a506460aa49e494cd05ba3bb476f82c902ce16f2071c3212665037e5b28279169d017611b80df00ba057c29e801103da0b942a8857311e223f48cd88db114a57a430982ed0fc2038c56284a119590bb63f083bb04f22a4a172c7e11666128465541ed8a7a2aa46bd88f111fa466c44488a52bd20eec53f82710fc22ab42508277195a343485586b50282047439682ed1c422a7a071cd0d21561ad4071811d03d908de06f805d02be14f4008956307da0b942a8857311e223cc47e919b233e2294af4823710ae1e8c3a687e71ba61ad41aa83890c2648d425ec27715590b96ab183b10ade0b945608aa9166e23e44a788a510ae1f9c6e68aea87db01741f6815e88c70a4c08643ed876215bc6f0881086c315546054355ab4e2a6a086c56d06c21a9406882ed06221e0206fc05d02be004406f87df0a7a118c2a8857311fa2294479883911e222241aa84a1021a05541d68e4d187a2b1c1f68ab50b522afa1aac4630a7a15442b988f1233657a43f08a9302aa0eb47268ac50aa215cc47e88a511e222241c48dab0b460cdc5a18adb22ae0d545774463a7a6118c56084a11879118e3f08b3287db2b1c1aa83ed156d0d561c0835487db0e1c389885687870eb40aa87ad03fa3aa414280d123761e04482826486ab0aa42b840df80ba057c29e80111bc2037c59b85510ae623c48cd95e906aa2b247268a9686ab14f42a8857311fa22944708b4481bf057c02e8de10a7a0dc41aa8551277e15cc47888f311fa466c8cf88a52bd255546e886fd07860fb406f8a931c9a0cf460243ed876220f21e1c53d0aa215cc47e88a511e2466caf48371277e2a4c7268ac5071236ac56d43558022057c02e8de127a62b0429e8355113a467c4cc8b3286ab0e243de433d82aa27c4191819118f1095647e88a515e63c0c56f410d87623f1206fc57307120cf202ec0df02be0044086835507da2bf429e85510ae623dc41288f111b60f0c55087e11602128425e8ae300ba1f7c581405d824e128429e85510ae623d4411884111ee209447888db11121ce423182f50eee053426a805d0be223443058254897b0dfc1d681550f5a0aa46e083210efe04742318ab904064c3c13581df0eba260a231cc130d16034c0f68dd2878714f41e143ed9f8a0d560b5815f01be0d543f2815f098e14f42a8857311e6467c47888db233608dc0918d6901760fb43e0435581be057c3f2815f00221fbc1aa43eda1561ad40f6430587f6133a0f6c4950e5a0fec26a414181aa0a2c0d7826c821b037c0af853d002205040b5846315fa15442b988f111ea236c4208823159e1f8458084a101a61e0408e81ed21561f7c3968b0309aa1ddc305814b029a178c086926c83db04744798aa11602195c567837311ee20944358ab903ea09d460983ed0dae085c34586090306374c9539291060a03dc0f641418ade05040b844638a7a2bf41e1c5510ae623cc8cf8c828283037c0af87e50a7a00440af87ef08c615442b988f311e2466c1e18e9503024ca46b48335017615d414787eb04da050425081af0a65118e3f2835488032b5c0878b2486ab2a3c59985551a5e23cc8cf88e9166d05068cf8b4515b6501c5a140df81be12f41aa815f00223f14200877f052a0eb40aa87ad08c607f4068814088c70df47348191065e118a200c29502be3f141d681550f5a004420081fd01a205043c044018022057c7e2856d075a0df429e85a715fa15442b988f5108206443eb814d02960204085897325e210044da80a1108e4aa2200c3ad0ada4bc46e98401295e381429182e2908f29b417145a78b4e20f62b788108b4f37840af4463a4ea079a1aac16b02be4f4c1aa84c708c62a140938011027e0f2482e84a11525131e3f7815e86ab05ac0af80110fde0d5454743c38a7a15442b988f3233e0f0a231c53d0302131a06fc15f0f5a15bc25e82a901be01a44e8817081bf037c25e801115fa) (ReplayFast.packedGroup 6 0x1fcc2ce866115fd1ad606990508cc32cf41c690bd02e20edc44d8951272a19844848be68cc305c456187c70b4709cc48486608b3b062c3f08b408317062c59d457988ae51c227fc0d50ac61ad20c7c54b0d49062e0c5816b031d131e1d480d102aa15ac68684570b46136a0c5caab03162a421f0d1b1109a256c68c93fd1859062e2ce818b02e21fdc59e8d1915d9062e0b8818b281e16720c5c17107c216742bc87f7098e2e8c0c544c792d2513c7d484fe8317152c3d5855b15862cc422b81f50d22158c263818a8ccb04744ac8dcb10e2537a2bcc1710af216743fb8b3d063e0aa41cd944f1e1224a456182750ab62b0c58d8b3103ea1a4432b93eb1e1e062c5128b0c8b3b0f845a0457982e20f842bc940f168115e60b883cb07922b6408a82bf1746403a299c1231e1d131e05d84c6831f063c57f43e1831e1f9457f418f96762aac0c783b10f563aac0aa85790a6603443328b1b0a960f842de86770b3a159c35ac457250614dc25981d487c353bc1d480d116822bb456c92bd244e2cc444f941910820f82299c579217a199429946a58b7a1a36069856b0d4914ce299868d11351a9699f827d0e491a3613c8b4115860c4c57646658cca152c2bc8eab0f561a3434ec0d308fd1a361d684da8ccb063c58d45799d56063c58d854b0af209fe0688cf70ad6343422b8497026604b4392824325e6036c90683eb04fd19865a08b311a262cf22bcceab031e2c6c2a585790c730e94069856b20a2115c24b8133025a1c94121827d25a115e6755856d031e2c6c0aa857906fe234c203c7ab0a96055471a853705520dfc1d280d320a2242424b8ffd025a162c827920d0c2249fc20380f88af32b0c56c8613113e21041d285788b7b421c40745a988ae131a2d1c53709ca1c922cec3a90a961eac26dc56b09b514cea77922689ff339490d8c2c89b7055422b80d320a214dc4d88ffc898f283c194c56325061c9413e8415065112761bf85650a961eac22b847f141e032c067824300524b4423d8d0500a2199402984c704b21f743df957c88ff15942a587ab08ae4cfc3928a0f07ce1054121847f1a0a09bc12c84b328d629ca24dc56901aa52ea1a3c69d00cd0ca612192d0854353241a38d2a836b19dc50a418f96762aac0c7836f0cae09e415081b529de12745a08aed01a615ac1da853d113622744508b31118a20941898ac307522c9c194840909b6124c22f87ce86531504686813501a62c3424f83290da61144345849b17c5136e27f8409011a136c3c1844c893b0dbc5a08a9129862bb2194c49f0b3906d624e83a50542063c23087ab0a66034467b81b506fe0aa438d832306521f1450e851b02d106d613c8b4115b22cc41c695230aae226c4a881b48a670dbc270cac31682245c2ab85a2893b0a840c78bad093a0aa41918b41152214cc91383a32989127613c8a911682085c3e8853285cb13fc51d42a18fbe063a10bc38b15b20b94598418f96762aac10b836f0cae09e40c794ef076a22844128b3d27d653bc1da889b12a22bb45a08b0d0e6e42ec29e87cd15861384598418f967a11843cb8217152209e432b836f031e2bb444d889d1142227c1c388891106209442093eb161a2bb41d681550f56034c82883e7093a2b641bf85a91bbe16fc15080b905161fc22d4c0d307ce0eb4828856d0812523c4a084930d5e131c0fb845f0b8e174407d808d08950a865768b311bbe0a848ab449d893a2c9a10bcaab16762cf413c82170f2e2d045488d130b47242459842179676085c555421986de086210bc797167a09e432b836f074e1eac1dd889d113e21ac42088230b460dfc1548a9101a641446e0811d03e6085c0c189ab245a052a2d1cad9074e168a2d3c9091521168e13c83bb113e2104548857981a641441f0c11d057e052a1a3d3fb0e5a04743458fb485cb27744f142a387160db41db889d11061c344ec810f0546171416142a387160db41db889f1046210444e88390e1a2764087861d270e0a8c1f0814f02961de42f0827700b64a72151c38b2a46227c420889d1106226c437810f133a052c1a382a3023a0b922bac735231e4a1210dc35d055a086a2b8c0cf005114f61c6952889c31a2c270453395862cec85e89170ab62a421acc2011fad074e14281fd07560e0415c80e7019a00948e58a37131226bc0e981bb06b1148e13b8ac2898f1aa40e5826f08a7096442941fb83fe4f820bcc4530d1a19240fd863882ef05dc0bc885c8433131c10c44afa7fa0db425744c790da184a257c93312b91286294849687db156c0a987a7095e34ca119c389054a08cc30943c3850a472a12ac4fb1fa107b61c086790b921f12034c1fd07461c0a02ec31d046e1f7c03481ed04aa0e4c18e810d046e01740088b1f15f20fb41e18aa504f21f8458e43c38fc20f0c58e827715790fb639c81270aa24664246889b0a1e46ba1c9c16b04ab563c12a431d83da331c18e805d00d22c846bd88fd114a01746e88af880d301740348ae6863b05ac1c9425580ba01a418e410d846e09543ef825500d20174008810d16322b4c57382a515f20e1c781889b163e22248ab4255998e0e4c034805d03da35ec47e88a502d62be412a8dd115cd0f6e093812316f10e4e034805d198e0c76545932915cd0b961d387dd1b4e0c72034c069046e0b9402e8011021a2c6457c85510fc2))) (q (ReplayFast.packedGroup 6 0x34c22b86b503f6136c1ac8725092e4be4adc851d04424bcc1f4833904de05fc37d435784ee03b42da82f38dfa191c172c0b501a656e4312429b83ae0eb43d68b4515e609dc8cc88a311ae0a6c59b8d7b0a72136a14dc57701a60a6a130cde104c20e245a4853f155e42d45a14261863a096c1c482cd05ca14fc1308551155242d459942e5966e154413042cd84e612f214dc4a3052f1b54589425b84b61d2c9b1856d075a034c35a86af0d5209bc3928c0109be0cbc31387a083330c841e940c78332031a100c54b0cfa16f20ffc673039302d4511418f876215bc0c7419983320ec42b7818f00b906661bf805d02f3152ca2b815501a615ac0e4415f8a960724a2b40c783320e24179805d169a2d2c29f80c7167235ec10b88f302be2bd2063cb4d0a7e02d41d8856f0ace19ec57a8d7701e6191c37e80c701a64cfc172847d2b7244a49a740c7a6c602d41be829b1aca0a5c1ae820103fe1d1403382cd0bfa031a07dc1ff232d031e2b3837d045e05e41ab87cf01f6031c27c42f380ba0bcc29f83890633034c2b58c29267d0bce1c4831d0aa6034c2b5933f0d161db44ad852b16590b3605a867508fa0efc14d925d1016185c3c1878f059a019a0ccc05d01a615ac99f81990d160bcc5588ab306b62ab2179c3890c26226c4a8876d169a0bcc5a3419981a60e249e7868b03322ac455981ab8a7e39220ccc69f0d160e24309889b1146254446b876d169a2d2c29f8d7b167219ec9b181ab0c420cbc14f819928c50c5e29d8c26857b2b249cc8aca857314fc56f42b18e6a2472157c53b16550a8e29d848c84c3558c9d8923482bf16cc0af42398952309a10bc551070e30920fcc1530242254c0ae823b0472222a0e9ceb11e1106c63848775126e24e446d919f297d06861ba87a523b506763368f5c82d301f409e40e9828e40c2034c0e9031603a41c087ab00d206840aa816903fa0a141ec80d1075238242d782651d5206c40374169834205ac0b44179816237620b4c0e900d2064414a81690e360cbc63c817882d303a414a8069032206840aa838103a619cc75a8a2317723bb40b480a10c3203c49dd84c282d319cc51180b103222ee40ce8db50a3648fc073816883a703a40d0806915862cf4407856d22920a540c881550702074c51188b101623bb40fc82e301424bc4078897283f348fc2bf41d38c8e03a414a81a100d22bfc58d8b3b04ee0eec450889f104a208c9f58b0d012225cc30487771f921b420d0c0e902e201a414c838103220cac4fb89f901620684155811283430cac14c89f70322358428f87190e3e080403380f126ca4f2a0bcd1c3065e36fc6218d60824b170c4b140a3a486028a034c12502d61fdc092806902f230dc62c8b711a321f9462e417980d205e410b406981d204940fc81d3073a07f414c82b9019a0adc1c08069168226240d081bb24462a420fcc1250fee04943fd81f8842f085c5a041f983f204940bc8261186e315c62e816b07c22dc2130c1f9024a09840b5821684c305e45a0421784c22bb20fcc1250ff604940b58179024a0e6c074829903f22fd462b8c5918ba2dc4a27869118aa3c3c9fd811d12ae256c411884d247202ec2188c470c160c9410b872d0eed085e1c09437062e0c64209807f05620aba0fcc17903f10446007811083f32cf458d8b3b15862a445a0944f0ab61a445988d6d1e1e25544ad811d1072213491c80bb08622c3430e8b2682f31f94092c125042e3104074828503fa07e46348179194a05c495e80d107520f5464f421795b203a409281f915da0a140fe817101a20ea413281a5270a268a0fcc0e9134e0ae20d4c0d503aa09a20bcd3d301d1049657f8ad9042e1fcc10b81a9217e1f7c5a087a70ede0db46018b3b158636ac48b869104ee226c44e889f0a2e25444378883145221043e68aed163626fc39d873d02f207e415f82a506da1ecc4b282bd0b861644473883f125e1c444e0812505de03041264217854606a41998171180636ac44d80e9057e0a6c08a900f1b6236b4561836d01a63edc11c8216854706a459d8ac3217e2a441b68277128e226c1998115057e203c7349005022a09dc15f900f1b5a36c41b68c0301de3edc120821790ba0a9457641a9842e42fc074867307022a441d2829b01a61ad4099812d00de08b411780f9008a06a210bcaff217e085c59d8ac30f8e09dc1dd889b12a2486c1518b7112123152151c36d09c22a4210bc2170fbe2d0210bcaff042e169c56c8505022a0afc0748b3b158609dc14a9010842f2cf410b856316362c9c5a08ac315b21d7c1514217842e148c59d420b84ee092a0c5c0b5126103a6555818b0fe6062c3fd8aff02e2168c59e836f0b3a0e341db889b1112062c576873701d22b0c1498e2481d30dbc1c683b71136254457687370f9a1c0c11a868b0416062c06992611b0a149424a904b17c2117420981f701d202843728e5d09ba2d7a2d1c1710b3a062c3f085a31586034467b8b3d0e070e341b783b7113625449ca8b308b0f0e6439a85868df30a4c35388ac8daf0324a1a46d38ac6198650782428417062c3fd820a84c3546c548420b9556082c56c423382a203e2105caff031609843f98333022a0afc6d68db115da0e1c152823315860a4c3f0900f04162274a7e8b4084170dcc441820b10f909860c587fb0cc209840c546618316) (q (ReplayFast.packedGroup 6 0x19d459b8b391de221fc0e5ca1111e103f60768199002203cc06387fb151e1fbc15e8aa9131e2cdc59c80fd10022cd2079c0ed018e066400880f31666072c547805d057a09145d48b38848b0af41ca84570ad2514c16593290176047457584970faa26020e5c18b00b903ce06380ed03320044547855501e62ccc5548b370e52196c4a640f3872a1fdc59a8b33155207d413a87e516723464348898715d619947874099a33e28b2008c0990332072c07683950fde00443fd93b10ac61554a298573017623c436a8a1101e620042aa8b4d165e09144c58ab2839703b4176853f0022072c1ca8163059602ec08e92830d1636a429f87b30ade4ca4403889515e90bb60e5801102c602ec110928327621a2c6d48b4c82c70e542aa816328a6213429d895b165e4ff459441cb872a0bcc00885630fca4ec43f5856f28a60b2c05d811d25061b5445e850b05da15549948a9f15de072c57242f38fca4ec41ca82cb023a22f415142ed853202d4ab28a1685474ec445f40fd86ee03f2127c2a3152502660cc80ed018e026440087eb0fee0a6c0e4ca9917522a4a04cc19901da031c54a801103921fbc04c8a990aa61fec14d8da90d16209c079824d94fe0ddc4838a8c813300443fd829b176e36a434580992505072654982ed049a004414d8379152a29fc54b8299016a0d445d48a9907422a3438382f309462a2436a882701761a2c50b82ad1c1207cc12785730a2a0724323852f0f6a0f244a588b31395093e38388f111e621bc8cf92130f6a0cd4365824e85e715dc479919f26ce288a126c2ed1526093454b8a99021b0ddc086424d84ea082400882a3128a253443788d70aee128c54486d5104e02ec34592ab049a0e3c0d28a7515090bb617680110a961eac2b184570442283c067824325a219f453f42ed8fca2a4c0fa801104ea088405d8a990aa64692172cbaf120e2e7207ec1f50f4a0e542aa81530ae60b2ca17891d1c92002447887330e5e1a4c32c885d11ce03f440942c98a762a3215ec53f166d0a8e53f8729152d0a6e29f853b174102de05a81fb08ae4a0c93092df0052104c05b4261816a08b212dc0cb092508e629d8b288443158c3d5854b08fe16a2100c5632805077e0ef827704e62d620efcb8504ea2d4205ec6c50d9602f20ebc4571131072e29f8729094647ca0d5c53b157d03b655a80c701da06643fb87eb15020cb40d5853f0aaa15cc0e588f1065a0e6c3a441ab8aaa30c40d5919b0706301c1cd899483972a045648ecd156d03b606380ed0331067e4e28ed728a503b65638a8101da067c1cd82a9063e155455f8acb13ea12a20cfcab71a322b2a076ca810fca15540cf932915922adc07683351d2a0b2c5e08ac0835723c411c419f8a7e0c5a0ccc0c71f8905fe54d8279158903b60ef8ac6818f05ac07680c7157103b60b580ed018e2b3a086c655001103b608680c702d615bc02e8de101da05fc0e5881082ff0eb434e80fb82fe0f42076c05d0ada034c99f86af075a1ad422b849300fa0f9c3d6819906fa02d407d81d701da578426d85bf033e147491f833905be4e4413740eda6c6300407641998fbe37840b5819916022c145508afb15fa1ca48f485da8333096c02e418f824e1ce4268410d818e05ac086415f8e6a2bc2086c2370ade043458282370a7e2c1c1cb831882ab0e5c4c39395168504362a5837f02aa034c2b5815f0d49031e063810d156905e6345854c821b031c08681ab033205e4063818f15b62b5c13b855103ff0a8c56a418f8d3a063a0d5c19902f20ec43b7860c8333066406381ff021906660638237071205540d58ae10aa6034c2b5933f02be1a2c1b594aa82f3031c08681790332031c3ef8adc833305e4063819903fe0e2456f8adb15ae4ec41b882771de907fe2b680d3291506660bc80c70332034c36a8adf15b62b4441d8a268333031c3f38adc82f308dc06381ff15ba2b840cc8ad705922b343f9817883ff0e240d5c0d30ad64cfc56f8ae10d1606aa0ccc54b0f56159c06984570e4a283c20a8329048653a2079c0b50cea56ac1df40c7818e03cc02e819903fe1f845628abf0a7612745608551091a09e43a88a9a83ff06641d8856f15962afc29d8db906de2a6c0ff820083332b241b88199158215440efc907157d066615e8ac903322adc23c8abe81e701740638ac701e62b042a881df1bc22b140e58ac9042e21ec55b88f303ae467c3948a9a83bf03cc560855115960b2455b8179071a1fcc6128ac881e719ec9b18ab7070e077c1d687df0fce2b24562853f216a03cc54d86fd01d9077e33d8ab7070e2b2c55f853b1c921a2c069928282f30e94069856b0d1a1c9431c86b5267e17f4110812d2bc21adc121864308fa4f841f581de81db159c0698725082619a417240c7818e01740768179039609840bc41cb8a960dfc2b683ad0f5a0554069933f09b6072c46983e3080d098624e80ec82f305e40c7c3b10ade1dbc408417f8ada0eb406987250d6a1b5484841799bc203b611b80ed031e0bb4076837f02f103b63b783b11225031e063805d01da062c02e80ed0fbe565c3f0838902fe0b3459a8551055e48d20bfc49d01db0c741308de1076215bc408829b02fe14fc0eb838901da2bbc10b8b3282ff14fc0eb83ad07120d5c29f8aef1aee0bcc07940ed84ee03b42da86fd0c8e02d42b683ad0f5a) (ReplayFast.packedGroup 6 0x2cb20afc15f13250f0e14391d8806b03ac01a43bf8d16270a1d9c54b0f5653a422b81fb0da50d6e06a888486b31a9c37c80d52bad0d5e0878afa82bf057c5a5873915e9075606380970aa201740ea856d075a09446bd85db0a1e034c3929051157e0fec08e8389099e1f246d5425186da23cc47e8883114a36ac1dd833f071209c40bf8ac9016a09420eac0c706da154402e81d510aa14ec2a6868b29562cba19ac3891849094633e822d04a20f8a10dc0b50cfa0e041e1409786ae1f9c1ad8097043615441ac853f0ae623cc8cf83570fc202641d98e95066a1ee43f786aa87671fbc5b5435b812e086c2a883590a7e15cc478919b013257a4541435986ae1f8404b809915bd0d5e04b821b01322a0c570836706ab14ec56a432d95062b84a278adc8437017410d8097865a1fbc04b8fc486830d0454a409782d60cb43f380970a7e15442b988fd114a0d141968b03042e36ac578838908c62b1a196c0970a7e15442b988f123360d14196835310022a544b48b4a86a70d542a8857311fa22941b394fd150d0cb60b580970a7e15442b988fd114a051402e8f05045e2c1c0ea8daa845f53f457d40979bc2025c117846f0ff62d340b58a9707324ec474a422f812e154402e836d13aa1fcc5a68a9702f252aa04bc097045e0d4c1968355960e275454c43539e0a01721a3c551095214ec38688ab283d08be11780978ff62d245a6944f012d0cb6196944f06832754581432d950e375c54a422f8aa208bc583836d03aa2154158c53b165d08be264822f072e0ac4157853b1bae2bea158c5510ae60ac447e8355160508be1178ab88627280c60b838f18d90bfe6d591b3280d02f6056857081370dc429f8555118e02f4471809a84170e2410540418082531a17dc59708a5091e2cf85d484030e2c12341fb819e0802008c2b5002102b605681fa859b158c25f42cb84ee0eca0c6c2ff05f502ae2a18ddc8153170c0c640038156000c05442bd857a551c10893d6857b43146af910a855b09d418942a38b9e1c8a148c65519a102f629f80bc850b366c2ed424d88563d6a123c399072a305a117c22f01d90916292827d1ff908be5608dd7158d037e0ef80de84373c1406341e3963e23e455741d587120e3456541b983722bca0bfc2cd02fd06e659b8d1d169906d632e92a482bf1cfc0af41b397e22f9205ec0bd118d06a61a78e92832f28ac57d410da69a17fc96f40cd8ada0f3a04fc7ad07563aa41be8285016a027c1a889b6813f0df40fe8285016a027c15e822f146e033401440998132017415a8011050a07f405a91c2813306a40d9810d01320ad400885550a7e15cc479919f11e20a4440081970fde0c7c1a08b4b156651a459741978ff6155429f857311e6467c9948ae9032e1c1c57841b3821a026440082450fde2a541228a990aa60932086c0990fde043404c87fb056a004414881b3063e15549d8857311e20d045a641b3821a02643fd82a2821b02643fd8245152d026604c805c815f116430d4099848a15bc0b88099048a02bc3f581b3021a2a4c5a28b470a7e0d9c599410d813202bc3f58b47048a02bc0d9809915260e645a2853f26520b2c51c8aee813302bc3f581b3036a026408693b115520d9c559410d813206d42aa81b3021a4ec45a68729129a235c2548d7b19a904360da80af065a06cc2aa82b500224ec4147810d0682200a086c10d054502660da80991566155415a8011073a02bc19681b905523c2447884a9154d06e60d993b10dc102660da80af26c60ad4008809903c61d4c0ea80670f6206e204cc1b327620a8c04c872883ab0de438e8a1a836b09140da8a7f048a06cc0868a96836b091454c41b3815e1fdc0d4c2451f89038e8ce801e815f038c02e409f8406032422d80af013d0336066821a81c70ad4008849b01c5065e9d882a3265257e454f40e3848e0ad4008856f101e201c1bc839d051e0f2406a81a92a6e26ec0d7826b01c64d740cb923f279106a60da87670352167c2d282ac835306a40ea81b3068d0ab605082ad28c21752123c2b50022126c2b782f3056a00444078807051e152c0da84ff01aa055c100833883730aa4147839d06f226344c081bb037204c412383398486001a0dac5930b2a06d2122c05d056a00447828244865310948b1431d8a7e208443a41359ede3ccc2658f56825f1e54170412b81a20ea4a0c8135025e1f3c121812a84cf022c1334245856a0044a5e82b5002205ac2b7824510190c6630f862900cd09163d58244862f492c18b86bf0d8645fa18bd1870d9246020cbc1972996272a179c7ad0f56201a176c35d121d0b9653284f0857b0a140fe837d1db509162a5819984fe131a0aac28b0cbd04ae101919681e704acac840118022066407680c702aa1fdc0798199018e03b4008815510021fac3fb829b1af623c44a88a9924362a4a0c7c7ad0ad212620aac18f072a278c0c0884d12b614ec9d887fb0fca055459741c9879648120c7c18f0ff60a6c6bd88f112a2072454a9285153107263f7818f831e0b240e4418f86f21544122853f1af623cc41c919f057a063c53f83531519063e29f8d7b11e2236c264856f0a0a04fc0c78b7b024e0f2482f418f8aa212c454a818f15090af6394837705c909163f28a9681fb1a8c24a40f3a7620602008c011018e066407980fd0fde1fec547805d016a))))) (q (q (q (ReplayFast.packedGroup 6 0x3542a6856b075202d40fe86b30e4a055432680f900da04ac20c40ed8012017400880ed15b6025e04b835b15ad03b600480ed159e05ac00480ed159e2a0c07d80ff95ae01040048ae1073201741aa819e81f7002402087f7065903b6004801100ba086c54e854b0f560104570838d244e226c06a819923362544541876d13c61a2c9418ad6813b04ec172400981f6154c07f809d00ba00440a480ed02d62a5c14d817b06ea00242b9864711e605f48cf8801049d03b604e80ff01f605249d8809d01f603fc0a4855301d905260a4815b02d60b220adc15b285e05ac293415b82d62a120a4c14900ba152c3d5801103320b220a4c05d0a9600443d585530ae623f445294fd03322a1a07dc0fb01fe01742a587ab002201040a440ff813a03fc0b193b126520d9c0ad8aea82c703fc04e8fc70fee155402081ab02c6056c29d8ae91a320aba0d5d2bd289e2bc20b1caeb1326248a07fc09d01fe010457a8ecd169903fe008805d043615540a9804115ea2acc152932907060e4409083730a22212c42683490d3222340f98b0705e20e7414781a510ed027604e80ff02c605ac3ab8a9682fb02d44f5417b952a0a1454b41638022058c07fc09d01fe154c9d880ed844215ca04ec01100ba086c07f809d0fee05ec0b5855300220b245468a7f152a15cc08783730e1a23cc44180ec82f702740088163a81e03fa0adc399033e017204ec15b01fe154c0088fc52a4a2bf41c68b25013a2bf20adc0ff02b61fdc0b1816b042e2a520b1c367289e0aba0adc05d0a96004413f804106a6284c4ea82c881ff03ec020801100ba086c5598373165e072c07f8b0702d62a643fb8555169612a438688f311ea220c42088230586053c4f98183010222d20a4c199153103fe02081ff0022017410d8ab306e6152c1b0827f153103ee0208b2f01fe2d32076c8c311ea2104478895105120c940ad81af023a05240f340c78e5e1152025c1fd074626240bd828703fa0e8c4c483c30376012c0be822a802300440b580fb008208dc07681d50022031c0b1855315820ecc11084a9157d03ee04b80ed802205ac0ea8041046e058c2a98011018e03ec069854d0d1606ac3a794ab01d906ae020823703022b0207dc1d50356010411b8011018e03ec6bd8ab90f660942110c8fd114a53f414c41d5802205ac020823702c60e5c2a98011018e1534345876d12b6257446b88a5095208ba0b1c011018e058c07f8041165d072e0878b2e82c700440b58163008208dc0088b39169a034c0c0c3b30441058e020801103aa2c1a04ec53b1465004604e8a81013a00443c38163013a004416483970aa62a0c5198ba9150e26e45494163813a010454c409d813a058c0d58399030201740cf8ac0830306ac74a4163813a0104565409d82c60274008853f06ce155402e818115aa072c56b41818a7e0d9c2aa80ff164a158c508880282c70274008804115c203fc597409d8022060404e805d012e15540b18b2d03962cda0b1c39500ba19c43fd809707661fcc2bc8401164a2b5c57e8b3507ba11b204ec181072a08e404e81632762219a0b1c05d0082088405d8162813b2ccc04e8b2484730d9c09188fb047106060208b4d0022010457083950aaa01740ff818128a628cc59c80bb160e1fec11042858a7e154c48541cb8952158c0e541ff80820ac2076c0ed182a03fc60640fb81da2b241428abe8083026407d80410582031a020c05d093607fc07d80ed05fe01043f38b72808303ec07682ff05962dd40208389238e2dba17fc55500820e2461282fe863b281c27942ff859603ec56f4041859607fc04b80fb00822dac6228c3f0a7e07fc07d80412652471461942cb8fc207fa14bc9af271507fe18e80fb0022031c5418297002203ec0768adb0aaa03ec13b81fe852f03ec0208011159d03ee07d87e7068a0a5c160d4bd00b90a5e1a282c100ba03ec06987df27620a5c07f8abf16520e2451382cb0e0a228c553864711ae02d46bd92d1164a25041938b0a852f034c02e8251168a075459b8327052d0b0607d80410fbe0a6658280ff15f503ee14c80fb05821f845a142c185320b0407d82ff00ba1ecc24d80d303aa11fc59a42ff85320abc160836d00ba03ec0c58aaf04f21cac54a42c1853201045814299868a03ec3d987ad00ba152c0c582c105320cd402e87e1068e1a74599429980ba1f8416082ff0a961ecc3d68299066b0cd402e80d308fe2c9219ac05d0332075214cc36d021e1c3414c85150982236441c86ff12721b344f942ff86da3fc42bb95c7067e23cc441899d154e09e459442c180822bec02e8041068e1a7457e42998a760db4254885511e60cfc44182c0842f0d1c54640fb80ba01042b780fb07260bfc1c280ff0082334c29f8551012e085c1a0833505322bc4563874101a20f04557438581fe010464c42ff872603fc020856f12761cb457d82ff070a0f421c9cb490ade010402e83cb166e03ee1a283ad01f50d167e2804180820c7624d805c85332d141a28b42850707f4141837b13d60d4451a40418fca1fbc1c98011079e031c07682b915b62a0c56f855503020e5456b87eb03f62b7408a8ad50f224ca4a298707153a2b3405d831d053202d405689e501f2191c0208028879f1fac0b583cf01fe2cac4b38a8c879f00443f58b49022a1a24596810f0e1a0f2480f43cb868e) (q (ReplayFast.packedGroup 6 0x6f2021c26b00860c441e0404385be05bc034816b051e0c7c1d19333078a1f540218d4508df11bc27e880688df1b7c0f740438faa0e8c99980690ea6201c36f81ef01d6010c1328203140d0f1614782a9063e05ac16f816f00d24f7c2378a63253d0b7e1bc82a904d60b7c18f816f00d20f12237c16f00d20c7c1bc880108de0f141cf446f82de01a4154828f063e4f7c0b5837907461b5c94f8a07299a010c1cf83110c0e07ba1e2c2a91d250f0618f82a91a4d0a361468ffe86cf42c4ace40d794ce035c1f8806c86af17ac480434f86ae2b3a1a0cb1315ee2c2c3ad8b14867f0fc4ab583c4850b0a14643430383d607c4181881e83c7078c5a44285a816322a130c5851c7906ee0dd81d50e6e0b02038c0690596034c67b807104560b0c3b4822080e301c40bcc01103fd01c6367801103fe034c0bc829519ee05ac0349217101618b4197882f1b1201c45f0417982f2004413081ff1e0a085a130c01103fe05e4069829f04c203e404582170752036c3e74261853e05e40698069042e0ea4a0d86a7286a0d741a7959b2af105e60b5823901a633dc11b833f050a08d4034956302d6098444d82c30512198c0bc822e867f07d4127428582d608e40698cf7046a01a419f8285051208ba142c06902d608e40698cf704c2226c437854d0d16092c139824e84c3184c142420f8cee14c20ccd11d224610a4895401182d608e4008821708da09841c4865502d600440cc820f072616d2130c24f0333066403486b908de004410b838906cd06660b5823908da0dc4008821704ee487444e919f01a615ac13082210c8e398207dc32114990046236834108de03ec00880d1045e3c444a788a51ba20f0416140119a1a0ea414a81fd105601ec45786b3015a15ac06880b504c2294400882370c8e06641c685390e0a08aa07dc24f08de0d04068846d046e0e3418a90b51136143438a89510ad603ea237c16b04710d06236816b00d21ae46e6849b27a608e435c83410e2a54844a788a51ba20b0a236c0690595116e323937c84c30a5405a872501f24be421b826088b31f8c5b44455951657a458c40ab81562c5a229c37d278616d437e884288874494221913b0d8e44d2221d12508861b0489944438d7a4492218c4231ecd109e02c9081084d0ca62178328884f109418e4413a1ba439c2659056865b0cb421389cd0b41101e49682e30ba21d0a1f1cb0315fa2ae42ba8b0687c3048c57e43d99e4e3cac2148f2e87ab447c89384671f390f4e1b88de6879f0f6c0908b92865b109c196842b083a3d62196cf51084a450a118c3810cce08c217fcb0116862ccc14cc76f065a0f3c03482991c060bfa1e7c32d16862a4c1c595e92336213444d895b272a2d1c3f183ce87a32b6c0878b28879f1d545a2432d82da07fa128c735071a3e2208bc4b5022d083e107825104ee0cb2107c27504f2083a1e5ccff1e850f0e0b680fe87674464365917c849f005453f816d049d0e5e27d819e802b093c00a816f154100561cb8aaf07862acc00a8a9d1a322a7c1d98aad11fe237454d43b3955e0e2c12787f907650f0e1278aaf07161f8c1d9cab1238e2a9a1cbc24f072e1fa45594397872e2a7400ac55b06da0e2c1278dab002a1a64a55889b153e0474345919b12a248e469580bb0e5a2a9c3ad8ab10ff22ab448b8fb515350e5e1cb8aad0ab6093c3fa9563122e005454d88dd153d0e5e553839715420e2c12783b3155e471c3fc8ab087671ffc12743ad821e39ea1cbc16f049d0e4e2a18220870b0a3c10b429188ae157c8ee827d092d02662a38f8280bb026402e41b383660e1432b8290870b13146674383954a19545904369955a133458e434380d21b3c0b5881085130b2c1278217068608e2142c28504a2374414440dd86fa0da418680dd01620d321b9c3ad0b810d9e165822f042e07fc38a882885af0b5c52186c50d9a46321b0c1db0dd10d361a692a084c302d423e93a504c10d562158354857f1eac2c595d28013002415f4069801201a21adc0090885023e004808e86ab0024256435380122df21a4c00917590d1e004952a868b002463f434180122f7219fc00929dd0cd60048e28865b00245dd432780122d8a18ec00909490bfe0048ce08597002459f42c9801212aa161c00915d90b060048c6e8573002459842b180122e22157c00915210a6e0048b82853300245d5428980122f22142c00917d509fe0048b5684a300245e7424f80122aaa11cc00915fd08de0048b40845f002458d422b80122b62110c009164d086e0048b3c842f0024561420f801230420ffc009167507560048cb88377002465b41ab8012311a06bca6701ad067e2ad859a833b156c1c58121298648f419b93bc82fb2a64af48b388097191c337800d009505ee3af831c82c72064028897882b7171c79c41558f5e1ec4033414984e21f2c10782111f0d04ae24384d681ff002458640fba7c64cfa076c0b51aa9026e8e38b0a813302645b7870716e902663848a30812f025c69f9136812f1bf44818d3f227101b60ce806d22d610ac8a7406d885e56f202ec9ff176501062af8536802307f41be859901ba08a2004c09900120044020809700b901060048adb00da2b3c020816b1505010600480ed05720104570836701fd01b600480ed15be0ae40208ae100ba00441c6809b118e42d45418271153a) (ReplayFast.packedGroup 6 0x2b414a87ab01ce03c40c68251050a103415b8029020614dc22e81f70229063603487f50ff20b7c00a828d03da097206ec0f100d21fd41268227043e19e410280ad0ff203740c68285081a00a40818101048d0636073828c81bb0a54034816d0f7e1fd43f18647001a19e4102816f015a1fe416f83810f56095408a923f0226517497582ab01ba0b7414680d5059a06341d7428d802a096412e424d80d21fe410286790fea093405e806f051a1034142428d802a0964078825d8b0a01b212cd2c50b5a18ca126c069031619e43f187f50f7e087c3fc83810036096412e89af051a005428380f101ce0932146c06908160a16078933084b30a1412c428780d21fe40b782fe850b03c412a425d8566105c8d5830f0ecd05e600a817912861d1a12cc9e5002a03c4073858500da035c96282b303590946205936d0be606aa123c0690cce1f8c3fa87bf0b0a410408a89af1ac2276c123424d80da250c9628494840b062c102867907f108ce87d91670d8a4562102c38100d2062c9da84d883ab003c009878a837b00542ae934d268603ac24889ef2b6106ee3e984f9096a02f20d4c52d096a0d9401440e18d16527a068c38b1d0d002608a868906b6002480f40bf94d202fa066c0d1019a3d4c212914a81a3457c1269144819b10742108f62800b05b403880051a19023622681bd002900160b6808d0a0603340b6808d002207fc0028504811b05b400881ff06b20234066cddf0b7e05b400881ff0526034478286a7133602e4326408d82da00440ff80cd0c560a4c070808d10ca3b2a070c16d002207fc09680e0819b05b400881ff019a118c0b6806902d6202a066c16b02da01a400881ff052603441d482ed0b7e48fc0dd880b2036033472581a9001106ee0b6801103fe043437c41b187aa3e642328f9a8357112c1968014833b0f7c00a419b89aa1454269417987b205e4811842f204d05e6216842b205d0026004822a81ff01cc00c8cf2813f1fd40344015802a2c4c07f809f0fea2c4204fc0ff02de05e458a83c31512066c5878d1915ca027c57b83bb11fe48bc44d8abb0176466c4a882a0813f03fc04f8179162a3464572819b161e09dc13c8abb2a1a2a8a0cdc01516261fe407f4179802a2c4c3f180fe82b3156409181b0802b03fc00a809f82de2bda04dc55704a1005604f8b15002a2b9407f816d0f6646e4544855b02f22c3c48b8abb01362c441c683b116160d042a18ad1216a2a8c14a815882f303fc04d87ff1621026e04f8b15071a026a04fc0ff0fd22c440b68a890716026a00ac09f002a2c3c1c387e701362c4204fc0ff162a027c0b68a88813f1ecc8dc94c2802b1ecc8dc83c315120054a618b14802b05e444e919f002a2b446a48b0a802b0f0c544819b16120e1c04f86e70029027e07f8547013e02d455d8277241a03b45858817274a150c229417983362c241e18a891e06289c0bc8ad1013e2aea0cdc3870a8a0ba485a827715464f4c55d4179803e2a8a086c1cd0466073ca7d810d038e0c0403d9201039a08cc0e78179037a01b485484e5033a01c49598d3b03360fcc9958eca8337066c775419d839a073c0bc81bd04661394036830102da4acc69d83f3000201020bcc30102f208cc0d2811d035605b408e81a5060208cc0bc807b021a48040e091ff23fa2c540d5892b03762b940ce8a892992212c44682f505e21cdc1528c4a833b0cac0ce8b7f171a1cdca1f836b06e20dbc1718b8f16a61c6414b419da992212c44682f5033a0a120ddc92b0fea0cbc19881bb16ee318c639855b0d6106ee0dd82f1111e2134a648a8883770cdc1528b6d040a30ea0d5c071056207541608259068a53240dd884b065e22349fc81aa84b30ac40ea82c10ab6386491e410d84661814301810c82f308cc1808259039a05e212cc56500f639a45cf8107027505e61198179065e09640b6834284b305e4180807b0466159419781c1038e0eac19582b50f5a073c95991fd027600840ab81071d520a34789825d24520c34276837f02e206f422680e70fda160c1438537062e1a1417b863d08c209642d8828f22d645bc36190fc851f0a3c18590a321850c2e7bc8a4e851f453c36690f6851b1eb41d58ea902ae00840b887ad01f2010405c428798e232cc6428cbb08f232f20bcc3c906020ccc3f382870fd205e2143c7e902e108ce180828f050e07340e78949089e0c0484181c7061607fc14680d504650c2e1808011027d0a1e0e781cd089a0a1c18083c3027d0a3e0b6813e850f073c0e681bc85071fbc0ff426b8fde08da061cadb0186339c3878cda81bb0adc06e42058ab61a62101c28723e906f6ab6832908623d5a052c0a507661afc35e910681930f3c1ed8c74808705bc02140c38e121c3466e404b92aa467c135404382820c940d78069037a010c147804b0186201c42d87830f0a07a469b819901fd030e192828f073a06f4141835d1a4e080c1028069035e012c0b5804310020324a1180eb03de079c06186230eb226cc0d140c98bf603240f4830b0346281c9a24283835e01a42c493ef01d611ba064c7830dbe201a025c1bd073a0a3c1bd81fd1f66476407380c90bf627ac51b828300963ce2188d1110d7a444a16fc54900d106f619281bd073d09ae6a4822082930524a54425f93be0acc09e40418a8e115c02041bd835e0e8c147887704be))) (q (ReplayFast.packedGroup 6 0xade11082af273e0ae2159c6db104d0ac64af820e8557226ca6d429d84e20ba213fc069059609fc14f81fe85374b2c170427f84fe0a7411c427f84fe08842a1829507120ac213fc0110442150c14a8271070a0aac193801104fe01a432a829b0d7216d419a8dcd06910aae14a82210a860aac1c582b1a16a093a155c38504710a861bb824e852f0dbc6f342938dba4a6a147c0a1040a45aa146c5cb25890a1e2ac81232336236c6b484cf017614d212dc55f04b5029614a80a4810f106c04342858836183a140c41b0639098620d82c884bf106c202425d8836100a042c41b07fd0056042801484a310ac00a424d88520052041c0830029091e2128014848b108c00a423388420052118c41f002908a620e8014844f0ff400a421f885e0052102c60b002907e6212842683ef1b7c4f7417b8aca05ea06cc0df01b107b6019835483bf018c1ab415b8db2056a059c0b30625074e2d282fa83830b7c0fb41bf89ce1bda0dec7e300d106660b6801083270b7cae9418d82a6074a0c5c38f03f105e61b883b7157a22742a28eac82230ae40b68a8e8037006c088413584ea09e460740df8fd2037a092c0f11359037e06687eb02e1035e0758898819b00443f381fe8193077c06f8b5c80ff014c2ec83f9005e014c69d93a5037e03242ec84f701f210cc0e0807f038a090c23b80cd01ae122c99540d78206041c03640cd819a0b5c52180d70621032601785d900a6071469d81bf274a070449680c9024a10cc27b807f25de032c014810300d904962a38473091e1ba422181fe819324b401780531a764e9421981c1037e07140928107091e032402084730dd207fc16b90ea824b014c03f89ec820b139427582f681af290c36086c7222903363748d5903fd032608392ee817b160409540b18116022401440a580de29ea036c91b20bd015630285f9035500ae036844f0029005e14a80170162064c11687bf00d2005c058838105be1614015805101160a540c5816d032608b411882810fc60cfc05e89b32a86106c1a684070fea05bc3fc8055014a0f441a78277158d02f620494fb063229e44af92b31c79015616f8381031600ac19f841b052a005c0588193045a0d34203805100d21614045816d0ff226ccaa195b7014a0f443668054814b3cb47bd903b1fea400402d812480ab0a540348017016205b41c081930502062c3fa808b050e161401580511366550c116834d080e1f8c0b7834f0802116413b89e9017900ae034801701620e0416f85850fea0a540c982290fc6022c07c80bb045a19e4140818b02da003c00387f904121eac02a811518f20c84959802b002a029406b8a790c6617dc0e784f50796033409a82868057005c14a8069016205b40c9808b00aa04541c0822918f20c8495985850fea1f8c140822d03160954227828714f2057c064802b020a046a0afd05b20d61b1483a4105a15a119c7c7402b802e02c40c980690702161404587f5052a015408a822918f20c843f182550ece106c0b692b3056a00ac104818710b24afc0af8f6f1b2e41da052c015001e004c0d5806d25de04acaad40a1893e005200bc2950142005c07c8091002e029400a818b00d2028414a801701f205b40b780ad0ff20e0410f87f5011200a40bc923f020a06340e681d9045a1efc17183332a5e279412f82ff135e17740cc81bd0c1640d20ccc015067a127c7d290fd1fd2414c86f418d843e0054102819882f3028400b80690abe0b7c10f87f50fc600540b6820502de1fe41c087ab03320a5407c8089002a02041a881cd03b208a41168281048a14dc537810b022a0c840bc84f12856121439681cb031a3f6c56241cb9fb62b1a0c6d24512f505e617f81bd02be1d9c3059184817b072c5fc401780d21fd40758069017a0a540508351040a0b7c3d5801703564bbc25a81790b0a113a0bcc0150a0e01b200bc0690b0a05e40c680690abe07b42fb84910a5a17d42fc8017031603ac05d8295014205b410282090fc611242778015079627dc0c88a2306421efc09f80cd026b04d4169849f0d8a332496b8b92826b1cc409a841305a6170c93c823282f30634034855f03da17dc248852d0bea005c0c580eb019e081416f8381043e11242778015022a50b40bc87c5067a191c24f91591eba1084289421f8b0a01a20f6c0a1052a29c403480eb017a0d4410287f905be0e043d58a0b0c6612dc9779330837b2cd45818e7b1529005e0c680690fea005a0c6c0eb017a0a540508351040a01a42af82df07021eac2478489035614dc53885f3096e282a084cb850246328200bc0690b0a1f8c0c580eb017a035414a80a106a208143fc82df0f56005c1438255096a279400a92ef01ae06f200bc069017a0a54050835102de02b43fc82df0f56005c08192ef04c20bfa06ec4691df1028607380a0814b01a43fa87f905be07b412c40a1843e01a41c080dd0fea1f8c26c8205015a0a540b680f10b0a063412a8251050a113c9ae840d00520294050819108ba26d46dd40a5852a103415b82df03da01a41c087f50fc6136437e855f02de1fe439386f30dea49040848485027e292417f80a5049a089c1a7840104ba1cd41238b2a84bb072c570424d96d20f8a113c3e3044e2cac59a824795ba0eb454a4227844e2a0454785751531089ea9a8ad7158212bc59c421f80d20b7c06e82050abe) (q (ReplayFast.packedGroup 6 0x85c139838706de010c10d83b500f722748cf80888087002411c8005042e09cc1b780cd046e14f4021404b8f4a467c665887c80130024161806904fe0b2c025824f00f6085c00282af01f6086c0908d19046e02941c8919b1112057405d90ab01ca09b207dc07b042e00141578009058604841ce80690596012c150824f04fe1fac11b949b25163c3c4a282b90d1623e406a9283045d01ee00482c300f608ac152804b049e07d41c7806905960a843d280fb043605ac1a382af2a3243344aa8945227a26a4141823681f701ec11580690596012c12787a500120b0c07d816b055d03ee152838f02a6546442480df236208da03dc00902d60abc03d821b10021fac0ff8237052223ea03dc16b055e012c12781f500d20b2c1508009058601ec1d0823705d602964a28089a8d2088203dc76f02d60abc1bc82350096093c03482cb04fe0024195828504d607fc179865504ea003487681c90d0a2644340813f03f618fc904404b82d60024161804b04360abc68c823700f64f4c10b407b80120a1415782c30096086c03482cb0f4a01ec11582a506ea1c24a998881128a4fb445387b70306116c38a407b8656012c157800904d608d410d82c31a3208dc1d0828506f609fc0c880a51096223403d868b0ad202243ee93cb01cb1cb471040a58586086c11a827f03220abc68c823707220a1491e8db702ba153c15c80bb01124f2c841826114bd0226078809101122494072407b84360b0c1578d19046e0a14420888d00f602040a6407b83220a14161821b04fe36249e581a52106507413082f5001e418439687390fb206ec15c404b801205ac15782850096200447681ff042e23ec03d404b801205ac14282af068e01a416587a504fe0b0c11582a506ea012c10b838f0fd608dc0c591b11092212c426833110fa22344ad82f127fa069412081ff1fba18b45c3404b809601ee3f58236809700241618005055e0e44142839d04560a9413f91b110962234a9c82f0808701c415c400980d200240218216801305ac165818d03fe0abc03d822b001208dc02593fc801301ec19287eb001101ee1cd83250342093c1bd827f02d60b2c0c682af055235840c8824b00f607cc46995a31f4d01ee0d0824f073605ac15782cb031a0c941548d6104961fac10d86fd072a07fc109807b0e5a1d7c15c81232a7621244258ced233e208c28787730d921ed203dc2a9064a358437e819101f60dec13f839b26f626344b0813100f606940db870b00de02943458a2304ce191c9ec938907261b5412987b484270684127839b02d60abc165818d064a0aa46b0824b01f609fc1ca80ad0ad2084c15188730faa21349bd898d12c20474098807b02ba02c40378634849707fc11b88070d223c3c3bd88c0842705ac1578395073615a4151868b0faa084c12542a3855e1c2c3ee82b90e5a048c15b41a1864a09fc0b582af072a0b2c0c681ff0f4a0d1c1cd837704ea07d40d0822b06f20aa4166919b10de3c2442e89e3046e0ae43af83bf0e1506860fa81ff04ea0b2c32a8209055e0e541a382b5034243b44aa869727fa08dc3f5821b054639da166c65510d225144ba8e710f6d0636400821b059a063412742cd855e010c10b83950f66200419282cd023a00243f782371002086c192839b05522604784872d126e390411042cd8fde08dc2ad832500d2002407d810b0b1909ae10d82c31a3209aa0c6c18d045e01a4165837702d60abc13580690596513c15c856304422844a3e418d8086085c0fa806905960ddc0b582af072a0e6c3d287ef046e23e44a2832503190a460088285858604841574261a2d2246212fc54701ea03bc6aa8d0507ce1a0212ec0ef01ea0a446aa424986964d1a101c5d117a507b636581ec83d316948248e0883bf15748cd85e7247104ae0958528835728041a5820282a345348b082331ec9045e7ad82291ec503960f484830459023e0b985eb03be18dc42f9309067649a2042c63703be17ac124931080cb0194849406b87922042032c58500d6023c84682cd212a046c032890d23d615ec0738f8480cb01ac032908f059a4254047908d0b6e046c169848f214642642ef828480d7023c84682d300ca423c21d8f3700660b3484a85b702363f0c3c492bf1222422c96782d3059a42543b7878d248e178484e4065811e423416683fb035601941669095010a0b3484a85e305a60974035907b039a422a042c8b912223f4c9564065811e0b341fd81ab0992423408d9095010a3f0c0328d711f9d021616984c9059a42542f180e51f0a15ec454924d0109023e845879d05a6110479b8433211e0b3484a850504be023c0f582631e260c0c18083212086051c7fc8051022e25f2047c11b1f86023c07c86c702a2425a12fc2d308823cdc219908f00be0b3484a85e30992097c45b88cd0236428c13042d3859a42541698f37043e046a169d08b059a425408d824d048a423484792cd039a0fdc84d907b213a1dc43758611059a42542f284c909be410c01382ef26490b36166908f05a63cdc222811b04520f1c84642d382361614169879900d220441e4908a85a70b348478247087e423435c824700be07b4130909711921b6492690990bd20972166c11b124e410c21c82cd03ca422a166cf3704a2051c84686951ff10b261eb93d3026d02a62a180370dda02a2160c16f04fd) (ReplayFast.packedGroup 6 0x2cdc3f18b38812b002c01182c115f9016610f805080170a7c005402d8a861d02005c28b01ee03bc14a800b005a1a140998a59081204b400580e5005b09fc14a854708ae03bc07a812f08f5002e016813304fe1eac2a487f500b203bc07a800b0152341436a812104b20814774400b84fe1fd4005405984fe1fd40168133052a016404a816b0a822cac07b8117028a049a04ac0590a1a09fc3f182c1052a09c457c80d907762c8c44d94ab0d16029c099827f03be2a2a02cc0e100b205ac14a80a7005a09fc3f187f50266157413880d9026e093c58f8b230c96194454583bb113625443d38153245e0fb49fd8d2b02ee025434780c682d70a540168657049d038613f87f501c200b202cc27f0fea00b40998059022e002c093c205024e44b202cc27f0fea0a5407b8133022e0512028d035028e41c2016c2c116020a5406c80a7005a09fc138824f1526536c44d889d233e014458e88f90fea2d12028c0df094e2d1a016c05107a20454160813301de03dc07a8f7b1e5a3ee4816901b005a016419981e1038e0b9c81a90090f121794a1041659da6087c7744051822e0a2c0288b1d0266029c14a80f701ea051404489ad216256841f98819014a0c84959821f2b6d0516ab581b5005504ce2c2827e826340ac15d915e8243341427f411781de045c13f40e184fe1ae407780e1022f13ec204828b14b1038600580f501c209fc160829515f21ae408b90b1036a078403141178b0a0a3a070c6b9051602a2005c2c116060a7c5a1828b04fe002c3f1800b04e2029c63086b9052a09fc12f80e08017029c14a8271022e2d9c5ad800b1769045e5a582710776226c4a893fd158d038606c83b9113a467c0f140a9852a09fc077825d0302097a028c27f052a04c4070825e80973dac8b7821f04a2091c8c091532636459a011c29f00460a54138804b00a2513c099405181b23e52025c0a7058201445438051014e012c54b80a9052a093c3a08543151902a614c802280a30a541388117052a012c1608b0505421e94091855902a6008c13f8271160e093c57d8561028a51a4567894510de236c14589d3237a2ae4571872d072a07d41d383210fba0efc42e404b8582012c0548b0702420142099c0a705822a1a090d44f004502a63f1827e80a30b0402580a7150d012e01180a7052a09fc13880d91bce3e54054402382e203dc090827f02ca140414a804b013e0144342802302461324053813313664e9c1f980fa82cb132409080a70096008c091809f02d6014407a8165274e0a54342912d02e30144090809f01cb0a540724165852a1a147c0906b20e611a40d98b1d0d7a3c3a0a1c1431ed102be833906b048e3cca028c27f009605ac090809f0046048c053829501de03dc07a8051015e04be6aa82931ab102be280847d23da00ac34b80ae80a31184264920f274a01444d993a7247e0a6a028c4c9274a059491d800f00a2250c0b8812f20ce3ccc7df822703f104be3cf812e82e341ac3cf83e482cb027c0b8816520d505c604f817102ca41c20b8c21f02ca3cca0b5c27f0fd20482099c0f71e6a41b4099821f048e1aec85890688267419407b906d04a23cd2025c28b04e2008c13f829505820484099804b07a61fa42ac820113c621344ad8b01160e35b455c4143848e4592099c1430266008c160834f073254d20a1c27f0fc604cc1608b068267008c14a8271022f57a406c811680972c140a18de68047008c053827f15262a5c02580a98fc62a62025c2c1014e2a1c14a80d904e20e341da889b12a2486c1458a808047008c05382951526093c541865507ea2a32011c0a705822a1c090809f056a029c14a827f004604cc15487e902d60dc4549824f153219541c6855702e22a2c0c18a8103ea35b4a73895510d6467c02589750f7602a49284183871a09fc13883a3076a226c4a8855f04ae1daa0b8c38d053905ae0538a968267027c0538a97014e09fc1388371150a14f43f48a9880470c8c09980a7052a2a342a18a93049e008c5424133814e027c54b413184ba09fa096d16d225a3da410f812783c245fa090c0a7152a04841608b02824357a48cd889b02420a5400f824e82430b0414a8271194e0a5c5f64117a3360aaa060c0c122be3d8c119914a81f703ec89340fd84a2454207dcf4904a2447a06ec11b0cd600fc7a640c1818245141238f528183094408b40a782da09fa031c3d501ba06c2005c36f03ea1a443d38389244e226c44e895110de0ab443587cd1ada029c10585ef0a2e018c0ba930310fa217c43086ef256e03040058093054e086410a81850c962612072c369049e195c1c140e184fe06f412e40d986de093a069c58522d903368b6915d18fa41b2052cfad22fe11a48b540899eba111c7b4407b8b060012038d09f0696074490f404381422ca2008d0f721fa09447a14005801208e403482cb06e2001416188570112226c008807101a6254446d81ff05723474093823706e603f439683fb033500160048171000a093c056827f074a034c35a8133025a01bc05880f8800b002411c8043046e0e3403482090112001410b82890c2608bc44d895100e2153407082b8808701a416580430586002411c807b042e036400282b91c060aba03dc00902e201a41658009047200440ff87e7043601ec309404388da010c044c00902e1010e0048239000a)))) (q (q (ReplayFast.packedGroup 6 0x1760158081029e0ad43a78c9b01a201720d3c2690395053e01580810336053c43c8845242224fc3bb80651f1e068608d8e39215903fe24086870c7a2f8a01ac6b9006a120407f8418806b2524104803500563f2c0f540359292272407880eb063605dc1348fdb158e025c0ec80350336170c43c921100ae492401b8f9e83373f6c13d90f72212093487e419982b6031c0c8c0e1031b55ac01540e180e603ac0708419031a005c34185a514a9063633f8f39147d056e072807b018e00042fb85c70dc64e2405e809f0f361a1433f815b0c7a12840c680eb1b0906362508d85082a009429b84e500da039c0058a3d022903060638099139203020c5c6e308f90626075932e8097012c0c48f4f04523d5a0c4c04b048e09448a0418594ae578a0c1c6cd0d9645fa0c0d11d049a44aa047c08f017a14b4525408f81f602f40478bd882c325449fd868b02c105e6093889a82ef45c48c1824d22a901fe0f7807f03e105c6891911d04a23d1a0b7d1711eda09448aa416d811a00ac3d580fb02d60fac208820f1d4a29a20b5c40f297105967d6918108ce1b1458e40998132451c8a08245229d026604c9159046245aa04cc229049a458a002c099000902ae0558004812b02540024163850e00120b0c1df0009054612d8004828b075400240418082001209cc397000903b60768004826f058c002413384aa0012098c979000904be26c8004825b0b44002412ba3ba0012093c4a7000904966ac80048243355400241178ffa001207ed28f000903ee2ae800481ef13ec00240f58ff20012077c7ed000903a6402800481cb15f400240e38a8e0012070c65d002e291a06ec4b704dd034e3ff8004819b05b400240c78b0a0012061d20f000903060028585011902f600d86328153079c0f7804f2819029e8e482b0811f006c8eb406f82ca348a035c38b01c60582034c1471f0101962dc818880c7081c6ed932c804f08b415e824e804711d4330401b8c52189c97b801b0046448a00dc0270b9a008c0f285cb01ba046c00d81cf0b8e18a431385971eba012c86f916d185e21448d3931322de123c7f481a70f520b9c2f7928d22e5012e8a38f5d04664562013c6290c4e4bda00dc1e103ca008c2e586290c4e43d472a90fd1cae009c99c806303c2008c2e581e50c5243f472a90f5004e189c2e680650b9244142d885c7039e434c99c8e57009604ac7ef910101ba0b148818269011e006c610406387de141a025c5cb03c218a401190fd0c4e171c99c8f82804f3d0411990f88037009c00d85c7009618a40ce802301a6194c2e485c703262cb2013c6270c46006c19585c90b8e064c408401b8c46189c00d806900d5006e2e680230236012c314819d03ca172c2e385c90036029c06086530cae018c08a802680c7314c00b8bbc804f04c415d82331e55006e00d8023009618a40f081e50b8e189c2c9802708d6195c031848f01ce0ef2031c0f902de045419989e5017a04e4037824e804f0fec0f28f61019a051c08a90308037012c0e781e103ca008c2e386290c4e006c03480d30b26165c03487e30ec6005c23085cb08d6195c324802702a23eac00c8942804f17242e380690fc613642e685cb00c61afc054811b0bde164c2d8817300ae21448d38027102a1bac83795e1018102a687081f701aa0922031c06502e6015c42890d30b6217bc40a86eb2209006e01185c70c52164c03181e50036029e8ae82331ec1006e4a195e1003641b40748f6080c7018c05381e5004618a42c980a91286578400d80bd8b0a56da054c62700c60ccc025846b0cae0b9c31481cf03c2079401185cd0236015c42891a70152039c05e82330bda3cf205ecfe721f2069c86d40a99e3e08cc7d040a78c46189c40840638096008c314862703320c9409f816f0a120d4c835404b8c4618a40ce8b288047172c2e386230c52008c0ff80a7163a012c232806303ca0252031c1ff08ca025407880628097012c01186230c52029c58e85cb017a030c07880a88187172c2e389ac815307fc05480c6817b008c311858503fd012e0118623014e2c740ff85cb0b8e012c2c281248097188c2e485cb004607fc025858522a9012e31486270c46171c2e585cd0046031c00a81ff017a16140ff800b015603f48568fe51d3a160c4f08235047e08ec02590d903ee12140e7894921061f8c3ea8a730fb6030c272937a817b188c2e385cb0046029c58e80bd01ce26b205ec6290a52008c31180a7163a07fc00085cb0b8e039ca2f80bc818f07fc2c28f4e8157161487b40a9848e16148a040a78b8e172c3118023013207fa04ac2510b0a3da2011c0050b8e008c2e580988047189c31480a1163e18a4050822f001218a42e380a70046093c050800b012a09e457c40958b0a442a011c0a70012002c0118629014217342e585c7177229c457c819901ce03c404a82c901f609dc0bc81cf24c9029e00480230c52028432a86cb049e05b457c8095859202aa011c023001305bc0044023800a18a405085cd0b96171c04a809900162c8400b824f0b0a008c15e40958b8e172c04c800b0c5202842e686cb012a09e413b824f177229c400b80e701e2308c0fe8265039e03ea04ac00b160a005c5e58585057a03f40788f688047002c2c280f10021002e13f82950016008c053829f05162b0404a8a8f16662c94127802d11fe) (q (ReplayFast.packedGroup 6 0x26cc09f904705ce1184981885f106a000a018c0af2b6e00c49b085c322e100e600e824701ce3e9404686e3007200fe0e791228073002c12390fd22da017c86f86150dbe45ba00ec08d22b200740a186e322b200740a180e71f46002c87d808d006e42cc1068039008a459c01f90dd039e4482022c0df004d00fe36292708073017405e91670bf21b1493890dc806f4e94008402780163b2c53c401d811a039c3238011002b04848584011802a0044005801d01e203ac7ba8fe11fca3fa423380c3163a1b2c01a8fee802b009c00a8063002200e403d920d006a060c01b403981e20072013c01d03ba002c07880c3006a009a01bc9ad1639005601c8011003a005401b914680730054005801d034a02ec01c4037806e456400590fd03ba046c41691a8806f17dc05e879b2245007600881710056012c2fb879b0179005600a803721be01940e189491da63b5401f906b09ca0104078811b0016451c2e28fa5103a011400e403f8236451c2e2803f02e60184078882d1f4a4924049885110b2206c9b4811e806f005405d8057049a094401b805521c6073489540558176005402b8251006e079400a80bb00ae094401b81d121ad00de008800b005603e479f80551a4a348c05e894901ca073c03884e525fa0104796803726c652dc0d6806700f650f2038c06d0092044c080811528ba008402084f301721df46b04057a1b2015c032c0710055015e00590f7002207448a786cd01e2030c58e8045806a26b200ac099009600540e890d8802b005402580990452074486e4015809602640e890de802300440788073011500460428065008a1ae4005804b002203e403e85f7002a250caf0894900324bac104806d012a09447918f3f0476076c79d883700ad02568128f4f028e418a042c04501c60212045c0450312012a042c6e31f0501f6022804b0bee00544a195e125d656da039c00b008a062c03280f9002a10f2032c04501d6012c00a852880c7002c884824d21ed011604c802b00e60194072800b01e2001c0758009000200d4069807b0dd23ffc2fe848525e61a6c29b84e90966019c01385d7008a07640d4809721d6093c0318b0280cb00ac07880c2809f2da406c83b6802b00d4005801503ba03c4013401580f6000436f803500ca03ec005816f00e201f400a8fdb01ce01e401280270196121c9778361141e1394014804f00d9005600580110d72005404a808b21b23d3c8a98083010a18547f280e71f3d0256005811b06c205c2045c5bb04a2348c79f8f6b02ea17ac04286371e46138c4728f6e802b00544f0407da2a202548b64071839e05c2032c0f50c0e172407d800b006a1e3c39086890de613cc03e80cd00ca077404581e5247e26f4038813b004202e40134015802a00fc7a740658016004436f80fb01ea181c2e4878f0e421bcc27980cd00fa03a434482b501de00d435c8171021a076c19082cf0df2009c95983af01ce3a947ed81e9041209ec43c921100ca015c0c380151e9d01967e690c7210a0214862406384e62b1a02ec5f30179010e7908f3b110e3d9a01dc9b300d900de1e880a1067900d601a80c10b8e1b8c07291950d06005c33f4035806a1efc01b804300b900de0ad80c7031a27240398081006e00d43df85cf0dfa056c063800b01c203ac35c80d30db603fc0d68209015a1bc43448793056a047401d81d9039a05340d3819b108a21e449f92110ef2019412690ac80bb056c063818c808701cc20c8a4701a6553a01bc0350f7e056c072807b018e000401b80d30db61b9476985cf2ad6553c39091ef0d124b5401586f3248201cc977845f08321e4c01d81cd007303c401c403b86fa2f54a9f8028806f031c01a85cf02b6064201ac15b018e00d42d885930ba2174c0158073083200ec01b804300ba20b4127405d8076056c01a85b10b2617442e980c7005601cc20c803700861a143e180eb01e2002c2ca80e500f6000403180db00ba121450780b080bb00ac02e81cd0301018e34281bd0c8e00340158073083209f4031805d24020c1c184879280bb017405190f7221244342c790d481470174059824d01464362059c165229d010e063802b01d603c4004800b0412005c05688091c22010c01c805d0166093486c80a321ed02ce8a790c31fda119c00e40a3849a17948298fe480733e948b590fd1fd200e486f4043a402022c0d4817a806f031c0ad80350ba200ac07580f1019a0024005803b0b2601cc20c85d301be027c34282090086046c7d2916b21fa3fa401b93b30126028a021c00b0c8e017402180b3033a02848a78fe521ee42b44438235047e09f48a940b396422be45458b230a8654840b089448087010c58b403b806a164c0ad85d10ba6165c36d86e5007501767cf824d1f5900ee06980ef01d2031c01580730832020406680eb17c600ec3b28793023a4c149a0805d012e0734199814d04d23f6cab4884101660dac44f83b71571017608e80eb034e2c0c0d281cd05c22b744d18af08077031c02e89e5022a0c8401d405d88be02c4015403b8302448a01ac15b018e066407480ef01a603d436d86e5006a55ac015807301d603fc01580eb01e202b40d6895f0076070c0d58be08077257c01580eb01e2033435c8269075e069c01d8045044a0874522403b841205dc1a6819b13be21e4396921100ba00ec7c781a12185) (ReplayFast.packedGroup 6 0x6c1218029160d004600280150016007437480f5002210dc20480cd008e034c0778009091e00dc05a803b004600fc59240238012008c7404011803a031c008808c803b005421a801c8053038c06e818e801f002c13c86b906de082426480cd001e0094545865722161a1404f81bd00922a52012c5590049009e00582790412059c7cb8115019a43f487582c720f24c7416a82bd080e43dc2338a8a801f033413c836f0992002c007813f136648fc808810f21d6379c1908a82801f09e400a800b001e0244aa1400f84f2002c72c8e5b001e0102012c12300d5006601c801900ea04aa00cc03902560064066813d020e002c01c801b011a038c073818f025a009c96840198032005401c83eb004a49bc9a6810703f6054401440398032005402c80cd002a015400a8025001200640668057011a172c318862f00a6218c0038808804b01ec026805d009e139c07d8075011a00642e580150c02055406680250a6e283495987590071013e027801480bb013400a801900b3296c01b404d8256023400c85cb002a18040aa81bf001601d40264057827e510c083926e80ab26cc5064053802a04b401a934d009f0514506404d80360102015c197160900060638001012218c4005802b00fe0232025c3e1150d012654c809b0221011e07a8009150e2a5c0248a8d008e0e348e3404981de2a62023c0d3152900c6018803f966a23548e38b36807700c45468c971932513c64e403195fa2c1c5818587150d008e1509563160900861dd91b31241007609580e30b55006e0ab8338803311240254013aa860434875400f8206517493f80490185001e36f80c70032014c00b935b003617cc0f280bd000e0b7c07d80cd037a045c00b87ab00161a2c099840900261adc51d86410176033c01280e7141e49fc007832117d204bc1b5801d023a00fcaa18023006240da00ec01d150e08040cf8046803b2da4027889b233621bc0ae80c9049e4aac540400f81f60272003c1bd0032014c00b935b039e006c2f981e5017a003c22480130d6e4b8c320800707f1004e0058a5d1d95003e16f80e5037a045c005840d091e121401b800f0d6e019c0e08249066604bc1b18588801f039406681bd022e005c005868b0d5a004c4d98049001e550a009c5a505be005c98380b9287a008425c400f801e0324091801d021204d45e6400f81923c3c00e8b06800f0b7c3d5800b0026003c02684b9000e039429b40198032077402a40198be6014c05e803b01ee00644968fd08033015c2f98053017a0b7c01d80f7019a06f4005801726b6045c345801b03ce006407c80bb091201dc131802517d20454097891b21d60dac06482011e1e011e023815c803303dc073811900da00640d78a3a8033006495993170275015e16f85f300a602f401d80f7019a03ec005801726b61eac0c981c106fe19040f38a0f00ae00dc00c8167213e04ec03640579e26427c69e81328077002c2f98053017a005c9ad82df0076064c0e0837f0c82024402b80c701ca0d7c16d8d3d02ce4c642244057818e064c49682d905be0334036844901ca0afc0ab81688077002c00b80c7019a015c0ee85cd038a068c054803a80af005c9ad85f300a602f4063800b00aa033408b8115225a01b487589b30046283480c8f25086a07b488e4055802e4d6c00580f10292093a029c0c70c620002028cb37152e14cc5a64047a336226ca378b06808b045406680f9008a00ac046807f00f2001c028810d03d6014c4968d37005e065407e92d0805f00ac046807f021a07ac0178047044a087417c82fd027d011e015808d00fe04340828a76808b031c7b340438a8a2c8a01fcf7b00d23c8201ec0df025604b405d868b168e4b5c549403988ba019a01bc00b01f100d60728490803b007417f40318422093a011c34f07a2007613c824e802b031c000401181e20482000c0010022011c09480f102610006008800b002a03e4000804d27724d3c91d812b024a165c03780410e0211c40728415004500560088015011a172c1f8801501ce0044046812d024201141464015801600547a18f5d01ce00442478f6b0d8a00c44a48529003900c600580151e863d742478f6b0d8a039c0188035024203ec00880e7002a002c7a18f5d091e3dac3628031006a3c846928d2300120bdc25984b5274a3cec10680d5016e05fc5e84035963a00d40444031891e0054073801100160d9c07d800b1e863d747b586c51a4a348c00880390dd202fc302801d9e7e4e9411e8042802b00c406680e7003a00dc10f80150016123c008836700721ba440b80588073038c37192d0802b002c03c8007091e004401c80fb09ca00f43718014807b004400586e91dd60bdc01a4039807a004201bc01d019a0044018821f006e00e401ed5e1136600f201cc0e7001601e4003801109ca00e42e58223008242c201cc0e7001601e4003848f002244248c08eeb0d8a4bbc02090b7014a2c7201bc03101ce0074008813700da01643cd931a8063020c073800b003a123c00890fd1f4a45bc01890df0c2a45b42e88037106256da01bc0e7001601e400380cd002245b476a83dd0a264f1408289b2806304dcadb810d22450076046801d048e00c401f90de8063039c00e8247001600dc40e811b0022023401c8fa500be172c06681a50be214848b98031224601543cd808e80ab))) (q (ReplayFast.packedGroup 6 0x457c8013000a033400a8007160e0e6409c8afd009625a4a27928b1e1e23ec4248b0315c61a2c55c919f013e0e8c06a8b0523f623e4127400781be003c00980030012000457c8007159e06f458294f9128a466c06f8b03000a2bf40ac953b0e5a42ac55c4007818e000400480df1606001c57e80cd0096004c002800b001a2b8c09f80f30faa057a006c0070002002406f800315fa002c57c8013037a2c14329800d0a8a1eb400283a70552005c8db8ab92a7621248cf81970f69005e001800900022be40098b050ca6002c1278685221609d40a08ab8800f037c007400180260014001838b000e037c00c80171646010c329870500022b8200bc011002d00660038017013e037c0088b4c802f001c0098005003a0064012824f002e007c1b6800115bd007e00380df000a0064af4884d12b6004c012824f002e156400e80cd169a01440dc89170d16542c5644019803a001c04f8b36800f004c01080050012001c00f824f002e2022003c02100460314003801501ee102478d8a1901d60062003c01501ee000c003809129f5008e002889b233657a44a88013004203340be8b350ab63464a64923927b64fec9fe8aeb023a02ec396868b1f6a2b02010c013000a003c0de8021166e3a04af480d92336226c01e4021801e00760098003019a007444d889d2336467c7888454803b1d54002400f802a19140074013800a0024580838b00262d0c00e81bd168a471c594401d802a002400982ff01ee2c04002838b006d004e00980091602031c002838b01be00da009c0091602027c5a28371000a3a04599400f802a03dc204800f14b203ac00c81851431004600280110029003e00a8645081203dc3af886314b24d342cb80d6800b0334546800300262a4c002824f00122a1c063800f022209e45458657002a002c016910b004e2a5c3df8a530812080c00c9542802703340234005819a00140238a92800b033400b8a9700122a1c3b08003151636bc4a788a51ba2289c542864f1501000e0018009000a004c57e8009019a2a1c0de8b07289e00ea009c003001200140668a87002a06f45838011873204e2002c00900060334543801500262c0c00280ef160e0e64a27813915f9001600180090026004400280151602007401080f7004600a42e780390e4100a600a80f7000a002c88781d322e21b343629183231618ec18c402380120d3c08a868920750086001800915f6000c0048afd019a2a1c0088b05000a191c9ba84b102c6251200ec0091012004e008800300122c14002864701be2c1c009894526ea2bea009c009000603340938a868023000c0048b0500222bec3878001159d004600180090055000e0088005000619c406980ef0c8e004c00e80230e0e00840144023805e2cda010c9210e0e25144b78b348027005400182b30009004600180cd008e00143238015000603bc06986710cea036400480cd071600445a48b2d169a161c09c8030802338c4928400380060334549838b00120054594801105fe2d0c07b91c7168a06f401b401180060334549838b000a191c00a80df168e004409c8b32802357a4424919f013e24845a24003802a004c01180110d72001432380cd00422a5c0018209004a1a5c59b80f70122075a001c023019a00143238011002600540108a9708c2002c12780b5007a226c8cd95e9166e03dc01990fd1f2e000c41a88cb050100ce00286470022004c0118021006500f61dd803384ee4f4c5644021819a24840168021129e093c13b88a50eaa4f4c540401380461ae40048013101100be0668b49152e161c5a64013818e005400580910002478c318802f022a34dc046824f28ce09e4009402f816a031c00a800b000a191c00680cd01220004318864d022a02340228079005e56dc36695428053033454a4023802e093c13c81bd0046001406380e50d72005404f8461001643f4014811d0502233c41980911e8605ac0b6805b014e0b9421a8087006602aa014c00b000a1efc063910f00220eec44f8841037a008c3d58647001a053482d814b0102042c25d81050031008e00b802301b2033446a83b7151e05e459c40238022005c0638022802303340148011002e2a34012824e802300a40668011151900e600580050c8e00343d784b3008100a60668a8d00520e2c00a8b25165a03dc0de819f165d00a60668a8d06e200540028647164a1d5444d889d2336467c3dd850d079a370a002c0c70009007600480cd151a2bec59280119c062cb2002c005002200e459240118012001457d8011165203340148a8c800b004406680050a8600e401e801d1526044454b800f002e093a00ec0050a8600e401e8011003a2cdc5a28029804a03b4127401d800a150c01c803d0022002400b81bd049e007404f802905fd00f600480cd150e2c1457e81bd160e161c01dc09f1605001601c800480030cbc000403981c6005496880e70da900de00a819f168d006e350801701b100160028011019a006c549811101da008e007824e8037001400880ed049e006c011801d02462ccc014c1790629008e00280110012033400d801d0ab65324425919b11be226c18a82ff166612c4182803c803b2d1c0128b3880370e2c00480df037a0bfc85a8025166d001600a800507d2038c00480cd00162a1c072845725a2039c36a84970e4a012c345840d1e1e) (q (ReplayFast.packedGroup 2 0x407791c7001203d45a64009800a001c1c580150002034c0778009019a04e407a80308007000406980ef00062c7c5a58b2b0016004459a400b8a8200142ad87a7000e054caf481230962212c4278f0f0a32237c3458451099e0fec01a40078002034c077800500122c1c581944f00222bf2000c0030012) (ReplayFast.packedGroup 1 0xe0004077800500060024740944f00350026001800101de00245928011165d002600380050716)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40371 : (runProg 6 (evenMask 217) (s40371,get4 s40371 0) p40371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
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
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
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
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h64 h72 h76 h78 h80 h84 h103 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40371 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3308 128),(R Z7208 u44 44),(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),Z4416,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1787 u39 39),Z5526,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2615 113),(R Z6370 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z141,Z3563,Z7492,Z141⟩,⟨(R u84 Z1228 84),(R (R Z5059 u14 14) u78 78),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1975,Z5707,Z1975,Z1975⟩,⟨Z2782,(R Z6510 u28 28),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z440 65),Z3767,(R Z7662 u104 104),(R u65 Z440 65)⟩,⟨Z1394,(R (R Z5144 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2285,Z5974,Z2285,Z2285⟩,⟨Z2950,Z6662,Z2950,Z2950⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4152 u14 14) u78 78),(R Z7819 u44 44),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1535 93),Z5262,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2474 80),Z6124,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3082,(R Z6925 u44 44),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3331,Z7248,(R u65 Z28 65)⟩,⟨Z1133,Z4477,Z1133,Z1133⟩,⟨Z1822,Z5556,Z1822,Z1822⟩,⟨Z2665,(R Z6406 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z247,Z3617,(R (R Z7514 u28 28) u104 104),Z247⟩,⟨(R u72 Z1247 72),(R (R Z5091 u14 14) u78 78),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2044,Z5739,Z2044,Z2044⟩,⟨Z2820,Z6546,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z518 12),Z3821,(R (R Z7698 u28 28) u44 44),(R u12 Z518 12)⟩,⟨(R u84 Z1441 84),(R (R Z5163 u14 14) u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2316 109),(R Z6001 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2993 u106 106),(R Z6724 u44 44),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z928,(R (R Z4176 u14 14) u78 78),Z928,Z928⟩,⟨(R u93 Z1583 93),(R Z5296 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2513 113),Z6170,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3102,(R Z7001 u104 104),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3434,Z7307,(R u65 Z62 65)⟩,⟨Z1160,Z4550,Z1160,Z1160⟩,⟨Z1859,Z5603,Z1859,Z1859⟩,⟨(R u113 Z2719 113),Z6438,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3668,(R Z7544 u104 104),(R (R Z322 u8 8) u39 39)⟩,⟨(R Z1330 u28 28),(R (R Z5109 u14 14) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2159 u44 44),Z5786,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2846,Z6580,Z2846,Z2846⟩⟩,⟨⟨(R Z562 u76 76),Z3866,(R Z7734 u44 44),(R Z562 u76 76)⟩,⟨(R u29 Z1474 29),(R (R Z5186 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2334 45),Z6046,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3023,(R Z6821 u104 104),Z3023,Z3023⟩⟩,⟨⟨(R u84 Z1017 84),Z4212,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5441,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2530 49),Z6214,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u128 Z3196 128),Z7082,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3501,(R Z7349 u28 28),(R u1 Z99 1)⟩,⟨Z1190,(R Z4595 u106 106),Z1190,Z1190⟩,⟨Z1924,Z5652,Z1924,Z1924⟩,⟨Z2763,Z6474,Z2763,Z2763⟩⟩,⟨⟨(R u103 Z345 103),Z3722,(R Z7608 u104 104),(R u103 Z345 103)⟩,⟨Z1357,(R (R Z5126 u14 14) u78 78),Z1357,Z1357⟩,⟨Z2225,Z5864,Z2225,Z2225⟩,⟨(R u128 Z2875 128),(R Z6616 u104 104),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4123 u14 14) u78 78),(R Z7774 u104 104),(R Z747 u16 16)⟩,⟨(R u93 Z1495 93),Z5226,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),Z6078,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3045,(R Z6858 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u84 Z1033 84),Z4331,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1730,Z5478,Z1730,Z1730⟩,⟨(R u49 Z2577 49),Z6270,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R u128 Z3292 128),(R Z7111 u44 44),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 Z3312 128),(R Z7220 u44 44),(R u1 Z11 1)⟩,⟨Z1095,Z4426,Z1095,Z1095⟩,⟨(R u103 Z1796 103),Z5531,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2628,Z6378,Z2628,Z2628⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3572,Z7499,(R u84 (R u72 Z173 72) 84)⟩,⟨(R u84 Z1232 84),(R (R Z5063 u14 14) u78 78),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2019 103),Z5715,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2786,(R Z6518 u28 28),Z2786,Z2786⟩⟩,⟨⟨Z455,Z3774,(R Z7667 u44 44),Z455⟩,⟨Z1401,(R (R Z5148 u14 14) u78 78),Z1401,Z1401⟩,⟨(R Z2293 u76 76),Z5982,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2959,Z6674,Z2959,Z2959⟩⟩,⟨⟨(R Z905 u20 20),(R (R (R Z4162 u14 14) u78 78) u106 106),(R Z7825 u44 44),(R Z905 u20 20)⟩,⟨(R u29 Z1555 29),Z5272,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2491 49),Z6134,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3086,Z6949,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3341,Z7253,(R u65 Z34 65)⟩,⟨Z1142,Z4512,Z1142,Z1142⟩,⟨Z1830,Z5574,Z1830,Z1830⟩,⟨(R u84 Z2670 84),Z6414,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3632,Z7522,(R (R Z271 u8 8) u14 14)⟩,⟨(R u93 Z1281 93),(R (R Z5096 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5749,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u103 Z2827 103),Z6554,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z524,Z3826,(R (R Z7708 u28 28) u104 104),Z524⟩,⟨(R u84 Z1448 84),(R (R (R Z5174 u14 14) u78 78) u106 106),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2320 109),Z6008,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2997 u106 106),Z6755,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4182 u14 14) u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1593 93),Z5302,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),Z6184,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7012 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,Z7311,(R u65 Z66 65)⟩,⟨Z1167,(R Z4563 u106 106),Z1167,Z1167⟩,⟨(R Z1866 u104 104),Z5613,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2737,(R Z6450 u28 28),Z2737,Z2737⟩⟩,⟨⟨(R u72 Z329 72),Z3689,(R Z7550 u44 44),(R u72 Z329 72)⟩,⟨Z1341,(R (R Z5113 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2189,Z5806,Z2189,Z2189⟩,⟨Z2853,Z6588,Z2853,Z2853⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3875,(R Z7742 u104 104),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1483 29),(R (R Z5190 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2358 109),Z6054,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3030,(R Z6834 u28 28),Z3030,Z3030⟩⟩,⟨⟨(R u84 Z1021 84),Z4232,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5449,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2550 113),Z6226,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3229,Z7086,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3527,Z7364,(R u1 Z103 1)⟩,⟨Z1197,Z4616,Z1197,Z1197⟩,⟨Z1940,Z5658,Z1940,Z1940⟩,⟨Z2770,Z6482,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z382 72),Z3737,Z7625,(R u72 Z382 72)⟩,⟨Z1375,(R (R (R Z5131 u14 14) u78 78) u106 106),Z1375,Z1375⟩,⟨Z2232,Z5871,Z2232,Z2232⟩,⟨(R Z2889 u104 104),(R Z6630 u44 44),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z776,(R (R Z4132 u14 14) u78 78),Z7789,Z776⟩,⟨(R u93 Z1499 93),Z5234,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6086,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3049,(R Z6864 u44 44),Z3049,Z3049⟩⟩,⟨⟨(R u84 Z1037 84),Z4354,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1750,Z5499,Z1750,Z1750⟩,⟨(R u49 Z2587 49),Z6280,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R u128 Z3296 128),(R (R Z7145 u44 44) u104 104),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3316 128),(R Z7231 u44 44),(R u65 Z20 65)⟩,⟨Z1111,Z4450,Z1111,Z1111⟩,⟨Z1800,Z5537,Z1800,Z1800⟩,⟨(R Z2652 u20 20),Z6386,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3589,(R Z7504 u104 104),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1236,(R (R Z5068 u14 14) u78 78),Z1236,Z1236⟩,⟨(R (R u103 Z2024 103) u104 104),Z5722,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2796,Z6533,Z2796,Z2796⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3799,Z7673,(R (R Z506 u76 76) u78 78)⟩,⟨Z1406,(R (R Z5154 u14 14) u78 78),Z1406,Z1406⟩,⟨(R u45 Z2300 45),Z5989,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2967,Z6682,Z2967,Z2967⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4166 u14 14) u78 78),Z7844,(R u84 Z920 84)⟩,⟨(R u29 Z1565 29),Z5276,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),(R Z6142 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 Z3090 128),Z6953,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3357,(R Z7267 u104 104),(R u1 Z38 1)⟩,⟨Z1146,(R Z4526 u106 106),Z1146,Z1146⟩,⟨(R Z1839 u44 44),Z5586,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u84 Z2674 84),(R Z6422 u44 44),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u72 Z285 72),Z3641,(R Z7531 u104 104),(R u72 Z285 72)⟩,⟨(R u93 Z1293 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z5758,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2831,Z6562,Z2831,Z2831⟩⟩,⟨⟨Z554,Z3854,(R (R Z7716 u28 28) u44 44),Z554⟩,⟨(R u84 Z1457 84),(R (R Z5178 u14 14) u78 78),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2324 109),Z6016,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3003,Z6760,Z3003,Z3003⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4187 u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1606,Z5309,Z1606,Z1606⟩,⟨Z2522,(R Z6191 u28 28),Z2522,Z2522⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7027,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,Z7316,(R u65 Z70 65)⟩,⟨Z1173,Z4575,Z1173,Z1173⟩,⟨Z1871,(R Z5633 u106 106),Z1871,Z1871⟩,⟨Z2747,Z6458,Z2747,Z2747⟩⟩,⟨⟨(R u72 Z334 72),Z3707,(R Z7567 u28 28),(R u72 Z334 72)⟩,⟨Z1347,(R (R Z5117 u14 14) u78 78),Z1347,Z1347⟩,⟨(R Z2212 u44 44),Z5816,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2862 u64 64),Z6596,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z618,Z3880,(R Z7749 u44 44),Z618⟩,⟨(R u93 Z1487 93),Z5211,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),Z6062,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3034,Z6842,Z3034,Z3034⟩⟩,⟨⟨(R u84 Z1025 84),Z4250,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5460,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z6244,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3235 u64 64),Z7090,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,(R Z7377 u44 44),(R u65 Z117 65)⟩,⟨Z1201,(R Z4671 u106 106),Z1201,Z1201⟩,⟨Z1957,Z5668,Z1957,Z1957⟩,⟨Z2774,(R Z6494 u28 28),Z2774,Z2774⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3758,(R Z7640 u28 28),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1381 u28 28),(R (R Z5135 u14 14) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2237,Z5942,Z2237,Z2237⟩,⟨(R u113 Z2921 113),(R Z6638 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4138 u14 14) u78 78),(R (R Z7800 u44 44) u104 104),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1504 29),Z5242,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6094,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3054,Z6876,Z3054,Z3054⟩⟩,⟨⟨(R u84 Z1041 84),Z4378,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1759 u106 106),Z5508,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2591 49),Z6354,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R u128 Z3300 128),(R Z7154 u44 44),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3320,(R (R Z7240 u28 28) u104 104),(R u65 Z24 65)⟩,⟨Z1119,Z4470,Z1119,Z1119⟩,⟨Z1815,(R Z5544 u106 106),Z1815,Z1815⟩,⟨(R u84 Z2661 84),Z6394,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,Z7508,(R u65 Z226 65)⟩,⟨(R u72 Z1241 72),(R (R Z5072 u14 14) u78 78),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5735 u106 106),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2813 u39 39),(R Z6540 u104 104),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3811,Z7683,(R (R Z510 u78 78) u106 106)⟩,⟨Z1410,(R (R Z5159 u14 14) u78 78),Z1410,Z1410⟩,⟨(R u45 Z2312 45),Z5994,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2979,Z6692,Z2979,Z2979⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4171 u14 14) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1569 29),Z5283,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2509 113),Z6154,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 Z3095 128),(R Z6982 u28 28),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,(R Z7274 u44 44),(R u1 Z42 1)⟩,⟨Z1151,Z4540,Z1151,Z1151⟩,⟨Z1852,Z5595,Z1852,Z1852⟩,⟨Z2705,Z6430,Z2705,Z2705⟩⟩,⟨⟨(R Z298 u78 78),Z3649,(R Z7540 u104 104),(R Z298 u78 78)⟩,⟨Z1316,(R (R Z5104 u14 14) u78 78),Z1316,Z1316⟩,⟨(R Z2133 u106 106),Z5782,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2840,(R Z6573 u44 44),Z2840,Z2840⟩⟩,⟨⟨Z558,Z3859,(R Z7721 u28 28),Z558⟩,⟨(R u29 Z1470 29),(R (R Z5182 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,Z6024,Z2329,Z2329⟩,⟨Z3009,(R Z6798 u104 104),Z3009,Z3009⟩⟩,⟨⟨Z979,Z4200,Z979,Z979⟩,⟨(R (R Z1630 u16 16) u64 64),Z5422,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z6200,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3181 u64 64),(R Z7046 u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,(R Z7332 u28 28),(R u1 Z89 1)⟩,⟨Z1181,Z4583,Z1181,Z1181⟩,⟨(R u109 Z1905 109),Z5644,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2752,(R Z6466 u44 44),Z2752,Z2752⟩⟩,⟨⟨(R u103 Z341 103),Z3715,(R Z7590 u44 44),(R u103 Z341 103)⟩,⟨Z1353,(R (R Z5122 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2220,(R Z5845 u106 106),Z2220,Z2220⟩,⟨Z2867,(R Z6608 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3884,(R (R Z7769 u44 44) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),Z5218,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),(R Z6070 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3041,Z6850,Z3041,Z3041⟩⟩,⟨⟨(R u84 Z1029 84),Z4318,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5471,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),Z6254,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u128 Z3245 128),(R Z7099 u104 104),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3546,Z7390,(R u65 Z127 65)⟩,⟨Z1216,Z4723,Z1216,Z1216⟩,⟨(R Z1971 u104 104),Z5693,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2778,(R (R Z6502 u28 28) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3762,(R Z7652 u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1389,(R (R Z5139 u14 14) u78 78),Z1389,Z1389⟩,⟨Z2241,Z5960,Z2241,Z2241⟩,⟨(R u113 Z2934 113),Z6654,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4146 u14 14) u78 78),(R Z7808 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1527 93),Z5249,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6114,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z6907,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u29 Z1056 29),Z4388,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1763 u106 106),Z5520,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2605 113),Z6362,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R u128 Z3304 128),Z7203,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3309 128),Z7211,(R u1 Z4 1)⟩,⟨(R u93 Z1082 93),Z4418,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1788 u39 39),Z5527,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2616 113),(R Z6372 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z150 12),Z3564,(R Z7493 u104 104),(R u12 Z150 12)⟩,⟨Z1229,(R (R Z5060 u14 14) u78 78),Z1229,Z1229⟩,⟨(R Z1976 u104 104),(R Z5710 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2783,(R Z6512 u28 28),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z441 65),Z3769,(R Z7663 u104 104),(R u65 Z441 65)⟩,⟨Z1395,(R (R Z5145 u14 14) u78 78),Z1395,Z1395⟩,⟨(R (R Z2290 u76 76) u106 106),Z5976,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2952,Z6664,Z2952,Z2952⟩⟩,⟨⟨Z883,(R (R Z4154 u14 14) u78 78),(R Z7820 u44 44),Z883⟩,⟨(R Z1552 u78 78),Z5263,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6128 u28 28),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3083 128),Z6946,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3333,(R Z7249 u104 104),(R u65 Z29 65)⟩,⟨Z1134,Z4492,Z1134,Z1134⟩,⟨Z1824,Z5557,Z1824,Z1824⟩,⟨(R u84 Z2667 84),(R Z6408 u28 28),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3618,(R (R Z7515 u28 28) u44 44),(R (R Z268 u8 8) u14 14)⟩,⟨Z1254,(R (R Z5092 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2047,Z5742,Z2047,Z2047⟩,⟨(R u103 Z2821 103),Z6548,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u12 Z519 12),Z3822,(R (R (R Z7705 u28 28) u44 44) u104 104),(R u12 Z519 12)⟩,⟨Z1443,(R (R Z5164 u14 14) u78 78),Z1443,Z1443⟩,⟨(R u109 Z2317 109),(R Z6002 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2994,(R Z6741 u44 44),Z2994,Z2994⟩⟩,⟨⟨Z934,(R (R Z4178 u14 14) u78 78),Z934,Z934⟩,⟨(R u93 Z1590 93),Z5298,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z6178,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3105,(R Z7002 u44 44),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,Z7308,(R u65 Z63 65)⟩,⟨Z1161,Z4551,Z1161,Z1161⟩,⟨Z1860,Z5605,Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z6440,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3671,(R Z7546 u44 44),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1333 u28 28),(R (R Z5110 u14 14) u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2160 u44 44),Z5787,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2847,Z6582,Z2847,Z2847⟩⟩,⟨⟨(R Z563 u76 76),Z3868,Z7735,(R Z563 u76 76)⟩,⟨(R u29 Z1475 29),(R (R Z5187 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2335 45),Z6048,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3026,(R Z6822 u44 44),Z3026,Z3026⟩⟩,⟨⟨(R u84 Z1018 84),Z4214,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5442,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2531 49),Z6218,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u128 Z3199 128),Z7083,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,(R Z7355 u44 44),(R u1 Z100 1)⟩,⟨Z1193,(R Z4596 u106 106),Z1193,Z1193⟩,⟨Z1930,Z5653,Z1930,Z1930⟩,⟨Z2764,Z6476,Z2764,Z2764⟩⟩,⟨⟨(R u103 Z346 103),Z3724,(R Z7612 u44 44),(R u103 Z346 103)⟩,⟨Z1358,(R (R Z5127 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2229,Z5866,Z2229,Z2229⟩,⟨(R u128 Z2877 128),(R Z6618 u104 104),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4124 u14 14) u78 78),(R Z7776 u44 44),(R Z748 u16 16)⟩,⟨(R u93 Z1496 93),Z5230,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6080,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3046,(R Z6860 u104 104),Z3046,Z3046⟩⟩,⟨⟨(R u84 Z1034 84),Z4332,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1735,Z5479,Z1735,Z1735⟩,⟨(R u49 Z2578 49),Z6272,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u128 Z3293 128),(R (R Z7120 u28 28) u104 104),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 Z3313 128),Z7222,(R u1 Z12 1)⟩,⟨Z1096,Z4427,Z1096,Z1096⟩,⟨(R u103 Z1797 103),Z5533,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2645,Z6380,Z2645,Z2645⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3574,(R Z7501 u28 28),(R u84 (R u72 Z179 72) 84)⟩,⟨(R u84 (R u72 Z1233 72) 84),(R (R Z5064 u14 14) u78 78),(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R u103 Z2020 103),Z5716,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2787,(R Z6520 u28 28),Z2787,Z2787⟩⟩,⟨⟨Z459,Z3793,(R Z7668 u44 44),Z459⟩,⟨Z1403,(R (R (R Z5150 u14 14) u78 78) u106 106),Z1403,Z1403⟩,⟨(R (R Z2294 u76 76) u106 106),Z5984,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2961,Z6676,Z2961,Z2961⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4163 u14 14) u78 78) u106 106),(R Z7827 u44 44),(R Z906 u20 20)⟩,⟨(R u29 Z1556 29),Z5273,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2492 49),Z6136,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3087,Z6950,Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z35,Z3351,(R Z7257 u104 104),Z35⟩,⟨Z1143,Z4514,Z1143,Z1143⟩,⟨Z1831,Z5575,Z1831,Z1831⟩,⟨Z2671,Z6416,Z2671,Z2671⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3633,(R Z7523 u104 104),(R (R Z273 u8 8) u14 14)⟩,⟨(R u93 Z1286 93),(R (R Z5097 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5750,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2828,Z6556,Z2828,Z2828⟩⟩,⟨⟨Z531,Z3829,(R (R Z7712 u28 28) u44 44),Z531⟩,⟨(R u84 Z1450 84),(R (R (R Z5175 u14 14) u78 78) u106 106),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2321 109),Z6010,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z2998 u106 106),(R Z6756 u104 104),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4183 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1594 93),Z5303,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2518 113),Z6186,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7014 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R Z7312 u104 104),(R u65 Z67 65)⟩,⟨Z1170,(R Z4564 u106 106),Z1170,Z1170⟩,⟨(R Z1867 u104 104),Z5614,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2738,(R Z6452 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3690,Z7552,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1344,(R (R Z5114 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2209,Z5807,Z2209,Z2209⟩,⟨Z2856,Z6590,Z2856,Z2856⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z3876,(R Z7745 u104 104),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1484 93),(R (R Z5191 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z6056,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3031,Z6839,Z3031,Z3031⟩⟩,⟨⟨(R u84 Z1022 84),Z4240,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5455,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2551 113),Z6228,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3232 u64 64),(R Z7087 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,(R (R Z7370 u44 44) u104 104),(R u1 Z104 1)⟩,⟨Z1198,(R Z4662 u106 106),Z1198,Z1198⟩,⟨Z1943,Z5659,Z1943,Z1943⟩,⟨Z2771,Z6484,Z2771,Z2771⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3739,(R (R Z7636 u28 28) u44 44),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1376,(R (R Z5132 u14 14) u78 78),Z1376,Z1376⟩,⟨Z2233,Z5874,Z2233,Z2233⟩,⟨(R u49 Z2895 49),(R Z6632 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4134 u14 14) u78 78),(R (R Z7797 u44 44) u104 104),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1500,Z5236,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6088,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3050,(R Z6865 u44 44),Z3050,Z3050⟩⟩,⟨⟨(R u84 Z1038 84),Z4356,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1751,Z5501,Z1751,Z1751⟩,⟨(R u49 Z2588 49),Z6288,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R u128 Z3297 128),(R Z7148 u104 104),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,Z7235,(R u65 Z21 65)⟩,⟨Z1114,Z4458,Z1114,Z1114⟩,⟨(R u103 Z1808 103),Z5539,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2653 u20 20),Z6388,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u1 Z195 1),Z3591,(R Z7505 u44 44),(R u1 Z195 1)⟩,⟨(R u72 Z1237 72),(R (R Z5069 u14 14) u78 78),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5723,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2802,Z6534,Z2802,Z2802⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3800,Z7674,(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1407,(R (R Z5155 u14 14) u78 78),Z1407,Z1407⟩,⟨(R u45 Z2301 45),Z5990,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2970,Z6683,Z2970,Z2970⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4167 u14 14) u78 78),Z7846,(R u84 Z921 84)⟩,⟨(R u29 Z1566 29),Z5279,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),Z6146,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 Z3091 128),(R Z6971 u28 28),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3359,(R Z7268 u104 104),(R u1 Z39 1)⟩,⟨Z1147,(R Z4527 u106 106),Z1147,Z1147⟩,⟨Z1846,Z5587,Z1846,Z1846⟩,⟨Z2675,(R Z6424 u44 44),Z2675,Z2675⟩⟩,⟨⟨(R u72 Z286 72),Z3642,(R Z7532 u44 44),(R u72 Z286 72)⟩,⟨(R u93 Z1299 93),(R (R Z5101 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),(R Z5770 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2832 103),Z6564,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z555,Z3855,(R Z7718 u28 28),Z555⟩,⟨(R Z1462 u76 76),(R (R Z5179 u14 14) u78 78),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2325 109),Z6018,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3004,(R Z6772 u44 44),Z3004,Z3004⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4188 u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5310,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2523 49),(R Z6192 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3158,Z7029,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,Z7317,(R u65 Z71 65)⟩,⟨Z1174,Z4576,Z1174,Z1174⟩,⟨(R u45 Z1879 45),(R Z5636 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2748,Z6460,Z2748,Z2748⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3708,(R Z7570 u104 104),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1348,(R (R Z5118 u14 14) u78 78),Z1348,Z1348⟩,⟨(R Z2213 u44 44),(R Z5840 u106 106),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z2864 u64 64),(R (R Z6602 u44 44) u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3881,(R Z7750 u44 44),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1488 93),Z5212,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),Z6064,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3035,Z6845,Z3035,Z3035⟩⟩,⟨⟨(R u84 Z1026 84),Z4252,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5464,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z6246,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3237,Z7091,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3542,(R Z7378 u44 44),(R u65 Z118 65)⟩,⟨Z1203,Z4692,Z1203,Z1203⟩,⟨Z1967,Z5670,Z1967,Z1967⟩,⟨Z2775,(R Z6496 u28 28),Z2775,Z2775⟩⟩,⟨⟨(R u72 Z391 72),Z3759,(R Z7641 u28 28),(R u72 Z391 72)⟩,⟨(R Z1383 u28 28),(R (R Z5136 u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2238,Z5954,Z2238,Z2238⟩,⟨(R u113 Z2927 113),(R Z6640 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4139 u14 14) u78 78),(R (R Z7801 u44 44) u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),Z5244,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6096,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3073 u44 44) u64 64),Z6887,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z1042,Z4380,Z1042,Z1042⟩,⟨(R Z1760 u106 106),Z5512,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2602 113),Z6356,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R u128 Z3301 128),Z7165,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R (R Z7241 u28 28) u44 44),(R u65 Z25 65)⟩,⟨Z1125,Z4471,Z1125,Z1125⟩,⟨Z1818,Z5547,Z1818,Z1818⟩,⟨Z2662,Z6396,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z232 65),Z3614,Z7509,(R u65 Z232 65)⟩,⟨(R u72 Z1243 72),(R (R Z5088 u14 14) u78 78),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u103 Z2029 103),(R Z5736 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2816 103),(R Z6541 u44 44),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3813,(R (R Z7689 u28 28) u104 104),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1411,(R (R Z5160 u14 14) u78 78),Z1411,Z1411⟩,⟨(R u109 Z2313 109),Z5996,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2985,Z6694,Z2985,Z2985⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4172 u14 14) u78 78),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1580 93),Z5284,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z6156,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u128 Z3096 128),(R (R Z6984 u28 28) u104 104),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3384,(R Z7275 u44 44),(R u1 Z43 1)⟩,⟨Z1154,Z4542,Z1154,Z1154⟩,⟨Z1853,Z5598,Z1853,Z1853⟩,⟨(R u113 Z2708 113),Z6432,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,Z3651,(R Z7541 u104 104),Z300⟩,⟨Z1327,(R (R Z5105 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2156,Z5783,Z2156,Z2156⟩,⟨Z2841,(R Z6574 u44 44),Z2841,Z2841⟩⟩,⟨⟨(R Z559 u76 76),Z3860,(R Z7723 u28 28),(R Z559 u76 76)⟩,⟨(R u29 Z1471 29),(R (R Z5183 u14 14) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2330 45),Z6030,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3012,(R Z6799 u44 44),Z3012,Z3012⟩⟩,⟨⟨Z980,Z4202,Z980,Z980⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5426,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2527 49),(R Z6202 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3182 u64 64),Z7048,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,(R Z7336 u44 44),(R u1 Z90 1)⟩,⟨Z1183,Z4586,Z1183,Z1183⟩,⟨(R u109 Z1906 109),Z5645,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,(R Z6468 u44 44),Z2754,Z2754⟩⟩,⟨⟨(R u103 Z342 103),Z3716,(R Z7597 u104 104),(R u103 Z342 103)⟩,⟨Z1354,(R (R Z5123 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2221,(R Z5847 u106 106),Z2221,Z2221⟩,⟨(R u128 Z2868 128),(R Z6610 u104 104),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z724,Z3885,(R Z7770 u104 104),Z724⟩,⟨(R u93 Z1492 93),Z5219,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),(R Z6072 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3042,Z6853,Z3042,Z3042⟩⟩,⟨⟨(R u84 Z1030 84),Z4326,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5472,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,Z6258,Z2574,Z2574⟩,⟨(R u128 Z3246 128),(R Z7100 u44 44),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3547,Z7489,(R u65 Z128 65)⟩,⟨(R (R Z1224 u8 8) u20 20),Z4726,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R Z1972 u104 104),Z5696,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2779,(R (R Z6504 u28 28) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z406,Z3763,(R Z7653 u44 44),Z406⟩,⟨Z1390,(R (R (R Z5141 u14 14) u78 78) u106 106),Z1390,Z1390⟩,⟨Z2273,Z5962,Z2273,Z2273⟩,⟨Z2942,Z6656,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4147 u14 14) u78 78),(R Z7810 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5251 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2468 80),Z6118,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u128 Z3079 128),(R Z6910 u44 44),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u29 Z1057 29),Z4406,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1765,Z5521,Z1765,Z1765⟩,⟨(R u113 Z2612 113),Z6364,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R u128 Z3305 128),(R Z7204 u28 28),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 Z3310 128),(R Z7216 u28 28),(R u1 Z7 1)⟩,⟨(R u93 Z1083 93),Z4420,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,Z5528,Z1789,Z1789⟩,⟨(R u113 Z2617 113),(R Z6374 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z156 12),Z3566,(R Z7494 u44 44),(R u12 Z156 12)⟩,⟨(R u72 Z1230 72),(R (R Z5061 u14 14) u78 78),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u103 Z2015 103),Z5713,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2784,(R Z6514 u28 28),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z446 65),Z3771,(R Z7664 u104 104),(R u65 Z446 65)⟩,⟨Z1396,(R (R Z5146 u14 14) u78 78),Z1396,Z1396⟩,⟨(R (R Z2291 u76 76) u106 106),Z5978,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2953,Z6666,Z2953,Z2953⟩⟩,⟨⟨Z901,(R (R Z4155 u14 14) u78 78),(R Z7821 u44 44),Z901⟩,⟨Z1553,Z5264,Z1553,Z1553⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6130,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 Z3084 128),Z6947,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3335,(R Z7250 u44 44),(R u65 Z30 65)⟩,⟨Z1139,Z4502,Z1139,Z1139⟩,⟨Z1825,Z5558,Z1825,Z1825⟩,⟨Z2668,Z6410,Z2668,Z2668⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3619,(R Z7516 u28 28),(R (R Z269 u8 8) u14 14)⟩,⟨(R u29 Z1255 29),(R (R Z5093 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5746,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2822,Z6550,Z2822,Z2822⟩⟩,⟨⟨(R u12 Z520 12),Z3823,(R (R Z7706 u28 28) u104 104),(R u12 Z520 12)⟩,⟨(R u84 Z1444 84),(R (R (R Z5172 u14 14) u78 78) u106 106),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2318 109),(R Z6004 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2995 u106 106),(R Z6753 u28 28),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z936,(R (R Z4179 u14 14) u78 78),Z936,Z936⟩,⟨(R u93 Z1591 93),Z5299,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),Z6180,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7009 u44 44) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,(R Z7309 u28 28),(R u65 Z64 65)⟩,⟨Z1164,Z4554,Z1164,Z1164⟩,⟨Z1864,Z5606,Z1864,Z1864⟩,⟨Z2731,Z6442,Z2731,Z2731⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3672,(R Z7547 u44 44),(R (R Z325 u8 8) u39 39)⟩,⟨Z1335,(R (R Z5111 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2161,Z5788,Z2161,Z2161⟩,⟨Z2850,Z6584,Z2850,Z2850⟩⟩,⟨⟨Z564,Z3873,Z7738,Z564⟩,⟨(R u29 Z1476 29),(R (R Z5188 u14 14) u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2337 45),Z6050,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3028,(R (R Z6831 u28 28) u104 104),Z3028,Z3028⟩⟩,⟨⟨(R u84 Z1019 84),Z4216,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u80 Z1649 80),Z5444,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2532 49),Z6220,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3209,(R Z7084 u28 28),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,Z7357,(R u1 Z101 1)⟩,⟨Z1195,Z4600,Z1195,Z1195⟩,⟨Z1936,Z5654,Z1936,Z1936⟩,⟨Z2768,Z6478,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z380 72),Z3733,(R Z7614 u44 44),(R u72 Z380 72)⟩,⟨Z1359,(R (R Z5128 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2230,Z5867,Z2230,Z2230⟩,⟨(R u128 Z2881 128),(R Z6620 u104 104),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4130 u14 14) u78 78),(R Z7777 u44 44),(R u80 Z755 80)⟩,⟨(R u93 Z1497 93),Z5231,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),Z6082,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3047,(R Z6861 u104 104),Z3047,Z3047⟩⟩,⟨⟨(R u84 Z1035 84),Z4334,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1736,Z5480,Z1736,Z1736⟩,⟨(R u49 Z2579 49),Z6274,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u128 Z3294 128),(R Z7130 u44 44),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3314 128),Z7223,(R u1 Z18 1)⟩,⟨Z1107,Z4431,Z1107,Z1107⟩,⟨(R u103 Z1798 103),(R Z5535 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2650 u20 20),Z6382,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u72 Z180 72),Z3575,Z7502,(R u72 Z180 72)⟩,⟨(R u84 Z1234 84),(R (R (R Z5066 u14 14) u78 78) u106 106),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2021 103),(R Z5718 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2791,(R Z6524 u28 28),Z2791,Z2791⟩⟩,⟨⟨(R u12 Z473 12),Z3794,(R Z7669 u44 44),(R u12 Z473 12)⟩,⟨Z1404,(R (R Z5152 u14 14) u78 78),Z1404,Z1404⟩,⟨(R u45 Z2297 45),(R Z5986 u28 28),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2962,Z6680,Z2962,Z2962⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4164 u14 14) u78 78) u106 106),Z7833,(R Z907 u20 20)⟩,⟨(R u29 Z1557 29),Z5274,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2495 49),(R Z6138 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3088,(R Z6951 u104 104),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3352,(R (R Z7265 u44 44) u104 104),(R u1 Z36 1)⟩,⟨Z1144,Z4516,Z1144,Z1144⟩,⟨Z1834,Z5578,Z1834,Z1834⟩,⟨(R u84 Z2672 84),(R Z6418 u104 104),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u72 Z276 72),Z3635,(R Z7524 u44 44),(R u72 Z276 72)⟩,⟨(R u93 Z1287 93),(R (R Z5098 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2056 u8 8),Z5752,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u103 Z2829 103),Z6558,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z550,Z3830,(R (R Z7713 u28 28) u44 44),Z550⟩,⟨Z1452,(R (R (R Z5176 u14 14) u78 78) u106 106),Z1452,Z1452⟩,⟨(R u109 Z2322 109),Z6012,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,(R Z6757 u44 44),Z2999,Z2999⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4184 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1595 93),Z5306,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2519 113),(R Z6189 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7016 u44 44),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,(R Z7313 u44 44),(R u65 Z68 65)⟩,⟨Z1171,Z4568,Z1171,Z1171⟩,⟨(R Z1869 u104 104),Z5615,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2742,Z6454,Z2742,Z2742⟩⟩,⟨⟨(R u72 Z332 72),Z3691,Z7553,(R u72 Z332 72)⟩,⟨Z1345,(R (R Z5115 u14 14) u78 78),Z1345,Z1345⟩,⟨(R Z2210 u44 44),Z5809,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2859,Z6592,Z2859,Z2859⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z3878,(R Z7746 u104 104),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1485 93),(R (R Z5192 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z6058 u28 28),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3032,(R Z6840 u104 104),Z3032,Z3032⟩⟩,⟨⟨(R u84 Z1023 84),Z4242,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5458,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z6238,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3233 u64 64),(R Z7088 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,(R Z7372 u104 104),(R u65 Z115 65)⟩,⟨Z1199,(R Z4666 u106 106),Z1199,Z1199⟩,⟨Z1945,Z5662,Z1945,Z1945⟩,⟨Z2772,Z6486,Z2772,Z2772⟩⟩,⟨⟨(R u72 Z385 72),Z3741,(R Z7638 u28 28),(R u72 Z385 72)⟩,⟨Z1378,(R (R Z5133 u14 14) u78 78),Z1378,Z1378⟩,⟨Z2235,Z5907,Z2235,Z2235⟩,⟨(R u49 Z2902 49),(R Z6634 u44 44),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4135 u14 14) u78 78),(R (R Z7798 u44 44) u104 104),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1501 29),Z5237,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2424 109),Z6090,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3051,(R Z6866 u44 44),Z3051,Z3051⟩⟩,⟨⟨(R u84 Z1039 84),Z4364,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1754,Z5503,Z1754,Z1754⟩,⟨(R u49 Z2589 49),Z6350,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R u128 Z3298 128),(R Z7152 u44 44),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,(R Z7238 u28 28),(R u65 Z22 65)⟩,⟨Z1116,Z4462,Z1116,Z1116⟩,⟨(R u103 Z1809 103),Z5540,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2654 u20 20),Z6390,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u1 Z207 1),Z3594,Z7506,(R u1 Z207 1)⟩,⟨(R u84 (R u72 Z1239 72) 84),(R (R Z5070 u14 14) u78 78),(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5724,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2809,Z6536,Z2809,Z2809⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3801,Z7678,(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1408,(R (R Z5156 u14 14) u78 78),Z1408,Z1408⟩,⟨(R u45 Z2302 45),Z5992,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2973,Z6684,Z2973,Z2973⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4168 u14 14) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1567 29),Z5281,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),Z6148,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3092,(R Z6974 u104 104),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3373,(R Z7272 u44 44),(R u1 Z40 1)⟩,⟨Z1148,Z4531,Z1148,Z1148⟩,⟨Z1847,Z5588,Z1847,Z1847⟩,⟨Z2681,Z6426,Z2681,Z2681⟩⟩,⟨⟨(R u72 Z289 72),Z3644,Z7533,(R u72 Z289 72)⟩,⟨Z1307,(R (R Z5102 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u109 Z2122 109),(R Z5772 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2833 103),(R Z6570 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z556,Z3857,(R Z7719 u28 28),Z556⟩,⟨(R u29 Z1468 29),(R (R Z5180 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),Z6020,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3005,Z6774,Z3005,Z3005⟩⟩,⟨⟨(R u84 Z970 84),Z4196,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5311,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2524 49),Z6194,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3179 u64 64),Z7039,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3491,Z7318,Z87⟩,⟨Z1177,Z4578,Z1177,Z1177⟩,⟨(R Z1894 u39 39),Z5638,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2749,(R Z6462 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3710,(R Z7571 u44 44),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1349,(R (R (R Z5120 u14 14) u78 78) u106 106),Z1349,Z1349⟩,⟨(R Z2214 u44 44),(R Z5842 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2865 u64 64),(R (R Z6604 u44 44) u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3882,(R Z7751 u44 44),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1489 93),Z5213,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z6066,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3037,(R Z6848 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u84 Z1027 84),Z4314,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5469,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z6248,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u128 Z3242 128),Z7092,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3543,(R Z7379 u44 44),(R u65 Z125 65)⟩,⟨Z1205,Z4716,Z1205,Z1205⟩,⟨Z1968,Z5674,Z1968,Z1968⟩,⟨Z2776,(R Z6498 u28 28),Z2776,Z2776⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3760,(R Z7644 u104 104),(R u80 (R u72 Z393 72) 80)⟩,⟨(R Z1384 u28 28),(R (R Z5137 u14 14) u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2239,Z5956,Z2239,Z2239⟩,⟨(R u113 Z2928 113),(R Z6644 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4142 u14 14) u78 78),(R Z7803 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),Z5245,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6102,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6894 u44 44),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),Z4382,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1761,Z5516,Z1761,Z1761⟩,⟨(R u113 Z2603 113),(R Z6358 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R u128 Z3302 128),(R Z7181 u44 44),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3327,(R Z7243 u28 28),(R u65 Z26 65)⟩,⟨Z1128,Z4474,Z1128,Z1128⟩,⟨Z1819,Z5549,Z1819,Z1819⟩,⟨(R u84 Z2663 84),Z6402,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3615,Z7510,(R u65 Z233 65)⟩,⟨(R u84 (R u72 Z1244 72) 84),(R (R Z5089 u14 14) u78 78),(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨Z2041,(R Z5737 u106 106),Z2041,Z2041⟩,⟨Z2817,(R Z6542 u44 44),Z2817,Z2817⟩⟩,⟨⟨Z512,Z3818,(R (R Z7690 u28 28) u44 44),Z512⟩,⟨Z1412,(R (R Z5161 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R Z5998 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2987,Z6696,Z2987,Z2987⟩⟩,⟨⟨Z926,(R (R Z4174 u14 14) u78 78),Z926,Z926⟩,⟨(R u93 Z1581 93),(R Z5294 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z6162,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 Z3097 128),(R Z6987 u28 28),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3385,Z7283,(R u1 Z44 1)⟩,⟨Z1155,Z4543,Z1155,Z1155⟩,⟨Z1854,(R Z5601 u106 106),Z1854,Z1854⟩,⟨(R u113 Z2713 113),Z6434,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z314,Z3652,(R Z7542 u104 104),Z314⟩,⟨(R Z1328 u28 28),(R (R Z5106 u14 14) u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2157 u44 44),Z5784,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2843,(R Z6576 u44 44),Z2843,Z2843⟩⟩,⟨⟨(R Z560 u76 76),Z3861,(R Z7725 u28 28),(R Z560 u76 76)⟩,⟨(R u29 Z1472 29),(R (R Z5184 u14 14) u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2331 45),Z6034,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3017,(R Z6810 u104 104),Z3017,Z3017⟩⟩,⟨⟨Z988,Z4206,Z988,Z988⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5436 u106 106),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2528 49),Z6210,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3183,Z7054,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R (R Z7345 u28 28) u104 104),(R u1 Z91 1)⟩,⟨Z1186,Z4587,Z1186,Z1186⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5646,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2757,Z6470,Z2757,Z2757⟩⟩,⟨⟨Z343,Z3718,(R Z7598 u44 44),Z343⟩,⟨Z1355,(R (R Z5124 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2223,(R Z5848 u106 106),Z2223,Z2223⟩,⟨Z2870,(R Z6612 u104 104),Z2870,Z2870⟩⟩,⟨⟨(R Z745 u16 16),Z3886,(R Z7771 u104 104),(R Z745 u16 16)⟩,⟨(R u93 Z1493 93),Z5224,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R Z6074 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3043,(R (R Z6856 u44 44) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u84 Z1031 84),Z4328,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1712,Z5476,Z1712,Z1712⟩,⟨Z2575,Z6260,Z2575,Z2575⟩,⟨Z3263,(R Z7107 u28 28),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3555,(R Z7490 u28 28),(R u65 Z129 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z4727,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z1973 u104 104),Z5697,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2780,(R (R Z6506 u28 28) u44 44),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z420 1),Z3764,(R (R Z7660 u44 44) u104 104),(R u1 Z420 1)⟩,⟨Z1392,(R (R Z5142 u14 14) u78 78),Z1392,Z1392⟩,⟨Z2274,Z5966,Z2274,Z2274⟩,⟨Z2946,Z6658,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4148 u14 14) u78 78),(R Z7813 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),Z5253,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6120,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3080,Z6913,Z3080,Z3080⟩⟩,⟨⟨(R u93 Z1070 93),Z4408,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1773,Z5522,Z1773,Z1773⟩,⟨(R u113 Z2613 113),Z6366,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R u128 Z3306 128),Z7206,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 Z3311 128),(R Z7219 u104 104),(R u1 Z8 1)⟩,⟨Z1091,Z4422,Z1091,Z1091⟩,⟨(R Z1791 u39 39),Z5530,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2626,(R Z6376 u44 44),Z2626,Z2626⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3570,Z7495,(R (R Z164 u8 8) u20 20)⟩,⟨Z1231,(R (R Z5062 u14 14) u78 78),Z1231,Z1231⟩,⟨(R u103 Z2016 103),Z5714,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2785,(R Z6516 u28 28),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z447 65),Z3773,(R Z7665 u104 104),(R u65 Z447 65)⟩,⟨Z1400,(R (R Z5147 u14 14) u78 78),Z1400,Z1400⟩,⟨(R (R Z2292 u76 76) u106 106),Z5980,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2958,Z6668,Z2958,Z2958⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4156 u14 14) u78 78),(R Z7823 u44 44),(R Z904 u20 20)⟩,⟨(R u29 Z1554 29),Z5268,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),Z6132,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3085 128),(R Z6948 u28 28),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3339,Z7251,(R u65 Z31 65)⟩,⟨Z1140,Z4504,Z1140,Z1140⟩,⟨Z1828,(R Z5570 u106 106),Z1828,Z1828⟩,⟨(R u84 Z2669 84),Z6412,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R Z270 u8 8),Z3620,(R Z7517 u28 28),(R Z270 u8 8)⟩,⟨Z1278,(R (R (R Z5095 u14 14) u78 78) u106 106),Z1278,Z1278⟩,⟨(R (R Z2053 u8 8) u39 39),Z5747,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u103 Z2823 103),Z6552,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z522 12),Z3825,(R (R Z7707 u28 28) u104 104),(R u12 Z522 12)⟩,⟨Z1446,(R (R (R Z5173 u14 14) u78 78) u106 106),Z1446,Z1446⟩,⟨(R u109 Z2319 109),Z6006,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z2996 u106 106),Z6754,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4180 u14 14) u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1592 93),Z5301,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),Z6182,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7011 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,Z7310,(R u65 Z65 65)⟩,⟨Z1165,Z4556,Z1165,Z1165⟩,⟨(R Z1865 u104 104),Z5612,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2734,Z6444,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z328 72),Z3677,(R Z7548 u44 44),(R u72 Z328 72)⟩,⟨Z1336,(R (R Z5112 u14 14) u78 78),Z1336,Z1336⟩,⟨(R Z2162 u44 44),(R Z5800 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2852,Z6586,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z567 12),Z3874,(R (R Z7741 u44 44) u104 104),(R u12 Z567 12)⟩,⟨(R u29 Z1477 29),(R (R Z5189 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),Z6052,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3029,(R (R Z6832 u28 28) u44 44),Z3029,Z3029⟩⟩,⟨⟨(R u84 Z1020 84),Z4220,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u128 Z1650 128),Z5445,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2549 113),Z6222,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3211,Z7085,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,(R Z7363 u44 44),(R u1 Z102 1)⟩,⟨Z1196,Z4608,Z1196,Z1196⟩,⟨Z1937,Z5657,Z1937,Z1937⟩,⟨Z2769,Z6480,Z2769,Z2769⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3735,(R Z7616 u44 44),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1360,(R (R Z5129 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2231,Z5869,Z2231,Z2231⟩,⟨(R u128 Z2884 128),(R Z6624 u104 104),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4131 u14 14) u78 78),(R Z7778 u44 44),(R u80 Z756 80)⟩,⟨(R u93 Z1498 93),Z5232,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2421 109),Z6084,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3048,(R Z6863 u44 44),Z3048,Z3048⟩⟩,⟨⟨(R u84 Z1036 84),Z4336,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1737,Z5494,Z1737,Z1737⟩,⟨(R u49 Z2586 49),Z6278,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R u128 Z3295 128),(R Z7137 u104 104),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3315 128),(R Z7227 u28 28),(R u65 Z19 65)⟩,⟨Z1108,(R Z4442 u106 106),Z1108,Z1108⟩,⟨Z1799,Z5536,Z1799,Z1799⟩,⟨(R Z2651 u20 20),Z6384,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u84 Z183 84),Z3578,Z7503,(R u84 Z183 84)⟩,⟨(R u72 Z1235 72),(R (R Z5067 u14 14) u78 78),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u103 Z2022 103),Z5721,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2792,(R Z6528 u28 28),Z2792,Z2792⟩⟩,⟨⟨(R u12 Z475 12),Z3795,(R Z7670 u44 44),(R u12 Z475 12)⟩,⟨Z1405,(R (R Z5153 u14 14) u78 78),Z1405,Z1405⟩,⟨(R u45 Z2298 45),(R Z5988 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2965,Z6681,Z2965,Z2965⟩⟩,⟨⟨Z908,(R (R Z4165 u14 14) u78 78),Z7835,Z908⟩,⟨(R u29 Z1564 29),Z5275,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2497 49),(R Z6140 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u128 Z3089 128),(R Z6952 u44 44),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3353,(R Z7266 u104 104),(R u1 Z37 1)⟩,⟨Z1145,Z4520,Z1145,Z1145⟩,⟨Z1837,Z5585,Z1837,Z1837⟩,⟨(R u84 Z2673 84),(R Z6420 u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u72 Z277 72),Z3639,Z7525,(R u72 Z277 72)⟩,⟨(R u93 Z1292 93),(R (R Z5099 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z5757,Z2083,Z2083⟩,⟨(R u103 Z2830 103),Z6560,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z551,Z3847,(R (R Z7715 u28 28) u44 44),Z551⟩,⟨(R u84 Z1454 84),(R (R (R Z5177 u14 14) u78 78) u106 106),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2323 109),Z6014,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3000,Z6758,Z3000,Z3000⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4186 u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1604,Z5307,Z1604,Z1604⟩,⟨(R u113 Z2521 113),(R Z6190 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7017 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3467,Z7314,(R u65 Z69 65)⟩,⟨Z1172,Z4574,Z1172,Z1172⟩,⟨(R Z1870 u104 104),Z5616,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2743,Z6456,Z2743,Z2743⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3696,Z7559,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1346,(R (R Z5116 u14 14) u78 78),Z1346,Z1346⟩,⟨(R Z2211 u44 44),Z5813,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2861 u64 64),Z6594,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z3879,(R Z7748 u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1486 93),Z5208,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,(R Z6060 u28 28),Z2382,Z2382⟩,⟨Z3033,(R Z6841 u44 44),Z3033,Z3033⟩⟩,⟨⟨(R u84 Z1024 84),Z4248,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5459,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z6242,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3234 u64 64),Z7089,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3536,(R Z7374 u104 104),(R u65 Z116 65)⟩,⟨Z1200,(R Z4668 u106 106),Z1200,Z1200⟩,⟨Z1956,Z5667,Z1956,Z1956⟩,⟨Z2773,Z6488,Z2773,Z2773⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3756,(R Z7639 u28 28),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1380,(R (R Z5134 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2236,Z5938,Z2236,Z2236⟩,⟨(R u49 Z2908 49),(R Z6636 u44 44),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4136 u14 14) u78 78),(R (R Z7799 u44 44) u104 104),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1502 29),(R Z5240 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6092,Z2435,Z2435⟩,⟨Z3052,(R Z6867 u44 44),Z3052,Z3052⟩⟩,⟨⟨(R u84 Z1040 84),Z4374,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1757,Z5505,Z1757,Z1757⟩,⟨(R u49 Z2590 49),Z6352,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R u128 Z3299 128),(R Z7153 u44 44),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R Z7239 u28 28),(R u65 Z23 65)⟩,⟨Z1117,Z4466,Z1117,Z1117⟩,⟨(R u103 Z1810 103),Z5541,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2659,Z6392,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z221 65),Z3595,Z7507,(R u65 Z221 65)⟩,⟨(R u84 Z1240 84),(R (R Z5071 u14 14) u78 78),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5732 u106 106),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2810 u39 39),(R Z6538 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3803,Z7680,(R (R Z509 u76 76) u106 106)⟩,⟨Z1409,(R (R (R Z5158 u14 14) u78 78) u106 106),Z1409,Z1409⟩,⟨(R u45 Z2305 45),Z5993,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2976,Z6690,Z2976,Z2976⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4170 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1568 29),Z5282,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),Z6150,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3094,(R Z6975 u44 44),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3375,(R Z7273 u44 44),(R u1 Z41 1)⟩,⟨Z1149,Z4538,Z1149,Z1149⟩,⟨Z1848,Z5593,Z1848,Z1848⟩,⟨(R u49 Z2682 49),Z6428,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z292,Z3645,(R (R Z7539 u44 44) u104 104),Z292⟩,⟨Z1315,(R (R Z5103 u14 14) u78 78),Z1315,Z1315⟩,⟨(R u109 Z2128 109),Z5780,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2835,(R Z6572 u104 104),Z2835,Z2835⟩⟩,⟨⟨Z557,Z3858,(R Z7720 u28 28),Z557⟩,⟨(R u29 Z1469 29),(R (R Z5181 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2328 109),Z6022,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3006,Z6794,Z3006,Z3006⟩⟩,⟨⟨(R u84 Z971 84),Z4198,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5312,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2525 49),Z6198,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3180 u64 64),(R Z7042 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3493,(R Z7325 u44 44),Z88⟩,⟨Z1180,Z4579,Z1180,Z1180⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5643,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2750,(R Z6464 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z340,Z3713,(R (R Z7581 u28 28) u44 44),Z340⟩,⟨Z1350,(R (R Z5121 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2217,(R Z5844 u106 106),Z2217,Z2217⟩,⟨(R Z2866 u64 64),(R Z6606 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3883,Z7761,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),Z5217,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),Z6068,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3038,(R Z6849 u44 44),Z3038,Z3038⟩⟩,⟨⟨(R u84 Z1028 84),Z4316,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5470,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6252 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u128 Z3244 128),Z7093,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3545,(R Z7381 u44 44),(R u65 Z126 65)⟩,⟨Z1210,Z4722,Z1210,Z1210⟩,⟨Z1969,Z5678,Z1969,Z1969⟩,⟨Z2777,(R Z6500 u28 28),Z2777,Z2777⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z3761,(R Z7645 u44 44),(R u80 (R u72 Z396 72) 80)⟩,⟨(R Z1385 u28 28),(R (R Z5138 u14 14) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2240,Z5958,Z2240,Z2240⟩,⟨(R u113 Z2933 113),(R Z6648 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4143 u14 14) u78 78),(R Z7804 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1509 29),Z5248,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6106,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z6904,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u29 Z1051 29),Z4384,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1762 u106 106),Z5518,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2604 113),(R Z6360 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R u128 Z3303 128),Z7202,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3328,(R Z7245 u28 28),(R u65 Z27 65)⟩,⟨Z1131,Z4476,Z1131,Z1131⟩,⟨Z1821,Z5550,Z1821,Z1821⟩,⟨(R u84 Z2664 84),Z6404,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z244,Z3616,(R Z7513 u28 28),Z244⟩,⟨(R u84 (R u72 Z1246 72) 84),(R (R Z5090 u14 14) u78 78),(R u84 (R u72 Z1246 72) 84),(R u84 (R u72 Z1246 72) 84)⟩,⟨Z2042,Z5738,Z2042,Z2042⟩,⟨(R u103 Z2819 103),(R Z6544 u44 44),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z513 12),Z3820,(R Z7692 u28 28),(R u12 Z513 12)⟩,⟨Z1440,(R (R Z5162 u14 14) u78 78),Z1440,Z1440⟩,⟨(R u109 Z2315 109),(R Z6000 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2990,(R Z6723 u104 104),Z2990,Z2990⟩⟩,⟨⟨Z927,(R (R Z4175 u14 14) u78 78),Z927,Z927⟩,⟨(R u93 Z1582 93),(R Z5295 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),Z6164,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3098,(R Z6994 u44 44),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3390,Z7285,(R u1 Z45 1)⟩,⟨Z1158,Z4546,Z1158,Z1158⟩,⟨Z1858,Z5602,Z1858,Z1858⟩,⟨(R u113 Z2714 113),Z6436,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3656,(R Z7543 u104 104),(R Z321 u8 8)⟩,⟨(R Z1329 u28 28),(R (R (R Z5108 u14 14) u78 78) u106 106),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R Z2158 u44 44),Z5785,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2844,Z6578,Z2844,Z2844⟩⟩,⟨⟨(R Z561 u76 76),Z3864,(R Z7733 u104 104),(R Z561 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z5185 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),Z6038,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3018,(R Z6811 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u84 Z1016 84),Z4210,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u80 Z1638 80),Z5440,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2529 49),Z6212,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u128 Z3195 128),(R Z7061 u44 44),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,(R (R Z7346 u28 28) u44 44),(R u1 Z92 1)⟩,⟨Z1187,Z4588,Z1187,Z1187⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5647,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2762,Z6472,Z2762,Z2762⟩⟩,⟨⟨(R u103 Z344 103),Z3719,(R (R Z7605 u44 44) u104 104),(R u103 Z344 103)⟩,⟨Z1356,(R (R Z5125 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2224,Z5858,Z2224,Z2224⟩,⟨(R u128 Z2871 128),(R Z6614 u104 104),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4122 u14 14) u78 78),(R Z7773 u104 104),(R Z746 u16 16)⟩,⟨(R u93 Z1494 93),Z5225,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6076 u44 44),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3044,(R Z6857 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u84 Z1032 84),Z4330,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1723,Z5477,Z1723,Z1723⟩,⟨(R u49 Z2576 49),(R Z6262 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u128 Z3291 128),(R Z7110 u104 104),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3559,Z7491,(R u65 Z130 65)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z5058 u14 14) u78 78),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z1974 u104 104),Z5701,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2781,(R (R Z6508 u28 28) u44 44),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),Z3765,(R Z7661 u104 104),(R u65 Z434 65)⟩,⟨Z1393,(R (R Z5143 u14 14) u78 78),Z1393,Z1393⟩,⟨Z2276,Z5968,Z2276,Z2276⟩,⟨Z2949,Z6660,Z2949,Z2949⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4151 u14 14) u78 78),(R Z7818 u44 44),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),Z5258,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u128 Z2473 128),Z6122,(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨Z3081,(R Z6921 u28 28),Z3081,Z3081⟩⟩,⟨⟨(R u93 Z1076 93),Z4410,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1786 u39 39),Z5523,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2614 113),Z6368,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R u128 Z3307 128),(R Z7207 u104 104),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40371 ok40371)
