import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s39642 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 136905775554745) (lf 548869) (lf 548869)) (node (lf 8633859947400709554314) (lf 16107044899) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115941660810297348) (lf 116561118134336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 114358605185036) (lf 1990885) (lf 1990885))) (node (node (lf 11476770955) (lf 3391773) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688749) (lf 1135014320024813612) (lf 62125695688749) (lf 62125695688749)) (node (lf 13758980235) (lf 6715398563727063498796) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 107762072190996) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 954848892909928580) (lf 3375433) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65424633258007) (lf 918844288233209928) (lf 65424633258007) (lf 65424633258007)) (node (lf 132505178579145) (lf 9371864822732938641460) (lf 132505178579145) (lf 132505178579145)) (node (lf 110620845065368920025317422) (lf 107763280150566) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1368227) (lf 3424633) (lf 1368227) (lf 1368227)) (node (lf 4362575925) (lf 100066027552796) (lf 4362575925) (lf 4362575925)) (node (lf 778323) (lf 9372081008709192351820) (lf 778323) (lf 778323)) (node (lf 139104933028083) (lf 129755526299716) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1335443) (lf 139104597410012) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 783715955829489692) (lf 97318390292621) (lf 97318390292621)) (node (lf 47833655336967) (lf 13690847308) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047258181) (lf 82472901722126) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835723) (lf 3162407) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466419) (lf 1135002774548742190) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114897932) (lf 9150503889449974857772) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 135249863294996) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782145159) (lf 3391829) (lf 118209782145159) (lf 118209782145159)) (node (lf 100617327796375) (lf 1117004868713644108) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134419) (lf 1144014369366589494) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946257) (lf 108863462883376) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 125906229436549) (lf 3408255) (lf 125906229436549) (lf 125906229436549)) (node (lf 16980091061) (lf 112161729380396) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 96766150443016) (lf 6241820749) (lf 6241820749)) (node (lf 9298276040563618513108) (lf 134154378182736) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 10000375941) (lf 1148553160883421374) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 954848888547205148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120453701) (lf 123159530176596) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 107761669537806) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593105863866925062) (lf 3391797) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 64325255864357) (lf 1116999922052169780) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132620) (lf 8855337970971087274030) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016382146554406048989228) (lf 107762206408726) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1279055281468375052) (lf 3318163) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 8120639543) (lf 138551552344142) (lf 8120639543) (lf 8120639543)) (node (lf 134704470204565) (lf 9371864829330008408128) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074449) (lf 134152230699056) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11208532105) (lf 12080930868) (lf 11208532105) (lf 11208532105)) (node (lf 12953575599) (lf 117659421818926) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 129751499767816) (lf 1826911) (lf 1826911)) (node (lf 113038991888536552793096246) (lf 134156257230956) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221927) (lf 819749701120606252) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035271) (lf 139654083887216) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 134149948997646) (lf 15638257831) (lf 15638257831))) (node (node (lf 1946329107) (lf 3408193) (lf 1946329107) (lf 1946329107)) (node (lf 103915996881045) (lf 1135007172595253302) (lf 103915996881045) (lf 103915996881045)) (node (lf 100949364644899552838074382) (lf 7379562419573154644020) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127393965) (lf 9002803831672416895012) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 157236471513110) (lf 3244397) (lf 157236471513110) (lf 157236471513110)) (node (lf 1116998273120780468) (lf 1117015863829921888) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 103367511432038389123694614) (lf 1135019264605536332) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662547) (lf 134152767569976) (lf 16443662547) (lf 16443662547))) (node (node (lf 15637815433) (lf 13691543628) (lf 15637815433) (lf 15637815433)) (node (lf 12953559217) (lf 138550545711156) (lf 12953559217) (lf 12953559217)) (node (lf 1585320401457348688) (lf 82472767504396) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 135805189939383)))) (node (node (node (node (lf 1106053) (lf 1121531563521933496) (lf 1106053) (lf 1106053)) (node (lf 59926403964965) (lf 16644333688) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713432342661) (lf 136352327729216) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 127552744914956) (lf 1990887) (lf 1990887))) (node (node (lf 909820592747806859) (lf 3522845) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1369155862660497452) (lf 819750800632234030) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 44535388921925) (lf 9297942734051098345516) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257865) (lf 108861583835156) (lf 15638257865) (lf 15638257865))) (node (node (lf 954862087519248516) (lf 3457357) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 93696104730989123407855638) (lf 1080973874818842696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 131955422757064) (lf 9372080995515052818484) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192058031) (lf 114360350015526) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29140078338053) (lf 3539321) (lf 29140078338053) (lf 29140078338053)) (node (lf 4094074925) (lf 10469621788) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 1144031961552699470) (lf 1827037) (lf 1827037)) (node (lf 139104664576181) (lf 8707800060372300988486) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2483101701) (lf 1139544861982818492) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 819744752848519196) (lf 130303739125901) (lf 130303739125901)) (node (lf 98531217821732469624815622) (lf 131955086458956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 6493992582353198022670) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552966797) (lf 3326247) (lf 112711552966797) (lf 112711552966797)) (node (lf 92487031301390908245950482) (lf 819754099167117364) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130305886871749) (lf 9372026947921477763116) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 91269531746326) (lf 16040943819) (lf 16040943819))) (node (node (lf 963870385950048390) (lf 3359063) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 1144026466477916236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135158341) (lf 900825483825446976) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856716849) (lf 8781587024572645507120) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10847144907794593103878) (lf 3539327) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1564735) (lf 123156845821996) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 101164197019656) (lf 6241755165) (lf 6241755165)) (node (lf 9298262528114529304756) (lf 8781695128555888640080) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349391) (lf 1116982328255512604) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535120453641) (lf 139652204838996) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 108861181181966) (lf 7986815079) (lf 7986815079))) (node (node (lf 11678113930) (lf 3359031) (lf 11678113930) (lf 11678113930)) (node (lf 93091568025198314593337380) (lf 1144013269854871604) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535523139599) (lf 9298077843139431333934) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104127639757) (lf 114359276273686) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10478164998020038557708) (lf 3473761) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8120705081) (lf 1117009266760155220) (lf 8120705081) (lf 8120705081)) (node (lf 1098995421161226388) (lf 7822338331533634011208) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507057660081) (lf 107764488110136) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15637815463) (lf 12215148598) (lf 15637815463) (lf 15637815463)) (node (lf 17114325167) (lf 138550143057966) (lf 17114325167) (lf 17114325167)) (node (lf 794719) (lf 127552476479496) (lf 794719) (lf 794719)) (node (lf 140204444672231) (lf 1998964) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 13355835527) (lf 3178765) (lf 13355835527) (lf 13355835527)) (node (lf 105015105872015) (lf 900827139401121836) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912455598217) (lf 7379508363183486566428) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781959) (lf 82473304375316) (lf 16577781959) (lf 16577781959))) (node (node (lf 5704491029) (lf 3522881) (lf 5704491029) (lf 5704491029)) (node (lf 9002857885867424759956) (lf 918839882200670272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62127843434573) (lf 7527172400960118521908) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368015970476) (lf 8560172045895129923620) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1573020) (lf 3408241) (lf 1573020) (lf 1573020)) (node (lf 516147) (lf 1135039058432458864) (lf 516147) (lf 516147)) (node (lf 135804653068487) (lf 9150539935839179931724) (lf 135804653068487) (lf 135804653068487)) (node (lf 16309182643) (lf 114362363281476) (lf 16309182643) (lf 16309182643))) (node (node (lf 1044931881714614408) (lf 639043) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 581699) (lf 112162400469046) (lf 581699) (lf 581699)) (node (lf 193520556818512) (lf 91268860657676) (lf 193520556818512) (lf 193520556818512)) (lf 9150697582724241866934)))) (node (node (node (node (lf 1597573) (lf 136905574121656) (lf 1597573) (lf 1597573)) (node (lf 59926672416781) (lf 16912449603) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172896167502018) (lf 13422411848) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 6124985643284297842702) (lf 1925315) (lf 1925315))) (node (node (lf 24740957888517) (lf 3473695) (lf 24740957888517) (lf 24740957888517)) (node (lf 12953460911) (lf 918829992434565166) (lf 12953460911) (lf 12953460911)) (node (lf 44535388872717) (lf 8855247897879028072492) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 114359142055956) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 188423) (lf 3408207) (lf 188423) (lf 188423)) (node (lf 101717107957927) (lf 1144024264971190339) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839167571) (lf 9371846809433940754486) (lf 5839167571) (lf 5839167571)) (node (lf 1144046262788374758) (lf 135251071254566) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10773348927598900822020) (lf 3391869) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8389107757) (lf 136349911810076) (lf 8389107757) (lf 8389107757)) (node (lf 1827019) (lf 9298239993616737894484) (lf 1827019) (lf 1827019)) (node (lf 139104933028021) (lf 130855172161606) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 4630618117) (lf 1720444884026638398) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 864776894858919964) (lf 130304007577741) (lf 130304007577741)) (node (lf 127007083520135) (lf 14227767374) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443580645) (lf 7231916388498450808846) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828892453707914) (lf 3359023) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12282388627) (lf 918833285130903604) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323589) (lf 8855256906177794457646) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 8560081966206000955414) (lf 1941613) (lf 1941613))) (node (node (lf 3825393673) (lf 3490135) (lf 3825393673) (lf 3825393673)) (node (lf 9076653869361651826838) (lf 117658683621454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262509879316) (lf 8855337980866691924032) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129454063665) (lf 130853695766576) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15503581351) (lf 13087506460) (lf 15503581351) (lf 15503581351)) (node (lf 8523358271) (lf 139649520484396) (lf 8523358271) (lf 8523358271)) (node (lf 16980386013) (lf 7674737322161552801800) (lf 16980386013) (lf 16980386013)) (node (lf 69827109511271) (lf 130855843250256) (lf 69827109511271) (lf 69827109511271)))) (node (node (node (lf 1543626759) (lf 3318163) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060943) (lf 1135014318951071772) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259970569) (lf 138552827412566) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 114358739402766) (lf 7449927751) (lf 7449927751))) (node (node (lf 10134659219) (lf 3178809) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025331) (lf 900827140072210486) (lf 134702591025331) (lf 134702591025331)) (node (lf 43435743043599) (lf 9150539919346505515054) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057823949) (lf 135249997512726) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12684861581) (lf 3195235) (lf 12684861581) (lf 12684861581)) (node (lf 136901614297269) (lf 1135023667417153620) (lf 136901614297269) (lf 136901614297269)) (node (lf 65426781003847) (lf 9371900862525073948744) (lf 65426781003847) (lf 65426781003847)) (node (lf 8892402629997261095088) (lf 8560226100085774745656) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416589989) (lf 12886237248) (lf 12416589989) (lf 12416589989)) (node (lf 11806208975238779568176) (lf 109963242962996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8523604047) (lf 6789068428839538032652) (lf 8523604047) (lf 8523604047)) (node (lf 136905775440055) (lf 135255500439656) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 1122313) (lf 3162383) (lf 1122313) (lf 1122313)) (node (lf 7010555477762724118670) (lf 954857689941966892) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560226109437932765320) (lf 9297969746852769595420) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642343) (lf 8707655917696434176020) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 99516339626131) (lf 3227973) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 1080969471201927232) (lf 1499191) (lf 1499191)) (node (lf 53331750395977) (lf 8265042163909842763828) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574827) (lf 135250937036836) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1835200) (lf 3277173) (lf 1835200) (lf 1835200)) (node (lf 1564861) (lf 1135043458626453624) (lf 1564861) (lf 1564861)) (node (lf 1108007568553951430) (lf 9150548943038434689100) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 64329148440629) (lf 114362363281476) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1400875) (lf 14228676692) (lf 1400875) (lf 1400875)) (node (lf 1630403) (lf 123157516910646) (lf 1630403) (lf 1630403)) (node (lf 123709958095056) (lf 101164465455116) (lf 123709958095056) (lf 123709958095056)) (lf 66528440393833)))) (node (node (node (node (lf 1597575) (lf 1711436585662906428) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651596) (lf 17046683715) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670172895966150788) (lf 131954818023496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 81373390077966) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887652997285959254020) (lf 3195173) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16174686381) (lf 1008901984982138926) (lf 16174686381) (lf 16174686381)) (node (lf 100344237589254090412032012) (lf 900814488709169196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712081641) (lf 1212436) (lf 16712081641) (lf 16712081641))) (node (node (lf 3691175955) (lf 3244369) (lf 3691175955) (lf 3691175955)) (node (lf 135802505339063) (lf 954875276826345539) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430150867) (lf 9150503894947532996662) (lf 14430150867) (lf 14430150867)) (node (lf 1144046262788341934) (lf 101166881374256) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12148056197) (lf 3506557) (lf 12148056197) (lf 12148056197)) (node (lf 12953559197) (lf 98967589650476) (lf 12953559197) (lf 12953559197)) (node (lf 6510321749) (lf 82472499068936) (lf 6510321749) (lf 6510321749)) (node (lf 139104664461525) (lf 135253218738246) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 9463472261) (lf 140204243271902) (lf 9463472261) (lf 9463472261)) (node (lf 6936768500368374268044) (lf 918841536836894748) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035937878814244998) (lf 16643981390) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676933) (lf 7674674275065304383502) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154239499) (lf 3522863) (lf 3154239499) (lf 3154239499)) (node (lf 1482805) (lf 1008905283517022260) (lf 1482805) (lf 1482805)) (node (lf 130305886822541) (lf 7527136368864564609070) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 101165136543766) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 153935386165268) (lf 3440987) (lf 153935386165268) (lf 153935386165268)) (node (lf 3825655861) (lf 136347495546947) (lf 3825655861) (lf 3825655861)) (node (lf 117112149942421) (lf 7896125303430559924288) (lf 117112149942421) (lf 117112149942421)) (node (lf 13577312605488242360368) (lf 8781695110963702595632) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 127005875364007) (lf 11677319203) (lf 127005875364007) (lf 127005875364007)) (node (lf 516143) (lf 109962840309806) (lf 516143) (lf 516143)) (node (lf 14832803997) (lf 8560226073697495678984) (lf 14832803997) (lf 14832803997)) (node (lf 69826975260759) (lf 130857453863016) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4764917767) (lf 3449251) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122169894) (lf 783720904101576748) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12101532530700077006856) (lf 138553498501216) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 6912794663) (lf 135249460641806) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161207443) (lf 3506491) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 954863187500105782) (lf 103916265447573) (lf 103916265447573)) (node (lf 100948774286038799349235726) (lf 9298276001523035996206) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057627309) (lf 130851950936086) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 4228046863) (lf 3178857) (lf 4228046863) (lf 4228046863)) (node (lf 12953526453) (lf 1117010366271782998) (lf 12953526453) (lf 12953526453)) (node (lf 12617996332616565440534) (lf 9371954905720602493000) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986913395) (lf 1507384) (lf 7986913395) (lf 7986913395))) (node (node (lf 15637880997) (lf 13423108168) (lf 15637880997) (lf 15637880997)) (node (lf 1441187618913452080) (lf 117659824472116) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 17114603743) (lf 81373255860236) (lf 17114603743) (lf 17114603743)) (node (lf 135805995245751) (lf 134156391448686) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 109960357789828) (lf 3408153) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781505959783715618958) (lf 1116987276527599660) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663051) (lf 8855392004271011168284) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004680) (lf 7674674278363839266836) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 117108525670533) (lf 3211591) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508519) (lf 1135012667535679552) (lf 65424767508519) (lf 65424767508519)) (node (lf 12396644407632502292552) (lf 7896125296833490157620) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 69826438324303) (lf 96768163708966) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 319523) (lf 3277175) (lf 319523) (lf 319523)) (node (lf 1564843) (lf 1144052856904466556) (lf 1564843) (lf 1564843)) (node (lf 1108007568553853078) (lf 9298239989218691383372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329300533) (lf 134153572876356) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11611234443) (lf 14362894422) (lf 11611234443) (lf 11611234443)) (node (lf 46734412161093) (lf 139650191573046) (lf 46734412161093) (lf 46734412161093)) (node (lf 843843) (lf 108861046964236) (lf 843843) (lf 843843)) (lf 1693419988264583224))))) (node (node (node (node (node (lf 548871) (lf 136905775456441) (lf 548871) (lf 548871)) (node (lf 1417261) (lf 16107462768) (lf 1417261) (lf 1417261)) (node (lf 97926681115943859833552900) (lf 117660629778496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 127552744914956) (lf 1876163) (lf 1876163))) (node (node (lf 13624254603) (lf 3440925) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446959) (lf 1144008874291871788) (lf 62126769446959) (lf 62126769446959)) (node (lf 15772246155) (lf 7527055302971760164908) (lf 15772246155) (lf 15772246155)) (node (lf 16175145191) (lf 8560172037099036901396) (lf 16175145191) (lf 16175145191))) (node (node (lf 954862087519248530) (lf 3457353) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 65424633159703) (lf 109956397858883) (lf 65424633159703) (lf 65424633159703)) (node (lf 132506252353741) (lf 1144013269854961716) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735787) (lf 108862791794726) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1400995) (lf 3449251) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 105563585773596) (lf 4362575917) (lf 4362575917)) (node (lf 778315) (lf 1080980466318344270) (lf 778315) (lf 778315)) (node (lf 136905641320661) (lf 130855037943876) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1597587) (lf 139104597409980) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 878297595318222876) (lf 130304007577771) (lf 130304007577771)) (node (lf 56630687948871) (lf 116561923440716) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047258149) (lf 8559964868217642598414) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049477) (lf 3211559) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 1135014320159031342) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082885) (lf 9371864818334892130348) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 90170020102166) (lf 16040960235) (lf 16040960235))) (node (node (lf 100065692762246) (lf 3424597) (lf 100065692762246) (lf 100065692762246)) (node (lf 135801968418967) (lf 1117004865827602499) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309182611) (lf 8265105215404137693238) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946225) (lf 114361021104176) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8412526040113556504708) (lf 3441023) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12684992669) (lf 11543363628) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 7231952413996934955016) (lf 8389369941) (lf 8389369941)) (node (lf 9298276040563618513076) (lf 135253889826896) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 11074117765) (lf 3162371) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 954870333855924252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259987013) (lf 131955623329876) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 107761669537806) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95667109314694) (lf 3424565) (lf 95667109314694) (lf 95667109314694)) (node (lf 64325255864341) (lf 1135006073083625524) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854107422429315212) (lf 918829986730311726) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091627) (lf 108861718052886) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1279072873654419468) (lf 3375457) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4362543157) (lf 139646433083459) (lf 4362543157) (lf 4362543157)) (node (lf 1098999269653364932) (lf 1144019866924728384) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507191877809) (lf 7674728341350577111096) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 15637733541) (lf 12080144436) (lf 15637733541) (lf 15637733541)) (node (lf 17114341567) (lf 123156980039726) (lf 17114341567) (lf 17114341567)) (node (lf 6510338135) (lf 130851011411976) (lf 6510338135) (lf 6510338135)) (node (lf 140204444672243) (lf 1933420) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 13355786375) (lf 3211529) (lf 13355786375) (lf 13355786375)) (node (lf 105015240155279) (lf 878301994438541356) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455614601) (lf 138555109113976) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 6124994653782087483412) (lf 16577847527) (lf 16577847527))) (node (node (lf 29139004465171) (lf 3440961) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 1135014320695902262) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712209) (lf 7527136372163099492404) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167116) (lf 96768029491236) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 157236471513102) (lf 3211631) (lf 157236471513102) (lf 157236471513102)) (node (lf 516157) (lf 1135030262339436640) (lf 516157) (lf 516157)) (node (lf 135804116164807) (lf 1144026463994495052) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662515) (lf 7674737355146901635140) (lf 16443662515) (lf 16443662515))) (node (node (lf 15637880969) (lf 13690830915) (lf 15637880969) (lf 15637880969)) (node (lf 12953526449) (lf 139650057355316) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457348688) (lf 90169349013516) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9372063017957968363734)))) (node (node (node (node (lf 1138821) (lf 136905708437688) (lf 1138821) (lf 1138821)) (node (lf 59926403964941) (lf 16643981379) (lf 59926403964941) (lf 59926403964941)) (node (lf 125908377215173) (lf 138551351017536) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 129751768203276) (lf 1892547) (lf 1892547))) (node (node (lf 1155085) (lf 3359007) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 864786790463569966) (lf 11879702701) (lf 11879702701)) (node (lf 44535388921869) (lf 9371729710346070769708) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803301) (lf 108861583835156) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1237015) (lf 3490125) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 1117002671837872200) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 131956429430988) (lf 9150449851752004452406) (lf 131956429430988) (lf 131956429430988)) (node (lf 140203907735727) (lf 127554489745446) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 55528894341157) (lf 3187075) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094074909) (lf 116558702215196) (lf 4094074909) (lf 4094074909)) (node (lf 1810643) (lf 1117024657037197390) (lf 1810643) (lf 1810643)) (node (lf 134706483601589) (lf 114362497499206) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630585349) (lf 2089087) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511141) (lf 819740898585133084) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821735768159698950) (lf 136353133035596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564517) (lf 6789149494732342476814) (lf 7852564517) (lf 7852564517))) (node (node (lf 774704907278172292) (lf 3309867) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282405043) (lf 864790095440904244) (lf 12282405043) (lf 12282405043)) (node (lf 112713566560397) (lf 9372080991117006307372) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 91269531746326) (lf 16040943787) (lf 16040943787))) (node (node (lf 117659959222406) (lf 3408215) (lf 117659959222406) (lf 117659959222406)) (node (lf 9076653869361651925158) (lf 1144026463994478659) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 7822320312737077985344) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695761) (lf 114361021104176) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10847144912192639614982) (lf 100066497421366) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592311) (lf 131952938975276) (lf 4362592311) (lf 4362592311)) (node (lf 8389369885) (lf 7674728314962298044424) (lf 8389369885) (lf 8389369885)) (node (lf 9298276040562678857908) (lf 127557308317776) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 13221798021) (lf 3227907) (lf 13221798021) (lf 13221798021)) (node (lf 26941189316623) (lf 1116978477548462108) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259986953) (lf 123159664394326) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 114358739402766) (lf 7047274567) (lf 7047274567))) (node (node (lf 11678113926) (lf 3408183) (lf 11678113926) (lf 11678113926)) (node (lf 93091568025198314593337364) (lf 1144021519816441908) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 61028331806791) (lf 9371864819434403758126) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127639725) (lf 127553416003606) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10537312397) (lf 3490145) (lf 10537312397) (lf 10537312397)) (node (lf 11511308769138242404404) (lf 1117009263874179139) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9003002017000365523092) (lf 963880277192065096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132506789224625) (lf 108863999754296) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12416508041) (lf 12214362166) (lf 12416508041) (lf 12416508041)) (node (lf 1144019871287656622) (lf 139649654702126) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6376054863) (lf 130851011411976) (lf 6376054863) (lf 6376054863)) (node (lf 140204444672215) (lf 2015350) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 11208417415) (lf 3195149) (lf 11208417415) (lf 11208417415)) (node (lf 131404458746023) (lf 918828887084392492) (lf 131404458746023) (lf 131404458746023)) (node (lf 128106595131529) (lf 7527082315773431414812) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 9002749779680795328532) (lf 16577781927) (lf 16577781927))) (node (node (lf 5704687637) (lf 3547567) (lf 5704687637) (lf 5704687637)) (node (lf 9002839869819446395028) (lf 105558351306816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750412361) (lf 900818886755680308) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298226494919463764140) (lf 108862657576996) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1835164) (lf 3457393) (lf 1835164) (lf 1835164)) (node (lf 516139) (lf 1135039060579942512) (lf 516139) (lf 516139)) (node (lf 122609976533143) (lf 9298113888429124780108) (lf 122609976533143) (lf 122609976533143)) (node (lf 1108019665060905138) (lf 8560226106682844512324) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1044936279761125512) (lf 1597518) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 614467) (lf 12214452278) (lf 614467) (lf 614467)) (node (lf 193520556802128) (lf 96766418878476) (lf 193520556802128) (lf 193520556802128)) (lf 9372063017957162926262)))) (node (node (node (node (lf 1138823) (lf 2072701) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 16913031292) (lf 59926403915789) (lf 59926403915789)) (node (lf 7822338331541218279556) (lf 116561655005256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 6789068429939049660430) (lf 1925283) (lf 1925283))) (node (node (lf 42333143932933) (lf 3490079) (lf 42333143932933) (lf 42333143932933)) (node (lf 16174686383) (lf 918829986596020270) (lf 16174686383) (lf 16174686383)) (node (lf 59928820162573) (lf 9297969755648862617644) (lf 59928820162573) (lf 59928820162573)) (node (lf 16712016101) (lf 129752305074196) (lf 16712016101) (lf 16712016101))) (node (node (lf 450583) (lf 3457359) (lf 450583) (lf 450583)) (node (lf 101717107957911) (lf 1144024269602144328) (lf 101717107957911) (lf 101717107957911)) (node (lf 7718232147) (lf 918834384776822838) (lf 7718232147) (lf 7718232147)) (node (lf 9372026984762366017710) (lf 1359910) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12148121765) (lf 3416479) (lf 12148121765) (lf 12148121765)) (node (lf 8389107741) (lf 138548935098396) (lf 8389107741) (lf 8389107741)) (node (lf 1728715) (lf 9372026969911710318676) (lf 1728715) (lf 1728715)) (node (lf 136905641205973) (lf 134153707094086) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 2483200005) (lf 14093884494345342271550) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884133) (lf 900805692213452828) (lf 130304812884133) (lf 130304812884133)) (node (lf 127008023044231) (lf 14362001486) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241477) (lf 96766553096206) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980775231620) (lf 3408175) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308953267) (lf 918841538447507508) (lf 16308953267) (lf 16308953267)) (node (lf 114912724033677) (lf 9150404811357684154414) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478765) (lf 96767089967126) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3825377289) (lf 3539287) (lf 3825377289) (lf 3825377289)) (node (lf 9076653868811560468630) (lf 117653516173379) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308434414017740820) (lf 9371846814931498893376) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13577312605488510992432) (lf 135251742343216) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12282290311) (lf 11544059948) (lf 12282290311) (lf 12282290311)) (node (lf 4228309039) (lf 98967723868206) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 108860778528776) (lf 15101304989) (lf 15101304989)) (node (lf 69827109511255) (lf 134154378182736) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 2617368583) (lf 3326211) (lf 2617368583) (lf 2617368583)) (node (lf 25841409253391) (lf 1144003926019784732) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874249) (lf 139652339056726) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 127552879132686) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013707411) (lf 3211577) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 918834390481076278) (lf 99517816152213) (lf 99517816152213)) (node (lf 61028197556239) (lf 9298113871936450363438) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057823917) (lf 1228822) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14832345229) (lf 3260771) (lf 14832345229) (lf 14832345229)) (node (lf 12953526455) (lf 1144030864524427348) (lf 12953526455) (lf 12953526455)) (node (lf 65426781003799) (lf 8855401035659521736776) (lf 65426781003799) (lf 65426781003799)) (node (lf 1085498367919390896) (lf 114361557975096) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11879620745) (lf 12885450816) (lf 11879620745) (lf 11879620745)) (node (lf 1441187619047702584) (lf 112162266251316) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778319) (lf 7231790286609372577804) (lf 778319) (lf 778319)) (node (lf 136905775308983) (lf 130857722298476) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1188989884648439812) (lf 3244303) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8781505959783715651750) (lf 1008900885470511148) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044945627757707400) (lf 7822320292945868685340) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642313) (lf 8781442893991406600212) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117108525670547) (lf 3293509) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772796967) (lf 1116998271643877440) (lf 31339772796967) (lf 31339772796967)) (node (lf 62127843418185) (lf 9298059832039456702516) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574799) (lf 1343524) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 15033958556) (lf 3309941) (lf 15033958556) (lf 15033958556)) (node (lf 1548467) (lf 1144050655733727352) (lf 1548467) (lf 1548467)) (node (lf 999917328870719638) (lf 9298122895628379537484) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727597867093) (lf 127556503011396) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154485291) (lf 14362001443) (lf 3154485291) (lf 3154485291)) (node (lf 1663171) (lf 131953610063926) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 7674728317161321299980) (lf 843877) (lf 843877)) (lf 66528440393785)))) (node (node (node (node (lf 1204363) (lf 1711436585126035516) (lf 1204363) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 17047249022) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1630279) (lf 136352864600136) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 8559955861018387841038) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270128132100) (lf 3227941) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 132504104607917) (lf 1116988376039227438) (lf 132504104607917) (lf 132504104607917)) (node (lf 100344827885064449117683724) (lf 7822320301741961707564) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175145161) (lf 127553281785876) (lf 16175145161) (lf 16175145161))) (node (node (lf 3691175943) (lf 3277139) (lf 3691175943) (lf 3691175943)) (node (lf 101717107859607) (lf 954875284275494988) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309199059) (lf 9298077847537477845046) (lf 16309199059) (lf 16309199059)) (node (lf 1144045712696983726) (lf 107763951239216) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15369412773) (lf 3539325) (lf 15369412773) (lf 15369412773)) (node (lf 16980123837) (lf 100067101294636) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 90169080578056) (lf 6510321741) (lf 6510321741)) (node (lf 139104664461493) (lf 127557308317776) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 10000343173) (lf 140204243271870) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486564) (lf 85767142006812) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8486466154191170060422) (lf 16912449614) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 101164599672846) (lf 15906676901) (lf 15906676901))) (node (node (lf 5301723147) (lf 3211569) (lf 5301723147) (lf 5301723147)) (node (lf 64324987412517) (lf 1080962877555081268) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898132676) (lf 9371810776238875213870) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 8560117995003019984918) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 153935386165256) (lf 3473755) (lf 153935386165256) (lf 153935386165256)) (node (lf 66524279136309) (lf 136352529055822) (lf 66524279136309) (lf 66524279136309)) (node (lf 134704470319253) (lf 8855355995265201438784) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507192107241) (lf 127555160834096) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8486322024707295297670) (lf 11678277678) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523341871) (lf 112161863598126) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 8707800026287440527368) (lf 16980353229) (lf 16980353229)) (node (lf 69826975162455) (lf 135255500439656) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122169870) (lf 878297596391964716) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455614661) (lf 139653010145376) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 1163278) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161436819) (lf 3522875) (lf 14161436819) (lf 14161436819)) (node (lf 134702859493557) (lf 954863182198366262) (lf 134702859493557) (lf 134702859493557)) (node (lf 100949364581849158054887438) (lf 9372062977818008420398) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104127590605) (lf 6789149506826970382372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 6375530511) (lf 3211625) (lf 6375530511) (lf 6375530511)) (node (lf 136902151184565) (lf 1117010363385823299) (lf 136902151184565) (lf 136902151184565)) (node (lf 12618104422856248672278) (lf 9372026963314640552008) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852679219) (lf 127555697705016) (lf 7852679219) (lf 7852679219))) (node (node (lf 15637717129) (lf 13422362691) (lf 15637717129) (lf 15637717129)) (node (lf 12953575609) (lf 123157382692916) (lf 12953575609) (lf 12953575609)) (node (lf 17114587351) (lf 6789077436038792790028) (lf 17114587351) (lf 17114587351)) (node (lf 140204310323415) (lf 135255903092846) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1006739467) (lf 3424537) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 1116987273641484332) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302231115) (lf 9150539909450900865052) (lf 5302231115) (lf 5302231115)) (node (lf 13282196226605860044872) (lf 101165002326036) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 117110136348821) (lf 3227975) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424767508503) (lf 1144019869408149568) (lf 65424767508503) (lf 65424767508503)) (node (lf 12396716465226540220488) (lf 8855355988668131672116) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 69826438324271) (lf 96768163708966) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 352291) (lf 3342711) (lf 352291) (lf 352291)) (node (lf 1466539) (lf 94568469331996) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 9372026965513663807564) (lf 778333) (lf 778333)) (node (lf 68727329169461) (lf 135253084520516) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15772000427) (lf 15033720928) (lf 15772000427) (lf 15772000427)) (node (lf 55531042086981) (lf 109964048269376) (lf 55531042086981) (lf 55531042086981)) (node (lf 106994141370981130044981282) (lf 114358605185036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1693419988264484920))))) (node (node (node (node (node (lf 548875) (lf 136905641238713) (lf 548875) (lf 548875)) (node (lf 26941055131685) (lf 16107044931) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111747322053) (lf 123158187999296) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 129751768203276) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3473693) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446957) (lf 1144021519279570988) (lf 62126769446957) (lf 62126769446957)) (node (lf 1053954476615417994) (lf 7822203208151649861676) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136904835915977) (lf 9002893894868871446548) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 954862087049461892) (lf 3375437) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93694038668630720082395158) (lf 954873085252239432) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132506252353737) (lf 9298239976024551850036) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090799) (lf 114360350015526) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1466531) (lf 3473785) (lf 1466531) (lf 1466531)) (node (lf 4362575901) (lf 109961632350236) (lf 4362575901) (lf 4362575901)) (node (lf 680011) (lf 1135023662652096590) (lf 680011) (lf 680011)) (node (lf 136905641320629) (lf 114362497499206) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 7158066364012550996100) (lf 139104597278908) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 810737553593761820) (lf 95119232770189) (lf 95119232770189)) (node (lf 47834057990151) (lf 117661435084876) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852630117) (lf 8781325797102559870990) (lf 7852630117) (lf 7852630117))) (node (node (lf 112710479093893) (lf 3227943) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557187603) (lf 1144009973803499566) (lf 3557187603) (lf 3557187603)) (node (lf 130306155323595) (lf 9298113870836938735660) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 90170020102166) (lf 15906726091) (lf 15906726091))) (node (node (lf 117657878806662) (lf 3490133) (lf 117657878806662) (lf 117657878806662)) (node (lf 135802505322647) (lf 1135019264605519939) (lf 135802505322647) (lf 135802505322647)) (node (lf 8929188018558074372242) (lf 9371954895824997842998) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856913489) (lf 8560226095687728234544) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1368103) (lf 3473791) (lf 1368103) (lf 1368103)) (node (lf 16980091053) (lf 116559775957036) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 7674674271766769500168) (lf 6241820701) (lf 6241820701)) (node (lf 9298276040563618382004) (lf 1704016) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 963856087936163868) (lf 1433647) (lf 1433647)) (node (lf 40136939708425) (lf 136353669906516) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 108861181181966) (lf 1892455) (lf 1892455))) (node (node (lf 9597698182) (lf 3506485) (lf 9597698182) (lf 9597698182)) (node (lf 64324987297813) (lf 1135014320561684532) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898083468) (lf 8855355985369596788782) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873101) (lf 108861718052886) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1279072875734867988) (lf 3408225) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 66524816023605) (lf 139651063988302) (lf 66524816023605) (lf 66524816023605)) (node (lf 990909030104334484) (lf 9372026958916594040896) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507057856721) (lf 107764488110136) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416589991) (lf 13087703092) (lf 12416589991) (lf 12416589991)) (node (lf 12819292335) (lf 131953073193006) (lf 12819292335) (lf 12819292335)) (node (lf 6510338127) (lf 135249057988616) (lf 6510338127) (lf 6510338127)) (node (lf 136905775538391) (lf 1949806) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 10134610055) (lf 3293449) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221903) (lf 864785697394393132) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147913) (lf 139654620758136) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 6493929535256949604372) (lf 16040911047) (lf 16040911047))) (node (node (lf 1946329093) (lf 3473729) (lf 1946329093) (lf 1946329093)) (node (lf 6936804533563976614036) (lf 1144014371850010678) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535523156041) (lf 9150449850652492824628) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368016167084) (lf 101166076067876) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1288081174635397134) (lf 3285391) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 499763) (lf 1144037461594194016) (lf 499763) (lf 499763)) (node (lf 118211661586583) (lf 7896161338824648720460) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880275) (lf 108864805060676) (lf 16577880275) (lf 16577880275))) (node (node (lf 828759099600830600) (lf 13691805772) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 869299194305118384) (lf 105565330604086) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 193520556818524) (lf 9002749775282748817420) (lf 193520556818524) (lf 193520556818524)) (lf 9372063017957968363702)))) (node (node (node (node (lf 1204357) (lf 1121531563521933496) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 16644595832) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377247941) (lf 139650862661696) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 134149814779916) (lf 1892515) (lf 1892515))) (node (node (lf 24740957888523) (lf 3408159) (lf 24740957888523) (lf 24740957888523)) (node (lf 106114751783085) (lf 900815587818102830) (lf 106114751783085) (lf 106114751783085)) (node (lf 42336231399437) (lf 7379508371979579588652) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388489) (lf 114359142055956) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 188435) (lf 3539277) (lf 188435) (lf 188435)) (node (lf 93696104730989123407757334) (lf 1135017065582231619) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 131956429430984) (lf 7896107283534492270646) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203773485231) (lf 129753513033766) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10773348927599370608674) (lf 3219847) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8389107765) (lf 117658213859356) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 1144050653250650190) (lf 1810635) (lf 1810635)) (node (lf 139104933028069) (lf 127556637229126) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 1409392645) (lf 1720444884563640414) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511117) (lf 878301993364799516) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023060679) (lf 138552156323916) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 91268994875406) (lf 6778560549) (lf 6778560549))) (node (node (lf 918820095354028164) (lf 3391789) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12148170899) (lf 900827139937992756) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871693) (lf 7527082325669036064814) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 6789194535126662774806) (lf 15772246187) (lf 15772246187))) (node (node (lf 1543675913) (lf 3424599) (lf 1543675913) (lf 1543675913)) (node (lf 9076653869361651925142) (lf 1144026468625399884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262509879364) (lf 7896107289032050409536) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129722695729) (lf 127555160834096) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282355879) (lf 10940022812) (lf 12282355879) (lf 12282355879)) (node (lf 4362592303) (lf 136350985551916) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 107761266884616) (lf 15101305045) (lf 15101305045)) (node (lf 2023543) (lf 8781713142954398154832) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1105927) (lf 3260675) (lf 1105927) (lf 1105927)) (node (lf 61026184060967) (lf 1116999920441557020) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874309) (lf 131955757547606) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 8707800029585975410702) (lf 7047274535) (lf 7047274535))) (node (node (lf 1543675923) (lf 3424567) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593222676) (lf 864791194952532022) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535523106831) (lf 1116988373153202222) (lf 44535523106831) (lf 44535523106831)) (node (lf 130307900154029) (lf 129752439291926) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12684861589) (lf 3514795) (lf 12684861589) (lf 12684861589)) (node (lf 106115288719541) (lf 1117009268907638868) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269653250196) (lf 1080973869248528456) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1085498367919587536) (lf 108863999754296) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15637880999) (lf 13087719478) (lf 15637880999) (lf 15637880999)) (node (lf 1581121) (lf 100067638165556) (lf 1581121) (lf 1581121)) (node (lf 8523604055) (lf 6051198665889813790732) (lf 8523604055) (lf 8523604055)) (node (lf 140204444672183) (lf 8781713156148537688168) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 13355901063) (lf 3244301) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 918841537910636588) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044949476249747652) (lf 7822230220953321111580) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15503777959) (lf 96766955749396) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004465157) (lf 3178821) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857884217955877012) (lf 107215269249088) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62127843434569) (lf 7822320306140008218676) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007367613317292) (lf 114360215797796) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 15033958556) (lf 3482023) (lf 15033958556) (lf 15033958556)) (node (lf 417835) (lf 1135043456478969976) (lf 417835) (lf 417835)) (node (lf 135804653068439) (lf 9371900864724097204300) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007157) (lf 8707800059272789360708) (lf 2007157) (lf 2007157))) (node (node (lf 1044936280432230536) (lf 14228414548) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 680003) (lf 116560447045686) (lf 680003) (lf 680003)) (node (lf 15101321425) (lf 9002803818478277361676) (lf 15101321425) (lf 15101321425)) (lf 9372058511608756486326)))) (node (node (node (node (lf 1204359) (lf 1711436585663037532) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 17046683683) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412634141899923931268) (lf 117661166649416) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 7305577264003856629774) (lf 1990851) (lf 1990851))) (node (node (lf 42334217674757) (lf 3522847) (lf 42334217674757) (lf 42334217674757)) (node (lf 132504104607919) (lf 107214061289518) (lf 132504104607919) (lf 132504104607919)) (node (lf 59928551661581) (lf 9297978762848117375020) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241481) (lf 130851816718356) (lf 15638241481) (lf 15638241481))) (node (node (lf 712727) (lf 3539279) (lf 712727) (lf 712727)) (node (lf 135802102669491) (lf 112155421147203) (lf 135802102669491) (lf 135802102669491)) (node (lf 5839151123) (lf 7822338321638029361206) (lf 5839151123) (lf 5839151123)) (node (lf 1080995317913796782) (lf 129753513033766) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11611185285) (lf 3441021) (lf 11611185285) (lf 11611185285)) (node (lf 12953559221) (lf 139648446742556) (lf 12953559221) (lf 12953559221)) (node (lf 122060556353738) (lf 9372063014101892137072) (lf 122060556353738) (lf 122060556353738)) (node (lf 136905641205941) (lf 1622086) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 4630683653) (lf 140204310388959) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 900827138327379996) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035945575462789314) (lf 15033172046) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241445) (lf 96766553096206) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453707908) (lf 3457327) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16308920467) (lf 954862087988478004) (lf 16308920467) (lf 16308920467)) (node (lf 130306155323533) (lf 9297978763947629002798) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930661) (lf 7231952421693516349462) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1261038683465875464) (lf 3359067) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1515577) (lf 117660831105102) (lf 1515577) (lf 1515577)) (node (lf 12544308438262509764628) (lf 918839882334961728) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 111225344864161882050265136) (lf 1441840) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 15503646887) (lf 11543273516) (lf 15503646887) (lf 15503646887)) (node (lf 516151) (lf 100067235512366) (lf 516151) (lf 516151)) (node (lf 14832804045) (lf 108860778528776) (lf 14832804045) (lf 14832804045)) (node (lf 69827109511223) (lf 135253889826896) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 4764852231) (lf 4764852231)) (node (lf 61026049777679) (lf 1144000075715338268) (lf 61026049777679) (lf 61026049777679)) (node (lf 12101532530700077023300) (lf 131956428636256) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7986798663) (lf 129751902421006) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161191059) (lf 3359035) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573461) (lf 918834384642531382) (lf 134702322573461) (lf 134702322573461)) (node (lf 61028197523471) (lf 9371900848231422787630) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 8707908120375079010326) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 121506572181645) (lf 3309923) (lf 121506572181645) (lf 121506572181645)) (node (lf 136902151184567) (lf 1144030862041055299) (lf 136902151184567) (lf 136902151184567)) (node (lf 65426780905495) (lf 9298122893429356281928) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367650955440) (lf 130854232637496) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 15637815461) (lf 13087801408) (lf 15637815461) (lf 15637815461)) (node (lf 1441187619047702576) (lf 12080234548) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1040479) (lf 7674512144379207122956) (lf 1040479) (lf 1040479)) (node (lf 140204310421719) (lf 134156257230956) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13490004103) (lf 3293455) (lf 13490004103) (lf 13490004103)) (node (lf 8781442908838841073806) (lf 1080958479508570156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1044949476249747592) (lf 7822338307344378200092) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282196226605860044900) (lf 96766955749396) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 117110136283283) (lf 3342661) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772796951) (lf 1116998268757762112) (lf 31339772796951) (lf 31339772796951)) (node (lf 62128917192781) (lf 9371846808334429126708) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574767) (lf 129753378816036) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1335331) (lf 3342709) (lf 1335331) (lf 1335331)) (node (lf 1548459) (lf 1144052854756982908) (lf 1548459) (lf 1548459)) (node (lf 1108007568553951382) (lf 9371909871923351961676) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727597867061) (lf 129755526299716) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 90068884478223274941366282) (lf 14362632278) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728707) (lf 136351656640566) (lf 1728707) (lf 1728707)) (node (lf 827459) (lf 107761535320076) (lf 827459) (lf 827459)) (lf 66528440295481)))) (node (node (node (node (lf 1335435) (lf 14020088509751603462204) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307602444) (lf 774708756574732316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 47834058006599) (lf 138551887888456) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315726437) (lf 8781316789903305113614) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049483) (lf 3309861) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174817457) (lf 1116988373153112110) (lf 16174817457) (lf 16174817457)) (node (lf 100344827939109294114947084) (lf 7896107278036934131756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712016073) (lf 9003074038853966594068) (lf 16712016073) (lf 16712016073))) (node (node (lf 5838921751) (lf 3293523) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669479) (lf 963882476215304259) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916691) (lf 9371864823832450269238) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 8781532981377116962864) (lf 1974385) (lf 1974385))) (node (node (lf 99517413499013) (lf 3359103) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058221) (lf 105564659515436) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 91268592222216) (lf 8389402717) (lf 8389402717)) (node (lf 139104664330421) (lf 129756331606096) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 11074084997) (lf 140204243140798) (lf 11074084997) (lf 11074084997)) (node (lf 8707655931444491223180) (lf 107212853329948) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1035945575395639430) (lf 17046683726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 8560117990604973473806) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301723143) (lf 3244337) (lf 5301723143) (lf 5301723143)) (node (lf 64324987412501) (lf 1116991674574110772) (lf 64324987412501) (lf 64324987412501)) (node (lf 8117504253868195217548) (lf 900815588220796974) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792429613) (lf 9076626829067826954262) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 153935386148872) (lf 3490139) (lf 153935386148872) (lf 153935386148872)) (node (lf 4362543159) (lf 138549404860494) (lf 4362543159) (lf 4362543159)) (node (lf 134705007206597) (lf 9150503900445091135552) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107217) (lf 8781713125362212110384) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11879637157) (lf 11677491246) (lf 11879637157) (lf 11879637157)) (node (lf 1040447) (lf 11677581358) (lf 1040447) (lf 1040447)) (node (lf 14832738461) (lf 114358336749576) (lf 14832738461) (lf 14832738461)) (node (lf 69826975162423) (lf 1900648) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943849737030778894) (lf 810742501865848876) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 128106595147973) (lf 136355548954736) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 129751902421006) (lf 16577798375) (lf 16577798375))) (node (node (lf 945853788350218387) (lf 3350935) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101716973625493) (lf 1008906383028650038) (lf 101716973625493) (lf 101716973625493)) (node (lf 100949364644900102929465358) (lf 7084369478396991160372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 91270471270436) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 157234323701774) (lf 3228009) (lf 157234323701774) (lf 157234323701774)) (node (lf 16711622837) (lf 1135024764781297750) (lf 16711622837) (lf 16711622837)) (node (lf 12618104419007622332438) (lf 9372081006510169096264) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986896979) (lf 129754720993336) (lf 7986896979) (lf 7986896979))) (node (node (lf 12416589961) (lf 13423370312) (lf 12416589961) (lf 12416589961)) (node (lf 12953575601) (lf 131953475846196) (lf 12953575601) (lf 12953575601)) (node (lf 139653010940118) (lf 82472767504396) (lf 139653010940118) (lf 139653010940118)) (lf 140204310323383))) (node (node (node (lf 2885804043) (lf 3490073) (lf 2885804043) (lf 2885804043)) (node (lf 1450033) (lf 1135001675037114412) (lf 1450033) (lf 1450033)) (node (lf 7181295691) (lf 9298113862040845713436) (lf 7181295691) (lf 7181295691)) (node (lf 13282196226605860028488) (lf 101165002326036) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 117110136283269) (lf 3293511) (lf 117110136283269) (lf 117110136283269)) (node (lf 30239992635415) (lf 1144019866924638272) (lf 30239992635415) (lf 30239992635415)) (node (lf 12396716473473078755400) (lf 9150503893848021368884) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826438291535) (lf 8707691956389057855526) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 417827) (lf 3375481) (lf 417827) (lf 417827)) (node (lf 104466222563498) (lf 95667980976156) (lf 104466222563498) (lf 104466222563498)) (node (lf 761939) (lf 9298276018015710412876) (lf 761939) (lf 761939)) (node (lf 112434676557187077582389300) (lf 1605700) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745452171) (lf 15033172035) (lf 11745452171) (lf 11745452171)) (node (lf 46734412128261) (lf 112163071557696) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 8707800028486463782924) (lf 1892581) (lf 1892581)) (lf 1693419988130267192))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 136905708437736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416811) (lf 16107724912) (lf 59926672416811) (lf 59926672416811)) (node (lf 125907840344261) (lf 131954281152576) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 1146892) (lf 1925351) (lf 1925351))) (node (node (lf 13624500363) (lf 3490077) (lf 13624500363) (lf 13624500363)) (node (lf 1369129474381430828) (lf 810743601377476654) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1679437) (lf 9150368781461153497132) (lf 1679437) (lf 1679437)) (node (lf 16712016103) (lf 107762072190996) (lf 16712016103) (lf 16712016103))) (node (node (lf 7822230220957683957892) (lf 3391821) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 1080973869248479299) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159329734856) (lf 9372062981116543303732) (lf 123159329734856) (lf 123159329734856)) (node (lf 140203907735783) (lf 8707800042780114944038) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1351717) (lf 3506553) (lf 1351717) (lf 1351717)) (node (lf 8389140541) (lf 112160655638556) (lf 8389140541) (lf 8389140541)) (node (lf 1558297154291384394) (lf 1144030862041055310) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 139104664576213) (lf 8560226107782356140102) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 872488965) (lf 139104060407996) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 810733699330375708) (lf 130303739125925) (lf 130303739125925)) (node (lf 98531217785703672605851654) (lf 123158993305676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 82472901722126) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835717) (lf 3309863) (lf 112711552835717) (lf 112711552835717)) (node (lf 7717953587) (lf 1144021519413788718) (lf 7717953587) (lf 7717953587)) (node (lf 114912724082829) (lf 9298122878036193493036) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 6494001593950499291158) (lf 15906726059) (lf 15906726059))) (node (node (lf 117659959222418) (lf 3539285) (lf 117659959222418) (lf 117659959222418)) (node (lf 135801968320663) (lf 1135019269370642508) (lf 135801968320663) (lf 135801968320663)) (node (lf 1744981) (lf 7527172407557188288576) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 8707800048277673082928) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10846928735012479320070) (lf 3506559) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16980091037) (lf 117659287601196) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 8560117987306438590472) (lf 8389369933) (lf 8389369933)) (node (lf 9150688575524852891828) (lf 8707908152260916215888) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 11074183301) (lf 3195139) (lf 11074183301) (lf 11074183301)) (node (lf 26941189349415) (lf 1080949679992627228) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874311) (lf 138552693194836) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 8781541969884674048014) (lf 7449944167) (lf 7449944167))) (node (node (lf 95667109314694) (lf 3522869) (lf 95667109314694) (lf 95667109314694)) (node (lf 93089501971846011145191444) (lf 1144013272338382900) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535523139655) (lf 9150503890549486485550) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057873069) (lf 114359276273686) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1279072875734867980) (lf 3440993) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 8120639541) (lf 963886874261880899) (lf 8120639541) (lf 8120639541)) (node (lf 1098999269653364884) (lf 9372081002112122585152) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507057856689) (lf 8560172056890246201400) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11879637129) (lf 12214255651) (lf 11879637129) (lf 11879637129)) (node (lf 17114325175) (lf 136351119769646) (lf 17114325175) (lf 17114325175)) (node (lf 8523620447) (lf 1114120) (lf 8523620447) (lf 8523620447)) (node (lf 136905775538359) (lf 135256305746036) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 11208351879) (lf 3326217) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 900814488306475052) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035269) (lf 139654889193596) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 6789077440436839301140) (lf 16040911015) (lf 16040911015))) (node (node (lf 3557007381) (lf 3506497) (lf 3557007381) (lf 3557007381)) (node (lf 9002857885867424759972) (lf 900825483422752832) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750412365) (lf 9371810779537410097204) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855504637150434525356) (lf 7305793448880598712356) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 15101075613) (lf 3375473) (lf 15101075613) (lf 15101075613)) (node (lf 499755) (lf 1117024659922944112) (lf 499755) (lf 499755)) (node (lf 135804116164759) (lf 8855392030659290234956) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880243) (lf 108864805060676) (lf 16577880243) (lf 16577880243))) (node (node (lf 1044936280432230564) (lf 1335374) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 565315) (lf 109963377180726) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 90169349013516) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9372063017957968232630)))) (node (node (node (node (lf 1335429) (lf 136905708339384) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 16912769148) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111747289221) (lf 112163608428616) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 135249326424076) (lf 1990891) (lf 1990891))) (node (node (lf 42333143932939) (lf 3440927) (lf 42333143932939) (lf 42333143932939)) (node (lf 132503030849709) (lf 900827139535339566) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928820162629) (lf 7527082324569524437036) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145189) (lf 9002947938064399990804) (lf 16175145189) (lf 16175145189))) (node (node (lf 5838659603) (lf 3359055) (lf 5838659603) (lf 5838659603)) (node (lf 93696104730988573316399126) (lf 1135017070347386952) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728595) (lf 8265042165009354391606) (lf 1728595) (lf 1728595)) (node (lf 140203773452463) (lf 130853024677926) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10773348923200854310916) (lf 3375485) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4094009373) (lf 131951865233436) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 1144052852273938510) (lf 1827027) (lf 1827027)) (node (lf 139104933028053) (lf 129755660517446) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 2483134469) (lf 1720444884563509310) (lf 2483134469) (lf 2483134469)) (node (lf 130304812916909) (lf 864780749122306076) (lf 130304812916909) (lf 130304812916909)) (node (lf 118210990497927) (lf 139651667968076) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906709733) (lf 91268994875406) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828891447050372) (lf 3457325) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308936883) (lf 918833290969448500) (lf 16308936883) (lf 16308936883)) (node (lf 121510062301381) (lf 7822239238048180518958) (lf 121510062301381) (lf 121510062301381)) (node (lf 1071986469458493610) (lf 96767089967126) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3825393685) (lf 3473751) (lf 3825393685) (lf 3825393685)) (node (lf 9076626847213796245654) (lf 116553870327875) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544200348022960848916) (lf 8265042170506912530496) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129722499121) (lf 129754184122416) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11745419399) (lf 10469531676) (lf 11745419399) (lf 11745419399)) (node (lf 532543) (lf 138550008840236) (lf 532543) (lf 532543)) (node (lf 15101305037) (lf 107761266884616) (lf 15101305037) (lf 15101305037)) (node (lf 69827109511283) (lf 129756331606096) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 2617319431) (lf 3293443) (lf 2617319431) (lf 2617319431)) (node (lf 61027123601455) (lf 1134992876326379548) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535120437257) (lf 136353804124246) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 8781587005880947834894) (lf 7986864231) (lf 7986864231))) (node (node (lf 3422740499) (lf 3506487) (lf 3422740499) (lf 3422740499)) (node (lf 101716973740197) (lf 864791188510081078) (lf 101716973740197) (lf 101716973740197)) (node (lf 61028331806735) (lf 8855392014166615818286) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091621) (lf 134150485868566) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14832345237) (lf 3162467) (lf 14832345237) (lf 14832345237)) (node (lf 12416639157) (lf 1135023665269669972) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 1144024264971239496) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587504) (lf 114361557975096) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 15637733513) (lf 12885426211) (lf 15637733513) (lf 15637733513)) (node (lf 11806208975238779568176) (lf 105565196386356) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778327) (lf 6493920523659648335884) (lf 778327) (lf 778327)) (node (lf 136905775440087) (lf 130857453863016) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 13356032135) (lf 3293453) (lf 13356032135) (lf 13356032135)) (node (lf 131404458745999) (lf 94568939372588) (lf 131404458745999) (lf 131404458745999)) (node (lf 936859236700815496) (lf 9150395794262824747036) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1908841) (lf 8560081965106489327636) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 3195205) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 963875879145463872) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62128917192783) (lf 7896107282434980642868) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 129753378816036) (lf 1957999) (lf 1957999))) (node (node (lf 15033958556) (lf 3195253) (lf 15033958556) (lf 15033958556)) (node (lf 1414164371881738282) (lf 1135043453861691459) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 135804116066455) (lf 8855401037858544992332) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415221) (lf 9002947964452679057476) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1044936280432214152) (lf 14227767363) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1614019) (lf 117659958689846) (lf 1614019) (lf 1614019)) (node (lf 15101305041) (lf 96766418878476) (lf 15101305041) (lf 15101305041)) (lf 2039929)))) (node (node (node (node (lf 1335431) (lf 1711436585663037500) (lf 1335431) (lf 1335431)) (node (lf 90673421184014633310388236) (lf 17046986878) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8412670170696942895236) (lf 123158724870216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 7674512145478718750734) (lf 1990819) (lf 1990819))) (node (node (lf 42334217805837) (lf 3178789) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953460909) (lf 954858789453594670) (lf 12953460909) (lf 12953460909)) (node (lf 100344827939109294114947140) (lf 7527172396562072010796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803273) (lf 134150351650836) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5838921751) (lf 3178833) (lf 5838921751) (lf 5838921751)) (node (lf 105015777091735) (lf 954875282128011340) (lf 105015777091735) (lf 105015777091735)) (node (lf 102158438002440724053245970) (lf 7896125297933001785398) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1144046262788374702) (lf 101166881374256) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 15369347237) (lf 3473789) (lf 15369347237) (lf 15369347237)) (node (lf 12953559213) (lf 95669054717996) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 9372081028500401651824) (lf 1810525) (lf 1810525)) (node (lf 136905641074869) (lf 129755660517446) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 4630814725) (lf 140204310388927) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884109) (lf 918820090991370268) (lf 130304812884109) (lf 130304812884109)) (node (lf 963880284776317062) (lf 16107044942) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443613413) (lf 7305739393590442262542) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3506479) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 954870335466537012) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306960629957) (lf 7379562416274619760686) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 7674674279463350894614) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 153933104447496) (lf 3391835) (lf 153933104447496) (lf 153933104447496)) (node (lf 35737953558581) (lf 136350381572174) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470319301) (lf 7822338327135587500096) (lf 134704470319301) (lf 134704470319301)) (node (lf 13577312605488510795824) (lf 8707908134668730171440) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 100617059360903) (lf 13087637548) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341879) (lf 105564793733166) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 114358336749576) (lf 16980353237) (lf 16980353237)) (node (lf 66528440148023) (lf 129757942218856) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (node (lf 91276186993368266130636814) (lf 1144021518205829148) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12101532526851584983048) (lf 136354475212896) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7986798631) (lf 130851414065166) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013723795) (lf 3391803) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 100060793167926) (lf 103916265447589) (lf 103916265447589)) (node (lf 100949364644900102929465414) (lf 9150666020136072118318) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091565) (lf 127553416003606) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 990895282651824268) (lf 3342691) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 16711622839) (lf 1144030866671910996) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248672326) (lf 9150593976835685220424) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1085497268139327664) (lf 135252279214136) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12416491657) (lf 13422362659) (lf 12416491657) (lf 12416491657)) (node (lf 1441187619047669808) (lf 116560312827956) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101321431) (lf 81373255860236) (lf 15101321431) (lf 15101321431)) (node (lf 140204310421687) (lf 135255768875116) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13490004101) (lf 3375385) (lf 13490004101) (lf 13490004101)) (node (lf 8781505959783715651726) (lf 1080971124496269356) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1044949476249731208) (lf 1144000075715428380) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13282160193960349040712) (lf 7305739396888977145876) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 99516339626117) (lf 3162439) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772698647) (lf 1135012670153392192) (lf 31339772698647) (lf 31339772698647)) (node (lf 62128917192777) (lf 7822338320538517733428) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856700463) (lf 134151425392676) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 303139) (lf 3252619) (lf 303139) (lf 303139)) (node (lf 1564851) (lf 1144052852273938499) (lf 1564851) (lf 1564851)) (node (lf 1108003719927611542) (lf 9150666036628746534988) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66528305913909) (lf 130855037943876) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745468587) (lf 14362001475) (lf 11745468587) (lf 11745468587)) (node (lf 1613893) (lf 138550679928886) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 108861046964236) (lf 942183) (lf 942183)) (lf 66528306077753)))) (node (node (node (node (lf 1597579) (lf 139104664527037) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 878296495806578716) (lf 97318390292645) (lf 97318390292645)) (node (lf 56630687899719) (lf 139651399532616) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852597349) (lf 9002677718788222386190) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093899) (lf 3326245) (lf 112710479093899) (lf 112710479093899)) (node (lf 1080969475564880044) (lf 1116999921649516590) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100344827939107644646129676) (lf 9298059827641410191404) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579048063176) (lf 134150351650836) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 118209782145171) (lf 3375445) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 1080976073842098252) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309215443) (lf 963870381587415094) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946281) (lf 107763951239216) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 125906229502117) (lf 3383707) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058205) (lf 109962706092076) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 96766150443016) (lf 6510321693) (lf 6510321693)) (node (lf 134705544077493) (lf 130855843250256) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13221568645) (lf 140203706269886) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488486540) (lf 954852741669879836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1646665) (lf 117661971955796) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 101164599672846) (lf 16443547813) (lf 16443547813))) (node (node (lf 5301985295) (lf 3326259) (lf 5301985295) (lf 5301985295)) (node (lf 31339638464533) (lf 1116991671687995444) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707800064226900869260) (lf 7896107279136445759534) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792233005) (lf 101165136543766) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1286173) (lf 3539291) (lf 1286173) (lf 1286173)) (node (lf 66524816023607) (lf 138546787237955) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510330671253) (lf 9298077853035035983936) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107185) (lf 129754184122416) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12416508069) (lf 13087653934) (lf 12416508069) (lf 12416508069)) (node (lf 12953575607) (lf 116559910174766) (lf 12953575607) (lf 12953575607)) (node (lf 16980353181) (lf 127552476479496) (lf 16980353181) (lf 16980353181)) (node (lf 69826975031351) (lf 130857722298476) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 97318524510375) (lf 810742495423397932) (lf 97318524510375) (lf 97318524510375)) (node (lf 110514274869385) (lf 138554572243056) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 130851414065166) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 3375425) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 1116992774085738550) (lf 134702591025301) (lf 134702591025301)) (node (lf 100949364644900102929432590) (lf 9150404814656219037748) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307497500845) (lf 96768029491236) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 157236471185422) (lf 3342697) (lf 157236471185422) (lf 157236471185422)) (node (lf 16711688377) (lf 1144031961552699459) (lf 16711688377) (lf 16711688377)) (node (lf 12618104422856248573974) (lf 963882476215320652) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577896691) (lf 130854232637496) (lf 16577896691) (lf 16577896691))) (node (node (lf 15637881009) (lf 13690830883) (lf 15637881009) (lf 15637881009)) (node (lf 12953559225) (lf 136351522422836) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 8559964867118130970636) (lf 1843297) (lf 1843297)) (lf 140204310192311))) (node (node (node (lf 9597722763) (lf 3375389) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622125) (lf 1135001672419401772) (lf 35737416622125) (lf 35737416622125)) (node (lf 15772262603) (lf 9298275991627431346204) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803303) (lf 7305793440084505690132) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 810733704834072708) (lf 3342663) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424633258023) (lf 918844280247222339) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709085556937) (lf 9298077846437966217268) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438094895) (lf 107763280150566) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1351843) (lf 3408249) (lf 1351843) (lf 1351843)) (node (lf 1548349) (lf 98966515908636) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 9372062994310682837068) (lf 761931) (lf 761931)) (node (lf 112434528969722038816768052) (lf 127556503011396) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15772016811) (lf 15033983072) (lf 15772016811) (lf 15772016811)) (node (lf 97926681079912863791333380) (lf 12885540928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 9002947933666353479692) (lf 1925349) (lf 1925349)) (lf 136905775554793))))))
set_option maxRecDepth 524288 in
private def p39642 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42560379094a2c314642ba515f8ebe18f430c494f87de253a432c041029644aa198c94110c90cbe197837706613ca601c8f28a2b305e48ac487392ee21ca8aec00d0012048a8adc009024945663268057035510d61f88434a2af01a421c42ef8f961f3409342eb85de0dcc17551559fe205828a9c4670c661a7a8a8c58902570f1c41e412782560054093514f8f9a14f263dc3af0b9243923d5c0d101fd1e963bd877518f51bb63d586010f491ba637685ff0dd145364cb88af92da22ba8a5c327063e079a8a4c5390b29451e3af87a2a28b1d7c31e87a2a2870c6418a837ca2830f14194513f81a2049289ec63909721bb24afc8dd12bd063e0bb802f0426063a89dc0d1020944e607d82e8a26f1d5c89ac6a30dd53ca603f80ae8fd71d7c3d347e78fce18243f54f259e4e3ca438f8f24a26706040ddc66b037512861e084a0a2630fbc2d685af083144be4d488db86de23ac46d512d8612268c466c983119944ae03f80aca253146c3b5496f931a25ba893c07f018944960c181f90049448e17c81aaa243005c30c442787d2109a4b8c96512e1447e155837ca23b06043338618a237446c5f0877317ad446e3ba8777188d218e4c68862917b25dc45e51198e32256248bc8f7122d445e0fb8270a22b14b4889c9951247260c4914991875a0f4242bc99110ae25142f25111870a0f4a4c0c9950ff2216642c8980a21f0e1c40b43ff87ce0ffa47bc98b11ed44360bb818ea217017c03c5109871a205a883c65b0d3d44161f38621089a0ffa881c86d1135440638a90ff83ee0df287ec22306f943ee3b08594a1f31e7441250f781a2040205ac47b0b361262058c0b1001602d2872d0e50bc943d62da8405097943ce2ed87df10790c7641d831d04f143c61da811302c143be1dc80bf02c543b634b85010ead42ee1d690baa1d71e643c38618a1d30e4435f881aa1cf179c872c3d521c7252c4a688e6a1c30f0c2ec883d0cc60e6c2d888270d46435286fc5d921b912860fb828d04ed126e24d857f094125a62d386b712d143761e1883ea1b7156c86cc92d111d435e2dd8826a1ab2094413875f0c6e1862084c2950e9d040e081800d0211434e02484129093006c00a80c4908f001c4248846a1a31aa4242443d80da10f2867c7c3107a163c3b550cd8bce432e41890c99fde250a43dc98310f510f61f8856f0cd210f2863c3c91081431631984108a7b0f1c41d45378a6e14f42ca50c3873205aa860c1710b6605a285fc2b306f942f6155832aa17342e406150bb870e0f5285cc01b024942de0688128a16b14642ca50b388ba42b24b9c639096e1062428c85112e542c6320804b082942be091801b018522664c68898a15b197c85350ab81a60df244fc04705c6041242ac855113d41ae04280c4911741ac445443787e210da854d08308e5429e1f88438a14b19943368272a12b0fc484a50a3832a0092846d08d111542863778276a13f136484ec85b1121426e0628fff8036048a489cfff122542663518710a12f06ec333866b108142563368438a12706040dd509181ae048a847c0d1024542364cf8942a11703e40798024a11304fc0b550878b6a1512842c66921070fc421e5081a0da179a83fc3f10cda10f283ec1810cda06ea838c6d920e141ee2d784ff097941e628c854a90db25dc436490f933e243a4b0c97712c141de3af87a0918f16bc25e485f90be231a83ac5b10742209a839c98d11dd24a64cf8928a0e3140425f506f9102251242dc85b122522b64c988aca0db3fec4a2506b933e263a498c94d126124b642c892ca0d30a441f2506791e6250444e5065872e40c2831c69d08ed418646189831105417e1af869d101d4176477898d12b5416e1418bb8a0b31dd41c68818a0af1a8c372496792ce1cda82ac8c313062652829c6630e2141460fb8272a09f197434f504d83ee1b7c0cb823aa09717f43f250498c12183c38850478bfa17fc388504590ba2662821c08b0d6240c2820c6630fc9267639c8967933a267c4b3503fa0261ae44cb873712d7216c4b55013871e404a81ecfef131d40ee2e890398de620b2814c38b205140de199837b04f540d60c1818506f940ce2e883b10de640be81783d2a06307dc11f502f9fc620c27f3c6f31fcd40b68058c18a0570e94370882890c321844648308a05316ac3ba8818a04f401c1e9502591c222064c98880a047401c1e8502183260e7411c4c9f870e0e0c64f48c19326230280fc3f307ea165280ec5110a61406e288855aa0330b3c807501781be1db42a3501587e219940368438a02716ac35c881aa0230aac807c1f7073a0df2806c5ab0289402e1428b9ea0130d143ba83d1102e401e7fd88e0a00b02fc608500390c224a42ad50018b5620624a7c63d082d228644b87199316228238bcfe307ad032e38b86070e3103260648013019523a642f88e89173217c45c4845908a253c2fd4fff92da269245ac96d116922c64cf88b09ffb14642a349698e6e206c4b48ffb932626427fcc05d01893fde46f8ff5933e222a7f9c1631fe3269c449c94d11253fbe4cf899c9fdb022c11f4feb86e60caa7f4c39d04753f9e1d885d110623f961ea8fe3933a267c46f485d90ba221a7f0cbad012e30aa1ecc4ef0b8a179a1ebc3d906c60f5a7efc59f070a05122f5c47f097517a62f5857b0bd13f7619e83ab07ad) (ReplayFast.packedGroup 6 0x1bc8595237858248da91dc06d215948e631683fea45f197c91752378c56064291ac47f0d5d48ce155832c880310fc200523180ca449a917c46122ad48b60898bea818f031c03c46778e62111c33b4869908621a404d5167a2ce109a82ec3ff20ba19da915c02f041a443201ac035057e0642914c05705ee06aa913c9231239489615583c50659488e2c48574a4430e74818521f829605aa90ec3a30475486e01e8078880318b48869067080148661bc823e8873018c21c510580c642b248cc01b020923ee2318078898b193488244bf897e163426244fb8c96111c21388fb11ee24644ac84fa9de33bc4751509ba136267a90bc7ed0a461d9c06e52058f021862114c2290d4e481290ac3bf07c9484e2f288bf1289484615582e4a41f07fc30c520d8636049a905c541083145a6325862122d1482630386e2a40f1aac902c0810401480e1cc83950f55262e331898aa4031e5c2a151ff82d243040ab51fd8b5e17c28fdc3c706f947e62ef816aa3ef16c441051f58bbe05c28f9c05f227d47c63329082a32b015c8ca51ef91b221fa8f6c5ad0a89441685c8731220947ae2d784baa3d303d406e499f8062267a8f3c3bf23530f941b983289a1b04540898d0c89f713ec33b84872351212e42580c0a3cb00fc8f1c6330829478601f91df80c601e28d4c61b08293bc62aa8ef090e719743ff91a8909721cc42551db8a8a164c25e48f1923223c233ec2851fcd19ee33e85f30cf547262a0894ea36f018c21b51a380c625da8b1c481011140de1e29036a2bf213c453510780be442c0068124a137417484d5105a232426a870cff502c142e602991b6a15f19340d4509b8c4219da84bc7f10ce9413647e9178933f1244882499390221d7c407498d8c7210524c5d0490fc5260e823910692f319b421d49778cbe10ea40fc637103d25b62cf85e492cb198c8b1431d878e0c724abc065215d255603290b892a7019484d494d8302425a4a5c3ef23b5250603591c8927f0fbc8af493d80b6468a49dd0e121bd02d627380b4831b05dc0c6419182ee0642201c3e70805069e0bc81a688530fa421441a982f206a2475c28b209910ae1f4842a912b23ac44a488991d6222246bc94d11ad24964a6894a9217253449248dd929a242a43ec94d10f90aa646e82a890a7237442945179282145a427c941109d21d64a0887490df2504437490992da2422481c96d1205230e4c188c2917f264c45f484d93262132483c993120d23664cf88d89193267c46448ab92ca22aa49cc96512f124664bb891890d7263443548439316210a2fdc9570bf524de4aa85fa926b254c2fd4587927e161a48ec9390b0d246e49d858691b324d42c348d7927a161a45fc9370b0d145e48e85169157246c28b436f91b20dba426c8d706dd0aa645f82a883eb22ac0fa4007909a001a425c84b000d210e4218006909f213c003485390a6001a8eec665086945e602d9178a2af0fc48ab418f8c4e063a868c3f321a143be2e990eea1a70fbc869497387de25ca862c3ef218908060c18200890b0fcc24241a382fe068a209c3ef082510661f7841888770fc421d42b7830a0ada292c3f50a4940061c99000882b0fbc20a441187de10424a8c66912a143ce1e390f2a0fb01bc83e50b187de42c2815c5bb2055476e2598414a3b30dec1bc832aa3af14642b842438ebe1fb211ec23d06ea090a8eac063214d08de11b837ca3a7006c05551d180c6473e33290a6a39b1a8c37151cb864a048a8c8c639232140461e29010910f221c1b7894d11b1472606883270251471e01d910aa38b017403c40c78016031a8e1d1190ced470633186a30c31459e8b38676a37f2514490c99312414636400918ca37b40941e7513d846244f28a4c53f229146ee0bc8255035110061f38400835705e40d5519582f219348ca41bb80d6060419381baa373052c07f516582f245928dbc64d22e946d60349082a2ef45dc490518d8ebe18f48c6518f8d4a165283fc22906f9257e037907e90cf219c4af867692c715a48c7495187e201b42b7843a8e031a8438085fb12c626344a851b38b6a151a866c5c7219946c609f91af879a05a28d6c6290a561dfa438c8690182262c43848d5933e23541b751878cbe461a8bac17922e946ae0548100a3531d7c3f151a78c1e1c528d2c3a105c9468e17b917891e700ec03c443987e2197c232843891531f0447988a88a9b1f4c19745498a92162c2a651a1872e08e28cfc7d30aed105e1f78416a33b17fc38a519b8b2616442b8519986ea09c28cbc03900f1465617b81aaa3230fbc0229190a3270c7c093512382f2448a8b8c14b02d123f68b888fca32312e420a51878c66461a8c7c5630b2943f60a58041015925ee3e1861891e723744bd481f8dc61b9c40f90fc90a32144479518d8a820b7c3d3518b82960402891c6572245462635186e6a30f117434f518587ce00ac20051838d461c528c0c73b0cb61c528bfc73b213145f6440888c91df07fc1be486390c623ba8bdc1790cae0c0c0d5517982f219640d55177932625142f15175849606a2116c14b008243da110c22d04420df247cd07311f145ce3f387e90cc6437a8b8c941114d45be2c884baa2db08c425c80aea2d7183c38d51698cf2109c8b3c8f712b1459612681a8a2c71f9438686188af330e462e86f318c915de2bb858f0af1)) (q (ReplayFast.packedGroup 6 0x2664358098a7f3198c38a53f7807604029facb99012e2f4a9f9c8a122194fc613280c8823305e438c81a9034e17e408c8842a7df17540b153ed8b560e4c40d53eba1de4fa67fb83d2a7cf16ac40d4fe19fc22e429f2c5d525ea3fc487853e3a4a24ef414453e1899a2ef29efd0051771135626a8a94a78b18e401f846927894e060759380a3031a8c8c053dd981e2e1404b8b9ea7b71e043b553d98f0220929ead3d527ae2e741408c06a7af09fc1418baaa7ab2f145cb8285176d440e881809aa7a70d4417453d1914206a29d0c04727414f3e04b8b96a79b183c37553cb80921eaa9e4c6a322394f1e31c93c5896210529e1c78f10494f0630386eaa77f1d04284486380f6026a039c3ff10c601ca9dec89911754eee2e48366a7730ebc1e953b788be11740f453b5822a057a87cc5b7074243e2368c097028d1b1636286d10c314ece273859b012e051c93e939ca76318e431b8542a75f1674813881aa75b0e9c2df937f104e1e049cd53ab919a238a9d4c6a90b294e9e0c1818104e14e962cf92aca71b140436a85bb0a3210149c685430bd643aa9d1c5190a894e861719378a73f0fbc1f984baa73b166c24e539b8d9e1b0c30c53998f121e6c30c53978b8e4a2486485e4a72b18242fe87a6a72711dc237865f21054e4636a84c2a5130edc944538fa11a17a29c6c681271710b423653898c7a472420b9387814a055a9c1c5930b2215d21b3c163043b42342f24217843a0d9c10b4f6b85264e0a6dccf6b1b7211147c351898e7a46229c2c5b90f1e4dfa9c1c1ad04e94e062d1877b103a444c80e537f874e20929bed24d0b294cde1de9336a64b16fc9925371870609fc9b8537b8c1e1ea29bcc63f03454dde34c880e89131614244852ea6eb0f249b9c7cb04f3176c41e427584f20de413a50e98b364204874537183e608629b7c6d509754db628888d8a6d706b419753698e164d8297cd2f910354d9e0d692c7a3b209ca94dc82f25364b1a9b2c2850d764c562749314a58f0d1496353638bb24d861e4883e84b702fc37f825aa6bf3f8c417535d921222429adc5b1104d4d662ce9058a6af148406e5355812e382a9a9c39b104d4d464a8897906554c469888994a69f1bd49a6c3bd0baa20c29a5c5db21b94d2605f88b984b622e426e52c581be4b12993c38f25061dec444899b264d4d1e4128827248f18dc92386e6a68b169c40d53438f6a0a8c897882ea68303543b28524a57f0a0495f533f8ece498299ec7b32677260480053398ff24a6c41753379fe20592850c0b721414cd63c882e6916f22dc12d53338f9a20f2998c84d11960c1245bc893116d4cbe993904502914cb60d68272a65718fc31d8828a513171c944532983e60a0410c53278d7e169c40e5325874e209a991c5a721d14c861b6820505914c7e3bd92e0a63b0da4165531b8d3207ba24ec47b09394c663c88824a62f18dc8c4531587621bcc2e88966a62716042985311924614c2363c6d30d8e1862987c3b125a31734968530d876220ba96ac5d125a94a764cd929ca6170e343bd8818a5b316c41d285d9078e209c41e883f0d964b6296ec3a525b94c262e983bd25a94c1e0c982e4a60b1bd441853038fa615d2980c2ab05d14bfe3c792eca5fb164426052fb8c72105a97cc8d71331408e8118818a5ef1eb4085832ea5eb1754945527f8b461fe493f8818a5e71adc1e892f1a00e206a977c59309814bb61d292eb8b62209246ec8dd092d4ba623d8496a5cf143c2a152e585464b82971c1a5060d4b861c6905510314b7e466888ea5bb16c495e52db8c7a105296cc66321a94b5e4448926931323a44c452d58de620c2969cffb10314b463d9882ea59f174c05f8164a59b0e4c2d586b110354b2e0c982e6a59314642b952c78eee1fe2962c76d05d14b0e23d84dca583019c01252bf8dea259a95ec6d7104d4aee16f86eca57301b4847496792ce20c295bd09d09b94a4e3df82a325254ad61de8ff3105d4ace33187e2a56319a421a4553817e174c37f84dd1222245442d88bf112a26940b285531065244e48984d6a55f1bfc41852ad81ce051282ad05505954aae7fd9058a55320c448984dca54f0bb4952c37b04754a8e28c8542a5430de411d529f8b461dcc40c529d8ee6400294dc85913454a664d0850f117d4a5e46b89a6a52b248c2965293a25e20ca948c3c104ed4a3e3df882ea51b045c184528b876e4a263da882ea50f0aec46a52858576086a91fd23f092d4a0e1c485a1012e03bc0a45281834a09ca45cc8b9122949fe42c8994a4fb2424442527b9262269a93cc66923a9237646e8998a4ef265442c87fca4eb12142ca52738d7e43a404b9271932e242424e526f847207ec371526d8c6e1e8c30786e2a4d7042c3d6832ca4d306b4138526780da10da932c62d2455468e23291a282ab010408381550b29498e32c81a8a4c3034c15b524ba4960df292fc065024949762ec883ca4b701a48e752478c1e1e9a8d3c609234d229e32092468663229c21f833100e549661be92578ec60ada92ac0450825494e2b59082a4a3188c915524f8c82012c20c524d81064342925c6ab0401492630785ff0f4d491e025841690cf219c0395245894616528b3c6470e4a132c8b352438c66119c4a551c9809247224a5c0451295490624e923f9212246a8b2c65322c948f602080aaa167) (q (ReplayFast.packedGroup 6 0x552632e8840aa8f2204a0b546b8b7251aaa9dc5ab286e03a4a9d55458726403494ec8892539550e0898ebeaa8314942ca553f9126269ca1c553d8b9e0ef4947811d22a954ee96b901c85a70b4c1be5539919221faa9bc99910ba50daa9ac85d282d06761ce819d01ee0b92a99cf591da654c60988dc6aa5f017c094552d87820f92a90c1f704e2414405b86ef2a424fbaa95c19f2549487e1bb837905ca487c81055299e623cb438f8f2e8cf310fc33c552783de079c0309132aa4b00ec1755523879a05c2a90cff12699547e4648876a8b31b4ca2c551d814608e2a8dc113061152362dc948caa331eb40858332aa2f175487855158b4e124c40d551387560cf41e9414181be0502a88c37b05d9543e1c38818aa1b1f7c420550b8f224dfaa84c10b02c1541e36b941c8283022c0a055058cc61fb2a81c7ad0dde20caa71c70f218d4dc69b88383115a538aa80c63b05d953fe80f90d4a9fb066417254fb86f20902a7cc6d521ad4abe2e892aea7a3015c9e854f78d3a2042a7ad481135153ce8aa9438a4d750e49358160a9e3162c2c984c2a9df1a643a754ed830a52baa72c3b129c942869a690a127dd53ae40d9045282d4bf62c492fca9d30ddc17254e783f60df212bcff51162095c46a54e5931e266ca179480a95702a4a5554e391c20f52a70c19f0f2a0baaa6fc76d259553767fb8160a9b71a6414c819303cd536615088d4a9af3fec40d500f855a403aa69c5ab0726534c0a2527f8ee649faa6ac0f7270d534e8229000a9a34dc4a67c8af11094df60a980a926f953363d082e881e303c407b8024a997174c87854c99fee0572a63d02507a953162da948ea9873fdc1ea54c1875e0d249f49424a97f1db489cc39f227152f6351823aa33b17f48ce51ab8dc601048d554bb880e5242a5cc37b06ea483aa5bc37b06ea0b9a691c1151a4552d6157876aa9670eac1ea54b1a922529c20c54af855a0092a56c5b5080a51b42a148b7a1de0ee445b425784ae0bf40ae54ab8b7a055aa54c08b02ad521e3ee9486a94f5244004803f210611d2a52c39f05560f243ee87d7241f40d4907837ca94701a423954a18d2e1d52a4fc2af06f952761f783f108d9526e30085fd0fd15186a3082ec929b01ac4a65499a7d243c2a4bcff7079d52560228418a9271d9430c549188ee11b40319082a03307dc1ce90190471523e20284ba859f0b3c1be548d81f6055aa45c39d0b7a02a40ab82dd047952263878618a90f1f5c30c54858a36150aa41c1fb2469520647483d2a8ff400406f876d0a911d4634d82930ea151f61d78162a8f70e8c054823ea8f3044c0ae54778e1a48d2a3ac895283d51ce08e94718b9e0582953c39d03260a64953546f933623a4a13546d8b2612eaa35c39d01f602a40ab53458d6e4d12a33c0fb28cd51a614994550e9d519e2028548a8cb1864a2e81b90655518e0cd8618a8c30dec120545f85a60902a2ec7c70fa21862a2dc19303dd51661ce828f033e515e0fb823aa8ab1c143848618a57f0eec95f54538b764912a03c447280d12262bf8488a75f0e1c9d753b3871e4eca990c3892641459e22391668cef192c33b509b889a426a262c44d098945a62219168a7a71e5c9e953898c7a4e22982c3bb260950b62dc942ca8530a3ca1454518b86406aa04c62b28114e061c69380a73b139c9ce53b58b9e4ed29c8c5bb27214ad62ea92b4a55b0e2c95652cb873a4b2a8b6c04522d945d602991748a2f0fb428b48ab87da22aa154c17d055107d60bd81f4a8930a2ca24544f871e1b42a1cc5d528714a3e1db928ea83b0e84a0e54178726505a91cc0372471498e02d9262a617168c98552538cca494a804c3872011503616a940ca41718f4905535b87364d6a9bfc5bf26fd479623591e492f301bc4bc51c1878643748e0883ca8970ef47fa8fef2895513698490c907b1512e2ea943902c21eb40858574a8930f2438781b120a1511e2cd84f50bcd1b462d486d0a88b16a48de86d0a88716a41e990250da151062cf838b0bca41bc9d2543fa162464411c543d836601740f440f981f2055a9e9c2ab01f64f4aa1dc5d5131e266c7fa8fef11d2058c9a68251217550e61de882ea58b0e4c2d588811ff605149629000a86f168c0748393028945060d69140a51f173494754358f8e1f4436254338b9a0ec43d9935f284d04ae2ec812aa86316bc28185f0a71310442de9388a85f17547fa8fef02c20bec417542d81f650ae3cb8546a85306c4384905092db170c4b6542786920f5a86dd0db02c150962e7811502c1508e2f29421a19220ba934c3c524d1507e23d85a10b0d50763c88822a8370dec1b9819304754b06139827700fe4b02952c39d254a4b2aa0cc387253d505e2d58146a82b1b8486b541387921c2c41d54118ba620f441c83a90dde4adc0b1497b8f9225ea179c36d07560f3c1798256896f12a425b8594861b18dc9e4430b861a0da4185540f87920322a06c0d324ad42be02790aea4170124905510588d6441285bc05f216d502e35186650e2150261628190a80f016c8b351c38012429a0d4d1c30351419e316803720cd501601b862d2219500e36c80aca803019c893512180324482833c3ff20ce443201ac62d00694ffe07580e916fd4f1e22d93c6a103420440d53fd896242c2435c73f10d54fee11884b5016121ae33382612305) (ReplayFast.packedGroup 6 0xef42ea914129e60caa10ac8ad109a0aec10a56978fa6202ab4ad04723995a4e87d87a8a82b0e94a0a53ab837e08e2183c2a30756583c9d58306814f065405353d9874a4f62b48c337292d453600e801722995a3e1d2837cad1b0d5c195568b832e08f2b44c19703cd5a1e11c86a30c761b8ab00c38b2c02584ab42c01d002e030ab41c08509095a063e59160acff45f4956567d86720c22b3dc5ff0f4559e62da85950956152ab3bc6b10479418683092acac0f0df40c382a10716039cb0392ac814f029c11c567587865902b39c7690a420adab12c28d07820e5cb1255d9877a5762b38c2b30655548614581ad078a5482b37c28b035a0f14828502f876240bab36c5230ed5090e4078243102156b6ad681e4acd70ad41be5669803600340565667803602b2850cff51fde4282970c77b0b4603ac9705665872e590ab31c3812c9d570e2e695c2acc30e349a2565fac264114985565b8726596ab2ec3432ae64ab2b2dc9a113524a3ca40565982fe06040f356578fa6203ab2ac35507c94f0e2db93c2ac0303bcb005653832a029c11e5651872e0a5cb1c487d822e21f2806c88125590af64c7887f0716403415e9000ac5358a446f564f876259361a283d2ac971b5441052e38f6a4b8a8afc3e922bd591e08a8138abd33fd47f793ef269a02dcb23539187de0fccaf49390ac7b16ecb1e56498d361d5a896c1e7225a07b2b23c6ef04f54b8e1db833b05461754a1c92b52686268c05b81f1119a4b8c13856458ebe1f92b21c3c1052259061af83e4ac7f0e6c412563d8db658ee3c68820aa1b0f1ca8652058b76435c41286c90db64812b1cc3bf2c6f0d4c1f254cf8f1e2082368d329299e1b42b1ac75f272a1f92b19c2a3110e1b42b18c1ad206d457e02d915f24c54b1e1e281ad05220d4cb188893134e50e49a687ad0dde4b1ab18c35305220ef42ea93ef02c202dc0859605ac0a49a2b17c3b511923fd4182815d034a02dc138560586f64502ad4d5a911054a3e1c99604840b081446a512d807a4de2462d61f2c3121f61db87bf225a4a3a076c87d1189038e07180ed10a558b61908270ac570acc3c1912884bf097c8ec56299fea4fbab13cff51fde49ac1bd90a0ac4b07dc82189a1111a4282b11c635047958860d0859321e9587e444899b205158763c987832911586e31887a8ac3316ac9565617a01a3b941629000ac2b1e4c4085613871616940778144a63f16ac077931eac232384b07560d8a325832b07c3ab07a5410e1c985ab11023fec82150a1877a4282b06c7ad0ae9582e01d80fea8e70ed4a3956098bfa1e8a821d4172086206ab03c88311860b1ab02c8811ff640341619000a5bf04742e7830925be0582a96c2952a59580e461888eac03418416555ff9332217495655fd8f261862aa7c5ab0726553ca0b55fb803a003c05655f98086010417255f787624b52afac383042952263869488abe7044c75955f1a24e01a402e8470abdf002408055ed9fe2545aaf5c013001202baaf4c01f002202aaa17c3b7285e21faaf3c5d5077a0582af2c3a10f3a16dc41455e3877a50ba9f7c3bd27dd03f620780fd210d57862da84c30b26152aaefc889126548e621f9238abbb457403c55dba2ba442aaecc3d31fee545aaebc77324ed57562be855aaba710b423a55d183fa027c8b155cf8dde02dc13a55cd8c1e181c3f455cb8a320686202908681ef03dc0d082eaaaeb19fcaba55c983060604139473392d61ccaa00d2df06093fce9a683bd0baa3fca9d3c277280209ca8a6c0c5274d086e40b914d0435571e02e9126ab8b06c413a55c38f7e20caae0c2ab0f2a1e14a3255bf8a3256f62da84050a8556ee30386e4ab733fbcaac83b51fea3fbc9f78301016e23540f88276ab6f0f041ca83e486030edc2ea943906020582adac3a1263142d62da90b4a9ab16f41cf94d4a51b1edc94655b38a421652a7ec39f01ee53f217fc2ff109956c61c183d4ab5f1e7489c55ad8d3a01e2ad5c88f2b5321ec09c55a78eda037c80e55a58f2e566e2dc959aab47263c40d526b8baa0ef47fa8fef24d54cce1e39332ab430b9431f82e885530aa42fd559f83e65602acecff52769518e07d913905d60abca31559b81f63ff2accc5a70d6e20721b7c89306dd565e1c8929e826b223c43d8134ab2b269c419559383ce07bc0309092ab231a5c407558f853a55f2ac6c9a71126509210cd4cf0431562e1d883d4ab131a5c4085587a00e0f52ac2d00720014c4e43f88831fde248c9898830ab0716d425d554581d25512ac0c6f7116d55fe33587e4aafb0f0c1f2557b8d321d5aaa7c8892a9d085e44288af042d55e64908530aa93196caa455778dae4c92abac66b101155ce81283d2aae31edcab7c51121b7173c86d556d83ee0a2c11d55678b4a559aab5c2dd02ad4aa62e892a8aad316941c2956781d20512ab2c05d00c209c290fc39d052e0d641f2819306b20a5c1ce921eaac74a841f2507f873a16fc9bf932505be0b4483f8156aac34c940b5555f81d24072aaec3c1051a0f92a79c7ad021653caaadc6d70e9d5566377934caaaf0e4c80655558a3e1f143c294b4a2ab0ef42ea9155269936c62218db0aa430ef4a90555385560ca2a9ac08b2a6936866d08e75025a3acaaa8cff52a2d53ae1c985ab29d5553e4cd881ca807500c11c554d8f420b9aaa5c05f0245)))) (q (q (ReplayFast.packedGroup 6 0x5d6cb5c8b912eb255042cb90c90bbe143420285430eda1e745bf83470ff140e62cf975b0b322e2cb5c8b912eb255045c785eb0af62e343d98b89205640e2aa0c39b29f1261e1e4883a92631fe42ad8931130d4e3632f8434a19317ac7d2502ba19217a22f5c59f0b322e2c4d689b12eb65d642cb84e3271a2e2427784eb171e2e1436a84052a8212fc2f58593090243ac2a5902b24794e362cf975b2eb24e3436a8b8f09de2e229c6d38d09c6167c2cc8b8b2eb65d645c484ef09d62e3c5c284050d02550423884bf090200e4a0a80aaa71b167c5c484e30b3e16645c589ad13625d6cbac859709de13ac5c78b850daa4e3420284bf0bd65e4433290eb210640acbb557918daa12fca7c83a52ed6420c32f874caf1f1b2491a578d8db61e64414578b877a4b42b26c3812c995e2605f92b6aa13269c44983bd0b8e5422897c1f3225e4c12bc3c5c30bc9560605f9580a6234c2c3bd9310ad970e2c0a24165877a0592aadc29b2ab5536e1ae94daa8cf1e5ca33566d874a5b2aa3bc1ff28ed4abe1dd92aea7a70e7c9e95409806650229d2c38b2749572615a966ca4a701b492953478b624d1a960d5c9258104660288118a5f30e1c97c5293876e4a4a9a1c3b72685154e1de8552a88b0e3ca2250818b3a42029a8c06d26a14a6e1d8929aaf0b0c5c9c15779870a5de2a95c6312a555e0e3e98570a8770eb4a1d50cb8b8e432c2f2574bae965c44b7fcdad089a36fab7ec2e723920b92716d6fd1c5a395c1268e32adfb5bfc77cd6fd1df15e061c88818aeff16742cf8a50aefb0e3c0a3577b86e20cb2a6bc38729ad5de6ab98146aea718ccba957778c7a1062bbad04526455dce1d79424aee301ac89f4feda58a505c1bd8feca2230ebc888576fa6462e72bb6c3cb06f95dae009800901555da60228414aecf0ef4866549589725252ba6d74b1b5a5d346df5421a842179abb2c37706e20b9abb1c01b001a02babb0c0d502015d3e0bf974eaebf16fc414575d87624332badc59d0b3e2e4aa46c39f291947a628e91e8aeb3167c2cd8b86ae3b0abcb8e575788a23da2a21c38f2885579636b95e4aeab279427889dcaea7011420b5751870a051aba5d74b1ee611147c6574f830608eaba6c4431b655d2e22584511ec934de2cd85991a6d5d262ce859916a15d1e1c3958aae8b24e43e057438b3616646115741a1621044869863d05d55cfe9cb8be8ae7b5c2c5fe573b8c66105ab9ccff72b615cde3db8ed09217242c4735735877e0f0483e57338b36166458d57318b364e5ab97c3a1273220a2a11c5c7284555062dd84ba855b0ab4aa053cd8c024f32aa0c2af2a8153b61cf94ed05d20b9c0bf80f0ae5b16f425d572b82fe06040f5571582fe5c52b94c27f17715c9e20a800f0c315c964dd827f13655676ace8942a3d30ab48f453c18bfa4f0210ec5c9043a057ab91c3af07a95c865da947317815c668589718ae3f1e7c173571d8f1644a2b8dc59d0b3630b2b8cc54505c6150ab8bd3b10dd55c560c081e4ae272204a2757119f0a3e6c2258db6ae1f18e420854958c725252b86c3c70fae59c216bc5c9043a0582167c2d7059d47ee15591faae172eec13f8ba0ae130e0c1c38a7cae0f51cc5f257058b3a166c69f57039fea43c2a57c39f206a52bc1be5701a00e0f5ab7fc2511e1f092c78756fd84aa3cc2b7dc6090bfa1e82aa6c17f030a5532ac3c3872b0e543aaa6c6170c0a5532b7cd419070e409a76fcffb264537ae6f582131dbd42362f3908d02c535ae2ce859b0b3235aa1b3c5c9075e0d9a736cf171b3e04cc73656f785d21d7ca66d5a129995bd61c18387175d5bce1a08be4ade3185430587e884a70ee412955fd8f0657f2b77d44f204a56c2b76c6150c061e9aa67c5b7299d085e04b86bb042e513a368c0970d761b42b75c3b928495756aea90588e671ccc4d25317a6fe4c5c99256e98c6e1b9ab3bc5b721d620929f3c39311023feca0b93e7011659da465d51b05465a8446556e7822a56aca1256e58eee5802b71d305207a4d12129cff5119223540ae8253060922ce37a85d505460edc14096a103e6268444688b2adc340f440d56b5abfe404a459c8b310665ad412c56df85465a82b6ec7ad0dde20e2188c37d062209c2b1bc3992c6d348e0898d22ad4b0ed4b5256db8c7e1e8ab6cc35306b20ada061d68501861862063c05d018d47661ab81ad23b249a2b6bc63b03455b56343880eaa3b0e64b3a524b80360ac49254195832a5472b69c5b90a895b460978e90ad930c8cb6456cf801600240625493a03e524c2ca40c3a242007c06156cd90920adab65c6dd0f1a208ab64c0d72d8f1d9c15b56c585464b7e1da92dead8718dc3d454ab874652aab17c1132c5d03e62dc83a3014603e2b60c6b128f55afe0359090ab870edcae15627878a589ab5ecff5284904d61db85d5022604d40b056bb873659561df9654ad730e6c9e1569f8d725a7a165c38105955ade0238238ad6b0c0c0b056b384620a7ab58c3871035415682a969aad5f1f1428f8570ad5b1f143e786c6ad5757ac8cb4247848e0c12b54c0eb20395a9ea8b87b52d4b223cb51c8cd2a3534961da83bd1a495a860f9838910995a7e3ba8816ad3b1b64a3d551b85460ce4a8d569b871a2072b4cc60922d503b607682caab1b0ef4ac692d0a9e70ce416549198016246215dc3c5035a) (q (ReplayFast.packedGroup 6 0xfbc4a288811ff65f1caab941720024fb406f808b0eda1ac4af089f0afa75f44be9894511023feca0b849527d95f4e55985e8a8ff2acc2f497d107de2514be3947f16355f461f78f7caf6317bcbd857bf89fe5efabe7c883124614ba559cab313b95f2e1d883d29567138c1f783f108da1a6cbe584e307de0fc4236846f2fa2078c0ed89ff09c604fc40986030046004430a97a502021e8417597bf2f9e2c6cb2f8ab2afa3138c1f783f10d3a11b2bdfc5af2f7d5f3e50384e913d55f2e27183ef2f9e5f2c4a288811ff651fcbe6941727da022c35884bf286e2c6abe7c5c513d55f361c988811ff65454a0b57cb8b561792a3fc8811ff651fcaab57c9a08a4fb2be3c8811ff6555c2959000af4b0fbc1fa85ad2f4a1514be2c76d01be534abd2c3ef07ea5e92be1c5d9203d5efe1f983ef273e12f4bdcc6b12f6f022ca7557b18bda407abd7cb0f160a28d4b2f8aaca93b1404a4e57ab900a1e8a799cf330aaa3ababd4c5fd0c0e1b9abcac3910d72167440d52db807e253a76ec54525b6151a313c6271db919de311867682db209c99285b102d958b62d8963eab3f19a449f50278726409c9f6553188be46da99bc6670e354c6628892272039496e261850a9ab7284c35b89e49a9b353437b86ff1ab535366a786f51a99457e0bc915e8d831a8438f86c0a30b18842289184a487212492f51478baa4cda882c6630e3542de45384ff249d42ce32c9175114250120d4c05b03513b76107910c9bf3140c0588e069bc7083c6f14de98c7a5d626f3c26d019125be1ad952c928313d435b9080927b24f462f86bf185124f635d86b91859234e32d866703d119363ff9146835319340d448d1875e0e0415183cf04a6237a452c5d5077643bc37f88932b2922761bd962c90df03a4ad4956690db1bd48664863875e1724873462b817e567a2fbc3910d7242022f9c5c90b3a42322b6c3a10b624c6229fc33f2c1d12de1e1883c8697044c87883392b5506361a5818d039e3c4a0c6c18d087e5eacbca8f7c895f5edc7ca434b8ffe5eac0c6834b087e3df47e48fa52f2a076c0f08ef31e6a00dc91b88970e3212bc4a88f950cb2498c8ba82450192396a257d237112e1c64769893d05ee015c7ca81a7245e092c72d434b887e138cbdc97b503b607840e789511e263df47e48ef31e6a3b4c01b82f700ae48dc44b871922ca069c7e2824b24b6396a0c6c4af031a3c4c0e790b32f7d06362578fa5095e17ccbdf91e50d2610fc01f84170b6a07840ed97ab0ffe3f247ca8ef31e6a0b04315818d112e1c648bc893d05e23b4c1a585471ffa1474a97434b869642da0c6c18d2456083c70391911f850d2e3ff8fc903b63bcc31597ab0582078479a85270d321a4c32e87ef0f8a12dc2b685d71da624f417b853f11460d2c44c83cd245605b40a58e06896f14e48f283ef229212dc255847f1f86381c11e86192f525ec453a45f3af5610fc4a88ed3220a54c229fc8d311a225bc38c85f6895f10fc29f84af0a7e10fc32e91c2895f15a434987ff0cba105c20a84af09464524bd745698ad24ac229fd243087e5eac34987ff128214fc01f81db03c24f142f98e0d1bf2379c6f78e0b1bd20b04315820f031a225c38c893d221637822f9c693087e14fc01f91e5090e4f140ed81e12f5625042f98efb1dba3c54017820d031e226c4368863238a38ba2f9c53f23ca121c0ed81e1007e10fc79a807900ba396c779802f041a218c452886f0be6227491548a5a2ea218c43688a48a7f1a4cbd5843f2f7a012420b84150a7214fc2518dc702623b4c2ca85ed0ada0bbc2ee57c185e245e24a0c43f039e5ef40248417082a14e429f84a31b8e04c476985950ada2502bdfcdc71f2a11247d257bd9b8e04cc74c57b5af6a3e52bddc2bf05823a7abdccdc71efa113c7d257b79b8e11147be57b59efa11047d257b3914224f2bd8c21303b63bcabd7cffd08695eb63e98122af57200c7ac45f78efe17dc91457a98e5e3cd2bd3c2c51cf13f7ea638fdea6bf0ec42e6935f2e8d5e56bca8dc6a9eb53d498657a58b5a150abd1c50d1f495e862c9858d0a855e7e2eb92c8af3b163c2f85765872a5d941f254218b8e5082bcdc5b50a855e667768fb305823d4aaf7c0152bdd558e1cb9562af2f0de41f25795888a04c47ca89511da55e4e2d7916f0be15e461cd8822a2ef16642e1917720395e3608983b505ad5d6e2d98156aeb316b47fe5461873a064ca30518fa762463c3715629aaae45f40b05509a55a45f4a1251c1854621f2864d62907ad40ee14295b0a0732604a874931870e0a1435c92f12b6122e636a94ce87a30a141e845ebaeb65d642cb85eb0daa40e441045eb8b3e22e45c183af0bd65d6c5c7903b074a2dec14289312b6140eebad8597104a40e62cf88b917060ebc2f5859917165d6c3ce878f16fe2e441c0834507a624c647389250bd122e62f5859f0b322e2c4d689b12eb65d642be857b0b2e15fc1cd96b92f1a2e44aa08b8f20722e541e19353282a43e441286c916f62dfc3b687872382176c5c48b8d117220ec3d694871702047419d8930917326b44d886ef29122df40f98281017e0ee445c50398b3e5d6cbac954120722e3c5c486f320761eb42f5857b0afe4c244d2885b09ae106ca848576a077167cbad97592a822e3c864903b171143264d188590b3e16645c590390a32) (ReplayFast.packedGroup 6 0x13bc4f548638b3e0e144314db18b3a0e1c43142618c22182c3e6914f06aa595419782610e29288e5118ab3154536ae1f883ef1b6236e4221844b1b5536c61f883ef1ec636c47c3583587e60fbc3a0873b2e5960ce08a82d6938b2714c18c3cd23e9603e1e4980ea1c7438c1e9582fae2625129c8d415272160b61d28826b04b139c2f34a4d949a2acc5b84a3d947a2acc5a04b3b8dde135a54fcb3b21de2a7a955d2ab12895ed61ba957cade316742cd8b26aa3b0f0c86e883b0bb65bc2a4ec0eb06952716a4e89d5138a284c2ef8f83955a05aa4e2c9c51f060a542ce89eb0b8a27c62f389431fea3e7a4e2c9eb0b8a27c41f18a0d0b3a17844a189451fea3fec82c89c52fce43c44e64f83aafa0e644d8cab3136127c64f589f113ca0a74bef951d136e3e0c4d849f1af6a14044f889c52ceb0e54b3a57b58032004403c829d06be1a64bda81ee93e300441f983ef003e27c4ac185b50db212f40559801873259d614e967493e30ae440986030046004430a87a9020a27c4075877b1d1d52761f883ef09c6607cc1289d5293a27ac27589dd0d2e11b2a4ec2b9293a43cc2ed89cd2f5e60044d857af8b7a407aa4ec3c32a8218440118615003e52741cc8d5b305e0adcb78837d28260802a4ec6030c2a1e8c011801101fe60b425797af0d365272c17c3c3053a58dac16c3ef07ea60ae2da854ab0530ee4a845825b04a27544e289cd304f0a74bf35825b03e2754aa08a1330471674bc6582186b60f92c00c59f0bbe6002c0fd81f13c95f9e1a697e6b03f139c4f5580b81ce04e2c00d78d13fd28e62cf859b147141fe1e0829107ca0d64b76907f07e60fbc27184bd138a28344e6814b2ffe4e8c4fc507f8b8241fc4e65593928617a2568cad1137d41fe9c790f095a32b44a0a89b7155a281c140862b13d52b46556932526fe16fc1d386110c06008c30a86e7052e2b440ab8229046a41fcc009655056e0df41ed80190c16424c00895ad2b2560061f783f50a8a5bb283fd325074e16fc0ab823529d20f6c83f54e9a9d20f92568caad264a184430186e7052e0e9c1f883ef02965ff4568850b300211b2568c3f107de142c2374aad853a4dfc99286d7074e16fcc0581572742182c556952d07ca0efcbfe869b2b252ab69bf93250dae0e9c2df980b02ae5504bea83db2c72180c25782df01be170430883f107de007ca06837d04022ab434d846d08e646249de81cb04e92ab6568834b155949c6274847b24e14af636a93249cf303fc2a54e77874a4af2709ce791cee13347094b358b762cd2c0ed61325ae14c2c0dc13d10f6238c1e95819aee60454ad5581786860f4a6adc3f307de1b646ad581583e622de05f88b6893b13a424e58138b6e604636b9352b01f1c2c13b54578dae515ac06d007277151d62e9851128ea5dcac05c011003e5504abb80aeada70fbc1fa96d2b0130e9c0ab5215869a4852c03c3872981575eaeb9418b00b0e549d958038b7656d2bffc2a306761edc96f5023870e408abfbc5551d9d5f562df901eaf87506c9655025a04a051255bc7730eea2adabd8cf71092a38029d9c2ab069a0ba29b7c3872a25422634b8756946b28d4580809714d12d4605b815e94872d445598a429f3f27ac87789be9f071afc9d94d5b8b7a02a42614b458d6e3f0a54ad7fd2faa2a5259ac3f307de4dba576c0bf1cbd2a9e9a68a1a952b5ec425789dd1ab62a5484483ef0b620fcc25e801f00221b8405597ff0d3a0fd42ca85d702ce28344ea89b713f20e0ca604a95895e27746ad85b10be24ef42eb86110c165e9438897ff0c060fc41f7846f2f86059c99286e70d3a07840e781db040609d47798a07154e2d145768b3b166a2a541419432954f5e942578aa720ce13a4bfb8f9e954f0fbc7c186f30dee2a9abe1c011003e02b41f883ef08de356cbff86110c065f0c37383a502d20784c00c1e303b65e5c11c57f78de6286abe1cd5b2f7f4d6c0b457a58b6257862ec85f09ab7356caf084af14265e944d855e18b665f0a832c28d20c92cb659693231509356e50397bf2f62184430186e30c161c444f589e51436356c27495e0af7f12bcbd890890c06184437283ef0b5e0fcc25e80a92fee26c4bdf8a12afff0fbc1f897fd2f6211b2bfec4af13b95fee2eb8570aff31694a8457f7961e2acc51a4b1f8f52204253bd7f7163e1afc53b57f78d6e1ae45364f339e663c82bfac5d70ae50a1e106828724c9445e1e09116afe716c4bf8c5d70be15fbe1079404afc3083c85953bd8032007c0624287a77a0a1a257d7e1095d5fb61068e04afd7083c3918a76afd3176c2ca57e7872a55f2562cb510eee2b12bdac60300225f7cb3a8395034512be1f783f1095d4e7e34c82930e9d41c607483f307de559c0a1838f011641c454050898b5e4e7a559cab321120fc41f983ef07ea5ed42f797e58bda1652bf1d1791143228491b4db188a236c2a88c39d0326544481057c9af92555a983c2ab073a4c1abf0c43f2fb95dd6bba944eafbf0e5c14b9674afbb00640088078afb705ec0be884cafb30e544b757d7850642eabe8c5ab11ba4fb2559cab313fe5e96008813f003e2774bdf80ad2f4a381c4f297d1092a54dea9b93ecaf4b5e944f857d587e20fbc28297d38d3611b2bd2d7a5156627fabe3c0ff0a9157863798faca8ff1db4a694ab3956617a4be9947f2fa2))) (q (ReplayFast.packedGroup 6 0x27fcb788d5b2efd0986526977f14ae4e5c5168ab315c5053e54a8f8282130a74b1c4011952a00440b54023869a48ca008c109152a2ab453b81090b7e4d4c26a84b5021200441fa8023073216fc0ab81052a162ab450d41098212053c13083f5073213543058023003200442de850100f20fc425a87450e92055cb2a810512de0d6c84981ec87e3053c0d483f1053a1d3a1f8c14f0d320982084c6110c061bac0a78261152a27fc1fa974909aa138c0d485c90bce250c7fa85070d2e04247cf4261952a27fc0a783f509aa138c25785e9128a3fec1308501141a26dc509839126464a7c58d426194d22c3c58595971609053e1f983ef151e184430186e50b7a130c1fa861504c21e841cc814b029e287c9d989e51f91053e54a89ff07ea5d2454797af0b82135427185e712863fbc7fa814f04fa09841488a63153e281c3108a84829f2a5413086110c061b941fa839909aa0fcc30a83ef07e20d641f28377299a052c0a7925a87e3180c30a87a10c221b940d48011034627947ec8f411dee5fac7ea4261952a27fc30886030dca0fd4ba4839909aa138c0d483f107e60fbc1308a8f0b7a5ebc26185c10a1a27c41e0814b277a179c4a189451fde3fec14893a704ea0dec1af869d035a11cc2ee81c10f5a0b94a1c8aca93e32a3c26a8a9507ea27fcbd785c12e92138c4f84a8f952a29de28584d487eb2a3c55185b9203e2a544ff84d52de2170427183ef07ea179c4a28ffb0a861db453b4ab7877a5092551ca8f09aa2a54556850a951f2a8cb5c8a8f14352a8e54785b90c22180c1f983ef0dca130c0a596d2951f135400c80110a0201e455685b90c0618541f783f50a8615149d08a8101f61e8a540c29d06be4c6a53bc9b7142629b62ce978094c7281c2fb8b410c562a8a2eec3f10046006409185770bb9286ebea85bf07362a544ff86110c062b4441288270522286c3734a5b852258e2528c3bb225d290e1cd9640943f06a4a8e483b878620ea4f2cab716e22b043bd8b4c8c432a544ff93052512296c9638a6289ab5ff426a8a9513fe0fcc1f78a1f097a12fc87a89e50b2e16f42dd86b10b92290c2f2894511023fec310907114a128d614e8754943f5ff450f83f107de5f4a50fc4d50022007c05583f307de5cb430886030dca287c1f984d507de5cb430886030dca2a54568829107e613541f7972d0c22180c37297af073216f454a89ff26fe286c5684a1f87362a54b218ad0943758e483f49e587e60fbc25e8a81097d27761c795668c43206c9f68391143d135654a89ff0c425d541f789e5146a3db41f88f891436188426a81cf13b913564f28a3507de3db45368eed0c5a06a47d683f11f12286c783805b14ee0784793824d22ca228c44c922b1bfa3ca4726827509a929de1f789e5146a3db41f88f890c422772536c9e5146a0fc47c483ef1eda286c31081db13bb36ec22289dc946b188430886030dd61b9c55684af0022007c0598a351c01286e308860314362cd43734a1b93ca18841f883ef1f123db47d3844313b9279631081a90d6227943a68dab1435279635881a913ca1d4c3108a9513fe182c3018a770d3e0e6cb5c82612c865ccc58984af1a9a2a3a4f2c6b1053a29dc0ea89e51dd9286e5348b010d762c224f2c01107de007c9928faf01665ec45368e008c43184430190ff0dce2de454a89ff0352286c1cd979126a616242db90dd0c422794834c3c120d1286e30886030dce4e424f2c9e5143626dc50389bf0b8e1aec95f539194ee3eba59ac29d166943fe14e869b16692de654a981f13fd2cd60d48754965b215c40d4a6d842629b251cc0bf137d27e62d1851101d64c420d4c1a913ab2a544ff49b18a2203a424488d883531bbc0d48b79272226c44f28b3513a926c64d889f907824e445bc85c7035227143778a39155a0e64b78952d0bce611c87f8b2ca72306a4c0f5215820a055a82ed4972ee536aebee8daa96f327e44e28a1a96af0e5490a4acb96f22b2c9858b56966b166cbae4aa7876e43324d8c9f9138a1844305871a8c430d7c1ac96ec83532cd424389f9138a1c74308860b07e20fbc4d89835154e3dc47c58fab3082192c31095591dda41740158dbd03821c6c784824503512a9e4d88b3513f21cf499289c50dde1724553859d14252a9e2f389431fde2a9a4d8c9f9272226c2aacc621006e417259ac9f907e60fbc2718b352ab25cb44d8c9b1142555664fc86d90d62138c59a89c51436284caac89a11ff6167440d8391136d2daeb70934c958b0ebc81d4ab7956e2b12593c50b1f5d2a0630886032ece1b9a53bca7716d62a0435d8b26b08f008c30a96d8b08b1b8cab6545b852e516ac21c3bd219561061f883ef1ee23e2c2218faab07f0e3c108814693f327e4c1eca9502d51b461c786d094af2de45598a5693f3184430589f90e212cb64a189451fde3fec9a68b2d16f127e6c1e8a9507e2008c00c850b2f5e176c41a81251f2a3f2c769855513f160f654a89ff1b723e92c1dc39907c960e61cd83e4b06f13bc2f45821851a445abb3c5bb0dc928e651c976696272a544ff84af16262c2458083bd09ea4332734c1331cd1583e1c393449f0f0e041a1960e9ec75dcc7fb93b8939b0e54c1042619ec660c44e28023003227541e19373024a27e413089cd271e51ca130c3c30f9a0d54196837304c13d8e4e28db9940e) (q (ReplayFast.packedGroup 6 0x4f9cb0855c19ff622041c6928f2c2d0be60c1818505f257041f083dd06f9570617c95ad86be56ae0c0800f002e05fcad69658aae716aca844e138a0a528217cce1313da0be42eb90c12ae617c428c85d70c26183400b801d214e13fc93a55738bae005c01092c92f5a3932a3fc0e728fd55be0d0814b21e927161c089c485f30be44e0555b8f7e518a17cc9d105f2283c1c689c513e9550e15192e0a63f0a8c98f4e139c26003c0108527020a181430b82f90f522704aa18af70ef63a5aaacc69d1019550e507952f875e525ea4b930a9c2703ac4e04b318b5a17c24ecc0e901d6289217cc2f9270a4c949bf83a7138216c40078021020a059c0ab949513da27441c085b1002e0074a9785f10bae03144ec89c51661276600b860d21060d0c075800f1c262014a4880792e962762a97c08b0d62184c00e84e30bda12d424285950a1e27844f385a108f6174c92042f9830606140b4839b06fa0efc1ed82f91391547627f85f0a9db14142f854e9801e007405594152bf53bc67788eeaa973042caf354afa6fe58b40b442f985f2008400b81232a8552961c5965ca92f266ca44c8e907dd39962ed968085f3008400b812305f1398e19c833d15550be6010800f291203fc0c08183030a525c1be83a906720cf455583c107862a1c56381130baa545c731889305f20f744d38e65049a20caa4bc12f1da552260078021030a05fc17382e50f2e0402a2bc28f28ad521e1d39034a1c3237c2bd90e0a8d329e4a32ca5d0eea29f2a31c2a32cf91636361858d107e16242c8882706ea1aba2c6c37106f2209c2c686aea8bb2cd429e54558fb6456a310c3c503ee09dc1d1837d05620acc310809d01460092a1ac4e9258513de27b8c1909de304227bc4f709d630da9f9c1ad21794fa662b8c5b0f6a2fc249ec93d17422eac35b8baea7c709dc5878270a7971ed462753c98026002405651d98fa647629ded5a92aad4ece9f48160a75b16b4202907b0b2615129cdc6e128f54e662d188bea72307fcbc7532f8d7e483a98dd64f2896237a988cff721dd264613f8990a5e318c483b52d99f3e20f2960c7db0faa186295fc1151d5d496e1d8834925a23f8c0a75237aa5e0034885520f870e4bc41ea52058b8e166442b930aa03f407480f9424a3af0ec41f7476386fa1d8c412462183ee09c48188621047112de2ec84b6a04b0e14812814ea373151c9e58542a2b7176c41c512f870216acb2e51258b7e4c949bf8fd92dd144761a493b8a1ff0ebc875d5ab02c1031e0638e20a02f22047fd9557202e206286ac3a11049428e2ec85b1107a3e7c41f5097af1243ba845c385069241feab99566a0e31694077981ca07b0454ab7501f9246223a119c029009e4fcc0d54227844e08cc1be4ff189d225a2039c02b089e013c0394b0b8c0e0d4415586090bfa2c2a7ecc3a527b259b441386cb0c313e7e33188270d462a527c8c7cd02553e2603484369f071a8c33286189edb1a5c4034f278b321792783c6990ea9102620480a509793be6803936e9dbf3d647e582f91e25393e28885c30ab139362eb91d69bfb1fa48fd87e29b770114a4a84190c7a20a26dcc6a501061212008c0112e4d36ae00894ec9ab70044b974d4d802252ba682c0112ced03c600880f099f70044afe4c9380225ab2648c0112409323e00895c098f70044a444b79802258725b8c01128c52d36008920e96830044a5c4b358022521a596c01129492c6e00892c092f700444bd4b13802250d2587c01127910c36008830c8d8f00443634b0b80225192584c01128a92c16008946896030044a2e4ae380224eb2568c01127351b1600886c4959700449cc4ac18022422a559c01125b125960088964955b00448924aa38022447254fc01121d524ee008893a952b004486a461980221862012c01100492a3e1ca94e8950b429c303848494ef176c3e5883894d329a472b84cd1f2129a626584cf1c89298e1a890bc8c93192430f909694af16742e38b2c949b168c9884a3d807e104a51cc0d1237128b6800903d2871288e5118a2d191e1adc6484a2d8d7e1ae467d4a2399fe324c35d8d04943f0cf4aec4a1baf6648da509c72127d9283603c803b02ad281e76f88e093ff16acbbc49f18cba1f8a4f5c063232d279601f910a93ab17f43f149c586863d8a4dfc0e9028526de008823f047601fc851496f8726025c9974835906a1f8a436c37b06ea0b923d0c20d27c51886008863b27911856006915a89270044b869488891f18542498dfb091e37d2249c493092a3da230acf9d1c0a12447ba4611a55e3fc4877460b855649aa008c01113a90fce46f93b88023177c008817087df0e04c0b436786ce31ec12890ca8353176441c414f870a5f2a00fc3c7107d00663798fc48023053c5038011152a27fc0d4801907e60fbc00f8db913d6031425089bf14721bdc1dc8e4f0a1660f42de80a9098617cc3708a128c070ef49c7942480470efc01145dd869a42f226ac5c7260912be1dd886c87eb0f0cc1c43f19df238d2130c3c1051a41420a7c011029e0a6c54a89ff03521a643aa955b09c60fc42e484af0bcd053e54a89ff138a00440d4814f07e20fd41308a570b8e17944a18fef147a4abcb378a2287eb053c1f88a9513fe00446ad85c907ea12be4a18ff5002206a400c801f018a12847cf43f5b03e179a1f8c011152a) (ReplayFast.packedGroup 6 0x43c251fd58507a52896089957094430e1483f49aba7de573c9a6454b90fe513a16dcdc71da604b474c420f802205a42a58a21069e27244d9801113a2083c3b682db141e4dbc46f88e11fea3fec4d5978085b700442a58a21069e083c16d82df001e00742df8157015e28944e480170042048caf94a218022083c2a58a21149228fc5044a498c0a185c3f787a306c2521c1e383c5142e26ec30889e6945316ecb2546fb8e1609ca107ca2914121bec1d78a290a9600445108a5106c22984107817093eb1724443c59d0bc9083e52483af066a083c7b189f4841f27044d985b902fe5d6495185d7029605345378a0f110e083a537c183290e45248a1978494c31bec2a5833514c1294651086fb0a960cd41cf8a51075e29864f696f926fe283a52cc0df2eb1294e089886e94a306140bf80fb05d929261c0838314b928a62a5835d05f20d5c19a801113a226cc4e089c902e627ec1d582a326fe283c2ce93af25c224c435886bf13da280c4f085b9145128fe17c817094530604007801702fe1a640f480791bca1014bd04a25a9f205d24c4c7f913120f5a510c01102d127662818756935715ec87849a388de078c23648db873e5d6a465c59d2b0d22ce4ec96171569221eaec9724841f1dd410790088a9700442a589d08df700444e8454bab56152c1a48a088a975c54b2c8011001e005c03c869b02ea3c5a102c5bf301105d64e889b3050a280a059ce6315520d0c5664011ab5a00441ac8a6f0c2e0f0c1df860d0fca02cc0c08ede816729bc1df89c88023004453783c3142d00460088a6f078202ccad68a6f077e0ea44e48a09138226cc3da88ca816729641df83c115122a1c00b80210246044c0598107911a579a059c3bf07822a2419c82a307120ea4460884d26420f6c756401194de0f041df83c3075202cc0088a7d16ea2b0c57088db154100460838a6f07820efc1e183a90b9200445638a8315ca2a941c681f30546213444690f0802329bc1e08011150e0efc1e08a89002e0084091811306720f6c75f4011820e17242ce80110fde29bc1df83a902ea005c0108205105e4d343ac864f0df627043bc81230a9626ac49a98332e89152e0c0854b1df60c0c759454b830209340898eaa87e31bbc1f88251049a38ba102ca6f077e57b44e4410780220be453783c1077e0f0c1d48a7316ca2b7454c88db157102ce3b6801126fe003c00e8a6f06e220942dd80b30b2e5ae41e083bf07860ea44598107158e2b945528b2914a62d4c1c482a303e6221c94141078042003c083820515522abc51280970a965df2102c389040a28fc54b8ad9162e07ccb194205871205fc1028a8915a628a40f99283012e03bc43f92871b9908161c4817f0546236c5108a912c2603bc04b887f1b9a08146e748db85465a844469516916729bc1df83c3150629745308a71143a584c2a5d55110fd00463b68a6f077e0f0c1d480112c5a152c5418a5d14f2298453987b525125a8c4d1454b802229bc504876d2c5a0f041df83c307520dc42a588250b2e16dc45985c711b62aa43da942291b70e243bb8a971bda2b62459cac70eee2d4a2a5cb6515ba2a646f78ab8802329bc1e083bf078651a477080110d620f0c1df83c107222b7c2a58775158e175494589a11ff6206c9f6859d144a059c5b0454b95be0e4455e854b16e5004630b83c3077e18343f283c100222aec459839115be1ae47eb8ef7157a2dcc54d82a30baa2942459cb7515862b844598aa080230f0c1df83c1075200447708a4916c22b7c46d8ac70eea2dca56fcadf0eea2aa2524c6130c1a140c38d875291b716741c883c111b61dd42a5ca9b03e6152a46dd3971579152e1d487750546236c4d492af166d0046524854b16921db4309860d0c0a185c00892a3169e2dd45618ae115422d741c485d503e64a4c37f8b3c969f185c30687e516421afc7eb8ef716e62b7c3df8b5894932d242da85ad0b722d845248b7516da2b0c5708aa10b8e0e246f64a498c2e18343f28b210d7e4c8c7eb89991dee2174a278a488a972d243b68b4f0a0210146f284bf0b26152c0a58e78969f185c30687e51dc20e4459085a70d7e3f5c77b8abd15be2a6c15181f3169d3bde3ba8ac70f6a2aa2590cb21155d3b865ba8b6d15862b845508def871217546f6c1f326853796280948e969f2354ad14a758f6a2b82537c183030a29bc1cd837c94df29bc0c1818507be0df2537d035169e37945378a7496cf20c439085e694df29f41cc8a1d0b560e5452e817f16ce29e417c8a732b8225141ec8a6e96cf29f41ca86050c2e1fbca3287a316cd3796b2c839514fa181430b86990f4651a45b3c39514ba0e6450e817f29a63d8477b80df2f752d3e5a7903496431dd45904b4f87322d9c5a7817f1bca378c6f78de582fe084c1088ee2841f083c10982111dc12d3e007801d0155083e6f2820f1bd92d265a48b6d15861ddc5a74e79801e00842da84050976164c73c4b4996922ad43b98abc96cf2d9c81a4b498eea1dec5a44b6787320e545b34b69abfe20725b3c9ad141e27042d595ff27d92d8e0c18185072e0df255dcabb16ce1dd45b44b6196c22ae43ba8b62ac9f282450787751381587637083a52e9d500e1cb800f030605fc00e829b28065d3ab0bc0e7147d40ce1a19032ac231b8cba755fd8b5a14647fe88010ae957661e2914ca7cf))))) (q (q (q (ReplayFast.packedGroup 6 0x16b4a764a1d93da02ac13e8a0f13a226ec9d290ba935b26b4055827d143a2744b8483a907aa237c7fa8ade943b0f2450b49ad93a226b40559709075209f41ea88df105606041e589e19fde3fd42ea89e102c126b60559709075209f41ea88df1fde3fd43098605030205fc14983c50dca26b453e8ae10baa578c0b0943906020c0c46a8edb04123bf24d6c293075209f41b889b3135a280c35c8a1c93db0f741f0903493830e748fd49ad830a05fc1728a89135a03ec4f689c1075240d25b9c6050c2e1e8cb278fd493830e1c1ea88e11ff606140bf85a326165064ac389c114121db41ae8b7305cd2d8e0c1817f0746090250ec9c12012282417c8ab513f5278697b9438815702ac1ee89d113c228241a4827d07ae237c7fa8a1d078a2b7e9b889ba943b02ac1ee827d13a22784504834907ae237c8fa816913f616c47fa83a906e2060400b80211392048ca8b8113142e05749bf83c9104e3afc75589bb06c2095416f8ed9040a1cfcb5949e181560f7455d8170815702ac1f1948702d105d62eb960c81572b7c50e8a03290e26b413e800f003a40d41f083a5074227444d980ab13820f5c47088e711022494a27961313c227b49a38b630c1a18140078017004203fc9d6817496c727ec2f583d913cd2b7e50e8a0315be27441488297137626cc31589e695bf0cd4a438181001e06140bf83cd27e62b7c5b183a105ce1e7487b8a0906520cfc4e44a1da90e09f4149829d0532274450e93af066a09f4149829d290e0a644e88a1d275e003c010818502fe4fcc56f83a105ce1e7408053f393a20d0c4e053af93a226ec1d683cf274b237c7fa9371a1de279a9a3cabb02e54d0e0cb956ca66b0e1c50f53218b7620a2970c7550d461d5a96cc1ed007a079a425c05100f6212a110c221015d4a8e1589356913f150444f529380de473a0a0c5910b1e43d40a081a0a51b1a4cb0a52878b4e11ec2c350d18106129c868418d901606344085283851e40c24c0c59d0eea260482c51c189fe560a770c3470eea49dc77051a5874e5d7a8a6c00d001204a288bc391050a5c0440d50e1875e40ec870893092db25b49d24ef7878a0dec15993e2860f0e041834c8f86a2323a512c27f1ded10262de840893d70ed451249bf88c627aa4b7c5a5137d1b062d4896e8c3b1874360510d8c625eaa44ec377113918ae140862aa2070ce48e04b6387422d8a871c5ad2fe141fe1cb955c8bbb0efc2ee4fdf8b5a4a8a51cc04114711936318864c82cb17540b24b4186f22d026dcc4ad1b713c5e36694829e1f118c8e842d985b2053408142158712085212bc3b304ad0c461e2831085e70d941794efb87364d1a183c337060d323e1e28c8e9def0eb49b84ee187125a7a76fc3b52d4d3ab61a0928c9cf318bca954e63877e58da6f2c3b52a352dd614e964096db176c960883c96bb176c5a9c39b07862ca259bc2b30ed52ca696c90dc957b0f0c9b94aa586ca14fa389c51d0a891bee0fb969c8daf438c2f243f1874a2cda056cde50c2618340c0827d015a1bec1cb974f157a2a9436b871313765a1413e83f11e1e397a552c39704fa5d3c5528b29157a059c4fd86b1141e270450b838d14ad2ca6552827d030605fc1cb82390152007487e8aa115870f6c5ae4abd830606141e1837c954b283c13e818302fe0e5c11c808b2e9e1ac4a7589ac8df7379413e86fb2e9e0e8c54cd1af13a11bee0568de513a22a641d48aa50d621b5c36c8181001e005c0bf827d141e27841c385a710361bec4cd88e907a60cd403c81e4954b26ec1418a029533060c0c2837d074646ba37dc27d141e0e1c2d3869b103659644cd8335290102b66f281810306005c0bf827d015a0e5c88b9127047102b64e88de504fa0f3437d80ad16a646bc1d1833506920d0cad5818502fe2af4aa680fb05c902b637d8335079a04fc0568aa51532283a552c3cd06862a92056c17f074a515c05646fba36209f48a6827d0c2618141e68b53235e0e8cba7818302fe08e405486e30df61ac40c083c516520e1c1c08b7515c22b0c9f294db16d938be2d394d711c12d4e4d69487078a0f244e48a1702e24f945a94def87920df26f6c3b1204d2ca60c093b914e223845948b751ff6169cb584a7194e24ee26f2c27d041d37369f7825126992dce1cf91ae96cb0d7417c402f805e440c8864a1d87060e1450e4b63830a05fc99a4ab9869e2ae25b0c5a92ef12d765b1801096b30ebcb48947296a72aec5044b4f86924f944e483c513761c5e1418717269d2cf619b82a305952cde36b974e8df706040c186fa962f0e94a2b4ae5870a3f7a56fc18502fe469256ec5b10be12b667fa94b8959b0b7c1b04ab9a7ca2b320bac69f00f25caa056c00f003a09f455c81752c3a02b2569c73d0e9209d255dc56d05f12ae60c1817f04fa2ae40ba83a504712ae60c1817f073608e40084ab58b3a483a431c4ef10c52abe37984e912cd2aa61c285a902891cce399934c954b46bc55546fb87921bea2fdc7790ede17ea550c18502fe0e741724a9b8b3a60ca4b6c881128a25b252cc76d14b129d65ba8a7528712a661ce8a88952f14448384a91869e4fca544c18502fe2a1e17397c505c92a0e81382112ef129d653a8b6c94f31764a184a738bb24da2538c8df1fea3fbc4d54a6f870e0d14c06905894c341b4bc34a51a92e0da49704a498b92) (q (ReplayFast.packedGroup 6 0x4dcc3e583a90aea042c74285d315d628ec5978ad7067a2882742c3ed07d6161c44a81609cf3223c4968b489ceb174c59f4e6b81f65d622abc3e90aae356a718d3d328ce2b520bacb2b163a05d49864e29870e4ee26adc3ed07d6173c45f8d0592562d2267dc3492df131ee1f683eb18f5324e59990f315ad32462d7951c991f29549848a3a92370f9c1f683eb0b4e236448284970d6e2bc40b3891a98f728144f18c738b4e1adc97c4c69946e56f45204b798ba617545a1491b92362dce2d585a7146d246e1f683eb1236216c4f483e907d6135c37790df140a1bcc50c4b718d6e4fb25b6c6b72fa12d9e1f383ed0ee6168c88a941896cb24cc44a947296c71edc1da811d21b5155e2ab927b2f152d76074852e96b3173c5a48933112a2ada5a9c16714892d3e1e38a0e923b0f9c1f683eb0ee64a5448e4b4987da0fa408a8558966b13fc4f149158ba602fc1f483eb09c6136448a889521dd2ca650896b913dd2c861ca911e8a6714cc2be85349627052cb5b8104961730b42738c3a961307dc1b982b104764a0c0218016960b0f140d6827314e20dec19a82ba96033fd47f78dcc95f70a640c9952695ef4ab4a9c946295e70fac1f688be95db0f149b345578afa15ec3d9855695c716d4a69900101be2664a9a91da95c31b240104adf8d2e140423b4a4da61629344cc8581124a3c9a568c339067a3392080c5b110510106020966702012b2e14592688f0b1a1c0c98fe91cf24a940fd878500411fae2d88acb0fd658ec20847eb8b622b2c413882106e20e8431e87eb24b92b2e258970e87a30e0c1e8420b878a0a441a99366840f0dac1058207158f531c0a3400f87860e6c2dd800e90c70a144314ac39e260c0c7694ac191ce249446f8fef0762171c2ce8b6715690fce35b83f295772aec07380eb18e52aee63480e919d9069e1258053034d2ae631b86a50041187e30f877e801f003c5944ab3801e2d4a555c00f16b92a860078b6c953f003ca2e4a99801e3e0a54ac00f25812a260078f9e94eb003c7ec4a17801e4492507c00f2145188600786209413003c58549b7801e26da249c00f0925280e007959e93cf003c6ad49d1801e524a4e4c00f1a0903c600780f09377003c67d49ad801e324a4bdc00f192125960078c8e927f003c63d493b801e2de2459c00f16e11b1e0078b348d8b003ca7f4619801e25ea30bc00f1625184e00786c68c1b003c5844605801e2c121f8c00f16010be60078ae2841f003c5684185801e1b120c1c00f159506060078ac082ff003c55940c3801e2592059c00f127d02b60078a9e8157003c49d4025801e2a52010c00f0c31005e00780248023015c8bd400f801e05ac055817f0306083c1d182390296003c0568017004205c4b1c8e7502462b7c75983db025e3c62007c0ad0156083c0c18017004206140bf800f07e20e9455d82392d1e00444e88a0914062d3c50b8b63024657cc4e4401d8bae420a008c16729d1003e055820f001e00440b394028023274400882f9001e02ac10791af07462a24ba786b113ce283c056801d200e02ca00ed6b1221e169c5904011801e02b4055820f0302060c0c2817f29b63fa41ce86b10db2004419a834f003a0bb43b680c30c0a0f5c46f88e11fde3fec8878a748c0b0d645798ab915f5030e055820f001e05fc0c18fe90db200441ac89e6803b02ac107800f02fe060c7f486d92042007487e4011830602ac1079021003a43f4550400f8156083c0c0817f0022181400780c303c9003e055820f0022003c302c0ab0c2618141d180a92c21003e055800f018746bc56189d0802302ac107818302fe00448108239074646bc54c89ac801f2aac055820f0c1a18140c0818302fe079c34f846b001e004411c83a302d1003e555860d0c0a02ac0c0817f03ce1a7c21f820f0c26060c061800f2bf61b8c90e400f8c0a185c3d180ab041e080c0078021090e02a4be388b281872aac3068605015606040bf81e70d3e10fc056820f0406184c0c186171fd22a84371814b090e46bc4e895b7018626ec71490671c612aae055820f0c2618140c18021030a05fc17c8b6525963fa455090210f2e46aa4f3c9d10bb202ac107818302fe46bc1d185b3047217c40558181001e060c00b817f003a14142818079015e07a43a2823a9377279c05f89ba95332bdc17c8ae1155522ce30286170f46003c01080ff02fe22cc5a48e6b20ce3a12532c6b129d50046055818302fe46840084a5d8e8e4c92517d311217528768788ff71fb927ee37b8aec93db0e045ac49b3812e5344a2749ada35e28ba372c3ab12610fce2d3920e858b175ca1840ab943a0a4c0558a1d05222742055d831015502ce1eb974706862b1a055ca1d13f602cc1488a1d079202ac4e886130c0a003c0c18017003a46bc56f8d4d0dca0be44d98a03141e1ae45b940b3942e27ec50e828b015627b450e827d01662d9419a82c5078a0d841f98ab915e50fce1e29709143e2722162c6050c1a185c0c28b4d06fe0b140c081832bd20ef446f95b113a10b160c0818314ca57a41f940b3815627b454c86050c261b9450e860d001e060c00b8617030a05fc00e89ad169a35340a6815105f21e8c0598e7d1ec23b946f88f5d058a084c52e40b3830a0aec0594eab9fba044ca644b63878e40d2570c8c515e52b7e1d19034951302a436c8b6294fb) (ReplayFast.packedGroup 6 0x104c208970f001217f48538f8f1bee084c7754a3387ce3df22a5c0df0b66115c0ab88db0746297c53f82c314a1115e243891507ce49547be437f8b422b241f383ed07d60dfc2ea88d9123e263c296852f0eda037c5258ab116de4c2cb589323157e1ac49538a7a86ff16845648001122a0fb41f58b6706fe2c3422b85d5156223642a58a3286ff2b242d083b107ce0fb41f483eb0baa236445f8901123e2684296852f28720dfc7424ac996aa2b2476d8a5495932d542d0891516220f9c1f683eb15622ddc5a18b7909ca2364482891f093214b4297808b0ef6037c46d8ac895630f9c1f683eb26fe1db4296891f16f2236254ec70703512a4e46e89f6951b27bc5b38a1094d716cc2eb937f264a18dc3618a9503521c1c107818321f636e424289190409299e0008a0494972d2c5254a398baa2362489c4112e1e18f44104871a44e14ba22bc915160e2c3496e8a6686ff1fc40968456800b0d3c7a4400186fe16844f78a6b0baa2a34438848700024e1448a88d707ce0fa44ed8a391416175c28c867300090dfe1f38a6b07d60fb42ea88d9120a244c24b86b115e626849a68adb11be2a3443885b1075e0f541bf8826951b0fb41f58c7290e329ac1d78871167d29ae4898a6b14222a3448991af075e2a7450c937f0eda2a4c1f383e90ce61154481898506921ff254ed1af074e244c1d7891507ce0fa42b6938526fe1e0499293890c6e1ac47b38a99153a06a453b92b0953b0f9c1f58ac916aa168424b948912192a4e1d38aff1672026c54e4a8d922629ac8d783af122a2c4458683a715fe2a3404d8b0294d70f9c1f58ed89227245446b48dd8b9e2d2486c977291af13cc4ed487187d20fac27485d112264b523f5c4e909ad05d61f383eb16d9026e05f8b348007216c59d93608003237448a80010006293c04d8a552f4a1c74284409b8e3a2ac2002c45528962402001c00501362de4001409b8e3a245428497a4800b39d4001c5a9070a0ebc1f683eb11ae236474288e710fe4ee4097814480030ebc46e8005000600041f683eb164a28dc1c28a6b152605d459588d711b222fc4d388e710fe22349829309158a051c0b18871013505d60ba891507ce5e943f58f7c82eb0e140ba8a938ba62c520bac3af02e929ae1c283af0af6169458c817594d60f5446f8ff51fde0ebc0b0810b163a5dcc87885d722c205d43ef8ad494d70a0c549828514d60e9457f8b2b2a42287c56a4aff8792283a46ecb73070e24541f383eb15fe28cc51b93450d6e13cc46e4aff922a3e0c35b838715fe2c541d783ed07d20fac2e984ed11ae22fc473891107aa1c8c26b4f8387da0fac97c85d316062c541f383eb09e65f4276cc3870b4e3b6277ec1df03ba11da5a5cedb16953b963bb90709db70f9c1f685a501d25f3cab4485f91d2217c98e83ce9db31adc46e93449cf3175c718c5b30be12b8e2028ae30eda52b4bd086b12f6e43d26adc33f2df13416579892b0ab1324e484849e991f1db440d86b12959290696b95669237274c0558a18922b246c1f483eb14825e9427184ff13c627a42e98915137a0f249b18a0f0dde0e9c1d284d7135e26d4b89891098f70e9c5074b3587d20fac2e9909f02c529065208a18965304fc0b44a4194822cd45944c69aa8253e41d3816896532ca44f44b339cf25092597d42515de55a45224b1da84a2c72594c91b0b6217c42eb8591148217541f683eb13ee278ca0a89b51652274c1c1867d140a53e436a83a7074253144d789c313de584c2d291ee965317541de891b1026059c4d781152b1a3a1450585a51651290648d85b1148217c42eb891d923a27da591c5a923de513a48ec5d5077a045448e8e850b5216844d7938513dd290628289e91482281256dc3e707d61c8c3948496948317541f483eb14812b5e48995f6956317541f483eb1476291c520c4e92612244e3798912947327dc48ec5571415246e48e84ff13c6247428284ff09c6284448d85d313d1246e63d891a923b247451c8a11148216b42f885d9143129061f683eb156229045a38a450b4650dc43f88d90ba62cca520cad7148216ac6ad4ad78b9e0fb41f593991a092ac62d981670be217042ec8b5516be2bf42d18115075e3a1251cc91d147204544fb4a398baa0ef4415891d14220fb41f495e71d0a223c44985970b56169c2d1892d134e17c42c7859114722b5c59192d10ac21eb45588c8f146e31a45258a47080a53143c987830d2e2b7c54c875503ba203a558c5d52bce223c496891d14220ef474285ab0b4e165c2f8858f0b222b5c5918adb1126269c96881672ade2ac45744b23948a55bc58e4adb87da0fa43df856094730fa47628a110baa0ef474285970be216442c795e71126269c2d385ab123a049c56b8adb148a28dc9688405034243d4525920114712b6e56b82f12bce224c4d38a110baa0ef474285a7123a059c1de83e707d23d9c2028b1d15d24b44558c9c5164638c45584ad7942217541de8e850b4627ba48ec5d70be216cc2d785970b16438c2a78a1115ae24742e98b7914762cbc59c8c9301d20d0408993bc923b0fb41f588d910fe263c48e8a4116320e4ca0b95151f4924761f683eb11b221fca1b891d14952b5e2eb8a1107da0fac56b8b7911b2161c43f889521e22b6c3e985750216579c5aa943714a92b6e515943715b52b5e2eb90f3157a))) (q (ReplayFast.packedGroup 6 0x4f941c08c4f0ada2f6203ec07d018221d40fa4a37874628dc6289577169e2bfc9bf8c4d17de2f049928283024e044c19e8ebf11a23acc5ec823105be5d6a51bc3af070e28dc6278f9117de044c19e8a45276528de51b8bd9070e0ebc1a496f9277230fc47080fb28d63fec61285a7268a206440d8c4d0eda1ac49534a47945e30ca51bc387148e313c1a293b911be23847fa88c11ff628da523c3871f222fbc19b93b911be3fd48788a458ba630ca51dcfef1fea0e8c0548c3321de57dc5e08c4d0db24a0a51bc3a3071a1dd482c91090b4e1ac461280a92956037c61982cd21de061c5e081f7048128ce1b8926a94632f644628b8d11c22514b3189f5180628ae0b38c4a944f22344d094392bce28663d6810b0045208614d96548c170efc1a6860a8b3f0e14a89430995122a642b8409b8bb614642db8821104e1e641b88aa1275220fa000c09b0002167c1844a178c7a1042508c7d30045282e1cd89c8940b1a343ab49fd8b6e02b441049f78f2e60124f7c2b327b527a6649888493c71f3c3e2802093c316dc412882106e61b6c36486c7153e44a449f49db870a04742e793b293a70f1c3eb88409397147ca5a49b5907e0dc4362c6c50b2a1a94413433b85460cecb7249af8e0616324c2c6dd105124ce0fd81f924e917d681d85f511bd24be53b93250cca0e9c53b897b05f21a8c50b40a5952a2a848ad83c90cca1c5204fc09f014a005a48dc6310c5e469224cd4a90931243635c911687d70d0c714400181360fac00043e9aa8205c2000c3e901360004508890d2a8228144f484ef122b40ac984490d93c6166c184490b877e23761cc8b7487d30fa404d48d787021ddc48583d28a5b4c949bf86c3015a1c1ca2a43e987d20c242cb852d00022aac50c45f98b7e14643ce80fb0a8d0fa61f489f68613172418443ed8e0e29da1f5c5c907d60fb42ce88bf128a221a2fac1ad13c10fa608a83e88a9716745309058800300040b8430987da0fac90942f385e60c22296c59d14210fa604d83e907da170c2ac892d128e2374486859b0b3a14b45188a37149e55045239837147514b62968af915d20e9ca7c8af10bd213bc575452d8732278c50894f9140a60dc4f444b18e1659ba22ac3a70b7e36ec10280492416106431c91a487cf00fc97d409b93fa000604d84b102ce11540008a4516b22952000c0010b4a14b41f383ed07d6236448f8b5c8a5b115404d85d50b9e2d7a22ac4b102ce152a000c09b000217d457785cf0a5a2bf448a8ae7169224bc4998903112a509487883b9159e2a2c7c88a7315ea2bc422a8aea8beb14b40b38a190a9702ac508809b0a9627da2abc28d16ad152e25b87ad0b9e0fb41f483eb022a158449588bf0b5626ba296c09b00020fb41f4852d15de17341de811514165092296c3bd0a5a1754599452d8a5a026c5a9452d896214b404d85570a962d645a3455781362d645ad454bad72152c2d58a108a97026c1f683eb0baa0ef445f888d284a27da296c557013627da258c00113a505d69a684cf27dd026e00089d302ce026c2a58175096226bc1f383eb0bea5f4435f89b5143258941de852c8beb16a41f683eb14322844502935b25ba17543588a33136912c687984b082eb152c04d89af0b5205d424383e707da0fac50888d726b61754358923e8a97026c48a854a89632454258854b8a96276a258ca0514e6272c1da852c846707ac1f181e88137175c4f191fd122a175c1f385f90bea0fa42f78f951efa026c84a84b3094612c47898e070b2a258c7e185190aca3f2c4538ac31de6084c11948d7800224544f189af1236235c0ba8a10921b0fb41f48d049217242c2994901aa921a7a000c9150002276a001cffb1102555c52c9000800327a4000800307d20fac2e991b1069227bc502890d0ce613b422a8a191202240c487898509ae1fec3778a7e93df2a4c2d7800307ce140c87189ef151a53e436a83a707422084513876d01d614cc1a58927145623a4879966314312a36546800288ab0f9c1f4867309da115253fc7ad035129ee2eb9160800300044f14a6785560aea528c3491c51282e86c8558921b13b45284003800600044f194310bae2a4a04dc3e707d22432001ca05122a276c50589e909da294450c8f9113960eac48a89db13d213b41f483eb0a5a174c04d90f1143222442ec800294bf175450e4a518ba2026e1f483eb15ad0006000809b1409292e21a84370bfa002420a4a39882a3f7a1bfc06d214d026e1bf85d926d2245404d49bda1a64954bad491d886a4ac454e409b93b60ebc4f489bd09ca026a296c9e9013626f21bfc37f1431126e1c0931a86ff0dfc24d852d21c6247224dc49b14cd28ce04b9240938716a4a52490d9b8e3df48f08f948937138c296837f07ce4b7487c85d5136a270c519937f270a4c9450586b1121a126c04582050a823df2486c90d11d2598a519c3ed07d62c8c4d7452d86fe286448a89db0a5a152e27289e88a5b152c48288df0a5a0f341f383eb0932022c0b483b1291a0fbc4e1454b8a5a0fb41f58a388a5b169c50844578cd2455a1bfc001140a27bc564837f08ae16841f683e707d6175446c891f0a5a1db429788bf111a21fc1d88e85079a3b6c0898b2f01d628ac51387d306a2202a22bc5a115920f9c1f683eb0baa2ac446c891f0a5a14bc243891507d2115c2a58a332162) (q (ReplayFast.packedGroup 6 0x9f40fb9011149e4e6c5f78c030236313419e807c82374b74a8595e51896313cba1939681c7314c06780c104fa314408d8ba707220aa45ec80e3189a0a14601839907824b1c5f792e32c86313a071cba705522f641c880c104fa175446e8c0301c6313c1a2830114e206b45f740e3872209f407182bb8baa0ef41ab8b0505761bbc1bd883124d2269c05b889327dd23765ec81671896167451885fb87822372154c0c1055231341428c03143228aa154c5d50552300c2fd8c4f06022fbc378c2ab069e0aea2fdc2a918060e441ae8a6701c5046e6288c53019e030413e811b17b20e342fd8c4d0de222e6601952100fa0cdc5f746f183ee0f04850898f268a309454981670b3a312a2fdcc5118a6033c08d8bd9071a03042fd8c032a42038a2fdc6f114550c061c38207a5163f8c29f411b949e300c1c3901101c7287c5f740c184fa17541de8b8d01c6300c1c2820718a2046c5ec8301174e0a140608c4d184a17ec7fa8fef135620bc0d881ad17de1ed4adc8c4f06e225ea2fdc87f11be584cb318c3f1172313a180c20718a20e9408d8bd901c6300c5c6827d282a30942d48301187e16dc9e18e77189e31341a2807c860303bcb09902510fe0cd419b83008237081c6288b8d01c6300c13e83a102362e9c1428c4d018253e461240c1877a510ca27809701820cd443f8301ac4e2fba08dc11b1719081e5c680e318060e1413e85d5077a081c5d381f702362f64b2d88310dde0c04821928f06e2053c85088de86030ef444688e127de0f4c05b833704ee0f145f74207971a16ac0718c03070a09f41de87011fea3fbc4d581ad17de539418093ed040e2352071cb8d04fa17ec62880e3171a2f641c5875b87824b1c521875a81c72e342fd8c5107360f0413e80e290eb47e462545fb878209f41c99625174e17ec5ec87012b722fbc4628c4f06aa589a380c5ab10fe263cc1f93ec8bf70f0413e839501c721d41f240cf98a6033c0718a7f18061c042fd8c50919707dc145939a8bf717541de8bd907020f5446f8fef10621bbc4178ff527de02dc47389250bf6312c52c88cb189e1ed47b58bee91974c9436a8c25270a30fc22a82931c263c7c1fc8c148bf70e0452c93250daa30942cd85fa8e0327cc1228bd918061c0462585d5077a0e041ea88df1fde20c43778ff527de23847fd88cb147630949a285a7189a483c82c828f0d6253bc62748cb97b2300c1c08ba726463094619867d099e313428182931e551c0600085d5077a0e041ea88df1fde20c4417864f1fea4fbc4658ab5158236c43b787790e0129fe53f8c5295630f042ea81f7051a4e6c8508c251286511a53fc291258e29fa54ec0f303412a4e1e081f7051a51ec85086b12b4528c662790591ff628c253fcbef024e57ca378c2950b3a0f042ea81f70df6428461289430bf7609461940e3819e2f6462985d5077a27cc5c6838b23f2312c3788c0307aa237c4708ff51fde2204af393ef105e20c4b0980510c9e30fc0718c510bf6296653f8c4c8bf717541de8fef10621bbc96e8ba72dde309436a94f92722140c3a6837106ea27f433095e881c700041c583d511c222042d59587241e505caab86a100f6038c2fd46f1971a033c5ec8c530de2314452a8c4f17b23b7c52c46f1ac4a2e9c37885ab078217541de829501ce23149569629189e21fc08990a117de0dd4b2a4a558736590a3adcc4f25c62fba067cc530baa0ef4067839f0eb6312c2d98a5518a215b462793e517de0f14155901111de0df45d381f103fa059c601942706920e0c46f88e1219240bc9d98fef115a02dc377810b105e1eb481b81b9036e279c0c180f10d620bb40c395f494ab17541de816718065d1c1c38a1f11be23845f78ff51fde3fec1e282ab2bce20bc418926b02161eb4377833514aa0ccc62781b72df230fca4691e9013e30949919345174e31340fb828f01f22c6a3adc0cf18a6177c3ad8c51151605c2546ca1d17dd2a2ea858c4f27ca29669638bee83eb07d4a96475b8eb6313450c8c0315825d1a50cca4f174e5e544c78ffb1fea289ca8b8bee8eb700042ce82450baa0ef44f9871d0eb6300c6d8920f2b0e5d1c31288df1fea3fbc9f7882f10621d643278701899e1c023add7d91432313a067cc53171a046c5d3838f23f2312c0678c510eb6313452c8c0314ff3f9c6194a598ada313c87c8c3f27ca559c5f78881144d1d6e0678c510742046c5d383bd055253e452c40cf82362e9c15c89f3019e300c15486f1989a404c4c78fef261230ca154c3952fb21bc4a9640cf800216ac1c785d5077a56c4907958711be1af435982071fea3fbc46a95e7105e20c406783010eb6193c1544a19877a4e5c16b942314322fba0fac34d03e92986c17944694b33094b778c0294ab0d441ad8bef143a300a527c28d2b6e21d61ad86f1869a313c0fad3e517dd046e1ce81f72a420a2c0c9902117de55b404586b129d631443708c250182300c1ac95b6818316a41de8b61285e5d4203ec245075e09f41428ba72a4207dc5f7807d17b2064c810808b01820e74ab68b8d0d622d848138c250dc23142060c285174e07dc13e82452a422fbc03e8bd9204217540548c25143e43c41c38ff518a2250c0609447189501f62ea83af07020a8c81793b927661bc437988df02363fd446a807d27dd030696e8c4d0e2e2f04a908bef143e) (ReplayFast.packedGroup 6 0x218e3e481a8848f2234447884d119a091a2f9c5d30be51d6e1d28a0e8bf71a6457d880e8be71bdc05f90ef213a50d22f5c5c709ce0c1e23d90ef017e1bfc95b42f5ad4a43c2161c00d0a490af61ce819305562a1a0cfc39723f60d34363819f296d0aee1d882831fca4c12094c0d702510aa61d88383255e09fc7f2421590ae4162103d29f20da3c9a094c06b0251051e1ad95b6823713bc2fb407d80fa312c2e4807d040e312a03ec2150236051c03e80ab146e300a103c11b028e085499286cb0dba1ac4a0a8c2526fe01f4abb8c4d0b7e0e94a238945120e081c5e083c903ee5a3c3b18c33127e4e7454f808b281a081210acb8d0552300c1c283af028e046c1d2807d10ea4b7457f8c4d17820a0c1ea821511bd0aa603e811b015605aa103c2151285046e5228c51028e01f41038c4b023628dc0b38c028237051c5c6811b18060ebc15d8c4d05522f04161807d0792497461987ad05790b0e1c9888d1fea22047fd88df2aae505c80093ed07aa0f4c161808b0d6209f49108bd8857b051c0fb807d07920ebc1c9820313e6058c0b080b7017602f407188e107aa09f41388acb034a2fbc1838bd9073a064c81097b92ad90aa61418a4682372e340a3807d072e0aa45e0828d2086223408d90f1189e2fbc4628b5717b10aa61548b8c82373e4408d42bb971a01f45398bc1055316ac0a38c3321de22344408ffb2aae505c956900127da037c0458bd90eda1ac4a304207840e314205cc0510172038a10acff521de30ca071c8811ff6038a103c59d028e01f48fc83a3040e2f041e481f718660df410a8c03075e0e1c12b8c4d09de25048739081184a09f4b60425783ee0f24385828f282641449d387670cd6184c941421580fa0f240a383a303ee0df41508c330b3a0a3483f8335042a31341ec8943128a58bc7fd8bef202259545ec9059189d08561e4837d2826603c15d876722865b32103cc3321de3fd4103416f817e4eea0adc3b909de02fc2f9414780fa2e9c0b7814718060ebc1c1821518a20e9c15485c918962d3c57f937f264a2fbc5e086b103e609fc51295b10116237c10288d504ae0a8c0ad812717b20cf416f8ebe855305bc10a8c51074e051c6018ba700fa0af46258b4f15fe2fbc5e0827f143908565d3814718060e0c1d7816f00fa0af462585b305523134142903b0d7224c447088e50b463fec4b58c3f102e08545e085d926c61bbc39b84e30be108560f98a25042a022ca468bd885530af4625814718062e9c03e8a7305522f0215ec14723e9081e4a18886828f05bc5d3807d0732051c62682070b7e02ac9bf93251566312c31b85c1186618ac2778bc1057a309428586e7288e1a8c0ff894310763fd48788bef165a453c8a18bd9189e0d1c7a942bd80fa081c0558c4b028e313461984ef0bd205bc03e82070156312c0a38c4d0b7e2acc61984ef264a1b242e0937f0c6e1ac44a189491fea25ac8788bef153e1bbc39b827d1cc5081e0b78167189617240a38c4d174e314435c8391210213bc619414782de01f461985d3040e31440559541264a312c61286b10d9e1b0c2cd9825128625147fa890721de4e745e0808b0e160a541028a9f028e037c5f7834b17b1081e03e816f0732081c5e08a732a5a504c62583350f5a167415d8bd90bf6260462742bb94e6312c14a97e72f1a2fba103cc330ba605bc8778ff51286059c4438c4a82df291415d8c03075e081c5c68ba700fa27cc0b78c4d050a40ecb7788df11c230947fa888102c6058415e8bc105ea312c57f936307421c343878bd92c2630fc05689e115190bd600083af2076238444082850bd6218c572977d019a024442542bd974e05bc626862b186505be15d8c03174e01f461982bd178229cc0b742bd875e09fcb9c90ee8577081c5c68ba700fa02ac62585c90bd60aec6268c3307b2251444082bd255a2f6215ed0f913ba30fa15dc0ab189655046128c33289e41bcc124207971a2e9c6288207180629142d583af126231341c7807d05522f045398c4b21ca16ac1d78931189a01f41548bc10e160e3c13e87011fea058c0b080b7301e3dac0f88bef11aa0bd454142a984fe291a103cb8d174e31442d58a45040e2f6415496b518990aa66288b8d040e2f64b2f8c3f2eea309403e8c3305762f049b4858f055216ac43f898f2aae5e0406f876d23650aee1dc90ef111a3fd415e96a0855330cc7fa90ef0575081e5c69775184a01f410382a9189a404c35c899929d62174045955701be1d6c62590df0dde30cc81f89dd09da30fc9d68c148eb7404c4cc89250b560f6461942a9971a01f461982a905772f04539816a85530e541c78245077207cc87780bf0192223471a884d07c60a84962420780fa09f43808ff5028d07d61ac9068828f5f9c08dd0f117dd01f6629807d1782184461940e380020e4c2d59557028e4d14066802d10d1033e1ca82ab258a289a060d5910d2e1d5c4c987550cc6184a03ecc53019e09f4071807d17b2046c5d3838901823134142875b1805030603e8bd902362e9c1c480c104fa07d4601820717de0cdc53881a503620c1c17c93ca840f06b415d8a71068a313a0facbd9174e0e243ad411b80fa2f640609577189a22e45588a2a80fb030403e8ba7023631341428a8b1805046e03e8ba701820e9c2ea950b189e07d460183830de2081c5f7407d8182)))) (q (q (ReplayFast.packedGroup 6 0x489e1e0828d03ee0e5c15b904915272a4c1304e77851a07dc1cb8e76a10360840d780a0910f0acc0dc8886862b0c548404d698b3616646b452238c5e588a910c42d0cba15da8b7c58922dd36ee8c18dbaa43b176ca86521582623b1a825c6012095483ea78979aa413147c3f251ef832621b481051db8a3247a48ed8078a3d300fc01d85449b7736ec38a51db80be018c96451d3837615ca8d9d09524f20cba8d5c58b0b12305493c8572a343028c0a5917d823e4a8a894d15d279244a2832c19703d139de8328e77047545ee8be96caa2b7445c2ba512bad5e0082894d667024544962368475007e5dda890d7bd1eb1445e91d857080cf019c02e81ec9f4f17f49044f259f4e3c927d6d2572d8e20327d3cfa91f4e1c9c7d64fa98e461cb47d45115a4de08f2887c6a50dc544060c994b7204143b69e49196a1cf0d7cb6a50e58eaa4b8438d4b1f93262c7a86cc35f20be53dc34e95270c7e278a864ce8d1b6e04b4763463b8b16305495c8570847f08fc31d8238a14743ecb0d50a1836e04842a6509face60df2044c01701460222846c59d0b363322840d4e7004108ae347822aa0e30a8c07394f28bf70d742fd4e6593763992837c47b017e5042833c519240140d6236803f08e940562ed93688ea71d543a9867f0c2540262c5946ca00f1e5434588109fdb0a64abd4fe587560eb45da4d0b8bbe342a7f1c0cb1e2d3f6661784e718793e7e54a915a96a71e7c5a94f838a3215c403691609ccb1f2c40386971cc93c7e0c9956c9dd71dccac34edb89de2f7276ccbd109d62f52732c5190bb61f2c732915b202a15c2755c3a50b16147c4128b3b104d3a163d488069cef010c8954c03a236300a6ffcdff1891300e6018c449ceb2e14609961317a137fe5ca8be32cbe319a6fec387070a2e4a3b0c7a70ec215c24c2c3a50f1a26125a5c337263d02865a580a1002d37ce9ff8b8b01ce2f5a6f7cdef09de139c6144def986e13d46104dd5976e43bc5ff4dbb83f608fa6d8c1f71bdd35b61d7964c9a3f318c6228b5917bd337e1a496f28fab1f5466f82b729ce2a52685c4f72f453416616936f17d1337e2fe86010bfe0adc8804cdd80ca423a649c5c92119314e365924923493146354968295a3314c5688c511a15323e9fc883e98a72b446294c738242047c00b4c5386920d0c66f4c51868e3372627d36f17f131365e486111875312e1f78bcc987f14849be4c3387460df4a7381f70e35309688d8fc8982b162c9114c0398c61dec5ef4bef98762f545ac8c30949b31245f180eb18ce31245268be295a30d045684bd986f6517a5e0c2ab06652e9e36f86cd00412d2e5a58016971b16742cc8c4696f31f843ec912096ef12040c04b7383ee0a2c11c4b6f8c46501a5b3c7730a612d8640382df101d2d7e2c5852124292d76342869100412d6e28f857496b303ac5264b55950a16525a9c40d2f352d2e5569162832b07dc1458194969300ec1024b47820a005c04e8204848307ec120476b8a3e1daa5a1c01b0a4249d259fc00b020a08120cac3a30329028e04e80a296771b743d34b2f8b322cba59cc2b12d1d23ee03188fa966b121430786070fc92cce0fb828f04712cbe2cd8d6c965b10bc2374b2b955a0df2592c3392a852c8e0348016963b183c30387e296374dfc17c88050e121d5258cc6c728252c5600a800902092bce30c870710750b560968e7c81a716fc1e0839b03ee41fcb47876301a60b5240fc5bf15e50b56b6c968e844716fc1cd935326fe18dc3658223103e1d8c16a87a6962318343a94b0d9bfe37cc2958dd4961313fc202846e8ffb1ddc3fe4b07a06e06e45a64b05874a4f0a581c1b7206d235e1188204825304a413847c9868603ac46b458d8e1616349b4858928261f243e18afb041e58ea57ed66d0c312b1e1c28ac695f718644c34af98b32166c6b2418b85620cca051c0a3002d06260c4818b109d2bce57a83c9074e542c579937f264a1e043c697a9127e2d348a7940d056e5d8c1024af3874e4dfcb1e897b0f022bca57ad66d14ea4f64579c93f0f92261a578c7c3127d2a7628e8a9c95df03ac09c47658eca03642924aeb8dba1b2c0104ae98dee50d2573c3c526592b9619f93e695bf0e1c94793b892e34f24893484f909e24da49cc8811fd908ae14c9688843f087c115837c85e70ebc19e811302ba22444478ff5116a233446f82f2926b0ebc755484b85261d5a3bfc5d1205d1896312877f12e224d23e0c7c1127224d2161c2c3082d0006000884a800f000400348538002214a421c001108524de0008936926b000449a484580022112427c001109d211e000884695b71ed468f4ad78a0a578256ad1d302492b3ebb5919694330a6c50c4ac985222b0e1a9963906e64502560c5d315152afe1cb829b2c7120861cb8820956b168c3bd969a95630a6cabe4a93a74e4eaa546c50521112a2e1da8113150f03a4b144a838b5e13fcaf04a7f88da19a4a484a6783ee0a2ca3d482d880a2b7a37dc28f0df5195637e882d0caa135a0a3c28d028d296683685e8949f0d64a2d4981868e2602523d49f1bf9291614b956294770a6c4e64a37867a5262518cc8f103128ae15592c4819f0d340674a258152419250cc6d921d927ce2ce92ab13e925261af8ebe91bb008cbb885dc917302fc71348878c262c2243ac5bf302121a699282f90e7e) (q (ReplayFast.packedGroup 6 0x153c2ef80a123f24c94358824f012a142c3a486550b36171c2f389431fea2e5c00393ee8cab166c2e385e712863fbc9579639162d02562cd91f522d602848fc9325049e0324358854f1ca212bc71a8b97000f166c2e385e7128a24844838943121e3fbc7fa8bbd178e26e423d939d269a579ca1c80bb017a1ebc9098655012a043405a88ab000d38d6992824f07764334377829d254d12be2cd84ae849f03242ef928f1ca2142c3a4873d1c6a397c5e5824f19254b5e5c4944f17454b369e78b7ca5832e5404b8bb0a5571bcc5e252a78d361d52356c6ad06f945ae8fa8aab0b7e47e2044caad01113aae28c8eaa81a7034c10249db876a276a3c2c35d0f0941c62eb95fc9f53139c8b5481f8e5e3ea2170c38b20e10b4e17082d28b1b163440f4af38c0e2bca5ecc39d17b1046e2e2811a96430efc590467d870619f28e0c4052381487e1db921e906b198c41a432186425afa94ac0a100f927be3e389eea3c3117c8f04acb83ee2b2a937c7ff25e12a461e28a90a4ab0a34adb4a09878a2822468c33711a128fe1c28a3ea44f0ebc9d9521f822e556a90dc0a117410fee1fd8a769ccb039cb144d678742060c412453586c23d621fec59b0b32359a1fdc3ed0e06399205ac59b01761be41fd92e9016a1ac404591a5040a1db406f853487f70ff41fd884ea3bf43cc689509f819a000249cc39d127124de1d6827f2b61145e28b893690470e843cd882299571a640f3499187062642654cca90d6e32aa6ddc6f517752d2661b8bbd0dea30f258bcbeb18425cc461c4aa7849a0c2a526c6ff1775128661086bf17450986aaa87950041068e11391de8087068c02380430409089e01c8b488103041404082048187075c32140a783ce486c0f640a1818602842ef92270bbe47d4050828d072e0f041f280c303ee029c0b58849015251ec13082270471030e8fa80a1051a0e5cb1c80a1018647d4146839707820f940fb84a128b20b3ca4f926e894336ec05080c3202a47d4146839707820f942ef84a1016e05ac43a8aa689430f041468397094260843779081037e2c5c5264dbb814259948fa40c3a3ea028414683972c7247d42ef921f23ea028406180b72cca0e5c1e081f7109209846d8968f154d030e8fa80a10bbe487cc1084a10cce5994146839707820f940fb909f037e2dcc92a87110bb620f46d8937d0185221e0fb8886954f5c6c7a083bd27752936b8d8a4d0b8e36ec2f38aa7128a2fdc8218b809b77432c88d83b709ce2faa51dcb7d0c222e22060cbb30c222f52050d1f5014228ecc09829b0bbe03045ab92951b7614642ed90dd02d64df4a465295ab4a05aa060d1f5014228ecc09851905360e5c2ef80c1252a58e46dd52958536176c86e926902d61b4c0cb937d04794a3e5e580bf187903068fa80a1251e28642f58abd0b920e5c14d965516ea0d7c82f83a90f5a03045f182f517f14a3e2ef816b23ea02842ef829b072e2dd41af869906f2203cb4e89ad0a0e3fb288dd73f185536ee6dd8c250b3a1f54bc6861117d524e67fd8938a1b32f1c5e4935917653d066328c6713e62f8a612cc6717ee4f946314a4d98ca319c5f188c51729030614d80c12b22138c3d69420947730948fa80a10536177c5268b57147605ac43a90d89603197c2b84a3ba3ea028414d85df06b605ac51d83792d3a541c5c683a92aaa2d5c61287d52196508c37787ad0ea656442834a4d8bbe05ac05091f510ea47d4050829b171a30942e48a4d1e8217944a18b011e6927ee4fd8bcaa1b32e342e485e512863fbc6dd87d5255e3f8ebc68bea9e832f245df8b591765347e5e380bf187130968fa8abd0142177c90f816b10ea3092685cbc721de30e2595cc3918622fac5c4833b17a9235e9cb8bca87bb5e345f94223a82a0f74992822311ad106601f841893f743bc61e4939a59a24e23ead78d17f1028606480a08c9b5b1c59540a18bbe05ac2ef91f5243e3f8c6858397052e58e43ea80cb13f65054a558d1f01e656fc07c8405014210bc03a84730c9a36ec2bb806b1c5936ee5da8bc727ca2f2a4fdc0cb1bde27ea68fcb8d1a3d1f561cb85db078620f441f87db0faa14846dd4d1f8b9229343768d1f0bca4e5c88d8943176a2c047a04fe39a1647d41cb82972c722af486c8fe30bd637bc2574c259a3e1bb461249fb895e166c6148bbb13f630822f5d7432d725c6a257d295251e12bc61b85eb18514a96051814b26ad4a8e3ec9670a52b2f145de944d17954a3e6308c3d0be630ba945d0b1287e08ea93dc91b0d3d36ee9be8dbaa4eb318427a8c2ea4df18349d38b32a44f1bec0b55081a85207dc0df81af166655b4051966b0c25029e1cb828d03ee029c47583c1094260848408667037e59ac92a802084c341fc1ac8397051a58e41e096c704f2489a061c359051a07dc1cb87672d8e59a45b9823f037e030c1305257a64a16fc92b52698e062a826cac6f71b290b5616a8ebe8fab20f43ea883e9b170d64bcb902099af362c66b86ff1b290c563ec87e10629482690485768c8f3cac7d88ec91c023eac7848eed24a2191c12693d0a4af1d8c575516b8b8a4b0a215c65908552a861e18aa0a0834104331916aa4ab07eca5e5241877e42fa5afc5770ae2457428c8b5e85830b04bd34887836e221c1be523f83ee029c0fb88eb035e24fcb3580a08c430a34c1081b70c41) (ReplayFast.packedGroup 6 0x166c003807d0b8617944a18ff505a65c820cfd1772022166c00390e922ee0e742f0834d162e2ac48fc9141250906761e3839d05560df40fc94e7069a06740cf8dab004601ac85e52858b86166cc1982d306c62f244a08bc4a2ef166c003917723f247d4310807d016e170cace85e4a4eb1c3c9d35177800e47e403e91770b3643a290dcbcf068e30228bbc5e12fbe166c2e185e5128a3fec86c91418bbe55dc6f7911d8a163e92874c07d05a62eda86cc2d321b1291e3318a46a14307f44e34c2585560d3c0c982e52b4e4b2a58bc00700f91d760c98b728a2f1d7428b4965a15604122f0d1f512ca1782456c1151da5215e08a813a8bc3447400391f900fa170c2cd85e1115a2f8ca858857162d22b62f0911d000e47e403e85c30b3617944a289211ff6450458b45e1a23a2ec400391f900fa170c2cd917724ea43a463388ad17c60d64003807d0b8649d42f0894312521f5415595af18920454169945117961eb454848ada2ee318488e8bb10d7649d4632800723f201f42e1859b0bc2251c43d8945115a250c7fa90e918ce0e241a390a1011657acbb1932917960a443ea8125276a0d4c6125177a3f2166c1cc81090fa94506b5c937f18921db4b54511d8b36001c8fc807d0faa170c2f289431fea0b4c9da8bcb223702dc31050a1840a037cb234a09800e2822836c2971cc53f66075917696170e640844a098e0201f24b2c00700fa166c38044e789ce2c2c9918ba2891b123429748efa6462e4a380c3bd30650b4e1dc9832823f237c38095b081ef1f4c1e2839f06a22824155955525c642844778021023e2594ad080f7002e0b9c0fe82d29a6b1bcc8aa4a37875e28da689c6f31a69001e2ef800702e126ae7fd979489430e0c88e40b5aace308a003c4a1000e2af405a8c2e894302d44d58007185230842f5944c800f02d44d5800723f230bc61084a1115630b2003c3bd016a26ac0038def185230ac9f285e912863fbc96a92c71a2529b64fa8a61a0da5e524d5c9ab14c2001c80a8fd8935747e41cc80072c8626ac05091f9000e02d4536937f264a18dc36192a72e86446a536d1f9016a486cb8d8a6c94c3177c00383c114c247e40039015052a02d48a085c90bd2250c7fa90f11cc634728a0c00723f2028405a91410b324a149bf93250d861b3c4d592a71ad24f9468a52a78bf2010c05652858b3a35f49f292c71a3545062e380b50bce250c7fa89ab21e22fa2536ca6d1859430e2db93b101352bbe19c8aee84331aec14282189f530e0c1c08b989e5306640f7436b8dde487210cc3832dde0dac10c4047808e07a2612c0b72c092d4628f93da94c3430c5ba46ad85261c24ae240ad852a0f0405692f70e121a0c0f4827504e6017479481fd03020812191d0c32ca902d605a80070d5a13d42e485db0b364da419185e492372af40b846ad816a177c0b885c90b36179c4a18ff521e2176c003936906461ab453090e9121e22ac8798b80921f43cc5fb46ad814243cc5cd4323a1e64a9a090c3b1207502d694285df02e202d48fc8399000e0f0435689431fea17248788c2517f20a441a981ad25462d443f0890f023e0484191837d169a07f448d8017044e07b2487c1ad06a60a441e08943121e4504b02837b016e09cc3778fa918792d460d6936b0656042c5a8889c984b3fd42e490f11fde001c9638bf326122faa356c5c9128a3fec4a18fef01422c5c71a930909ea1ab205ac0b523f2001c2ef8c2502e1447ebb78c0a984b0e64b2140b5816a4a124d5d1f91356001a05ac5df016a05c24e3c3c5223d26ae14a8e62816b47e4003829512863fd42e490f1184a02d47318bf8816b16fc9a986c3000e0a544a18ff50b9243c44a28921120e3fbcaf393ef13564d34a1c8111021a193c97b92c717d62fd45f689c701694bde0d88a0a984b001c4a28ffb014230949638b16849f1c2412752f18b7e4c94bd48d66a5c70d4491240b58f5e139c05a52a792863fd48788bf2a50b17242cd85e4a3bf044c1da8e64a3a70a040f983b908f61bdc9a4516b975e2e6c5cc8b251749365e35f8d96915f044c1a090ea8433513c04b8218910b0e4435f944f012e21fc442954f11aa22bc9424809910227723c8c7912aaa50741ad820f0d321f3c40450cd82262fda0b7c3bb2dbd001e003816f177522ae2df8aaa82df47d400388ab02dd38fe1f18e3e9157165cb8d8aab115630ba536c3910b8e30ac10385e52236308c4a28ffb14da4d643b68bd301f66012250d21b023630a20b7c007077222ac0b784a09157184461044a19ac65e348ef4007a19a22ac00384a109ce30ec61e9323131e43cc7fa8a4917d5128686682031156139c0038c3b09420e4452b50cd9156139c0508ba29c6b317c9918baa9157028400388ab0b8b2f245cb90e90b8a2ef26d4cb9b21d22fda612cc2526462e6a58bcc6726462ec2455c007014217a44a18ff521de1724356cba321d230ea340c90f08f6135c20d85710cab143c46c42d585aa36a2283c06b024513c63568484800f001c28384f109ce3042283c0070bbe141c7d244afa3a615c2127c6810ea902561a3980a800f45ac2cd91f5000e138c27380951bde1a5c7ec8bbd0776432ca1186ef0f5a1d541f19590812b001c273916b23ea0e6c6f78fd902122c5a003d16b23ea177c00384af02d60be43e7905e800f45ac8fa839b0b36))) (q (ReplayFast.packedGroup 6 0x2d9e2888b669a7b172c9b64a0f8dea11ec2748d3c85fb0e84507416585fa0592576c35715d934f605f92a89a7713a42e991d29a734d6cb168781041e19fc2b6835f053a44b433590e686df0dbc8774d378baa1954a254d1d8b5a151a58ccb1928e5346e3458d198da61d5a68ac393202d21b60c9902122025f144364d13a9be2062095c6c7025533fe282964899fb07a467cd6cf238933de3c4820e997332e421a4a6b841e209a431c70710c514b62968a6a98eb169c63a4ce38b521aec04b944f24fa1272664c6c710810bb615582ec998f01045474cc5ac5a4d6c31b839b0b620f0414681f720fe5a3c3b193e310925b62414c3a50dba18c44144cc3874a1b749a14cb99f123282656c849168d2ce60fb83c516713286332909504e9320e19a8e2898eb09fc1d6932e98d71dd41a28a3e967f042c3ef8a7a965f1db47354b17874636c2515c7cb0351288e3e995e7124b042c53d475d873a1d7238ad3250d9e55dc2df89af074e0f1c0568715167d239e08a870a90470ce4385d14125591b5e51592ac884b15f48014081800e02041ecc4e700f9095e67e857d2f19088e2e49440815b26bc6b385fd084902068fa8081069a47e41fe839f23f60f6412f80ad03f2095c11183f484bf0d343e69655229e097c35585c4815b0f6405683fd23f202041a68b170e161b5c4a18ff5284a0ee41cf9069199233145368c828daf06742ab876d0dad1c2eb8d97868daf250c4a28ff51ff650941b183b9211a206466443d9810247e41cf8108810347d41fe91f907b202046f785df2239142ebb195eb024902062df83a70e2a02021ecd1f907fa02b400386d70a160f645978007015a0ff48fc86d707b2142cbc389431fea02b4bb98bfc87b3142c6b98d3919f235bc2ce83af07de239c49283d88a1701f4b8d83990bbe1c2c99987cd2caa453c9f88def0a163ed41cc8def0bbe142c72885c3022a0b4c76492531f16154490984d12c86330a385d787128a3fec4a18ff5073260cc16993b506c602dc385882314b63322411c81b0a96288c3108cac8e1735f46bb8cc72f2a188465046d787fa02b400388230dae1c2c597c59d2e0a271467f470baf0e250c7fa870b0f9a504c597470b99721c2c2a5977319c51b5e6b98d3919f216741c383af0b920d0c36b4823a3f20ff458b98012e365e1c4a28ffb12863fd49da80b7063a43623ebc7d70d8e083c411484f909e31ac0758c74909f039c0748cf6884b1c1c54f4423884610944274cb9aee634fa597d77305a632e2385d7731a790c7614a870b06390f661ec8d5e95f30e2c19c886e89ab0ee4b5e43fd815a30bc57c83fd09aa2c5a504d02f0bd71bcc61044d5815a60c469d81151a2645521feca09015a001c1fe84d5015a1c042cc953d1a325ae468a44d58b8e345c9f290f11ae23fd4b5c89431e4e35921feca0915f22c5c05683fd0e0217ac59784d51a03269c4498ab6965f02b4963958d198d0ff6380958d07fa5ae46bb4b0b81be27da504c0ad15f2001c504859d1af235cc08a91550de6358257cc0ad15f247e4942859d1b022cbc9c28d7f000e35d42be811519fa2c2c68e4cfd876a1edc86d4b0b874e35d40fc8d01138a04246a04af99a364a142cc857d0b2e47e4056800719fa56d49c28cf715f2045455b83bd21b63fd43df88df1a2a475c5858d3699fb47e468d9285000e02b403e8d69254e35ac67e81f91a3133f6ac689c519f94a9e9538d19aa7a563468c52a7874e04226b4d58d1ad135aeac68d3c9a374a142ce8d6b0afa47e400380ad1ae6045455b83bd1fea436c46f87b30f7e35f468d93d319fe475c69f80ad19fe001c6b98399156e223c466921f0212346a942ca09015a30ba920d24110fd28ae07383472b5126c61a88a2a879f0d0c1c083ce90e33fdc4c8448b936225bc248848b10e14906494901a936321fc4d88882a2ef347c9da514181ce56a2558c397156143a661c97ff17d5020699286cf135e55dc1cc83c3153e1c1c9258a0b041e4904100800b01012cfe54f87072496272410790bf240e2cfc1004e358f9a0d449bb4dab90f6591a18ed80f063a5ed26d4c1170f7e406a4d8c92313612bbea8f8aee964f0dd41f24b199126269cae14af38f2e20424a0c28318bd21d61a795528e2b26bc58c86cf104d02b6c1880ac8bc34ab45f045c5a7f21c5433385dc8b370a5cbe144f590ea05aa056c0ad23e907e6155834f2b5d067e5c5944f174902b62f080ad033e001c58b81f923f2095c273c1271159095e9bf879b264a0e548fd8b570d4e4bc439f8a9e83f317841ca81f90b36170c2f289451ff638d49428941069a41a20fcc59b0b8617944a18ff505a64ed4a3980b703f102b60cf91f923ea0e642f083c30b36001c2ef807d04ae16fc992963f0c6e02b42858def0dce1a9c351837d10765b241eec1151d9102b699285bf2c7e18dc0218399000e26bc27383dd28260094056939489cf4c942df963f0c6e2bcc17c43dd80fa170c2f289431fea0b4c084972084af166c2e185e5128a3fec4a18ff505a64ed4bc680b703f238d427a86e9127a177c59341f98b3617944a28ffb09ce36a42e282950e160c74a96419f833e166c0fc978d17c907e60cf85e1072e07e458b91f91b6236ac2cd825712820f726d5c1f7072e0f0ca2492569283170c2cd98332f1a0d8c4a08bf684af0e5c12b41f9833e) (q (ReplayFast.packedGroup 6 0xdec09444ab895630ea6c2d2090ae507d61ca81f49b07396c7ca84cd1f4933660fe916281fb146407e4ccf823a5cda652c6010bfa1fb2645ce691b3116d60ad91f500460e541dc811505a615f486d87ad19160efc155834d0b6a06f62ee8b57037a0b92645c54f09cd321e75983e31d7d2e363778b1891df1a740f745b581be0ee42e1854f05a604542be90eb21b60cd43d692332ee242f20adc15b00f90a6ea2788ee82b747d4011829b02b512ae2758c1c8537008c25580072a82333c2ce829a8aff28ec5ca429b877217249dd85e50afe0a6c947457f87724eec05f8fe28957001caa080a1077217242ef8abd21e6176c86e92690b6a2e346458cd927760e4405f8d1f040e30c20adc57f0bbe05ac25580cb0192028400385df02b603ecae584f70a1a39447d880bf1691056e0ad8ca48aff177c0b585f9095617246c1857f0b32321c61886f709de425a6c1c3b9277602fc9478b49308512ae00385df02d6176c6c18519216a523407d84ab210d360e00385db001e02840ad8d8299175e345cd415b8b3a0ee40ad8c8b2775056e0ad8a6d1745360e0508ca499b30ee486682d6994b0ee42e48cb502c63fd44a18f271b2236143158ca499ab48d40104cd38d3220422dac5b50f3e103483c80fb02d512be83e84ae99a30d44b2b4165a55e26844d289a7116a224c0b24ccf987618446334cb5817e30ea659d5550f960fb453b870304c20084657c68b100d322e05f8c36990f360c3088d92990b43bc277938e990318ac6184b21973a18ac5ff49f597925ae45df460b873a064c06f92108bc7144408a85990b9213bc2f18943128a3fd449488bf1c9e4ed20ced5410101008e5d9819d23ea182c01148d78b3a1c045e5479b8fa64dda305c19d23ea59d4305802381021e6c2ce978d0b9216742f289431fea2f2c1de94232bce1eb408580231769182e46b859d072a5e343058bb491af02043cdd8031791182e12f8b20833b06748fa429b8c16250a0cec0810bbe05ac0ce9541072a1e6c66c859d11ae321c14d92950db2522cabe870119b5235eaa08cd90b3a1724c118cb305560d3446b8943131e3c9cbc094bf19a1235e1df8ff524d6336c879917700f91e6e1ca879b13ea250c7fa88d705364a5436c948b2afa563494793b491af1e6c4fa89451ff6250c2e488d7077e0aac1a6926b304e167464583912f02081c3b6913919a9235e3cd859d2f1a2ed23cdd541179117161ca83592b1d067604091f90f362f1c2e2929528d652ac2e18c8101be17944a18945128e3fd47f7892912423fec43d94732f16235c64081153066591c1b18c850eda1fcc0ce945119a9321680e881919a5235e65a8b67195d17162e28bcb27ca235c1df82ab069a49ac4a189f51791171664280fb0b8a01f412b88d7300a1db4667859d1791333e2e485e5306625141b18ffb10322f2212bc11504ad171664280fb0b8a572c46b84f719634e3c5244c858b923204bc685e511ae250c7fa85c500fa50941b18bc9040e333c2e48a6d040e32122e2c5c5243932062ce859919a5235e65a8c8114da32c23cdd0f90b921e6c7938bbe8f371e6c4a18ff51492235c2cc8cd50c1632ba46bc79b06b2250c46b83bd17952aae3f081b50bb9235e9dd88d7077e0aac935928e8f3716ec1ca8aab2c7e01f486b879b022a1b2476981270b8a2a7a920c27d2f85474e3f38fca91af2f1c46b8bb48ed31824b0442b78ed20ada636c77318d90b56bde82d4a2a3079c96c96d68d1b1a34a5d514da482559a8a0c35905d1066e0cd971e940b140450245c58b8a1aac5904e4f89a2393a88ec43d101d44063db8bf8a1b31edc69050cf8f661efc5fa4d9594fe201a321c19b0c8536366ca8d8ca1874a545cc508d89de30ea82ec7c72c5509262778c3c82bb044c123815d049609249985057875e4172829d4d924d525fe3ba87f912fa25fc4948ffb2ba940ee1dc92cea02f460c2fe9056a00743bc44688812c3102e61d790bb11be23847fa8163017205827aac3af1dcb16ac49840e3817601440714e95adfe36da6f7c049082924362d3890c9b9b529cbbb4da980da04926bfd1a7233a1ea26bec63726f61baa6bccf551d2a04cc6e14d778cc600826bad14d0f5503fe00480fe9ae759fca8b47998dba1e648d24a0f877a283a6b8d0ef0506530a0b2c3bd03e61bfc05f884d02ca09726b7c5cd1b5135ae1de87b320792cf64d0888d1b992bbe65090a68e17487c08b8aee884b545cb018b3c860f175418343bb81ce04e4212870a84b70eec12d4d698a325fa243bc51923711096212887695f704548aa486186ca21824f0c113068221ba387c70f13c21b2436d8787127e2a7a563c1ff20a51c3ea3b89e113fa1e643878a9e93a7469c4e949cb8f12272a4d7c1611fea237c81d4871879258f4438897b06e626bc49f9391004126be3c090ce90e3181c3878afa8fbb1b2436d86c68faf0d2438b4043874e16fc9958042829f08a492c40cd90e243ba056c9af015a45443ee87d6812716a456340018baa0e141d8814f205e238437997db0baa0e142d483b1029e5de4913902511be024c0668ff50002058a6b3c4e925d12bf62bb8c151532209a574c0bf15d12bd61e48af50b124d8441e870d15f9359628c90c29ac30e4c3bd9613208a56626afc3a501361b2c4e4417d8a223b920bdc17b02fa235269fc6f316d5) (ReplayFast.packedGroup 6 0x30ea12cc611186e4a5430883b90b924c1437a89a1134a269c4d49155116a224c474810b1746545c8eb828103e65a845f58dd504b20a841df81a506a60ca22c6c31d0c2230dc2a5c6f515f50c760078c61001e321461e430d98e615d212bca9b17c1088e5fb960f17d1057e575956c817b044405e815e843b0a0c51740b99eaa02e2069c2851749028608a807c801f47d4007822303ee0a341e190cd0142034c8fc40a1863a087465482230bd225144a18ff5001e028403e828d072e2f8497c93b5208602dc3108b7e84470874007831d0bbe095c111858d02d5095e8fc830d115601f400790cd043a0c745ee8bd517be02042f1825717ae1c3c5e6430d843a0c74111d0cd19522f745cc85c90bee2f8210ec081043a47e4455807d001e21c4111830d187213bc2f185e9188a250c3878ff514922fd2186c2230572020410e91f9115601f408a94150086003c4389325068e095c1488e63024e43a45cd8ea5190e13bc1068ec9096a3782111c081043a47e4455807d001e21c418e8c5d237e095c621870f17e508762e197df0b86003c18e929512da02042dd8115044616742a5978d043a2e4488d830c84474a54111908d18c652ac2f4834701be36ac4a345c3801e47e41cc96430b861f34277908d13e630e23e6c5c323f20e642e487cd001e17a44a18ff51492296c5fb47cd94b217dc5d645c3863a458c62f40d3a47e034a2ddcc5f0a963172186cbf50a962fda007c30d0046298418e8081219a003c2ed807d195217a426a8942861b2984040800f0bb6505415c831d0bbe0c34b5c816b00fa010c3e681270b76170c5f945bb822e3b4a186c2b901022984a0a85df02d6010c00785db00fa0c741868edb14c2020400785db0bbe05ac03e94150572010c18685bb2c7e1db41cd90d70db61b247ec85e9128e21ec08a8bc7177e4b8c1a38a0b153e04ec0da918100e208ca186c11514c202042dd963f0736435c18e82d3077215f4a1290db111e1eb443d883b234e4604186823300e23bcc42b82bf026d29b605f8b8894c3298401182b7063a2f845ee92f314da430a530ca612fbe298480a80a100fa492e2ce82d30a962f1a80ac081014201f44b68bc91726318c1dc94ab068e037cb734a61863a492c55e807d202a167493a859d05a65e1c5308b96a4eb0b4c5e2524ba02a0c744f992e8a2c727cc62e5015863a49d462f4a5994b24d62111c223172526065c788c518b90c761e191f907322dd40ce924b202a01f44c090cd17c24be408a859d22c60c724c0d1f924960e64a96901500fa504c3d68981022a0c7c769524ba19a492c01192f721e64be65f0982317994bde03e92f3a5e22f82925d1f90786492c87985db107a1eb44c0c5c925e6260417a8bf4a5e70bd45fb524b8732492c03e52f18b3a0b4a925d24b178e152c5e4524b822a0b4c1dc857d0b3a436c63187b702122fda8a7c0bf17a944065c480bf16f9320614e835f0d324544640485f8686217a84ec661065d2dde1d19282905b1a5c280882d080a2a742368063013e43d45bb9620996b44046324c81853a53ba435ccb517911a16342880e8b87170c5d285e31745170e2e18c810bc652745f547cda64a0e6455e83c32d760d548a787cd249621ac98b9181213a07ac977c05f024932066408bbea4eb2ebc5e4862b187548fe93a923ea5d32f1c62e8bad0c5630e2971cbb52ffe2f1a96cc0cd178d41461479050a59f4dcc1bb83b306e21f2c53b8afd182a1e3441241598726045428880e92ace58a443f8ff5125234f40ac93b4a55f0dccbbd509d865a0cbc1b981b512f52ba6574909d207527b60049092866f102ca484247a8e604741c089ed066e0a8c1234ce7830a4bf22c2c58509ad3396672958d19cd46fe2e18f270b321ddc8df96a881730a0c05c5257870e4bca3fec3470ff9097e1ca825e96cf168c5b350978ba6425a91fc3a324ad14b695e852c9a731694aaf4cbba5ba34e25a8c3af197516d61cd952c87671f145a842b7857216d20adc2b902b5036e06d82b686130c244134367875a0d9a136c26d247d091e1d9824696272c4c081431586320c52840c3a3210118ee2c4863a9dd7168c77549b5936a20e2955c3752521324e5d88c93175537ae9558de39bd608446f152ab9dde5fb4797452b9eea3a4c2958fc0a553037cb1447a38c6e1e8a433c45110cd360635c8d8082eb05d446f411b987a318408d8c66849309246304cbb877a0ee465d52a7812e2e6a649d44d174505d67fa8fef02e913ae2ce83b9017e13ac6495285a58230ba93ec669236922160f988849fef2d2437f92aa9db72ef42778bc48d1b17f43464ca99db62f52519c04525f926c651989b0926f3fdc49b4ca39952328a934c09f02ad4966a268c38a46b27ac5f2415982b213442ac47498e924c920cfc19f18452f06af5820487d3177c1f441b7878a06dc5e0520983722f028bbc3591d79458e05b821ca19b177c0b882b903ea16d285ec4491f1937166e28d990aaa36ca843c58b25dd2c4613a82710cb62d020ccc1992a4922ce3cf88b2940b14041278185140a2c4283ec1ff04ed41e676385551f0940767ac812f1d313d4e76496d11ea53f8ea6a8d4c9f7f5c740104f7b869e5812759c6890d2a0082734d5291cd21c8c3938fb69cd33efc3968fb89c9f17a462184ef1861364e3d6933a9b233dec2aa8ec08253)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x250c13cc6f905ea5ffc3d6827900f9250e426833902262af4093894892830ce4151877b20a924963ea81890d6e1f0248ac6330c721d5a0bdc6b72f91058e1c98b712f9253ac4c7802d1fea05ec0b0909f02c5207e40f8f250e521cc47e648d78ba60582445c46b007e105a443c3c50fc24822438c5cf022a2a1a003c00727d121960038d2290af001c692484d800e2fc23fbc007178513e600384f88fab001c62a47cd800e30123e0c007184d13f600384fc8f5f001c6874779800e31023b7c0071a5d1c3e0038bda8e03001c5d446fd800e30d237cc00718ad1b4e0038c5a8d7b001c6ac46b3800e355a327c007182d18860038cf08c070d5c40745f78f5a13aa2fac3bd0baa000c4d0888d287205843d689248bcf1fdc3fa8a2c896317541d7833d0226287c878836528010c561c9838d16fd0ace036805f08e1085602e94a280cf0a2c03382152cde17941d1839702d108561458067078a07dcb3782150c1a42fc1cb942909620acc6198168842b1b4cb454067959601fc2fa83a300ce179c9a1821480cf17d418a806706ae2b2c893806500ba052c16a4315878a0e8c0fb90bf051659bc565893f224e065c9a1862f2879019e5659231035a0f1443a828b0bea398c033807d062a271456580b72a42351c6a28d412cc2222c9da431599ca548468498071a0d019e2fa83a303ee0654565807f051659bc63988652342017482391cd0476019c0ec82d480cf01a403383150aed17d64b88aca8bd30ec44ff45e78da608522f2c1f72d0e40c22f1c3470775177e7c292671d8d17267e2898b1f950c363ef830c8b8f174c57445c38fb6538a2ddc4052b960344847954b1659122e07485a50a22173c245459d8c1a2d0413b4599a07a407c3f996e68b1b224c2ea95948a2f18bc8e6450d870a46f4ab444f7a5ae3082269c4d309d513be2d88a7489d70f2492e44d395e24d8a255c3712431038e071816087fb54fcaf343e9886a4ac432f880e87130ebc1c28d7086cf3a541b38f9b089e3dca1b3c4532ead0c761d18aad014608e216bc0071786316c4528c34856f25045e44295883615ca140c5a31261095e3d983bd2671081e1d885f4833b444c5b34189800e31620add0cf1969046e930976c821b001c6208c01188e02ac6244023a14a455a007c1231b09001e8fc810d0bbe17240b890cd001e008c5f183bd000e0ff437d8b9907820e640ce829517c2095c2ce839100fa046c5eb815b1286263c2f384e314623b620adc1892b722f3208dc023219a001c00783fd0df62e640ce8be10722167414a8399040e5e345ef965517990436086859d004643340078be302b62f72086c5df2a46043401190cd001e0ff40038bcf17c62f841cc96b917be56349f2807d179a06246549592821b043401190cd17ba2f5c2cc815a821b008c866800f17c50206afb8c30804760c408d8007021a47d4140808100460e641e08b750b3a5e345fa4281a3ea04340ce8007001e0ff437d8baf07120a541e08081077a046c5fb833905462924089888d111e455442688cd0dde07c4940830484b33fd455b41899fde3fd42de93ef2bce4d34a1c80b702161bbc3d695d1160606048be92688237001c8fa92c7010104368fa80810b8e003c1fe8007021a1674011838d0bca295c4a286b11ff6289440c87790ede171c2ce85e5128a3fec4a18fef04b25e543598a01186e1c04bc6934d28721bf43e0410d823647d4040810d2d72317c84689151875043614091f50102433400780070bbe0adc03e831d0a1a13dc2f489431fea3fbc9f795e714924d34a1c8051021a15e432787af05ae1bcc05d86f91402317c5d5818900863bb218ec11b23ea02042e3800f07fa001cae580df06960c749638bf2863b0ef400382d709de40ac96a42d7a58e2faa15bc081220647d4003958d258e2fd208dc2b702350b4e3798c30856f47d41cc9643000d0a068fa8081001e0ff40039295119641b48818bf68237020408d8c5d188a166492c411ba3ea02042e3811b1e4e393a08dc9431fde046c2cc8c43261230c208dc9431fde4a24140811b17e50a06963800684b3003c6494249ab1a3022040c081000e47d414a83990492167440990cd001e0b4cb2a87d481030204124859d001e1f52040d1f50492204c0078c6101021674007978720da25144d58bb0849309240078c0d033a319a124c00f049209640078cb117f109660078c0d18ce001c1d38a5a842b07dc1e290bf0c1a0a3c1e2888720a1056ea268bd4823751345f54081801e046c94a8bb0804716742e38214800f47e41f482b7000e056c01185270b92003c5e48bcb13722e5c040859d071a0ef45de8a5727760b5ca1190cb0d661af4086864f09a6145c909415b87d2001c94a8081801e235c5e4400787d20adc12c808102b64a5403e800707721724255882d09d618441408ba317aa0e240f983670bca5e345ff894317d60d5418e44eb801e319c61e84eb183d12ae1698611187230ec4f98bd485a7003c7a040818b1a0fa415b8259010220b42dd82d30c06167425545bb801e4bc4633458da19a0fa400792f32496319cac68c62856f0fa42c682b70b76008c5df9205179116ee3088bee8b1b003c6248c67056e2d645f143e981020fa412cd0cd04b10c761df905284b3003c12c8bcb178a2ef476d891484b30c743088bd5063a163412c42818b3a) (q (ReplayFast.packedGroup 6 0x2dc57e8867178a096c61b4867878a2c1a3fec7c9078a2d340dc968c8f931f542d893d514ea0d5cb6a47b1804a05a424d8c5d0faa0e9c1dd807d0bae2b74271937f0f1a05b4603857d1f222bfc5f988d31789126e1d3857d004a301c1a183af07021f5424d8c430222318457f8b4f178a2fcc43e82a302b90446075877706860ebc1c085d52cc64a6c87588e111c61f24c0d87b10222230442c802b059a1ff4316886689371f541dd807d0bae0094603857d0a3227fc24d8c6093ff0e9c1dd807d0faa0094603857d15fe2d3c6b2809b2f4a2f145f984e311a721f446993d68777009460389c50af900962be87d5015631842ea802500fa04544ff96b918ba0d1c3d9816707762e3a4ffc7d52c5a1db462187d502ce2a5c5c740258faa295c3ea80ab18c217541cd857d004a3174b5c8c432c2621fc7fa95e721e2042c5f9965506aa1f4c2a6c54d0392203a012c57d0faa02ac6308edf17e60094621860ba1c658b43c385190bae16c49a98595094a2ae43f08e4d085a1422012c3bf068e1fbc1c587d52c5a16c41cd82b90a4e5b944379249272a0a84085802506a60cb22becbdd0c1631742be8c6127ca2fcc3788a0091a71f542ec94150d9630a454a906f186d15f6508876d0c1631745ee87d50afa2e3c2d98167073e301c1a489ff128a317c57f93250f3a1e245a78bc518862fcc4f58a0b00fa223c7fa887b11be04e409d899101be01c45d58157046208d457588d328a925161c38e29244e251447049ff86920ebc3ea810b022604545f9807d0fbe2d3c53d8c5f2df2310a2bec57d13fe044c8798bf293ff28443ea85d90c1631745ee89ff17e60d048d88c070156437425b8a2d18be1d7c5e28393127e294c3cf8c428afb28443b6860b18ba2f7403e811513fe2fcc1a087b713d62d8c5188c430afa301c3ce903918bd27fe4ff8bdc94232f745088a31180d28463ea8bdd12ce317c1d7860b18ba2f743ea838723622e3c1a494c12df2289403e49678b624352305cbdd0faa259c7c883510c163184085811500fa1f4c9128a01978a184461b496797e628045088c6112ce301c19e9375178a0d7461b80c9017e38ea508c7d50ada317c4b39335180d28063ea856d18be259c603838700fa173c08a860b146e2fca305c967180e0d44305496792ce042c3ea8a3114922804630807d024e579c46e980513ee22340b3876d1886248469c8b8e92cf28c463083bd0baa0d6c3ea8a1112ce295e0b38b8e92cf1f542b68c5f2c52037c0748c430f2e259a508c113022a2fcc508807c94931eb40858a3118c20ef42ea87d50ada317c500807d024e40f4621816713ee4aa45c74a0194623184af3888d11020ef42ea87d50ada317c0b38b8f2c5250dc06f8c430f2e5d62305c9ff18c2579c7fa88df111a3fec49087d5079a182c62e856d1492317c03e8a012e8e2e3c1cf93d318861bc42d18c2527a9182e4ff8c610baa0d2491383831756182c87f4a49879a0aac3ea856d18be28041c39747171e4f4c07b8c4327aa168c68949ff8faa3e441e38c5d05fa317c5188c07070e0d244ff9226946307d45e28a2d8faa176486e86ef07860e541ac83e504fa0a5c5d59815186d28967358c42941727fc8784a01a362301c0678bf314020ef42ea888d11263fec4d39001105e4bd43b687ad18ba0d6c4054a01aa2e2fca4ffc5d3186d27d61ae880e93e73bfc7bb82551c8126e63d98ada9363159c59a859482c71adc0b149ab8dde58c24bec56d270a04122a5cbab12fa1c042b68ca70a9654f43788c948a971c042b68ca70a9632224bec07d2a7a25f4ba3825911bd25f61e693d50de22e6a4b6c3510556237c4d888e092cf0bac40881db0b7d25261de9508928f1ac44a04861a4fe21844be48d181b6165243ec11311a1205e1a180eb303120261df839516e9179e35887010faa0b1c35c818907364c820c6c2910fee0a440c68bc901560a7414885e7031a21f413e8bcb177a3fdc0b38b7d102e01f4ac68ab7178e223440489f4902f059c5be80ab179617541de935b0d624c244b389a109c6220487189dd177d1cce9ad86c92c5a18dc1cd897b13c6439a2f3c29705222e5a0c6c291052e2e5c43e8297053a0a4413e818d02ce032435c8813102e16bc2f390df078649742ec86ef202e4fe472e93a90a1e1ae45df8bbd16fa168c2e993ed207e263c26488d88bcf0e4435c8bcb177e3fdc2d18b6a831b09f4148829d052e21f41f1818d02ce1ae440985e7202e3f0a2f3c6b921be2f1c5e58ff716fa3d7c2f38732831b059c0c648178d72204c37480b11c164b345dd418d87221ae40c6876d0f2e205c4cc885d16fa58645d9418d831a53dc5dc49438bfa56ea43ec291053a2f123e0ce9b1dae04bc7ad45bf99163ae2164cca305921aec6c042c99b2e35ea163c93d26b61f0438086bb0fa909e602181e8826b21343878135031209e437c96b90ef20b1c36985d529390b1e2df8ab30b82527213cd7ff1dbe01f445586d2826b1c3c426813507861bf42e982791286600409ac943109a1c3c59287790b720ce4089838d05460ed436985d52bce0bd443e888d111e001c03e88c1119a0c140d2813501be3ff43b682c9030e0a741af8caa826b0a8c08983392bce22344608135058e01c40c38a809287213408987d512861b4c69a86fc928b15ec96949438786213438786fd0ba6) (ReplayFast.packedGroup 6 0x5aec0b842799b9a5242107c7c30e7e1b3c3a792dd041e52bc3c08b0f197615b413c8168841f083c1d3839b02d1083e10787c30daa4b742b696ab197605a416b88f32eb5083e3e186d5295e1e3c3c08a9f041d1f0e99297be8e9f19fc39d82f92f7d05ce992979123ee05ca3a1c07d0c7f1424bf944af94f2218c2ec8f910b660be4af081970e9e30720cbd3690f9629dc659863f0e821c0c3a184af22ba201c5a1910b024607a40369379032e44aa3a7c3870b66578443185d926d23e445f3833d00fa1d3c39e81a90f86184c5cf972920ad18fe3e58a770aee15d43a087030e8642548ea851f100e008431f81e88e9f16ccaf084e314f217649b48f9117ce0cf41d5807d181e0e1c82b94250b9e09f4448869910b61d3c3778bb9200a4b0c60846df8b665784284894d119e3e445f3833d17724dd4269807d0dbe299c4b046df867a1b7c4b0cc9f205a415a4a6c5b32bc23e442ec856d26fe4e1499287810a12129425a8595040a035458a852502464b3a467c025183a0874608486187e6009242bc10b022615345f347f9873604223d7c5cf022a0d1c4bf476f914e5bf2310c3410ee621843fc44ad80fa12b408e8be68ad70ebc1c3871d205a0f52258cbe7095b01f41d783870e3a5dcc4e28ff511be0f54816905b20222f42185c47b212d0b1e3c691f684cf1a94ad94153895a07340e5830b08ea48342b591fd039a072c1858475241a0c6c03581231092423c848915d095a15ac23b8621037e07148498153096205a4b9a835906be0f7c1be85f121c62dcc13385b112e65ddc6f9875518060b1c74e44b1803616ccbad95b306e212c20a9d12902a65d8c0a895b31b7255b235ec3b1140d12c624286a920f912b618d8ac702e10c2e0e581cd129a0c2a1fec4151bd2104a185d095063601ac256920d034a042c25887ad06160ff4688430b866a0c2c4678893076a579c0b086b38ba6353a310c1cb095a48340e6831b00d60694ae9866d0cd628b4258c10b066a048c06c85710b82175c35e87af10ae43c444788cd06160c1435982a30c420d6c258876e895b483418d84ad095f176c03584af01b2048a4a6d095145912b64a6831b00d648340e28359039a4574847812301b20f24807801b02e2176c1e48a7302d2430446d8d4d0b2a02bc13384ad1cd200924a6d20d1136176c18d83c3129a0f7c9b0883d04ce5b241be489b82e24304af0461d831e084c44d89610c3902ce4a7863d016614dc23f84148b3b1ab42ce47538ea60632559c6110df91ef62e986fc8c4b1d6435087bd0c491e46b09904515691d4e31586fc891b16a449080e90a22123445f45b580d247c2255c4ab04e113d668d860d0ea5021e043837c85af0e9c9e192bd162a2f020b7d06105c1001e012817103122acc2ea85b5000e2134878888d09ea1c043fb816f0e1d001e2da8ab30baa20ac87c8779109a43c4447892d1ade01f43c8800705ad16d62da8ac786b204d2559c6d30b8a04d609a816a955b1be49f286d291ab0ed446a81f12c5d28c665091d4945b5c445168a311b652a9608981151a2d275663f877718f9267e30089d491e309c456382748ed754fc55b47219e6e1c8479c44fd8ed6572409244918922267c47884fc953f1a5c28286650cc644947b64a758d464f0438d4a3994ea28e254dc65323752a1e40381df101529d67ef80492eb110965ee80e708492986376810314b737cc52ccc031d3d295e80e8ed294a73b0c7a581311b65209666f8c09067a2fd23b1c825104e1d8c59d47b59c9a5b2496446b38d661af43da87ae940f0e0c50383d28db71b6c5704981869e4c1a469c5ab012e234a0b1c3931302058a000c7170001058e2ea85a90d6e0e4c69f81628b7f049c68685be94930454b144a31888e36fa516c4532179289635b953694234ea405242ed873a0bb2505cf031e2215547544a01878e33224ffc37129f526062ea96e291c71b8c3cf86390a91234e35b927116e1040631e8100916333343798cda8ffb17cc69447d5817e4adc81d4241874a1b2c120454d86aa1f4c2a696ba8f930d1cb7347b18b9e28da2f1d54b08e507ee2ec837903ee07ec647925c8afb10d495886650351126e3db833d2ee63fd496f88df154910965ee80eb18f10eee1ce8c2484b71ecc129c3b129e900962be825300fa00944e28c06804b094c03e81150b9e15f43ea802518c2059c25b8b8f0f5a0bd45f98f910bc63172012c25300fa009462f857d077a096cab98b8e84b7059c3ea42538faa094c6038a5704b62fcc08983b504a6301c0128c5f0afa1f542d580e715ee58a43d685d5096e31821b6c5190a42041212dc253180e1f540128c5f0afa096c3e9835502ce202ca3f8b8e84b7094c603857d004a317c3ea81671301094e3ea85d7004a317c2be83af0686094c5f983ef2a5e237c6218519289631847c887df18ba29ec085816c82bb057443e42538afa009462f8343022605b462e82a3071a287ca898c6111be4dd41298bc482db1dd44a24025804a301c1d7857d02d20e9c1dd807d093631749c2937f0f02310c0b6876d0f1a03ac3d88c61084a2fcc3e9825b11c6223c1e793ef04fa1f243fe80b71ded096e0128169093631741d383bb00fa15f4603937f0eda4e1462180eb0f6231842128bf30fa61e343c08343075e230c165836d05421ff41e788df1fea22c4af393ef0216))) (q (ReplayFast.packedGroup 6 0x12b60dc8bfa875b140c1d684ad248639442658e48895b3e942658ec4875b499c7c48e2685af289c5f342cb8a32463a154d0fb2d85038e1d78ee511be23847fa80e2837306e460f91af05961c74a9186df05960aa482d8c1b06920f5c46f8ff505ae43bc608437ba1c601f216bc2a917710b2e154952305ae0b2c1bd8a7919810dee1bd8c1b069212bc1c383ad095912be60c91af05ae4af460e42d786f6306c1a482a90372307c5dc84af05ae2f441c0887d20ae2f9c879807c85af548c1bd82d7170a06e460f8025183612c460e90f90a5a1c54609807d13d62f9a258d52306f60b5c5c284af05522ee41d68c0f18360d242d396f9300e408c6098b2f00f912be1548bb9075a548c012837b18360d2413f8b9f25ba30741c384ada7d6304216bc37b18360aa41c28bb9181e0eb42568c1d18d631d45e88b9f095e09f416b44af895a30741548bb906f6306c1d695231dd642ec60988e10006601c03e44ad85522ee41d69523004a303c09f837b18360f342d892dd173e1f0c13f94450d620d1441383a117a10dee8d782cb004a12bca9142d7857a064c5728be685530b5ca9182cb14e60aa410183af004a4384498856b021612b42bd85a311be304c7fa8a7b21e21f7c5f342d785960f24a9183cd183a31ec0b442cb8372307a154c1b9183e0f24a9182a918f60ebc5cf8c1d070e0b2c1f7951305ad0b2e58b82a12a460f2463d8c1d14e600941d788df11c23fd44608ffb284a583c03e8c0f26ea52ac0548c1b01be0d24a0c8c13291a2f443ba82ca85530f24a9185d9170a0e141bd875b05fa20fc41e8c99191a198c38683af0ba60aa447088812c26326c4fe8a3713862f9c3ee8c968553548c7c38d6d05510dee5c283852a4629cc1bd88e1183a16ac5cf802503ee0ebc1ea827d09622f448108193011629947f444b194de3e1c60d937509610dee5c28c1d2a4629cc7fd90010eda4fb4358838513ae2e7c01283af1822038c7fa88df1c522b7c1ea833524822f42071c5d3075e038ca3e42a998363e445f341b986f62e7c60882a9177206e464f867f17a21bc44d9467f86f61d3c0dc8c9f0cfe548a3a7c1b918391d0e36c89d8857b0d3c15e46c38a061b647f6437b8372548c60e838706f619fea978c130c4b0ec41f788df1fde0d0c2ea89c528721d0c913437b837230741c382030baa28dc5f3874f1772184460841b9aa4618940dc837b1822215c3088be70de22ee21bdd5230c4a06e460d83cd06f62f4460781110d86304a312cc6918320dee1bd8625282a19fc5cf4625983a0e1c2ea82bb17723044afb8625134e5484449951717cd0dee1bd871d076230746078387268a0fcc4cd905b205a23a403383d3067a2f9a1bdd5230372306c42b8be706f61f5c5dc437baa420dea42bd3e518350dee2ea83b1078a1bc40d68a0710ae237c7fa8fef2bd20584a1c837b2a31281e19a8345040e32324d9ca1f17cd189664f900b1fcd0c0619e83b1070e44bc5109027147e0c041298625205d26167e48fbd0fe23f2a4bfce9f1d421fc474d4961800e3a12434c80b2146203a42bd3b92cc60e0c64647fd991a4b745ee42c7858e1b0c32787fd0bae1464a25887f10ad0b1e361864f183a1ff42fa82c690af43e40b38b85105f16a49568bd08ffb306c3c7d58d00f91b0e60d86c327ca2f9a361cc1b0c9e1b0c3a488df0f1e598c5fd478f8e9221fc5cf8bd117f6260406f80fb15522e123a7c2f1173e0b5e16b8bd08e9317541de8ff51fde579c417978b0e87042c3a146c38c9e1b0c44695e7021626842ea83bd18365e2c41787438f5a29ec03e46c38c9e2204a278b8502ce306c3618ff511be12845fd46c38d863fec9918c1c8d872204a278b850c9e0e9caf3810b0b722adca8b807d17ce175c28c8a7b0fc21b1216bd01117cd06e61d882d707020d0c1e988df1fea001ca12874282372e142b68abb0206046c6958ced1a9202ac1c585a91aa205141de887f2a123fd40dc411b970a001c08d82d70d8634c469387fd196d1b0eb098883124621fc7fa85a52c5a1db4b5481b98156307c03e88572bcd046e2b6811b14aa338208dcb850b4a16c4b09887f11063fd4491811b25da26141d284ef27b2331457a876d1a6605bcb5493ef2bce2f9c69680b702161f440dc8afd206d1a2e67496131a9119fe33e8c1085af1fbc16b43cba70a05a217cc16715750b5e5e8856d18350b1e0b38b84841f0e1c3d842018822105c5199430829f162cbce404388225c3c163400790261c7433f80071976010a08dc0b127ba3762021c169029e204c38e867f000e4b742b692bd264a4dfc02182f9270a059c3618781100a218c08d86ad036208041498b1a840314143a48cfc82370e9c08d414f90261c7433f800725ba15b40a78201264a4dfc17c87490e8a203c335912c840305a4409871d0cfe32ec003414f90261c7433f8007041e0b5c65d86991e0e0a4c3a688110f1e05a436188130e3a19fc00392dd0ada0e9c9bf88690f02046e1e5814f040a2464100811a829f5d8c0a742d7841e1b5416b874c8cff1a2c36786c307e21d3c17c867f0c051d3e3a78cbb02d1233e6008a97179d1f0e5c28bfb173e303c4d98bb88e9f05c414e96ba8e7f1cfc413468b8d161cfe2d895608d174d4c992816885af19fc345820f145253e43c0837519a9083e107956110261c7410780070e7e) (q (ReplayFast.packedGroup 6 0x5ac09a8165069a0e7c0a386f92b1a1b4c8fd81f1041e06241fa80ad0dfa09f40c695810049083e0a386f902d65634369820f0ef204d40b2839f0b46086c48f898f184a565c380421b8b46144408a85cf1fea24a446c93b50ab2134437e420f826a05940b5839f23f607c41a682ab291a03ec0fc9139011648440c4876d0b8a064c0c383990e020e4410d414782d604542e7854f026a05941a6839f27a61de410786d3077a579c81e888d11261eb47fd89a711ba4c043b68147101200920a3c13502d6542c0c4816527a61de42d193052f021fdc0a38700841f47ec71a825e82cb21340b2807d16ca083a0b2c84d02ca0c8c55e87cd05ae06241c387bd146d083e42682d70312153c08b855d0f5a083c191816502d604d41cf83c306b620ec09383e5031a1bf49f888b8841f083c3e6455f9df2583a2aec84d022e15743bc901b0b961bf22aec16b0a9e0c8c0b28135073e03ec3cb817107860d6c09382d505d6074c1f244ad8abe16042ae432382e20c8c37c4399804a062409a816b0d722494a35870086470c8c0b283990fb64d2c2ed87ad109a05ac1da82d7031204d408986210ef216e428c93a915420d644594399909a04d4432812706820d6475f432382ca0f0c426883d0bb601f443281272e6d0596369817105ae06240b58135109a0c8c37c83990ef2168ca8b888d1ff612b438083912f02206c3b685e72fb21fdc0b286fc895b04d419186f9028e2acc3fb4399ab4a54f403e4323a7ca213216bc84d05ae05ac09a950b15590b5e0b5884d026a542c37c817121f222ac3bc89eb00f9057615183af06860e040ae42c7810a2c8a09ac13502e1095e2e78256826b1bf438782c70df20d1c09a818d048a02fc0648e3e826b04d41a9816b026a0efcc1d42c7858e0a5c1918134858f0b1c09a816b07321c04b2a875300490b1e0b5890b0269096691e967883731dcca9d4095812a12b208dc6d90a065e4a04ac09504b20b5c08d96b90371046e12c8095023606e62de8e748237306c16b811b2a82193c055825917a2307c76f958d17ce182c03e411b8c9e0b5c055811b058e193c16b811b0b7e58b49ad8259012a16f45c292470d161c742d4944f255a1ff208dc5bd0372046a2dfc64f05ae16f40dc94150b7e046eb5c811a8b7f0b5ca0a8259012a16f45c285bf105e1a2a2dfc2d70c9e505405582c7983e0b1c60742d785ae09645e842d7812a16f45c296191839096612c864f05ae02ac60f83bd0baa193c2d895b5183658b43c4935b012a16f45c28c1301d227744b78d6b115e2f9c2df94150db62aac64e45bf96ae16f414b93dc85af09642de8b85012a3074a1b8c12855f20440ea82e684b30abc12c8b57069a0aac1ca80950b7a2e14aab80df300a56843c580cf0c9e307c86f893f27e24f7c72d42598b7a2e1404a825901be555c157d0f9183909665f383b50c9e0abc16b807d28e6224c4d38259183e4b4460d42d7855e193cbac87970b5a14642a297590bae438c2df96450cd20b5c96445bfa1c616b428c85450bae29ec16bd15d07fa128c85a42af8c9e16b42ec84b721be096415797590a321e7c9d48a94855f12dc1ca91730f160abc8a042598b5a1e5c1ad89f71ffa204417581db0b7d025604a8bd10c9e09640558c1f0c9e09642d895b51836220416b4259983a22244cd85bd170a400443f8ff504b201f4b75867f012a33ac0fa8cbc8cff21fc7fa807d28e62f9c33f80951112266c32785bd170a1acc539802517a2404c2ab8b9e8d6721fc7fa90ef197e4f7c9da42598eda193c33f86b304b2306c441887b21e65d645f380df0682044c09c467f983e19fc35982591836025443f8ff51102193c2de8b85156e17d416b8cee8cff19fc6ae46b3982616f45c28c1d04b24a7460d467f84b2306c04a888105ae33ca17cd6fb13090966327887f1fea096417c45dd852e064cbb242f990fe3fd403e8abd05f219fc5f342f986aa1f4c40782f916ae07242ee42f98fa62af4327809510fe3fd467a95e7021629ec38a409590fe3fd432782f9012a01f412cd473156e2f9c7c88c1e812b0be4327888310f6306c35980950156307c12c887f1fde3fd455b8d532612352a359c889133616f48148b84812b16f45c28d55022a025217cc5bd170a220c46182f917ce1acc60d82e10c9e1db43ba962d18391ace55e82f90d662f9a17cc64f0bae096415c82f906aa1f4c405880f0c621b7c2d787c30b26146439996928dbf0d541df82b90b7a2e1407386df06aa1f4c40785bd039258e41cb93dd01621c340818dd68e1b425472646df8fa6203c405863125461b7c28490e28dbf16f40dc811b0f510be615c85bd0dbe040c32782f918360d1c1a98e7c8dbf1464879864f0bae21fca258c1e84b316f45c288891336193c36f870d04b21e6c2eb85190e9e1f0e1aa87d322b6203a3cdc07d0dbe193c43f8ff50f36306c7c88ab7183d1e6e2de8b852c3e1c3212cc70d1026193c15c85bd05f2040c12c8c1b0dda1dd474b42598f361b7c3278f91183e01f412c887e8f371b7c3e183550f351f0e2de8b850e1a22244cd874fa052306a38ac5d706aa1f4c9c18c1510d11c3636f87f918391b7e5f3864f10fe232435984b70f5a3792359c87f1fea19fea8b86b321e10b5e9f282d68b7b12b40b3864e8ad704e42c0957910f112c62de937927424e1a257d2431c95) (ReplayFast.packedGroup 6 0x41e3858785000e302c2638bcf17fa12bc6008789015a2ffc23d85d700fa17646068553176e1e345c181150f36125c083479b8d621afc5bb8b9c8f1b1c2c2688784898f12bc600858f285a131c5c144979ff6241c2c4858f092e5a6c1fb876d0a851e165fe84af180202b45ff85d9181a009437984e90f091e262d385a918164e145c147858bb23e947e290470f0a4bfc8c494ce8f0b302c8e68b44893f127c385cc09015a175c03e85d92b1a303224fc08b015a2ffc5fe847b0bae01f42ec8c0d0b1e12bc0038c011816169c2688b830e16141434b814b156e47b444683f7120e127c270c6b109c21d32385c0ad0bae01f408a8bfd17fe097c27285ed0bbd13460038c0b0b5602b42ec8c0d077a175c03e84c72a122f3a263c0ad095e30042ec8c0d077a175c03e85c10b12163ca1580df149112be29380ad0bae01f4600851117fe176460685c1022a1c2c60585ed156e22344479399125a156426884c7095e3b1a385cc01015a176460683bd0bae01f42b68bcf0e165fe45c1470b8b1e300405685d700fa1764606856d179e1c2c5f289ef01d60ef4992937f0eda407c81e96e70b421eb419a8bfd101e1a1c36d44e1815a175c03e86ef0bb230341de85c10f0a13843d687088f0b02b42ec8c0d077a175c03e85c10dde30243d987099a0220ca270c0ad0bae01f437785d9181a2c645f28bff000e4174605860d176e1384452460d8e0a1c2430689bb195d138605685d700fa2ffc2e086ef176e03246ea80bf1122225442d84e117fa5e4c20291dd0aa3097c72244e188f64a1c2a884e08c0702b43bc85d700fa1bbc2ec8c0d16322f942e083bd156e224c4d388330f6630243d6889110b622540a587850e76180a3c2c0ad0bae01f42ec8c0d0f6630240038c0b0f5a2ffc2e092fd17fa11ec9438551091e135c9058f6d09c91de671880ac8ecb1d7c6bb4753815a1d4c03e87650ea601f43a78527074e0e844678b828ecb14445a78b6317c91d4e05690f317ca2ca45c1852d18f600941e48113176e1d4c5fe85c717fd1d4e0568c7b07922edc2968025282a2c823a7c76d0eee1dcc5e7863b18151ccebfb8fc68e57291c41f47218b4e495a38ac03f0cf6104a387cf931f4211047bc467b8b5a3b72059c5d701664b2227ccd911ec9096e2e6825a887f10fc27c43ff887e0ffa214c43f0851109e21f842688b310fc33d409588b20252228c451012913b6276809489cb139404a444f889e0252226c44d0129112e22580948893112404a4447888e0252222c4450129110e22180948883110404a44218842025220fc41f0129114e22980948ce719cc04a470d8702217a136c28b04d91ace3598f8c85af429416b459d8526167227ac28f09e905b61a2816c8bb7174c3ea430d8bb60c32380c3af2c511a364158ff682530ddc09445018a021a322eec3590bb916de2eb87b489231134248457d832e15f205ec5d3017910762db841c80a7014c54d45178e76145a37ec32313cd1ae62b387648d0318cc445463b92ce02b22e1c5db0b850bf617e80ac8adb15b405645e38ba61a0226fc5ab1a2909b61e4826c8253227409443fba36e4e341b343ed8c6637ba07fc01501fd0ece30a87aa816716b42eb8a7b0a325d643348545214e002405941978f962af431d891b1f2228ac9ba937306f2137c0cb8a7915060fec8d3919d129a1ea44038a87230251ec01293d5076645ac35c8f2e876703244358e32832f246c26f85b326e60dc41bb937514563e442ed81970dfa4f0c9bf9325259e253449783b30f1a0c2422a91810a42178a0cbc91b0bb6137c2d985f11f220fb456b81968dfb246c9ba8a2b0c761f2c37e80950d3a201c1fd8d7e8dfb246c2ed84df0b6617c421f85088b0714241b344df957a05a21fdc91b26ea28ac2ed87cb07f616b47268519233a284226dc4df0b06136a37cc5d323bd18ee31d80ac87f30fe47a746dfa2c2146488b463b8bb61f2c7c886df0df218ec2f846f98f961b7c5b08cb30d3a28ac9b9837106ee4dd42ed85090b5e4674aaa835d13ea1a1c405918100421e5c8e486a9098656ccafc918a8dbf4dcc1b8837719664dd45158abd0f961b7c1ae89f505ca46043c281db27aa39b236fc35d13ea0754172434b81ce044c36b857b06951b668a3934c8da71f145ad46b39d9615547dd468b83ee0e5c1e0837c8abb157401244f189e21652336c66d223a19fc408466d80be0344091913f06ae595a327c0d10d3a193c1af81672c162bcc9fb464f8c9e19b433fc47303e213fc905466d81a210f4036880f06aa048a327c81106aa0d6c0b38621820635d42d6887685a70b4c62445e7815a2f845f185f516fd012e320804b212a116c0569131003a17c2037c81f1e4a01bc39045bf93961b6a037cf250e4a1cac79e401d8cda01bc00e45bda7ea2dfa2dcd21b06860d245ef458198560d245fe455d9fee2d2437b8bca89e748849c54477822a34d2238c8b10dea363220ec78729090fe690a8db686cf0d9c23b809487eb13cc04a43998b5227a40a14101931a040420a43238b6202b216bc95f236a09c212fc41d0129086eb03823a841f056c03e41f188ea0626516809482e3245420b416b80da47c20b2c4712e9602520a3d74d012904d61fc8094815b05c40b5813502ca0d341df839f015a06341f240ad815a01f40a38ab30da5051e8798164815b)))) (q (q (ReplayFast.packedGroup 6 0x18d477686330c6217f430d8f711e125e6401b8191112e1c640bb8053233a09149318f8b23aa2882029d3631f6203240298e5082ef1c643188fb30c5e3ebc31a8eed02ee17f430d89831f62194c3508053108a39443ac91571f6a3e2cbe0904a81ff069c0f080ff24461a3c012824b1e6a1c8c7e290470a56467207fc1a70d1e009412586950d26078407f89831e6a1c8c7e240ff815a069c0e780ff0c5e18c48fb86950d1e1424125869303c218d43198f3527aa14ac9078fc91bc62eb45d78773174914ae0d386950072442c34780ad0b36073c07f81e107924714056862f0c6247dc00a86350c661a4cb028271293652dc7ef8c03104a3d82126c3712541092e31786311faa18bc00a8f5d0d1e18bc0d381e1039e092c78a8f3f048a09348ce8fd284971a5431786330c6a069c0e785fd23aa3c547c08f971dea055493141a78d2a18cc08c80150d2a48eca994155806e228208ccdc7153e3df207fc0150c6a1a3c34a90df233a0a4483481e519f22492015c92520d100565548a870056092c00a402b8c5e069c0e68f0c802b18c431781a71f822a8430d86950c5e18d40f18a9b034e2a5454385fd214e37040158015080623d442a8eef281249940c88e931c0a0ae40a580fe802b1a543178a9b034e48ec7668aa10d2a18c4317863503c62a6c0d3938d150e2a4c55485fd214e370401586330232005477741198a4e225c08c807b0a561f7470240158a4e00ac2fe90a7002a153c2ff861b24ca064415c87710eee00447eb85690ac614ac702808302a9004632b8010834f18d47798aa9150e1a5455081cd1e262a6cbf788970e32069c91d81131da52aa65498a9b245e396a550c6331ef92a6e3198f7d0d2a2a6c54fc4451f292a6e0f18db3039a078c54f8a9b1b392a7e44b8a8703c618d43178a9f2fde370254fc1e31b352a6e543805b0e32498c8b2824503c61a3c8ce8dca952b121c3478a930d2a1422215c05b08552a4e0f186330d2a28824ebc9d71ed12a1e0ef8f34925f24bc7904a7792c64ac2537cc09178e0a0c012459b835213ac8ce42598d1e009434a84ed07ea308434a8a6f09da138c319862f0c621a4c80484bf04b22ffc2768c3909da19bc1a4859b2bae30c22cdd1713055096634a869309da18bc31984e3015a30e48f58481097e40248b78a6f0c62059c5c488c52a8a2f5461883590b360962537c0ad0d2a13b4317863123ee30ea533c80f0ade0b52532cdef2292298e2fe8a55907a004c8534a499ee236f42288faa948f2924523844f089a369a524cf431b4a11447a84a479b46114c7a346918702415a19bc5fd0d220cda519c3852e4526360a3898d146528fe51f8441089236ba51fcdb5089e3d9a420d1dd256221024eac9d518e128ce7db8f8f08963702516d4dd2e45021e0438594829303a46b795df0291143619e850c94570d3c376483d8bfe1034242472b8e5620f2514cfbd08a63e92510cf7d1f4a113c6e34a11826a3df2503c7d314c527f61a887972d2d127e155819b093d0be685682f9214d27de12f84d88ff719cc3fd49ef921652824f6c5a924e521b6bdb886c93d31a8c3b249e79b8e3e542258fbc93af36f42228f8a936713fc2028a9d08da0d9c0318077013e005c87a808519b125960fb83c5202225924b3c28d078207dc1cb8a92929b128c8a4492f9b3e111478d49299e5a3c6c2218f20924b0dc48cc40938762024a48fcad30c09246e28e8546922f1464499490b8a0a02b2188c39720fe07dc73b8310919f0364aa548c9878a07dcab248b98bae5e0a459d0791f4522c672c8e210aaa3912455c2bf1d1d22a648a97689117254c16a4879a45e1d0413a487790223ff41f68fde90cb02a40b4485f800e29cc70986972b12093c54687050486264c13089bb2d85215e88c90b889572b4c0fb84aa909b392c72284471ca520ee7208e450886394a419ce031bea110c6fb47f9914e5cec4f681e48107020c3fc482f99ee18ea40fc12b0e06007a404c20321651ff63b387e2858f16b428c92c9058e16523fcc4a709091fde16f8b148607053cbfa401180220c0c454443f922e10fa3eec14b2bdd1f5e00484168fab0f4c3e6c74911bd1f2e7e88fb50e4a3f6a3e1ceb91e9615547ab47bd911a3fd449c88df19051ed646f8e288f3f245482347338e663e4a3cdc1cb039a07c23c6c5052fe51e260b380ac8f0b2eb45d28d6b17611c2e16a920b06cd1b1e5df8b7d177a2f242d185cf02b11a9e2ea8a8a8c071854bb58ad48bbf55145bd45bf82ce2dea2a9cc6318562e44622932717591386408880f0eca1d52268d7d9104217ea267ce132b122a3435187652b21131e2df87d90db506760ce929e895f0e4c1c88b7a893f1b1c7df43ada09a109a083c0ad0b8217642eb8c0d17fe01f41de81070e1612bc600849f0a0613445c1882d04be045455b85df1126269c41884cf0759127e05685d700fa2ffc2ec8c0d08ef11dc012449789fe43d2083c0ad0bb230342eb807d17fe041c24f80250f0a1bcc60487b30bae17642e4410797fa02b42eb807d17fe1764606870b095e30043c48785000e302c2638bcf071a041c27184e50d2e2adc4468ffb092e1db4270881c892f001c60584c7179e02b42ec8c0d0bae01f42578c0109a22e0c55b888f119a487c5f286970b12163c2a18d1d2b123db42058603029a0fc48a186a70e99) (q (ReplayFast.packedGroup 6 0xe3c01292bd174204d4002438f8e2e1bc45cb436f974a4dfc9928637015a16c412b807d0bae2e643d3924901d643ec17f84a517421154373878d026a121448c8e8685ff5fcc05642f3815a059c056825700fa0bfc5d780ab17620e6c5d682f327ca2e6c1b783e5053a0e84305838e87430e6c05682f307ca0a74012827d01562ec49f28b9b077a17549ad86b11556131c5d08aaf17450e3e5bd8ba501d22e6408183471cf90dbe05682ff175e2eb40558bb127ca0d4c5cd42ff85fe2e945d680ad02ce177a17fc25700fa02b417f8bb102ce43cc5bd8b9b0006223419dd0f10ba62e8a17fc0ad02ce17d45bd42f3877e2e6c1e193e51761095e5d682f3173a095c5d28785015a059c0558b7b03722eba12bcbad05e62e74056825717320bfc25b90df0cc60f0c2ec83950a9e0454769872b024e1aac1a6849e8617005448042ff975a56345d842f3975a0bccc038bae85e70bcc5cc8bad015a0e8417f8b9b169e2ec49878305934e224cbb942ff89362eb2179c38129822eb212bc34705e602b417f8baf0156095c5d842ff868e0bcc05682ff1762059c25b8d9316f50bfe1a3933d0b7d0bce056876d0eea58b45d742e1876a51e2153cbeb017e2ed20d2c1a5054e02b43c48df8854f02b417082f30a06059c4b893c905fe0a9c0c98a4f06b21d1452242ff872e0a7448581f725222bbc9458741028d0bce281890b02ce43b2170c397015a0a740b382e0834b02b414e808b02ce06941cb82e185c2362c15342e1872e54b4941873d12cd0a9e05692dd0a06007c2718abf054e09fe13f8c3d17c62e5463386f917f10a9e0488b8684ff175412e827f060e2e245ea91df187509fe5be8bc923be2eca12ecbeb060e2ed212ccbc7060e30e20f9d2a717010696056850302ce007c942829d04fe06945c38ba1071e4fbc4468881118207cc2de961902ba58b41cd876d02120b845f441f3a7de224445a888d18420ef45ab81f517d22eec12c81f3114a0bfc12e41a584fe02b42818167003e4a142ea84e3034a16a404b93ef17462234448847b1102216c95684dd17321bfc0fa8b96834b02b40b38b8908f6140c00f9285077a175427193ef1122223c42d88cd09ba1bbc37f8b7d03ea4b1c2de8b8102260ce476f82a3060a2e440d28c8084ff02b42818167003e4a142ea829d04fe0a9c5368b7d03ea4b1c2de8b811dbe0bd45c887ad06be4dda153c5a9012e2e8c05f8b97078207d496385bd17360e2c95683390546235443f427f8baa2e1c2ed81f5258e16f45f48edf23be30ac003815d985a2e4c04b8bae803f007c046ca730159007e056808d003e059c0ae827f032e43cc2968bff18722fac4128c3b075e5be40898945165e30c213fc15d015a023400f816700fa2ffc5de83af2ee63fd446f82472dce264406f8ba325ba26042fd8c3b300e30e2123c33d06922fac7c88c3882bb02b4046801f02ce2ffc5de8bd5048e01f4879815d17d5091e1a183810bb2415c13f8ba325ba30ecc03824718724ccc5f5401f86760ebc00f94cb21de5094153401f8676023405685d90a06242c2718891111e3fd442d892d11be007c5dd847b05e601f4879852d176a4dbc5e442f38ba6045412f84ad2dba135a00fcff511be0cec04680ad0192140c48580bf003e0bcc48e855100f90bce879852d1a09007e05f888f119a224442d833b015a02340b385d91216138c185906f04361bbc3d6807d003e065c296882506de2fdc0898aa705e50dbe7fa87b48677174c056808d02ce16cc2ec85031216138c6ea8bb717fa2234448888f077202fc23d830b120e216c43d86ef0436136441f801f00fa0dc45f281970a5a044c4128c09181622bc2d3813b01be111424c408d811a05a2153c07d21e62ed2152c5b114d5086e2e780bf08f627da046c08d015a12dc3d690df0dde02ac28184e3043601f436383b9207a0a9210dc4e3015a140c86f86ef011a02ac0cb90f30b8a086a152cc23061630c210dc62901222cac1858bbf178e2ecc19d8bb4818728f4061408d8b8a138c056850321be1bbc31485ad0e7a0f0c14e80ab0bb2023443585db0b560a942e9847b061627b45d98b97072e2ac419a9619043621fc32a8932854b16ac2d683c3053a17645ea8bbd077222145d1839715620cd4153408d89c602b428190df0dde18a42d6873d07860a7405585d9011a0e5c5588335012216a41528bd5177a0a9ec14821b122e01f2152c5a90ba611ec18584dd17664034488409198422f4c5dd90031859023627180ad0a06437c37786290b5a1c0c38384b70bb237e42de838b0c6a30845dd89df174243bc84b83b903e60234048889108f211f41b7885b1ad2274415382a509b601f430d84228c6b4b3404b830b174518a65c38b7d06162e222edcc21017e2eea2cdc1130bb5158e7ad8f4908863d32297cf7d1eb23e5422181e31f790eb602d83ac891b465c50643ff8b4a03a428885cd022a0ef455b9509207a407c446888f0f722204490887b125a25bc29781370ab212343148031088a0ffc428877c8a570ef443844f184be3e32167c65b233a1a7a043c08709e109666108a4d185d092eafb86f31339069e474941e8323128c02491492e7505de1ba837103d20b3c0f640ff9eea3edc2218f8e80a70bac5ec92ca802b096407f86330d2a02b400a81cf212a275a00ac0ff002a096434786950d26) (ReplayFast.packedGroup 6 0x10c09a8e86812b023c04a83c1016a001c06540b5811e02440898af8812b04fc293810327fe023c17880ad0006025489480b501220ce41af8dd1012e03849608baf0baa477a070c39720fe0f9414e80ca816b049c2d8800726a658b4bf98637016a462204ac08f015a02542d8800726a658b435186370dce02d666280ca812b04fc293810327fe023c048835f0672044c733409197c21a9c5f1408f832e01f41da808f000616a4a849425111a2204a2797df1731023e0cb807d015a12dc3d6882b079a000c043808f021a0ed481e408f878602b44e6829d004a0d6c1ca819700fa12dc3d687ef00b5021e1ad90df0bb21e5c59888110d3a4efa02dc393022e0ae41da85cf28e621c4b14888d1122223c06f80e501c222047fd97db1206233449694172b32023c3b682e905424b7c18781330ab612b4289805b22be196442985c711fe25d4213861f235a0fd404a40038006174c6104003815a02445fe80b5185e12dc0018f91032e0bbc5528ed2800704445e9809117fa1e245c380ad016a30bc25b87ad015630b41e185d9072a30acaa28c230b5a000c5f482ab21e60d3403e92c5022a24ac2ad850f010d000e056809117fa02d46178789170e02ac6168c2b2a8a308c178811321e2223400180b9824e3b4a05ac11117a602d4615856d185a02e45f4809117fa02b42ea8789170e54f403e85f51516308a05ac0b5185a02e49f28be8817304445e9809117fa1e240678b86816b04445e9809117fa1e245c390f918464f945f48b57144e22044ee8297174102461e6811117a602e4616856d0b0202440788b8702222f4c05c8c2d0ada30ac1c280ad2772237c4708749110202d205cc0910baa03c45c389df01720c045f440b9817230ac04880f1170e0e141d7811117a60d444b683d504fa047449c9011167a2eea08ec0f1170e0e141d78091017230ac0888bd312da0f5413e835117425c2cb13811e817302441e687ef0b0205b2048c0f1170e0f340888bd3015a30bc04883c705fa30b405c802514e62eec6108a2f21de09f43de973c817330bc048811117a60f1c17e8c2d01e22e1c7aa82bd1741024661780f1170e04445e98be90122009405c8c2b067e276c03e811d185a0bf41e48bbb0712308208ec0f1170e0e149dc88e1075e02b4b7c8003184502e60788b87012200940888bd313be02b42b68197185a01f47aa85cf023a2e8405c89db0e022eec19a80df29c2134a078c0ad01e230ac0b38c2f1f2211f45f4416782222f4c0788c2b0ada30b41c38a1f17d20aac1a881671fea49ac9f783c50bb5059e0888bd301e230ac2b68c2d070e287c5f493d31846168c1a882ab075e0f3446f898f07aa20643b686f125965cf2078c11117a602b41a48167185e4f945f4816d185a03c446f93b907062e8496e9011004a1c5c5dd40f182222f4c1a48167185e05b461693e517d20aacac6807d0baa0e7c7fa8fef2bce4fbc986934d021602dc3d686ef13960a8c85089c7036e07fc443886701e2060ca8086fc8547059c6178ff50bb64fba0b6c3af015a5be471487cd1845059e0888bd3015a0d241cf85b3075e176423e8be905560f1c5a78c2d300e5be403e8c230a32021a088c16717fa0a8c0568479170e0444611836f185e11f45f483c718f630b4c03816d167e01f2088c2a302ce11e45c38bfd068a0e0440b807d090a30bc2ea902f0bd60442242c47d21e62fa223ccb2902cf0a8c0568167170e039c1a5847917d230b40558c2f077a1f2403e84850c1602b40b38b8708f230b40558c2f0546121401283bd2c5a1db407387ef0572308c77d85a52c2633146dd9312890b02b41518167170e11e4616839b069604245f44479918a0a8e24c8be90546121461680ad08f258b43b68c2b2d72308c3c483392c022e1a24cc485185a30ac23c96b9184602b40558c2f02ce2e1c1ff961300fa21fc56c854c88f330ac2428c2d000e00945fe8381093211e461785d5141111e65fe8485185a126461580ad1f22065c5f4807d08f25b142fb8bba890b30ac056849f185e3e440cb8be900fa173c8ef8b87090a059c5fe449f871a02b424f8bfd2a5e1894611449f815a127c03e8167170e17d4b2f8c22893f17541de80ad022a39940b38b8689332ff42c083430ada2f4a242cb8708fb11f46168387090a1ec403e448588fa30b41d583cd05e202b40cb8c2b104a5be46118113128a05b43b68e6b17a511f60568c7b07922eec23c807d0a5a009414185db126911e619e80ad2ee6173c7fa88df13222e8496e802505062872048cb29015a29cc0b380ab170e17140484423875e26ba1d4cc390f6630f21d0d5ef11e50b3e18580150792413c1678838871f1a64149850306774b8427042578982421c25f938308fe280cbfa400585e62e7412b807d175a02b400296f5071e2e941a4833b17620ec43ea433ba1e62e6c29f88df1fea0cea1c7cbad05e62e740028baf2dea095c03e929f133623a41a4927f0f5a0e3cbe58bb0871f02b4879925d17360ea46ad400585e600140b4436f8f9a598a002c0ad0b620bcc5ce825700fa175c1d3932526fe18dc002851921f21e1c184859517323ea455c94550c4a2ec2002cbad05e62e7405683a704ae01f41b78005176214b457f829f00334f5479a4005815a175c002878d004a32445d19317003100165d2834926fe0e9c9c493e51736))) (q (ReplayFast.packedGroup 6 0x4b741d180a3063a08140ec81d702ca142433f92ea82cb02b40b284750201019605683a300ca497c4db8b47153216da157c2af2956019a0a3c473028d0b1e01b8400857b42a421d8146857302b42d984a52fc90abe05681f7078a0e8c85f80672cde0654565828b0df602a4475893f2062502c84c865b12ca26cc67c89e6854b2c2405642a3815a175c163429b8a12291a14bc7972b7909fe00a869e84bb1f1cb38424184be3b0a10fc68f1a31085e3ba9277221107fe358886c83ab18e41b341b7870e0ec41e9902f11c215eca6b419f9b3e1124790418792164222034c06920d5021621f842680ff021403f907a830718e420c416f851657120b6c5212fe9059e002829b0005058e1d292eb104e2bac3af8b5a826711c466b411f9a3e398208ecdc71efa11447de4111821a427434f410d802a413a078ca3f13ad03be41382a50db61422053c08f004a000c5b8898f1fea029c0748bed019f0ed408981610ba630c2053c08f004a05ec001408f810e023c05383930086033c5fc89e11891033e0568a73019202b453983930b8a04fc6f98c030dda040c70f80cf06960a9a067cbcd13c22f5a053c0ad0086000c2d481a521c601f409381150dae029c03e811517f22f8c10787e7068245da053c0ad0006176453e8ec909ca17145ea408f810e02b4021800318ca2fd42ec90df14e61bbc5e38c3908f6023c53e84e50b35023e0218c3915823112043c08700b6009402181a50baa02b40478bf5151654f41bd8c44811f02b49f295452b1a0dec5f6408780b6009414e80ad008604fc5ab81a5077a021c530958d06f5021e05681a5053a2d5c02180030b5204fc5ef96192a1221fc03e8ff521c631142a987910d620c44685405b81ca000a021c0432d72023c01280030b5202b402d8087077a039404a8be101ce5b2ca84887f00fa3fd4511409586aa0e543cb82ab055e2d5a043c05b06aa02b47c880432d72023c01280030b52319c1c986b7010e01f4b4b89fd0eda2da45f140878006023c01280432d7202b402d8f9118ce1adc1aa85a9027e173c08a808720fe2f2c1dc98292c522c2c5f1408781621ba49428e0480b702b402196b90b5a023c012805b000616a45fb80e517f2437c0cb80872bc201f45e685cf3052039cb658bb51112134c49d850917d6102c97392868087023c012805b015a000c2d480a700862fb45e6838b01de05146b0887f17ee3fd4055839b17f22adc03e9643015a5fcc271825c80870d54053808f004a04fc0018df300865aec04a4043814e04fc6f98355015a3e4404780250fde000c2d48095102658b43b6804300fa033c624894917ad033e1ff8a9717c5010e0568003011e00940538355027e37cc04a85b126a609f47c887d32fe6153440793fb02160754053813f1be6000c2d4804318922f5c8bd95e6808719bc05697f309c658b43c085b126a61ac4053813f1be6040c04780250006033c0218b5d187a09046718bb0819f04fc05695e7111a2244440896b12de584c39a85bd0dea33145d94095815a3e443f785a901e2025406783bd00fa058c2eb87d317c2202c40796cb0c621ea443f8ad90da503c66248c4701cb0ef40b140cf812a0ef40b183fe814f023c01280ad0fde000c1ca835b0ada029c7c8965501c201f40678c4707fe319a070c3952caa0efc50381c919a1033e1df8395019e1adc1c9827d055616a462494371112266c40e876d05ce061c10f82171761029e2b6808f004a016c0018bed144a2fda047c05b015a04fc001829d011e029c1ad84d1016a2d5c05881f32e822fb409a8df4814f023c003805b027e000c6f980a701c22fb45e68bf7026a1dec299892711125862070c29d01c21a640d2875681c3023c41080071afa0242053c08f053a001c02d80ad0d2e2a3435880a706aa20846be8810814f2fb45e6879117ed023e056829d000e016c00185a90b5a023c0538a7d15ae242c34b8a8d0b1e175c970807d2e2e20845e6894917f1029e047805b000602443c98783014e0a740d286990675029e3b68007015a04fc1aa8801179a2fac5fb84b701ce13940d286c104fe13d45cd409186be334a047c35b0f2e334a02dc0ad00b60244047829d000616a41da81a521c6053c03e9509014e2f8c58c86ef1e0d029e2d6829d06b61e5c05a97192ec90246047809100b6001c09f8c49188e0ed408995170baa58a44468df3110213440cf405b815a029cb5c85ad004a023c3f7800301c20e541ad87971022202c02d8fdf21c6119c43b405b8f5a000c03e805b18ce2c643798c3a81c302b42d682f10b5204fc1da811301c2058c5f1950902de2bdc03e876d0f5a3ff43108a7a81c3319c6b98be0814f0094048808f000616a462483b502c6311ca8b856d111a40345eb409597c63584633409181d202442b6835b072a149c04782f1015a04fc00181f5012a13445ba80b106ee02d43b78135014e374c96086a702b9029eaf780a6816b0a741ad9007099d029e34c829d11e6029c5409093274255d204ac08f012215b40fa80b506b60e54293813f0006009404a85dd052e064c3ca8cc7222902d65e586a71791025604a86d10d4e2eba04ac6d11761024604780030b52025404881131045025604a813f0a4e040c9ff808f015a000c2d4962d0eda02d466280b11bae05bc9fa40b5800e15740648e1d02de453c5d940438a4e) (q (ReplayFast.packedGroup 6 0x42ac99f8b1314f6257c16b40c5815a0e8cbad80a3056a1f9404cc0690bae15d2034c29b00f901960568027035a0e8c6d880db00ca5d6c9b180ad0bb24df2032c0ad00ca0e8c6d883c90bb22bfc01381af051606b40fb90ab267e028c2f290c680cb02b41d18db10bb2009c0d6826d29564cfc863402780ca1e24013836115a23d62013c0c5004e4484056806501aa457489d80990bae423c7c1836d00d2009c2d9928d13c64ea4145827481ab009c062953280d302b404c85d7004e031403283a303ee222c66e86d324c20df4131806901aa14645894069815a175c2d997f500d2165204cc065024e1e2403e8027018a0e8c16a8099020254f455b83bd1fea237c6258be482032f8c4e28c0c813302b4275933f1b61009e05680c500ca0e8c14580272eb652ac04c810103d2068c0f2812705b5079605683a30b6617b4bad81e5216e116c7fe88011c9907960a381e5085e09d461f80a2834702b414581e9046a41942f683a303ee4a2c0a38509197218149cf851f26f9040634e86990a11026604c90631441026605694ab07465d6c14581f7251605b434e81e9046a55ec871807d024e43246d08115004a1cbc3988ed4804f1e2414583a303ee04048b8823903b203141b381f1051607dc1d1878922e208e40ca8065004e33744248105113e0a8c93e8806804f02b41b381f105160e8c81881f7047216ccaf087ef040604fc122827528161c74361928b249e17c4871925300fa04546cc81a31d62388c6ef828900f6009c04c88ba834711644ac895d0e3222f485782891d4d040605681a30d3a141427f810083cb08548934101815a03141459065032a04043c483a30b6645c42f690310bca3e9c37182750d4a21242ca810506da14e48da814683471e24032828b032a03141d181f722e208e481893fd03b2051c0d1850905720db465c41a3815a17b48b884ab1972254c22b818186da15d20b6d495249e55b20afc4431d850316145878902da01941d181f7018a057c818956d2b8e075c0ed8271079206040b7c06323e1057e05680c502da01940af81010f120e8c0fb816f16e602a48b895c70a2e09c40f3837707920cd4b4a8ad30d5a053c06e80a300ea10d4056814f0e2a14ba0b7c0c5032a1e240b6806503ee075c0ed816f238a46dc0d1416f83b6075c06281950f1205b403e806502be0e8c0fb807523e205bc0d1c271079206060c0880f132654120b7c1f704de21241be864d1f5a068a062c0ad032a1e240b6807d00ca057c08083a303ee09d4139805d238a571c062906b281e5d6c11c823f2062246424b81d703b605bc2f687550dc63e9c30791b50fda090c0d1cad10f8505be05695c700ba031448c91c520d6125c2d991490b2a14ec0b7846d0a0a3e9c121818195a20b5a0b7c05d00fa23ec841927d0c8a3e9c406871d15a2045475d8eb51bb6426c75b416d815a01940af85b30bae05b401d836d0ae623ec2f8416d851602b41d1975b0b66571ca5585d700ca057c0fb827504e249341bb92a50b2a147c056806300ea05b40eb83032ada2b4c284416d815a09d41818509277e08ac48f415f815a0e8c09388cf2a960a2c2eb80d110925d6c9be8274820302b403283a30b66232c0af810102da175c145816f119e552c02f859501a25d6c893924d04e905be05688cb02da06040d1816e830302b4113807503ca5e7c22f842d0301079605685d70b6608c20b7ceab2fe905b6056878906c22b441d18aff055d0406056810100ca1e240af836115a2232c1d18aff0b660b5c2eb816f1052065414581e502da0b9c72685190cba1b12173c0ad0bae0e8c89d975b046a4694b1a876082db02b42eb816d05aa4b2408242d780fa049c3f387c282df02b42eb85b3028e1154726979f1362004c7ff4101815a01943c4815f06c24b74080918702dd0406032878902be0d84080865f02dd0406056810100ca1e240af88cb07462bfc0ca836115a20604157c07d024e1f9c14dc15b022a3af20c0c0ad0b66175c21781810463314c5a18b46830302b42eb85b30f32146420e93a30b2a0084241818082df0a2c0f64101815a01943c4815f06c22b4446592dd020205bc93d829a82df02b4080836115a24b7432f829a820302b41d1845501f204020afc15f02de068c118416f815a13bc332938508620654656816e846302b40af84ef11964e1422a92dd0cbe160a0afc0ad09de181c465938508aa16cc9ec92ed25ba01940af8147100a19745ae81650c7e049a0b2c57714a601f46e2844509f1057e056816509de057c0b74165844e4e1402e8cac82bf02b42d983a300ca232c9c28455044e057c27786870c0e19143f792dd04062a24407850903ae01d45a381650bae2d0a0b2c07d024e1acc77886230cf2256c44c940509f1057e05684ef0d0e0a2c97697f3224a01f409391c5125205bc4268a890d66282c27c84c51165019605681f7078a0abc4658065270a13bc22a815f044e5b3c13d865b0cca051a0afc0ad00ca0abc27788cb270a11549928b39078a0e8c0fb897d168e5d6c1188273214a232432d814680cb02b41578b39078a07dcb4783a3217e16ccb37819515960a2c66180650ec602b459c8195159659bc4658c5105160e8c57f92dd03ee0f1485f82a305ae262c197815f05ce0e8c0b2415f83b2196c0af4165815a01740b285ed25d614dc0a342e7815a) (ReplayFast.packedGroup 6 0x110478d40ad815a3da47b284471ee502b60568f8508863e6a056c441089a3e3203fc07f0159058e0b180ac81df03bc05640b5816a02b21b7c36f01590e3e1c780ac84af095c0564247848e02b2275d07501591386bcf80ac86070c0c05644dd903e02b208dc11b0159136e3c680ac899f133c05644d7afea02b224bc4970159134e33d80ac89a31c5405644c7a3da02b225bc8b9015912b642f80ac803b007405644ab8c9e02b2059c0b3015912a63a480ac893f189405642c5858a02b224cc66d0159121646380ac89073474056447da5d602b2095c12b015911e664880ac88e71d0c05644718d8602b20a7c14f0159080610080ac87fb0ff405644578b6e02b2228ca390159111659880ac887f15f4056443b8c1602b20fdc1fb015910c663d80ac885f2764056441d95ba02b220cc4d30159100627580ac87eb33fc05643b990c602b21c4c75b01590dee66280ac86b72b5c0564345950602b20d4c1a901590cfe5a780ac86732bfc0564321937a02b218ed5e101590c4653d80ac861f4704056430194fa02b217ed36301590ba646d80ac85cf29e405642d79f2202b215ec4b701590ad672680ac855f3f7c05642a9af4a02b2151d75901590a6ebc980ac84e758b4056426da16e02b2135d75b015909a6a1880ac84cf4d6c0564263a5ba02b20bfc17f0159090e77d80ac846b44c405640ab815602b2118d0df015908ae83d80ac842b175c05641e58b5a02b20e6c5d90159070e28180ac837f13fc05641b18be202b20d1c5ef015906562f680ac830316cc056416d8b5e02b20b2c5d50ba636220a9cf1b08a2367a06dd1b512be09d2062d0e30159028e1e4830a80d35fec056406584e209dc8238aa2809702b4a18850319cd009e0568027035e06b40328069018a29cc1d180992afe028c847851f0362591414581952fea036c18e810500963f7a06dc0ad004e06b40328069018a29cc1d180992afe183c2eb86fb0b662d0a051c0ad0c1e175c37d83a30b665d6c5a180a281331a644d687c50131031605680690bae019437d8027035e06b40ca83a3018a5d6c05185210ae2036c05681b10c264df484a85050ea1036e05683a32eb6028c2eb85b30c1e2d0a062c0ad0bae423c0c04069815a01945398027036206b43c483a300d2031459981c3037e049c03e824315a20a6a062c0ad004e01940d681270df606c40d7828b0f120e8c0fb80a3018a03548408361039a09ac709928b057903160d6812703620704ab686130a460ad48b880dc81334d0c3024069815a1bec53981b1035e0a2c0d68195074607dc3f387ed0d321d9c4af837d04d64e7c70986b100f22632032c0ad004e06c40d683a30b6601a404c80c502a61fb4652860f00ca27445b9801d0bda070c0e081f080cb02b401381b1035a026403480c502a61fb43078ca500ca13bc3c483a30152036c0e0984482a702b41d185b30bb223446d840db815a06bc05181ad024e06c41d185b301aa06fc0e688012ada0af4a4a80f3123503160568027035a02640938069036201940d78789074603140518db92686134c8b8921681ab45c416a40c5815a164c01381b100ca13bc14583a303ee2dcc818823f0386070435286e309520ae41b34099815a01a401381b100ca13bc0d7828b032a0e8c0fb87c501aa0264818823f174e443a04cc195004e06bc04c80d5051606b41d181f7015203148688db92ada06fc9d38377254a423c89040d5815a175c1d185b30b2a56cc1b680a32eb5026605685d7035e0a2c0ca83a30b6607045b9956d063a14846dc859480d302b401381b100ca13bc0d7828b035a06541d185b300d2175c06d80d50396073c0e0880d2ada0c7431b809881b702b42eb85b32956423c1b693830b2903560328069018a14240568027035e16cc34e80d502a6028c06d80f32745054e1d18b73037e203a06dc0ad0d3a051c2eb8027036213bc0d781ad074616cc05185210aea423c4038a67037e55b46dc82a881ab02b42eb8027035a0e8c22d8e4d02da2d7a062c0ad00ca0a2c01387890746031434e906303e2012c5b988ef22e205b40a99070818b02b403285d70b66009c0d884ef035e0a2c0ca83a303ee4a2c1b381c3002a55b418e809984ce1b8a034c0ad013201a401381ad024e019427581b1035e0a2c1d181f702ca036c06282b928f5031616a80c504861a7406a4165815a026403284eb004e06c40d681cf0485036e0d68127035e0a2c1d181f701b602a45b9895f038607c206dc2d5018a0d9c83180d592ee0592062d28b2416556204cc0ad00d2009c03281b109de0e8c2d981cb037e07345b9956d015202643cd8367003a463c0b64099813252544af8146813302b405485b30bda463a034c0ad004e06b403281b109de06bc0ca83a303ee164c06d837d04d2022428e852300d206fc0e6956d2d86201a034c0ad0b26163c2d9886880cb009c0d881af035a06543c483a303ee2b441b08065018a02642c9837d04d2022429080d90a461fb40344099815a009c03281ad0f1206540d780992afe1f9c2eb860f0b6603542b9908f024652ac5a140d5815a019401381ad0fce175c3c48361032a16cc2b785f111f654ca04cc0ad06c22b4404c8127211e175c2b880d511f6448206ace790159026604c80ac818b02b40328027035a1e241b08ad1036206bc14583a303ee0ddc06d8321018a))))) (q (q (q (ReplayFast.packedGroup 6 0x30041c9814887b728d402186ef0a362e520bac1b702ea32941ed810683e706043c48107036106de003807d02ea32943d6890b0d2e46bc0f983df121606040d885c1075e001c0a781f3095a09f40c389ef0d621bbc0db84af17f112b61c3905687bf0cd419d827d26be0cf45fc41758d2e203c19a8f6d0eda05744858007095a177c1d7807d0b9a07cc1c383df1f4a0f4c0ba8bea8bbf242c03e85df020e134a2efc697000e242c3c4829d146a061c37786b10a36553c58c8bf68a372c645c044ad82ba001c256807d18ce2fe460694730f122234aa38b94895b0f3434b880f066a3db43b6890b029e001c0b4807d18ce2fe486085cf070e43c482b81b1111a09f42c88ffb030e1ac428d415d9216053c003815d03021e242ec81b100fa16442e08107075e07cc1c384ad17f20cf48789057111a09f47fd81870d6212bc3d68f6d0eda146e40e85a70b46000cab78c48895f0bd481e8be3285a3122256c15d0f12242c0c081b1020e001c2ec807d03e60e1c1d785c107be2fac08a8f63145a184419a827d095a2ed21efc7bf0bbd07ce633953d17ed05760ae8697000e242c0b4829d143228d402180b5030e1bbc5ca8b9317022dfca8b8b190d62223403e8ffb018a2ad45c5415d87be146c003890b00fa000c0ae8169018a07cc2d384af053a010c05a818716fe2e2c6f989468a370f7c34b890b0a35177e19e82528a3705a40019285146a2e340f943df858a14040b483db853a133c1ed83df16e913ae14e90c089bf079426f423d847a13aa221cf9508863df227bc51b13e113ae6f5800486531f9c33187e30ece0ca2274c5df08060bea244c82f09d50bee24480e505f62e24274832330220e6c27b887f1fea579c084922c89d3021c61d42fb89122e2400185d501ca2ffc2748c39000e30ecbe689a1111a23849a6930d2bce4fbc8888a330dde1eb417d825104fa2fac5768bbc89d3000c5c48bff0fde16a41de94a50be213a45ea448989c606042ec84888be30ef45ff8c3b18720e1c1a496f9277230c4245c4a911bd12263c48bff00fa1224bb98893134e4c3c61c448989c60394003807d156e22347fa8ffb11be000c61d85a72e8e5ac413e86b12af5039612380e509c612241548c3c8913091c00180e509c60ef42448b890b520bfc03e848b2a1230c487c8bd48913091c00180e50646138c2f883bd0baa5094ac6888d187224842b6938526fe2f54618876d0b4203ac244931889d30ec41a4925b211616a403e8c31204a1e7406f82a287e702ac0b4424789d2000a072c00309d2138c1f9802518762e2412380e50a3a30f402181cd187255142228c3087e7009400184e91876091c3c4851c848f1adc2d383872c1e0ebc4cd83f311d21ca47148b6b048e30f22f8c5d900f913a627480248bdf4d7c083420797fe081c5d1451b8a361d7c24145ed889e11346e445eb9b5e114c7bf45e583c2073c67c82748bbf100c61e44818cb645fa219c367037e047207ec29f27aa054a07ac2af0f1614640f2920101ea2d4c07e8215037e070c8ed8517028e165423f8481004210cc00b45dd808644022edcd1f0266397a2e3c5c718c90a3614683c1203249522ecc215036110be14e842e8baf36a409382b126a1171e5c8808718c516de5c887b3172911468ee8754832306441f64411826a30c2005ca4b042a16dc1fe800b0012429c54285fd082214dc22845698ad216fc33492b10b6e429c00483fc8b7f05b42518a768b171fc42c545b794ca434a2d9c437086a17f43eb45b186be203a2d7c54d0e2116b632d862f2306028c84c459bac0a4414b029337065d164e28c9760833f067c79144499f4a371c2248f948b171d64008412d9d0236b40968ec08b0757bc86445818c2a0b6a2bec5fd0d2609fa2bdd0c513cd156e32d827e8aa718640d445518c0e17f4500908e8a9b06a420091a68a7f26e486c453b922a105229cc367149607c2297cbb717922efc1d78cfa8a5b1c943988f1c89df4f5414f892882a7054c79642c188060b04173807d09cb0854269d0c1036112162098a4b0a3208540f2859514c610546f7800909a5104e8628411147a104c2fe91c303e1100e272800285830b9c03e8215080603c405681e303b6078427f8eed084206c42c58323030246ac03490ed00be471c937807905d60b0400691cb07ca0e5c2de8dfa884308542104403842a100c0f88a3d084307948ed4403818a4312173c25f1f0905567168bbc806b1a64173816d0362085403e84851f2a121c078842103c213bc0aa844101e2078c0e781db09fe3c1477680370c5a14b47d19123114641cc44c8403245600d42938dfb045a3a32296c7e710e60bc4bf1870e82ab107c22080f111663b1c439870f03c6073c0ed84ff1e0a3bb40aa9228890b03c47b3816d03620a6c2c887470e761214ae381cf04ea3da44f993e11c81028e0e68419014509567858fb904aa394a160c2c11155123e25f848f000502ee05d8bfe806722ec45e889912ba14bc31380331d0614b473f452f9dd23b9c296c64b0ce9110e2218fbc84c31f3c4f182610c85148e6268c6689a70794269800b16a914862e98d350846303228fc4ed00491476001802509d22ffa165c2150595145e10a827f021a2c02289c63720ed141628c84c68a070ec41f9931518750b2e0f282ca89ff3d2c7a784f588823d12277cf211e46) (q (ReplayFast.packedGroup 6 0x5c44a780ff83ba2042079c04b000e030e1fd80b38d3202b204cc1690f122e22022cc3119f630ea01cc0392b1a350a01cd58d300e363a019c5f1187900361df8feb2ca9002e1bc8b26800f0694005800d000e242c019811d121642543a588788067242c08c400f83021652005c00b0092003a005c1c31216002c525800d23c6279a007c00b001a1602005c1c31216003c1fe80450386242c00783fd02d200341748205001615ec28c82a301660ad48ae84b72289003e0ca81690302242c0e18007029a47248698def2b36146407985950bfa20f452a919b002607f4964845723960df2006c00d1216001c0e193bf0bc900360198007121633e41498a31011a070c38e800d007e082420a807900fa18f44cf81af00be1ccc7e58f33141622c435988570c9100360198007121633e41498a31011a070c006807d001e01e40d7805f15a600e446496052d56075c11e40398fce1acc27c811502bd003e4858033001a01f4003829319f228c40468039007a185411e873d15a63dac0e587e7104a1f0a006c00712160a4c67c8a3112521ab4046809900f2465c0068833001e06b4565800515a6084407f40999216108410a829314621ab404681c3035e017c5698275124a46ac6c285770e0a166c7bd8a8916f21bb40614033800e242c67c82931462070c3f78699038e086c10a803300f206bc02f8ad304ea24948d585770ae61c1404c816904c25aac1b681568067001c4858cf905261fbc34c81c71462086c8ec82152d5e07cc12281c30e3a002401c803d0076457441991ab02d2000c246837106ea167413b861b0e7a03fc108849500660a2210dc00712160a4c67c8a3103e6091438e807d022a086c03c9197007a18546ee8ea30f423b2a10dc04d00be3b041208ec322d23b2a0e3c90b0d3202340e193c5147a00fc1048415273e18043c981c70c1907ce0e1890b125200fc104807900fa017c95f41c790220d5c652401f832e10fc16b807d024e045412040078386000c0d2801f0642086c0038bb113f624dc5e540078386000c0d2801f0642086c5a881f31216138c12c80070a46071c00186bd18ea0d0c172839f1765001e0e18003034a007c190821b04b217540f981811216138c0038d1f000a0d24ac6838304a6489c03e87ad02160c444898f7d026a2efc1838c3084b3070c00181a5003e0c84271833327de001c7fa8259000a237c2504321857e303210dc32103e60e8c131801f0386000c0c080c91216138c19989fb18ce30f45e588911fea22542e9847b250e216c46f850f09b2086c20d807d042a0a64499928b066e294463243378d3220ea199d3ef1fea237c4468ffb003e070c00184e30a464ad471485a70f5a0cd41a4950f04b21db4405432183e60e8c131801f034a2d440e180031216138c947886b0baa0afc1c38a37054e0b9418385f106424f4c24f914e8643000c1908a1118610b962ea886b070e28dc153800305ca347c199832114222efa199d3d3093e2eca172c3490a5e122c1e942bf89c62edc1838bfe838f071c5cb4279aca20012104c421147907ce0d28168838f0c1c5d141bb86ce12140f841b7842a01f20c3c60906fe1b4a0bac51902bb145c219400f842a003a023c077008d050e4128005028630e496c8c08828714bcb758ff511be26440a14071921607340d890c10b8a1e240e683011be607341808789020601c402582bd0156144c52c40718d3601c20a1d235180101c64858757053a226a025c90b0d2e012c0e6819707720d6c222807109d6061a038d4a712e65242025c07100960a741aa81872b1218dc267404b80e2012c0a183572b11050e485844502d220b403893d3018a01f419b81690b8201c434b800712160d5c407833b0f5a1f4453f827d05260a64a53920b01924de40ae870b08be071c0a1415d8f5a170421e81bb02873bcc0a1815d02ea17bc43541759c9629a417d415da51e395c0ba815d1c7238ac71e8b6f1c6d05d670b8e1b1c222dbc70a415d857e392c5348d028287050c0f94149877a163455b414394ea1bbc1d781430e12319a0a1d35f251e39545d886bf0412358c45b8cca809701c4003869706ae595c40787d113265624485816902861404238838f0c2e012c58f833b0e9a45c40a8920705560b941be81d3064a0b520a1c697121643042ec8278827b0854a5840b5803a420c0368332812751d461d40718d2e001c485815d02920b142ec80c50b2e060405a80710d62061c3a686ef01262e0c5ca8b9317022e2419e83870efd024e13e82c5000604f45f2809317f104f613e80c5000e04f46058c470756143209ec27d058a000c1c994170d7e220447094b305322e72038c149058a242c06285d90b2e060405a800302ba001c0ba813d00e203a46008c4718920cf46f6413da9d62fda038c90b029217642cb815d000e0b140c08003018a02d40ba8143110621ec34b81b7181630ec19e847b07320fdc09e807106cd06de48581490bb2165c0ae8007058a060400180c5016a05d40a1887f2a9e1db4ac481b7181a30045ff85d108f623642948398836f0cd44858149018a05742f48c4916960d745f1417597062e545c98b8107620e1c19e8e2f07a502d6003829d016a010c0c38df316fe2e4c5c08b8b0d620e344a0414982ba1a5c003890b00fa06dc0f9817504d211140d8859707b62f946068c0b1706) (ReplayFast.packedGroup 6 0x131470395f11cb5004e0728fa48023013401e801300223b4c01d81dd03ae072c79a84431e1e018c8cb8fbd1c0e3bcc92888970e323f14789805722c900ee026803d0026004452b803b11f6110a026c01103c6295c00881db03c200ec01e88fb238a073c01e801300223cd47ca8f7d1de63c4c72d90b32fc2080c1068fc304c2381a01ec01300223b4c01e81e103b6073c0f1806111e6018c02e810f00f60132087c8f300ba018c7c58f711dda3cac7848e512166080c10682531c0101ee03d8f671e02390c17b84cd022a08fa03dc4411f290186008803d03c6004c7698f53087201340978e8b08823a1a026c4f51e9900f60088013015a018c03c88f3232e00f40268f5323a207740e58646809b004c7698011015a018c479802f025e01342268f4923a207743aa852d004901360098011015a018c47987c123a207747e787551e761ca4012402f9d0e113474d4013802247840098ed306060282016c8ad00f9004e00893c5007e3b4c8f080790026018401682092162105403e81170c7a3f0c7ca8f131de645e47e488a31132063ca048e0721fa3a62016c011007e47148f093c5090e12cc01684e104da105c30d8fc31cb6381c779807b042600ba016c1a3032a004401f807900c201348e291e11da601f472d84b3022e043c7ca8f131c0e45e42aa817900f6228c7e5884702aa00b474c4011802204e62248a21058a28a46e340118022047476982db2392012408e80071b8e3f247de844b1f2a00949e38fc30e3e3f14949850923ba3c4c2df854f0b163f2a008c0070022106c08c82db2a660124b9d84e100fa0a247e58803021900467ca938d0a9e001c09c87ef1da654cc40188051f963f243ac909500223c4a162d0ad271a0024062973a80ab015416242e5a47223e421342c5899a0212160c73109210ab64b1908485131554769427786822fe2088ca411a71031e036913e806f1d7c00392b310e61d3200ad107088600540e781db03c6031c088832f04ee1ffc7be8ef31eb23e547898fc9006e286a13bc2f102220cbc7618ec11d723a8c75487ff006e45e44508ece818f01f422181cf03b6078409380a11d863b047578ea31d52110420f80370c5a3b1c06388a31132189c91594051d9a37741018261896a5aaa063d26322ea091406342599d863b047578ea31d52388440493d484ab128c87d863d0b2a14dc161425382962b3a128c0070159090603e825f007108fe8bc88fd085508c6085915483e706fc0f9422b804a0b4c8aa8c4883fb07f4012421b804e05a2108cd1f0f664a3a100c16d036107f610787ca83e705b42ec407f80fe3fe20e3c0071469070ea55816882fb05f479640f188de03c20dbc29d06b247bc14e839507ca0ddc54795a103b644dc51a41af858200e2041c1cd0302001c7d386e9239a1a8c8c181fb07462c5c11f8083004e45c447182ac812f025c70341738cc620dc00387e9293657343af8173239a3f0a0b9c17307121b9a0d2c3430d2105f66cf84531e4505c631b876482ab128c2ca894d26810536086855b035104e632f827e825b19cc12a40ff8c1e59ea076c9d50f4a31b463740c38d1a3f12034c13906d203b201cc007007201a204cc34711cd01a609680c300d201c4003809902da10142ec8169053a01f4ac68d8701fe27ac0a640ff98ee361c0be8d028187001c0aa80398302176403e803901fe030a01cc78900d201c404c92bd007105560348169025a046e003816d04d2046c2ec859104565dac9c9869b08da05bc51a414d96ae3482096c0c3000e03fe17d8fa4818701a40388c3c80d30264061821504d2001c06284130362060417f87ef00d203fc0dd90ad247657bc0968411000503fe3f7806324f20be2034c0c5029e0c0c03480ad01e2471c93781e303b60bac601870e8187001c061938d01fe00d407881e303c2073c27f8cf9029a1e2401590ed091e46040aa414d81320d245ff40ff818603fc0a6807d000e026486081b1039a00e20a6c00702d24af41d38a5d07da22a413540ff8132030c03e80ff057a053404c853f024e0454768414d800e0a74061938d077e0d4cb1c83730656073c22440ff800e0a749c687ef01fe08c43f3835300163e9457380c91cb63e547e28f3504a24f8207fc0070f120a74319873b040207940d881cd106a13dc3f3969916ae0ecc56140c3800e02643f780b3039a030c14e8a3525c2477405681f1007e33e4885807d01fe1f9c1a9859a81ff02643f783a91f95030e00380990fde05a406191b723ba0fec21b84352562114429c874d002618244c2916d257a16cca4687a28187001c7d28f95088e3ef2059c007036209a40f281bb082646dc0564099800e30e40258099027e02cc061938d23ba28d40b440c39872026409f80b301e61a6400381f1029a079407f840d02d20a741af833a8167012c0038215018a065c162841309d202cc0c380c30376475493c85fd13ea2582061c007215a10e491d85828167012c00380b28133001c04c8181036206dc61c804b000e153c0618c3902be153c0258171271a4ac44038541236e499c16d4171800e02640c0831d009605c42748fa481ff001c0a7804b09a247a48f2920b01fe14ea0b8c00702be012c38e840f02e201e48858699009a04547638ec309f63b2a0b8c007009611220afc54f009603cc2d98699029b001c02581f1007e))) (q (ReplayFast.packedGroup 6 0x4ec402b91f3034205a410a91f303ba16243aa80c7040a055c1d19134818f08540938313062e05440f38125021d015e042801b00ea16440b48057153a027c24b40578036004c042869b032a013400d8013010a0654028821500fa05a40ee80750d3608540e6875523e222cc3f383190cc6015a009c1690b22163c04281952ade004a042c195003608548db81e3220e080a00dc01b02bd015e0e682150fc6183cb4c81a71095006e0ca82150c2a490c00d8127062e0c4c18f80b500ae0c6c02880f123c618cc10a807d039a077c34d80e5010a392c13a82111f69015e10a8127062e0c4c18f801b00ae02d610a865f0169015e15281950271006e10a801b018e101493380568037031c10a858f0036120c89f806d00ad031e10a85890b1e151406381468037150400d8057832a07c200dc2150c2a18f420a8127063e0c4c18b80511b5205ac05a845b003605a47d280e50eaa0d3c11082050ed1014610a819101aa014410a8057236e54c42318a7f101d015e06a805700a2447440882d50a8206541b340d580ae014410a85910b12163c32f8439271a1174841804b08c2150c036880501aa0fe487a80e480af014410a805700de072c32f8439100a1174841806d01ad072e02880570b2216240e582ad087a200403195328397203c10a81918412057e10a802c80df085400783e880af014410a8057271a075202bc05100de085403e815f032a015c32f845d210601b40c885910b1212f400940d7842a01f40af81950b22162406a83f9097a039202bc051042a01f4408880700ae22b2037c195042a46dc21c95311b2901460ca806f040601bc10a807d00a202be7ca82891f950146037880300a254ca037c169032a02bc06b82150d3a185423681cb00de5dda0e5c0af01ae085434e812706ae2042037c215039602bc06b869d08da101c977801b024e012c1ab821523e6017c4078993064a0fc403787a90d924c92037c39f05d248447f1949503a61aac0378024839702bc06b8215024e185410681cb0d3a07c20e5c1bf03965ddc403831f1021083605780d7032a11ba0f3c2150a15035e10a8615220e035c0ca80f081af5cec4a781d4815f06540f39385042a049c30a807d0b1e012c10691f325de1a741ab81a1098e006c06b84690816203c3d6832507e2084c13594e7015d084e07281cd0b220dd41d186e90d5e1bbc0a482c91f39083610a812720ba4e142c7942d0b1208342a3819508ea4434890420d842a049c1ab869d093108261ab8126840707c40268fa483cf08540ebd1070271075600788108397119c86241c182262fd20ddc28f08e504960c092430c2a049489f831b04e2006c0ab81f7015d069e3fe92b302e24dfc61993cc834706044cf89d0832345c416d418f800e1d32091c00f218a285c40840cd97963034066800480a301447d2411b880a046a05fc0bf176d016600391350e760752011cbbf05063002007c059001e008c08ec44313ca0042011c00f00b2279a007c00f24ce0042007c21506be134c003850902da0d5c10a81910046146408e83111f06048c95c87130946003a08ec023100215a41574023800e142402c802303ba0472011c02303220854003850902da0d5c1ae80590346069c102818f24f24754aed8807270617f4b4941a780b212cc4df815283470644003850902da0d740d140238322001c284816d06ba008c0d1cb1505b212340c7402384fa06441af80070a1205b484a835d00b252ac9ea802304d626fc25381e90962258c4034023a12a0dc41ba80231249064610a80070a12061c1ab835d06be01640c781dd0842075c93c91d5137e201c2fe87a9282a004403188f31e1e1084003850902da121c10a856512a6165451884a527aa39a477184251ce639bc6e7861d1ce1063e02c80070a12047610a816d0362004408e85652489062e28481ba80b3016410a835f06ae2014269818b03220a8cb9d915d0021062e0f1818a80b30d5c02c418b802248ec08c401780ee01d400b4155864608541018155031607cc5ca937f264a18dc37386a50b2a143c28c8c49187a000c0128ac50ba6069a0c5c155079a05a40bcc3a726fe4c940bc9191239209aa0bcc215064606c499283a70a12004415c84b50aca09ac8e3811882ab001c17f412f88f61faa088c5cf022a03a42d2859906c6044443787f32299045e1e2818a821f08a411b40a1822a108a042c0cb20920f14588407b84ea124c47840618b26135a02eca490bda17aa02cc1270021015e2b7919280a33b4c0208f9500b20044026846b1efa01446c1803901ca121c23c829b039a12047e281db0ca20b94779405180220134235807f0d360392026c041060601f40088041206a01347de80511e6a015c7ca8ed300b211b41818555022e3f2c02e81c11de6188c8b38de71f8901767ac8fbd1e6a1cc432580111da63c4c0f39195075a190438c84cb046a25640648fc50362116413781cd0fde0ca202bc0411f2a192c76980590022072c0eb8f131de619dc4ac871911ee456408b842880a301040268ed31f7a3e5402c81d301923bcc132862322ce3f12026c04100223b4c7de8e5b00a2360c7ca80390c960394243808480833b4c050803b8022118c2ec818103e6031422f84651f7a3e947be80e50e3a00ec52b80410922381a01dc45f1efa118c7d2846503ba072c79a8f130582) (q (ReplayFast.packedGroup 6 0x1e24016803b00c1007634e801b8f12006caf7800d211e004200dc00d0022576c890400d8012006c3e9880f20be1b7c004801b0fa6203c82f80e10d26202c00681c92d761ea40c396ae801b002400d87d3101e417c070869321ce202c1df825d001a1ea41f0832301de107200dc02d003a012c92182d70056490c03e80cb0f12157400d401da20e0072015c291035a00aa00ed1210c2a1e241d9809521ed006e004801b0a9e22b430a812721ee0d5472b8d79220e007423c85dc803b590c14892aa803700242a7844506be22b40f28127012a0ecc6bc92ef220e11a4389401988f20042004c21500fa006401e80090086015c0848373053a2d5c1a983bf000e08540e6878900360074561832d2352257c33590e50d36073c1208a52803b00241cd82150b12163c30a92032372296a00dc009000e1e24021805702120e6c14e8b5706a608540e6858f003a006c95783b30dda1da426390e5003a00243c48043053a08540e6869b271a09048e48f991d12083c3d985b701ce2d5c5ef401d8086002414e8007042a073400e8873006e05c43aa404380120a740038215039a3c1c04880f30d3216c4abd879f13d100f645680090f1206540128019042a163c30a8127008602140248c39172201341de8149188a1eb401e87ab17be54242d48003034213b493382e6809308540e687b30b91010e08580090f1206540128019156e22344498ffb134e010c028930922aa2e245098fa48087006410a8009156e223c496887b111a24841de812706aa490c30a810b0f1206542e082732d7215b43b6913b1be6010c288903d203e14cc74681371c3215643dd85a100aa113a021c0092d720e6c3c48195004a00640e682d318622e2c0a4804900861eb4342897a80a31fbc0048789032a009400c81cd172630ec021804d00920144115408580320734ac6857880df34d461c40518012163c0d084ab1da5013629583fe80831ecc7e5401d842a073458e4019803a00940038019003a00940e680090f122e5414e821500fa04540258c650222312408d80030b521b5c5f18b570171007610a81cd00fa30f40ca804118ca0074024c4ed00de0b9a00ec009042a073461e807d022a06547699243008231943c48b950b8212ac00e8c490b4a03a40ac8e8d1c32319c26482730eda4c62020c0090f1201041f18195042a01f408a8ed3042a07345ca8c3d0c2a01245f187ab068e039c73d4049842a490c093803d087a360a00ec1cd00125ae463385910b1e010c1c985ab003a0a5c18795bd11122f8c358876d13365a6a020cf350012073402b80412ca22ec2020c00900ae0efc13e81cd187a08543158bcb15860d4c0d69243001609c201ec009042a23741558395069a06f200ec1bf02810026024801d008200f41de800900a2085403e81cd022a509444989a7010a049c3f3882502b63af2024c04d009200f2042c5c11ed6540c00d404d8082396a00ec04d003a00f4028821500eb01f4a9e8bf4803b00f410a807d003a1daa026c03d042a1e3a024c051042a01f4ac68d1e803b00f40048051042a01f40e687ad0f66012400e832f021636a4158832b078a04cc68f86d880930124085803d22aa00f410a807d0f6601440e68578809300f410a807d0f661eb4020800900a207349b580cb0266347c02485551c8d01260e680cb0266347c7124041842a490c016403d839a014401e81070692319201ec0091eb1006e0d68293078a08549b5832b24862272004c1690012065400cc21503ae00f2009c2b3227d00260e6800900a200640ca801b00260854024804d13460074a058057069e1bb40209243062e0c4c18f8275016a0212020c21500824e4c58a82da80af08541ec404d842a01f4026834f09cd01360288013292a015c0264049839a00240288019032a006c009821503ba077c0e28efd03e244f4a05805700ea0d84024826b06e20dd4117829f128646d413d4049842a0734024913b162a04148428849022e02164c285da80eb077c10a81cd069e1f9c0fe4057a5760ba43764019832a006c0098051042a4dfc00c81dd00ae3bf4a4a820505be1fdc9ca908280af077c0f8401980324dfc0ca801b0026014410a807d0b221154a4a8409040a0b7c3fb918d22764e5484180ae80334dfc00481950036004c0288215039a268ca05805708721a249c980db00da1fdc03a86e1003101d607290c880af18dc10a85910b1e0d9ca48822700ea181c9ca834f05be0b4409382e901ba571c04f80890dcd00260ca801b00261a6c004937f257a1b3c22a813d224a3bf43328754801300e400d8013066a014410a807d039a0214004829305320324063834f0dda041c06696f51806096c02b40c78026014410a814300f9002634d8195042a07342c492e10eaa031c0f88367003a47c42da8665122a4edca4a80090e3604f40dd89252ad65b5a063c1950d361d5410a816f0405021634d81950026014410a858f024e490c18f834f0dda2cdc4c28c0300ae1d5492981f11346060c502811e80af0a4c08f401b80364c9410a812700260d3c02886ed009b300c7e4401b803606fc2c48591098212ec009917105b63e94340804c8037004c0e6819500361a6c3ab82930e9a07740f886650e3617fc09e401b842a01f407283dc8027006c042819500261a6c0ee8757010a006c00980750d36065410a85890b1e) (ReplayFast.packedGroup 6 0x145c7de402f800e0efc03e8789172a0444624800d18ce23145f1839505560d34962888d276a5bac05b8bcb1522066c0c681ad00f500360888c4904e643e43b68be301ce003200fc02f003e00ec0238bf907b21e245ca8113076a30f42e988d700aa223407380e917c6312487c851909be319a023c04703e60f62023c0070012002c0a680250ce60af40b681b1008e004421e95db0ace01269228146808f01f409381151d9500ee0058c650012002c5fa81c108f20024005878917220af43d680ab18c616ac1da8af717be43743778c390ba6235c54596291122223c62280df10b624b4009807d018a035c15184a30a6d007e0178c0d007630241a2801f17fd00ee003803b00fa2f943db8341076a0094b8389eb2dce2d8c4478c0101be143c42c81a10ff500ee004802f181a065c01d8bff037e0aa46058c0917ca05a42e9804718021014adf80f5062242d4ae584f30ebe2ae40a580f2808f43c44468ffb00aa565c06f94ab173900ee0178c0d032e302402383c90075011e0048007004a00f6339830b1f7900ee0038025181219cc5ff8bb7019202fc37b8e570ab6394a01cc011021634d2017c007005e2f945ff85d1076e009437995ed106100be0038025001600bc01ac1c100dd00be017810b27ca0072017c3d9005b07cc008401d800e009469a8bea8027001c28f825f0b0a1582003c0090076004c0fa8035005e0a4c063869b013e0fd40168071003a001c0b484e505d2049c6dc81a31521004e004803b052600bc1fa802d06021a6c038801d000e004c01e8169024e07cc26d85d90dda00e42b789850b8d00f60098169007606b4017829307ea1a6c1a9965122a1004e0048035007600bc14983f5005a0c0434d801d000e060400980270bb21bb40938615248606b4b6b8925025207a48a5826b00be13f4066850a806b002401d8293005a00bc18080d1006a00f40d68506806b002401680d1005e0c04116803b0526031c34d808907ea001c3ae8489006a0d3c09381f30bb201640c093f6806b002401680d100760a4c01783010d3600d487b93f71e5100d6004802f060200b4116803b05261a6c00381810bb247ccbb8803503dd004e0048007005e06042ec802d06021a6c13192bd08aa0e9c285801304d500ee00480070ef205a4017869b00e2001c14e83f50076176401c842d01dd00ee004802f053a0fd434d81c7009200b4180801d024e18541a98b572ca258e490186ed22a2180c1b9832700d6199c27e8185008e00ec004802d024e59441a9802f0d360a741fa8b5722a20c9cb1c8301003a012437681c70cce01ac1b984fd030a01c42e34049805a00bc26d8169053a0e6cb1c8126808f002401783010d3600747f08df312fd00f6017869b008e041201ac02f0d3607b40bb82dd06b247fa016c035005900ee004802f06021a6c00e8e0f1c121fd43f88df11456383201cc02f0d36001c236903500d100d6004802f0d3601c400e800703e6136c0a78575007200d430087d900760a6414986eb2082063a01dc009000e00bc0a78575006a1d9c181842d09b607cc34d807107ea03bc9e6868b09a500d601c802f000e0c0c21681f309b61a6c010803507ea022406a803b00b100e60048007005e1a6c04f829d09a500be0048269000e041c01780c5006a00e44bc83d906a60efc2eb91e68073001c0d7402f80c2041c3c4802f188e2e2c043808f00ca312201ac29d020d00be01e8039005e001c01a81ae807b00bc34191d5000e04e201cc527005e0124862402f807a149c02e802f147a00fc97d842f02d100be01c803d0a4e01741d0802f0806040c0048007083a018c02e8527003a001cb7d91d50159018e01780e901d600f402e90ed0072100c29383a1003a001c031829904c6544442780ed026a3dba031c527000e00e40178403007a017487683a1161a16f431d81b702d100be01e852700ba0e840598007097e0944031807923aa199436a801d2df600bc9ff819903ba0222017c02f0207001c74840b381662b3a02ec52700ba229c08190950466041e01e816880bb001c02e4103800e062207ac5bb024d03ce0b6825681df001c87240e1837e2b8a028c3c500a1037630785ae80a7064c02940db8016090a06bc0f50a090356003821e819b0a4c50240c7800e093a051c46d0159023604680a281731cec2d640b58b9e0592059c29908e5027e00392e0812b07949d84091800e454a044c0070ea90216191982c80ef1a3c2be406983ca25ca032c00900e243cc26e868f0165018600480070839015e0b684c280ab0ed44574051835a0e7c43a834f05564284a7e8c72809b0ef41d78c0c803b0024134801c8097019c0024049801209a2021c52f178d00f60048181000e06c201bd43318cd007600480070096003c22286990022048c40789510885006ea37960e801b0d1c3e4811506c601a2005c35f00121e24006800b003a049c8ae801b08f2576c004844503ca44844a690670f55006e004800b088a001c006801d024e006c284401d8012002c2228011005a13842319532803712ac28284692241002e006801b009600744078993006e00f41e0829103ea002c5218b1f05de254c2ff8064807b002400d84790f12177400e880f006e006c025800d05de255c065855d1cad00de52b801d101e204400d800d0f12040caf782e303ea44cc0f580770956)))) (q (q (ReplayFast.packedGroup 6 0x5b435c8039000e0434349865d05ae003c20c93d5053e1fe44974033800e00b4933802b00662794221810d05ae48da019c02d24ce00ac01f803313ca110a01fc2d72bb500ce003802b0ab614f491b402d800e00440158017079a00940cb8005050a00b4019805f00f200fc023814d000e005c008802b079a10042774047800e009400b80110056065c0028285079a04343ef8929104a07742b14033800e002400b83cd005600440128197000a0a14016816d006604342b38039809207c2019c0070056065c019855b13cd00ce0048839005500b6003800902da01b491d8565214e473c2e1921d053e57740be85950946054a008c02b00720044009c019087a01b48e781a88023001c0098039005605b4016831d032e004401986930832011c32d91a7004211fc08c800905861652019c00902da110c12a81d4802300b400980390022110c96d81d4802300ac01c803303c2594c8858010808f3c5c2a940338d261b3405c8552805b0024003803900560b3c01c89e7006600b4009803902da0f9c96d8055015252ac1d1848d00a62c52019c039088500b60158013007200f400480070616078c0ec81df06e20de411c824d2ea612d407840138012001c01c802b002600b436f938d00660c2c1b88379008e078c0ec81df0472093425a84b901e1011e0038009005600e401680330026156c29e86df271a01f400b83cd104a049c3e14033801200b401c80130056005c1e6800f0352202c05c865b137611fc29b886500ad00b60098039005a003c407402d8012005c1e6802b0072004c016807d008e279c84a8f8924ce21048ee83c7079200cc02c8ff511be20941eb4059800e0094685812d2e41011e8db803c805b002415a91611f06429c8e785510385004e00387ad007200ac03084e3005a011c337810d00ee0b5c0cb8619083201f478b86ef002e3f9401c80190216001c00b80250b9e51c4448888f10b625ac496873900260a0c5de402d80724ac421e802c808f00e401ec11d13cd00ce0038017079a00941418a6f199e2ed2017c2851e6900ae01580548033002400c402b802e0f34026802f187a174c0198007004a005c015946b1762174c1e685210142011a019c007002e00945f18033050a0a0c5d8803b804e2f2a019c017079e069446f807d1fea00ec0b0402f800e00ac00b8025005e00cc1c1867d093e2f52019c0070066009c2ae805d06860302019cfa9093e2e62017c007002e51ac01780052b4a152a017c007004a0a14090867d11be297c2548beb27a630e2015c017079a00bc0158168805f001c00b802f1f52009401e8033174640cc5cc4033800e009400b803d024219f446f8ff51fde287c9f795e728724d3c9a68beb016e042c3d689ab177900ae003802f002e0f3401593d5053e15740658f308057001c0178025002e00f401583cd00c206fc02c8005050a0e0c7f38179006501662b680f72dea016400380250de619f43bf833d173501860048200805f005c1e68169002e01840fb802f007a52ac1d19415004e271c06f8007076200942ea80630de648b487540638baa45548178113070e2fda030c02f000e00f42ae80170baa3fcc8178387282a21aa02ec007004a175438b902f07022eca017c007002e00f40158349067a00e4017855d0196017419a8ff322aa347c0858131233e46cc6e1402f802e0f34017816880bb0a9c7f94059800e00946188c3b17d62e8c2d186e4807b31240158017079a013401e8bb1235e001c0128017027e0a040aa8c66807b5054624803d172a005c6338dff187a001c1ce8a15004a08740718bcb1c5207dc1458193066a07fc11d403da82a319c00380a9002e0094a978be30eba2f2c10e8c3c8057001c03e8017004a00ac2e6953d00b200f45f580a1174630c440b901117a90166003847700f901568d78016805701f405a8007002e0f340128169020202845d8802b000e03242ae80cb251e395a01ec00700fa1574182934c8073002423c402f804e00ae054875c803f43e408040178012005c23c807d003e00ac5ff825f0022499c7ca401783e6001c00f802b002e3034012803917fd005e00f90f3000e01f400f802b05ae30241e3802517fe00bc02a81bf080a005ca488a7f0146199429e4017800e01f400f802b004a0b5c1e38c0917fe015401781bf0552302c01e8b83022a2a74202848700b20a9400b92ef00fe073c0ed81e12ba2096202cc0070cde01f408a82d718120aa460583c7004a468c4af8da91d8e21d47548ec11b322f3c2dc80730d6a085a02ac007001219cc185884109e100f6004800701c200f2017c009000e007c01582d7181230043a98c0b0e9e01f44fc81b9179e2e0c155834f073e00bc06f94cd2dee2a444e9402f8b4606741b1901e8057001c017802b077e002c0128009000e11e401e402b800e002c0179651000a0d4c8798025187218ac5e3802b24862b22017c00b005e30e40038025001600bc63286f3269a269c44983bd284a34d4023c07d0077042c016402f807601f4ac6802e8077001c012802f001607cc3398fbd04fe19742ad820b018500be01781f300161e245ca803b18ce50541338273000a1db40238c4901d216944ee8883124614c4287800902da06c42528594808f001c004800b08421464062945302e900ee0038789172a00bc0f980250ce6002caa28c490a32) (q (ReplayFast.packedGroup 6 0x1c3f78025050a001400f801d06920f3400c802d00420134b7c402d800e00940078003003a0064b07899b11d20e1c00f801306925f2c5fc401f800e00740078349004a000c00f8019070e6034b074029801e019a010c007001e00940338022803f001c00e8013001e00943f78003102600445f6817f067e00141d382191715006e00d8018803b001c0098349004a00b400e8f591f7a077433986711b8e07140e88f131de6013c0d58029066100760038025005e3cd4016801d1f7a001c012872d1f8500760038025001e1fbc002802d003e007401b87270042002400387ad0d6207940d88fc50b92460c41b838900ce05ca010c007130a3f1406e86370d46008201bcfbd005b001c00f8527004a1fbc13f803f03be076401680911e6a3bcc7be8285058d007e3f786090bfa181c00f865f005a00dc01f81e31d66077c0ec8119129608f201fc3491eb100de1a48f59000e003cbd48fa7003e198432d865f0cba007403e87ef079a43e40d48fcb015e0d840ef966f0f6625547168bca805b0024222401f800e003c00e807d004a000c00f8fa7005a3ef47e1872d0d6e00da016c01f0c0e17f400e807d0256004cc038bf6803f181c2fe83490fde0f3400f90f9025614d200fc007003a1fbc016801f0f5a262c00386070bfa003c0128fbd0b92157438f966f0dce3f0a00fc01d00fa0f34020801e805b007403e87ef02b6474a00ec0090026003c28c801d007a15c43f087db17f200b4004801d0a32003c01e85710fc200fa01ec007085a197c210818a803b00f400e803f800e004c012800f06922fdc11189971212000c2d386b705961fbc1e68beb1ace0fdc28282af159a3d7200ec009000e003c01e82cb0a3207948798595000e003c1a487ef0006009401f801d0aba010cb378005050a140c4868c668087001c00780e50006009435b87230e3e30ec1258c66803b001c0078349004a000c7e986b7127a30ec63395f70efe26a46fe88e9003a0f5a01fc0070d521c4201ec3cd0067002428c81e502d216541d393250d4a2722016c007001e004c1a48003004a00041b78b810bf22f32009c3cd093601f4009802d00660bc41a48009000e00e41d2851906461fbc04290f908fa1b740b48361004e1e1c184855d1ebd00e600483a50a320c8c6af8d650c120c24a2a40338012001c007849b00fa00b428c8013064646bc2ca93250d4a0254373402d800e004c409801107560d2401287ef005a00141e888df1fea033a016c00700260e944098011001e000c01293e518920ce4015cbbf0be630c2009c007001e009400180130abe00660088c4680270f343f78013000a00ac0b44013800e0eac1a48025050a0f4400980188057001c007849b00fa0b2c01280030abe00747ee801991be3fd400c401d800e0e8c15b8f1f004d00565bf80271765004e003800f0692009439080028023149c00791af0022004c00a834907ae237c7fa977300fa000c2d0801917ee1f7c90e86ef000e00240078ff52ee601f41d7800301ca178c0224019a99630ea00ac007235e0044009800f075e0d2400185a1004a1fbc13e8285056e00141e481f7162e019c01382a128362fdc81086b12c5e022c482849d0089004e0048007001e060401283cd08aa10c49bf83c707921db499286b10c6e004c14193d5176a1b2c4f5811300fa3b4c7cf918116860294aa58146802700241a483d71312237c47287ad1fea25ac41c97730dde01f439b84e30bb100461e6804d001e0d2400185a10fde004403e958d02023d8cbb9903d07062234107800512420eea008c007001e0f3402691af027e000c2d080250fde004400980150032319c0aa8bf9074e00140fb828b004e1d740c9823b01161ac461e94cb26ba127200cc00f0692000c2d085d527ca4ce43d68017800e00242ea800f0006009400e8beb021611ecafb92990ae9005600891af0eda00549f2937f17ed00563b691af26fe319a009c0070022003c01280030032001c1a4802527ca1c5c5da4011800e003c1e6804d235e009400180130eda0054008801700332f2c2f98c3c802f001c1a480250baa1c5c99c87ad002e2ecc1c0868d205d005e1a483cd069e272c00b89810326037c87f810b24660cbc0d981b523422bac4ff4017800e0a7c9ea8f188023001c8d7800f002600541d387ef0022014414592470e7d00561a487ef18ce005437886ec802746bc1a487ef00264dfc00ac007079a009463387170085004e003800f235e00943f78003002209f414580050d764dfc003800f000600942818c66802306b41a4800f0022319c03396f514e100460d6813f06921fbc02880271f5200145388154801f002423c80110056005c1e6800f0026065c21f80150886014c34984188027005c1e6802b002200b40078013000e0054019938d021a156c4c380528027001c28c842102b9003e0048201001200b4206802b129a006400780130079003e003801700220f34015814d011a003c9ea829f1cd90066016840f22160062019c0070012051c07e83c9108100b60168018802b001c8db8014805b00440158017079a00b49338033007200fc02380490802014e00393d5053e24ba024c007001205b4319808d05864f5414f9245033d011e003854c807f00240038017079a00ac008802d24ce00cc01c816d03e2051c251859501b2153429240398012) (ReplayFast.packedGroup 6 0x5c03e8019000e003c0018001181600944c7911f16e2004c5c140198002003c5ff801700fa172c0018c09002a302c2d3847b1fea34f446c8515003a001c0008c01001e005c03e81151812000c00a8c0b0b4e009435b8bff139e50949da80bd06c602ec40d8995132e21ec484849d1ace022c0188019291a210c5ce8bcf0b7223b4770918502750076003800f000600047fa80251706234c462817b2e0e2e745e780df1301005e003800f00060004604801518162ffc23d851d004a005c5c18b6d02f60fdc00080df0a0a03a46004017800e003c00180011812005460585a7004a1adc00b8c010e9e20544c78ff500321ba47e1401980022ffc2e990f11baa00845f24017800e003c00180011812005460585a7004a1adc5ff85190ba6005c07c80190116027424e830d120a5c0c5f24019800e00040078003004a523401385f3176d005e00380010a32003c0018c09002a302c2d380250d6e2ffc5ce911f072234ec4ca89971186242424e8d6701160fdca4682af098e2f3c2dc876d01be0b34972828717ca0dac7f84015800e0024000800f06461d4c600801500fa00e428c816901364c5cbd489b4802b00540008bff00022e0c00380010ea6300487c8bcf001e000c0128ce32ffe2e740bf8be4802b00043a98c0121f22f3c21883c72ffe2f92009c001001e000c60585a700262f3c0139059176e13544c74013800e00040098c01001e000c60585a7004a1adca4680fb002a22344478ffb119a4d1440a836306ca1db47568be513820894176401580025c1cb759011176d004e003800f0006000460585a7004a1adc3a7938113d620545e78be5131e40447fa96eb176d0016000800b000a3032008cce317fd001616b801880030f3400980010796001c00080130ada00540128bd7000a31241d883ef11be3fbc0404005800e004c000856d002a2f5c1a18381004a065c03e800501a6415a002c0070002004c00a800f0006009457a802a8003001c008801718ca009400e85d517220e1415d8bc7001e000c10c80052a42001c1e68011003a003c0018017004a2e4463288250001007600b801118ca00546228013003e2f7c2fc81f900e9005e0038011002a311400983cd21f22f7c00b83a706720cfc5e38a6f10fa2fd200bc011005a30e200ac007002600441e68025003a005461c8c3d0baa15b45ea838105762ef410d8007004a004461c80130baa15b45ea838105762ef41e68ba3084648b41ab8206802b001c00e800f01ca00440018025235e005400b80070012007400780e5235e00542e98013074e000c23d85a1064600942b6937f0e7e1db43c097a915721654287802317622f8c14280eb0e1a161a011d2972bed0056003800f002604fc1e6804d0022000c012801518ca17cc2b6803a802b001c0098011001e000c01295f7135223a41f780230ada0c1c00a4023800e00940148d352a42070200ec01d004600ba016c013002200b2017c3f3002500b600d8029074a0ce2011c01300220e9c19c80230053001c0078003004a17cc5e34023801e000c0cb947500f900760098011187215b40cb8bd5102e01f200dc007001e000c0128b9119c6001200bcc6526ca0012009c3cd1652005c003801300360e1c012800f0006583c4c78ff5133623a400e80112a265f5c0118bf5178e2b140254023800e009400780032c1e266c474898f1fea169c1e697d7004600a416b804d07de24c400a8b988053001c012800f0006583c4cd88e9070e544c1f58bcc80475694bb9807c803b001c00883cd004a31145c583af2ee65c8c1f7951300fa008c5eb80f717d9006e009801118c6311c00d8bf705ae319c00e8b9327a62f8400fc381093d0076003801118c6006c5fb82d718ce0ec40098c47001e000c01289c304322f845d7879705560d44965401b8022318c0098c47001e000c1d5801b1bfa2e4c2d489c30b3e2f8446f88e10f2e3fd4440814501be0a8ca39807c8037044c0088c6305e20064633833d0026311c2ea953d244e01f41c095a517c100660cb83d88027001c0088025001e000c00995691112266cb078c63110223841c282190b3e2ebc5fb82d700ce319c15b958a8027004c00bc007004a003c0018b932c1e266c4748dfd158a544cbeb8b7b1702019c5be40138032004c00d8007004a003c001960f131e3fbcafb899b11d23fd41c385a12876287cb919773287238a413e807d0f5a0cd400b96271779006e0038013004a003c0018c3b0a464d9469a8baf0226009c8088bf68033006c1d7801880370044007800318c6065c049807c8033001c00883cd001e000c01283872c1e266c474801905ae0a041ea8005005229ba00cc007004a003c001960f133623a41c38181079a0a041ea83d32a5e4dbcbeb8b9b04fa20945e68bb503ee064c18e819705fa020c7f44013800e003c001802518ce583c4cd88e900260064142828317622f2c0338c4e8033001c00788610005004e1e6804c8023001c0078003004a007400c801b000e007c00e800f004a1fbc001881300223124009800526ca30c2009c007003e007440980111892003c1a480250006004c0008b8a8027001c00f801d10260044624801317da0d240128717177e008680880268033001c00f801d0026003c01287ef079a000c14280050032204c0088bed0046312480883b117ae009c4e18b8a8033))) (q (ReplayFast.packedGroup 5 0x34002824900fa2ffc004c007001200142ea800f0006009423d86f3261208c44d089a5117e216c2878295025d0036003800900160014000800f000600940068c010b4217545ff847b261234d44d0810b0226045445f8be500fa143c981400d800e0024222800b000a00040078003004a003460586b70b4e2ffc3799155057e2dac089838d07222f945e7901117390036003800b0002003c0018025270a2c145c180111739002e0038009001e000c3c480130b52003400580051056009400a85c727ca56345fb807d1876148c23d8ce31a6e0bcc43f85570bc100560038013001e002c0028003004a005400b93e517d6283c6718bb506f60bca00bc007000a00d401240158026003c00580032ca20bcc05880968027002c5c8800527ca2e049638a3a801b001c00780050006009435b805b0b4e003418a8b6b0de62e22006c007004a0014005800f1056204c2e3805b27ca2e0451388811ff6059c2ab857e800b001c00c80150026005c633800518ca1e245ca800d00fa006c21d8c488037001c004800f002600543c48b9500362f8c1c5800518ca0d1c00b8c67001a01f413983230a4e21bc06d93950216058a00dc007002600540028789172a003c0018019004a2d5cb28818d0da20bca00cc0150026005c63382730eda0014632800f00062fe413b83b502261e245ca85a906962f8c87c8c4901d215ac8754017800e001400a8c65001e004c001802510261adc00b8bf900322e545b880a7131e3fd4a7588c507b2022c94285e705c20a3494740198f12004a00bc0130f12001c0078003002a30f4002802500262e544698278802b001c00a80130f1202ac0078005002e0bcc49e86e90162003c00193551711005e0048007002a004c86e86ef0f1202ac1e1800f000600941cb80e518762e241c98b7112d2266413e885d07ca58641ac8bd4802b001c00980150012001c00b801321ba1bbc3c482bd0156003c002801b003a1db407f926d0ebe5b6c9fc8245003e174c00c401f800e003c001847b048e00040128be116fe1adc18a954f16da3fc41438ef480330af43d6878901560bd400c807d21e62e044628bf680331ebc00c401b800e004c15e87ad0f1200145ef80290036174c17a839703f641fc8a18bf4803b0af43c480ab003a037c00f8b9317c200641a5890f00f9007e00387ad001e000c012817b16fe174c17a87af17021f7c03e401d800e003c0018025054601f400c86b70b4e0c549a289971212359c1fb85488033003c0018b9317c216a404c401780261e24055800514c2001c00980158786003c0018025072a00541f285f3031900561ac8013800a00046068c09002a) (q (ReplayFast.packedGroup 1 0x2ffc003800100160094002800f0022300400680030de6002411885a709c2302c01e8032801b003400580050002092403e4011801e000c2d080010016) (ReplayFast.packedGroup 0 0xb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39642 : (runProg 6 (evenMask 217) (s39642,get4 s39642 0) p39642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h44 h64 h72 h76 h79 h80 h84 h103 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have good : Claims4 f s39642 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3082,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1091,(R (R Z4033 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1736,(R (R Z4852 u8 8) u72 72),Z1736,Z1736⟩,⟨(R u113 Z2508 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3452,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1205,Z4364,Z1205,Z1205⟩,⟨(R u109 Z1906 109),Z5419,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2660,(R (R Z7250 u44 44) u108 108),Z2660,Z2660⟩⟩,⟨⟨(R Z507 u76 76),Z3652,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1376,Z4556,Z1376,Z1376⟩,⟨Z2068,Z5624,Z2068,Z2068⟩,⟨Z2810,(R (R Z7596 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3860,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),(R (R Z4756 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2302 45),Z5816,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2973,(R (R Z7762 u64 64) u128 128),Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3205 u125 125) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,Z4134,Z1124,Z1124⟩,⟨Z1774,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1774,Z1774⟩,⟨(R u49 Z2525 49),(R (R Z7061 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z283,Z3498,Z283,Z283⟩,⟨Z1254,Z4414,Z1254,Z1254⟩,⟨Z1950,Z5478,Z1950,Z1950⟩,⟨(R u49 Z2682 49),(R (R Z7292 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z558,Z3708,Z558,Z558⟩,⟨Z1400,Z4610,Z1400,Z1400⟩,⟨(R u109 Z2122 109),(R Z5686 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2843,(R (R Z7653 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨Z929,Z3882,Z929,Z929⟩,⟨(R u93 Z1533 93),(R (R Z4804 u8 8) u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),(R (R Z6828 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2993,(R (R Z7800 u44 44) u108 108),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3263 u125 125),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1146,Z4163,Z1146,Z1146⟩,⟨Z1819,(R (R Z4884 u8 8) u72 72),Z1819,Z1819⟩,⟨(R u113 Z2558 113),(R (R Z7130 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3564,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1322,Z4460,Z1322,Z1322⟩,⟨Z1974,Z5547,Z1974,Z1974⟩,⟨Z2757,(R (R Z7355 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z3756,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u12 Z1423 12),(R Z4644 u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2182,Z5724,Z2182,Z2182⟩,⟨Z2872,(R (R Z7686 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z3998 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1581 93),(R (R Z4820 u8 8) u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2382,(R (R Z6864 u44 44) u108 108),Z2382,Z2382⟩,⟨Z3023,(R (R Z7824 u44 44) u108 108),Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3341,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1181,Z4322,Z1181,Z1181⟩,⟨Z1850,(R (R Z4900 u8 8) u72 72),Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3615,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1350,Z4506,Z1350,Z1350⟩,⟨Z2003,Z5598,Z2003,Z2003⟩,⟨Z2780,Z7509,Z2780,Z2780⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z3813,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R Z1462 u76 76),Z4698,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2215,(R Z5794 u103 103),Z2215,Z2215⟩,⟨(R u113 Z2927 113),(R (R Z7731 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z1034 84),(R (R Z4014 u8 8) u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u80 Z1646 80),(R (R Z4836 u8 8) u72 72),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6931 u64 64) u128 128),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3100 u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1102,(R (R Z4038 u8 8) u72 72),Z1102,Z1102⟩,⟨Z1751,(R (R Z4856 u8 8) u72 72),Z1751,Z1751⟩,⟨(R u113 Z2512 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3458,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R (R Z1224 u8 8) u20 20),Z4374,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1925,Z5429,Z1925,Z1925⟩,⟨(R u84 Z2664 84),(R (R Z7258 u44 44) u108 108),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z511 u76 76),Z3675,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1383,Z4576,Z1383,Z1383⟩,⟨(R (R Z2079 u72 72) u103 103),Z5652,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2820,(R (R Z7611 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z900,Z3864,Z900,Z900⟩,⟨(R u29 Z1505 29),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2313 109),(R Z5827 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2979,Z7771,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3209 u125 125),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1131,Z4142,Z1131,Z1131⟩,⟨Z1789,(R (R Z4872 u8 8) u72 72),Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z7083,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z293,Z3506,Z293,Z293⟩,⟨Z1278,Z4422,Z1278,Z1278⟩,⟨Z1956,Z5505,Z1956,Z1956⟩,⟨(R u113 Z2719 113),(R (R Z7325 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3716,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1407,Z4618,Z1407,Z1407⟩,⟨Z2144,(R Z5709 u103 103),Z2144,Z2144⟩,⟨Z2850,Z7663,Z2850,Z2850⟩⟩,⟨⟨(R Z959 u20 20),Z3886,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1553,(R (R Z4808 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u45 Z2338 45),(R (R Z6838 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z2997,Z7804,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3320,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1151,Z4178,Z1151,Z1151⟩,⟨Z1825,(R (R Z4888 u8 8) u72 72),Z1825,Z1825⟩,⟨(R u49 Z2577 49),(R (R Z7144 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3572,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1329,Z4467,Z1329,Z1329⟩,⟨Z1981,Z5557,Z1981,Z1981⟩,⟨Z2768,(R (R Z7376 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R Z696 u13 13),Z3761,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u12 Z1432 12),Z4662,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R Z2186 u108 108),Z5754,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2882,(R (R Z7696 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z4002 u8 8) u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u93 Z1594 93),(R (R Z4824 u8 8) u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z6873 u64 64) u128 128),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3030,(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3372,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1191,Z4332,Z1191,Z1191⟩,⟨Z1857,Z5117,Z1857,Z1857⟩,⟨(R u113 Z2615 113),(R (R Z7181 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3619,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1356,Z4519,Z1356,Z1356⟩,⟨Z2033,Z5608,Z2033,Z2033⟩,⟨Z2784,Z7525,Z2784,Z2784⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z3827,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1473 29),Z4714,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2232,Z5799,Z2232,Z2232⟩,⟨(R u113 Z2939 113),(R (R Z7741 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z1038 84),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4840 u8 8) u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6970 u64 64) u128 128),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3104 u108 108) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1111,(R (R Z4043 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1759,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1759,Z1759⟩,⟨(R u113 Z2516 113),Z7040,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z264,Z3464,Z264,Z264⟩,⟨(R u84 Z1232 84),Z4386,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1937,Z5439,Z1937,Z1937⟩,⟨Z2668,(R (R Z7271 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3682,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1388,Z4587,Z1388,Z1388⟩,⟨(R u45 Z2084 45),Z5671,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2834 u103 103),(R (R Z7616 u44 44) u108 108),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z907 u20 20),Z3874,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1509 29),(R (R Z4765 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2319 109),Z5848,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2985,(R (R Z7778 u44 44) u108 108),Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3235 u61 61) u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1137,Z4147,Z1137,Z1137⟩,⟨Z1801,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1801,Z1801⟩,⟨(R u113 Z2550 113),Z7108,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3536,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1292 93),Z4435,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1962,Z5528,Z1962,Z1962⟩,⟨Z2734,Z7337,Z2734,Z2734⟩⟩,⟨⟨(R u12 Z573 12),Z3722,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1411,(R Z4626 u103 103),Z1411,Z1411⟩,⟨(R Z2159 u44 44),Z5713,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2859,(R (R Z7669 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z3980 u8 8) u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1557 29),(R (R Z4812 u8 8) u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2358 109),Z6848,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3004,(R (R Z7814 u64 64) u128 128),Z3004,Z3004⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3326,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1158,Z4184,Z1158,Z1158⟩,⟨Z1834,(R (R Z4892 u8 8) u72 72),Z1834,Z1834⟩,⟨(R u49 Z2587 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3581,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1337,Z4476,Z1337,Z1337⟩,⟨Z1990,Z5569,Z1990,Z1990⟩,⟨Z2772,(R (R Z7381 u44 44) u108 108),Z2772,Z2772⟩⟩,⟨⟨(R u80 Z711 80),Z3767,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1443,Z4668,Z1443,Z1443⟩,⟨Z2203,Z5773,Z2203,Z2203⟩,⟨Z2889,Z7706,Z2889,Z2889⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z4006 u8 8) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1628 u64 64),(R (R Z4828 u8 8) u72 72),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2396 45),Z6906,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3034,(R (R Z7842 u64 64) u128 128),Z3034,Z3034⟩⟩⟩,⟨⟨⟨Z141,Z3382,Z141,Z141⟩,⟨Z1195,Z4342,Z1195,Z1195⟩,⟨Z1867,Z5125,Z1867,Z1867⟩,⟨Z2633,Z7233,Z2633,Z2633⟩⟩,⟨⟨Z491,Z3635,Z491,Z491⟩,⟨Z1360,Z4539,Z1360,Z1360⟩,⟨Z2041,Z5612,Z2041,Z2041⟩,⟨Z2789,(R (R Z7550 u44 44) u108 108),Z2789,Z2789⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z3847,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1484 93),Z4724,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2236 u108 108),Z5804,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2956,(R (R Z7747 u64 64) u128 128),Z2956,Z2956⟩⟩,⟨⟨Z1042,(R (R Z4024 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4844 u8 8) u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6991 u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3181 u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1119,(R (R Z4047 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1763,(R (R Z4864 u8 8) u72 72),Z1763,Z1763⟩,⟨(R u113 Z2521 113),(R (R Z7046 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3489,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 Z1240 84),Z4402,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1946,(R Z5465 u103 103),Z1946,Z1946⟩,⟨(R u84 Z2672 84),(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u15 Z524 15),Z3691,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1393,Z4595,Z1393,Z1393⟩,⟨(R u109 Z2110 109),Z5677,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2838 u103 103),(R (R Z7642 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u84 Z923 84),Z3878,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1529 93),(R (R Z4800 u8 8) u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2330 45),(R (R Z6772 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2989,(R (R Z7796 u64 64) u128 128),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3258 u125 125) u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1142,Z4156,Z1142,Z1142⟩,⟨(R Z1814 u103 103),(R (R (R Z4880 u8 8) u72 72) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2554 113),Z7120,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3543,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1307,Z4450,Z1307,Z1307⟩,⟨Z1969,Z5533,Z1969,Z1969⟩,⟨Z2749,(R (R Z7346 u44 44) u108 108),Z2749,Z2749⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z3737,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u12 Z1416 12),(R Z4639 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2171,Z5719,Z2171,Z2171⟩,⟨(R Z2865 u64 64),Z7674,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z980,(R (R Z3993 u8 8) u72 72),Z980,Z980⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z4816 u8 8) u72 72),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2362 109),Z6857,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3011,(R (R Z7819 u44 44) u108 108),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3333,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1170,Z4314,Z1170,Z1170⟩,⟨(R Z1844 u44 44),(R (R Z4896 u8 8) u72 72),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2591 49),(R (R Z7156 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3595,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1345,Z4486,Z1345,Z1345⟩,⟨Z1999,Z5584,Z1999,Z1999⟩,⟨Z2776,(R (R Z7394 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u15 Z741 15),Z3793,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u84 Z1450 84),Z4682,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2211 u44 44),Z5782,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u49 Z2895 49),(R (R (R (R Z7717 u44 44) u64 64) u108 108) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u84 Z1030 84),(R (R Z4010 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z4832 u8 8) u72 72),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2411 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3041,(R (R Z7850 u64 64) u128 128),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3433,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1199,Z4358,Z1199,Z1199⟩,⟨Z1871,Z5174,Z1871,Z1871⟩,⟨(R Z2652 u20 20),Z7240,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z503,Z3644,Z503,Z503⟩,⟨Z1369,Z4547,Z1369,Z1369⟩,⟨(R Z2052 u8 8),Z5619,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2801,(R (R Z7571 u44 44) u108 108),Z2801,Z2801⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3855,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1490 93),Z4732,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2240 u108 108),Z5812,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2964,(R (R Z7751 u44 44) u108 108),Z2964,Z2964⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4028 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1723,(R (R Z4848 u8 8) u72 72),Z1723,Z1723⟩,⟨(R u49 Z2497 49),(R (R Z7008 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R (R Z3075 u44 44) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3087,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1095,(R (R Z4034 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1737,(R (R Z4853 u8 8) u72 72),Z1737,Z1737⟩,⟨(R u113 Z2509 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3454,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1210,Z4366,Z1210,Z1210⟩,⟨(R u109 Z1917 109),Z5422,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u84 Z2661 84),Z7251,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z508 u76 76),Z3656,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1380,(R Z4559 u103 103),Z1380,Z1380⟩,⟨Z2070,(R Z5631 u103 103),Z2070,Z2070⟩,⟨Z2815,(R (R Z7598 u44 44) u108 108),Z2815,Z2815⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3861,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),(R (R Z4757 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2303 45),(R Z5819 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2975,(R (R Z7765 u64 64) u128 128),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3206 u125 125) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,Z4136,Z1125,Z1125⟩,⟨Z1782,(R (R Z4869 u8 8) u72 72),Z1782,Z1782⟩,⟨(R u49 Z2526 49),Z7062,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z290,Z3500,Z290,Z290⟩,⟨(R u29 Z1255 29),Z4416,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1951,Z5480,Z1951,Z1951⟩,⟨(R u113 Z2708 113),(R (R Z7313 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3710,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1402,Z4611,Z1402,Z1402⟩,⟨(R u109 Z2128 109),Z5693,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2844,(R (R Z7660 u44 44) u108 108),Z2844,Z2844⟩⟩,⟨⟨Z934,Z3883,Z934,Z934⟩,⟨(R u93 Z1534 93),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2335 45),Z6829,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2994,(R (R Z7801 u44 44) u108 108),Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3317,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1147,Z4164,Z1147,Z1147⟩,⟨Z1821,(R (R Z4885 u8 8) u72 72),Z1821,Z1821⟩,⟨Z2574,(R (R Z7136 u64 64) u128 128),Z2574,Z2574⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3566,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1323,Z4462,Z1323,Z1323⟩,⟨Z1975,(R Z5551 u103 103),Z1975,Z1975⟩,⟨Z2762,(R (R Z7363 u44 44) u108 108),Z2762,Z2762⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z3758,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u12 Z1425 12),(R Z4647 u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2183 u108 108),(R Z5731 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2876,Z7689,Z2876,Z2876⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z3999 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1583 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2383 45),(R (R Z6865 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3026,(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3352,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1182,Z4324,Z1182,Z1182⟩,⟨Z1851,(R (R Z4901 u8 8) u72 72),Z1851,Z1851⟩,⟨(R u113 Z2612 113),Z7175,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z465,Z3616,Z465,Z465⟩,⟨Z1353,Z4508,Z1353,Z1353⟩,⟨Z2030,Z5599,Z2030,Z2030⟩,⟨Z2781,(R (R Z7511 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z3820,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u29 Z1468 29),Z4702,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2229,(R Z5795 u103 103),Z2229,Z2229⟩,⟨(R u113 Z2928 113),Z7733,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z1035 84),(R (R Z4015 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u80 Z1649 80),(R (R Z4837 u8 8) u72 72),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6952 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3101 u108 108) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,(R (R Z4039 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1752,(R (R Z4857 u8 8) u72 72),Z1752,Z1752⟩,⟨(R u113 Z2513 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z247,Z3460,Z247,Z247⟩,⟨(R u84 Z1228 84),Z4379,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1928,Z5430,Z1928,Z1928⟩,⟨Z2665,(R (R Z7264 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z512,Z3677,Z512,Z512⟩,⟨Z1384,Z4580,Z1384,Z1384⟩,⟨(R (R Z2080 u72 72) u103 103),Z5660,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2822,(R (R Z7612 u44 44) u108 108),Z2822,Z2822⟩⟩,⟨⟨Z901,Z3866,Z901,Z901⟩,⟨(R u29 Z1506 29),(R (R Z4761 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2314 109),(R Z5832 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2982,(R (R Z7775 u64 64) u128 128),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3211,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1132,Z4143,Z1132,Z1132⟩,⟨Z1791,(R (R Z4873 u8 8) u72 72),Z1791,Z1791⟩,⟨(R u49 Z2531 49),Z7096,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3524,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1281 93),Z4426,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1957,Z5508,Z1957,Z1957⟩,⟨(R u113 Z2720 113),(R (R Z7331 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3718,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1408,Z4619,Z1408,Z1408⟩,⟨Z2156,Z5710,Z2156,Z2156⟩,⟨Z2852,(R (R Z7666 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R Z960 u20 20),Z3927,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1554 29),(R (R Z4809 u8 8) u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2339 45),Z6840,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z2998,(R (R Z7807 u64 64) u128 128),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3321,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1154,Z4179,Z1154,Z1154⟩,⟨Z1828,(R (R Z4889 u8 8) u72 72),Z1828,Z1828⟩,⟨(R u49 Z2578 49),(R (R Z7145 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3574,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1330,Z4468,Z1330,Z1330⟩,⟨Z1983,Z5558,Z1983,Z1983⟩,⟨Z2769,(R (R Z7377 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨(R u80 Z708 80),Z3762,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1435 u20 20),Z4663,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2187,(R Z5762 u103 103),Z2187,Z2187⟩,⟨Z2885,(R (R Z7698 u44 44) u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4003 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1604 u79 79),(R (R Z4825 u8 8) u72 72),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u45 Z2393 45),(R (R Z6880 u64 64) u128 128),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3031,(R (R (R (R Z7832 u44 44) u64 64) u108 108) u128 128),Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3373,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1192,Z4335,Z1192,Z1192⟩,⟨Z1860,Z5118,Z1860,Z1860⟩,⟨(R u113 Z2616 113),Z7212,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3620,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1357,(R Z4523 u103 103),Z1357,Z1357⟩,⟨Z2035,(R Z5609 u103 103),Z2035,Z2035⟩,⟨Z2785,(R (R Z7532 u44 44) u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z3829,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1474 29),Z4716,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2233,Z5800,Z2233,Z2233⟩,⟨(R Z2942 u125 125),Z7742,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u84 Z1039 84),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6975 u44 44) u108 108),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3158,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,(R (R Z4044 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1760,(R (R Z4861 u8 8) u72 72),Z1760,Z1760⟩,⟨(R u113 Z2517 113),Z7042,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z265,Z3465,Z265,Z265⟩,⟨(R u84 Z1234 84),Z4387,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1940,Z5441,Z1940,Z1940⟩,⟨(R u84 Z2669 84),(R (R Z7273 u44 44) u108 108),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3684,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1389,Z4588,Z1389,Z1389⟩,⟨(R u45 Z2095 45),(R Z5672 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2835,(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R u84 Z920 84),Z3875,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1510 29),(R (R Z4766 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2322 109),Z5849,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2986,(R (R Z7779 u44 44) u108 108),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3237 u61 61),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1139,Z4151,Z1139,Z1139⟩,⟨Z1811,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1811,Z1811⟩,⟨(R u113 Z2551 113),(R (R Z7111 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z298,Z3538,Z298,Z298⟩,⟨(R u93 Z1293 93),Z4436,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1963,Z5529,Z1963,Z1963⟩,⟨Z2743,(R (R Z7342 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨(R u12 Z579 12),Z3724,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1412,(R Z4627 u103 103),Z1412,Z1412⟩,⟨(R Z2160 u44 44),Z5716,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2862 u64 64),(R (R Z7671 u44 44) u108 108),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z3990 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1564 29),(R (R Z4813 u8 8) u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2359 109),(R (R Z6849 u44 44) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3005,(R (R Z7816 u64 64) u128 128),Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3327,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1160,Z4186,Z1160,Z1160⟩,⟨Z1837,(R (R Z4893 u8 8) u72 72),Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R (R Z7152 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3582,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,Z4478,Z1341,Z1341⟩,⟨Z1993,Z5570,Z1993,Z1993⟩,⟨Z2773,(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u80 Z712 80),Z3771,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u84 Z1444 84),Z4670,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2205,Z5775,Z2205,Z2205⟩,⟨(R Z2890 u128 128),(R (R Z7711 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z4007 u8 8) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4829 u8 8) u72 72),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 (R u15 Z2397 15) 45),Z6907,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3035,(R (R Z7845 u64 64) u128 128),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3385,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1196,Z4350,Z1196,Z1196⟩,⟨(R Z1868 u108 108),Z5150,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2645,Z7234,Z2645,Z2645⟩⟩,⟨⟨Z492,Z3639,Z492,Z492⟩,⟨Z1362,Z4542,Z1362,Z1362⟩,⟨Z2042,Z5615,Z2042,Z2042⟩,⟨Z2795,(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z3848,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1485 93),Z4726,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2237 u108 108),Z5805,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2958,(R (R Z7748 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4025 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4845 u8 8) u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),Z6993,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3182 u61 61) u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1120,(R (R Z4048 u8 8) u72 72),Z1120,Z1120⟩,⟨Z1765,(R (R Z4865 u8 8) u72 72),Z1765,Z1765⟩,⟨Z2522,Z7047,Z2522,Z2522⟩⟩,⟨⟨(R Z270 u8 8),Z3491,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1242,Z4410,Z1242,Z1242⟩,⟨Z1947,Z5466,Z1947,Z1947⟩,⟨(R u84 Z2673 84),(R (R Z7282 u64 64) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u15 Z529 15),Z3703,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1394,Z4596,Z1394,Z1394⟩,⟨(R u109 Z2115 109),Z5678,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2839 u103 103),(R (R Z7645 u44 44) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u84 Z924 84),Z3879,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1530 93),(R (R Z4801 u8 8) u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2331 45),(R (R Z6799 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2990,(R (R Z7797 u44 44) u108 108),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3259 u125 125) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1143,(R Z4159 u103 103),Z1143,Z1143⟩,⟨Z1815,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2555 113),(R (R Z7121 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3546,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1316,Z4454,Z1316,Z1316⟩,⟨Z1971,Z5541,Z1971,Z1971⟩,⟨Z2750,Z7347,Z2750,Z2750⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z3738,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1417,(R Z4640 u103 103),Z1417,Z1417⟩,⟨Z2172,Z5721,Z2172,Z2172⟩,⟨Z2867,(R (R Z7677 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z988,(R (R Z3994 u8 8) u72 72),Z988,Z988⟩,⟨(R u29 Z1568 29),(R (R Z4817 u8 8) u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2363 109),Z6858,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3016,(R (R Z7821 u44 44) u108 108),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3335,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1172,Z4316,Z1172,Z1172⟩,⟨Z1845,(R (R Z4897 u8 8) u72 72),Z1845,Z1845⟩,⟨(R u113 Z2602 113),(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3596,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1346,Z4487,Z1346,Z1346⟩,⟨Z2000,Z5585,Z2000,Z2000⟩,⟨Z2777,Z7490,Z2777,Z2777⟩⟩,⟨⟨(R u15 Z742 15),Z3794,(R u15 Z742 15),(R u15 Z742 15)⟩,⟨Z1452,Z4683,Z1452,Z1452⟩,⟨(R Z2212 u44 44),Z5785,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u49 Z2902 49),(R (R Z7722 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z4011 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u80 Z1638 80),(R (R Z4833 u8 8) u72 72),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2420 109),Z6921,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3042,(R (R Z7851 u64 64) u128 128),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3434,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1200,Z4359,Z1200,Z1200⟩,⟨(R u45 Z1873 45),Z5175,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2653 u20 20),(R (R Z7241 u44 44) u108 108),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z504,Z3645,Z504,Z504⟩,⟨Z1370,Z4550,Z1370,Z1370⟩,⟨(R Z2053 u8 8),Z5621,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2802,(R (R Z7577 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3857,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1493 93),(R (R Z4753 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),Z5813,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2965,(R (R Z7752 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4030 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1729,(R (R Z4849 u8 8) u72 72),Z1729,Z1729⟩,⟨(R u49 Z2505 49),(R (R Z7009 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3077 u44 44) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3093,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1096,(R (R Z4035 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1749,(R (R Z4854 u8 8) u72 72),Z1749,Z1749⟩,⟨(R u113 Z2510 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3455,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1216,Z4368,Z1216,Z1216⟩,⟨(R Z1920 u103 103),Z5424,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2662,Z7254,Z2662,Z2662⟩⟩,⟨⟨(R Z509 u76 76),Z3671,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1381,Z4564,Z1381,Z1381⟩,⟨Z2073,Z5648,Z2073,Z2073⟩,⟨Z2817,(R (R Z7605 u44 44) u108 108),Z2817,Z2817⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3862,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1503 29),(R (R Z4758 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2306 45),(R Z5821 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2976,(R (R Z7769 u44 44) u108 108),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3207 u125 125) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,Z4138,Z1127,Z1127⟩,⟨Z1783,(R (R Z4870 u8 8) u72 72),Z1783,Z1783⟩,⟨(R u49 Z2527 49),Z7064,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z291,Z3501,Z291,Z291⟩,⟨(R u29 Z1260 29),Z4418,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1953,Z5492,Z1953,Z1953⟩,⟨(R u113 Z2713 113),(R (R Z7319 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3713,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1405,Z4615,Z1405,Z1405⟩,⟨Z2133,Z5701,Z2133,Z2133⟩,⟨Z2846,Z7661,Z2846,Z2846⟩⟩,⟨⟨Z936,Z3884,Z936,Z936⟩,⟨(R u93 Z1535 93),(R (R Z4806 u8 8) u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2336 45),Z6831,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z2995,(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3318,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,Z4167,Z1148,Z1148⟩,⟨Z1822,(R (R Z4886 u8 8) u72 72),Z1822,Z1822⟩,⟨Z2575,(R (R Z7138 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3569,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1327,Z4464,Z1327,Z1327⟩,⟨Z1976,Z5555,Z1976,Z1976⟩,⟨Z2763,(R (R Z7369 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z3759,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1426,(R Z4648 u103 103),Z1426,Z1426⟩,⟨(R Z2184 u108 108),Z5749,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2878,(R (R Z7690 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z4000 u8 8) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u93 Z1590 93),(R (R Z4822 u8 8) u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2384 45),(R (R Z6867 u44 44) u108 108),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3028,(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3357,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1184,Z4326,Z1184,Z1184⟩,⟨Z1854,(R (R Z4902 u8 8) u72 72),Z1854,Z1854⟩,⟨(R u113 Z2613 113),Z7176,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u12 Z470 12),Z3617,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1354,Z4510,Z1354,Z1354⟩,⟨Z2031,Z5605,Z2031,Z2031⟩,⟨Z2782,(R (R Z7521 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z3823,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1469 29),Z4706,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2230,Z5796,Z2230,Z2230⟩,⟨(R u113 Z2933 113),(R (R Z7734 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z1036 84),(R (R Z4016 u8 8) u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1654 u128 128),(R (R Z4838 u8 8) u72 72),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6956,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3102 u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1107,(R (R Z4040 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1755,(R (R Z4858 u8 8) u72 72),Z1755,Z1755⟩,⟨(R u113 Z2514 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z255,Z3462,Z255,Z255⟩,⟨Z1229,Z4383,Z1229,Z1229⟩,⟨Z1931,Z5433,Z1931,Z1931⟩,⟨Z2666,(R (R Z7265 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3679,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1385,Z4583,Z1385,Z1385⟩,⟨(R (R Z2081 u72 72) u103 103),Z5666,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2828,(R (R Z7613 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨(R Z905 u20 20),Z3868,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1507 29),(R (R Z4762 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),(R Z5836 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2983,(R (R Z7776 u44 44) u108 108),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3232 u61 61) u64 64),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1135,Z4144,Z1135,Z1135⟩,⟨Z1799,(R (R Z4874 u8 8) u72 72),Z1799,Z1799⟩,⟨(R u49 Z2532 49),(R (R Z7100 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3528,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1286 93),Z4432,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1960,Z5512,Z1960,Z1960⟩,⟨(R u113 Z2726 113),Z7332,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z567 12),Z3719,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1409,Z4620,Z1409,Z1409⟩,⟨(R Z2157 u44 44),Z5711,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2853,(R (R Z7667 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z3978 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1555 29),(R (R Z4810 u8 8) u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2356 109),(R (R Z6841 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z2999,Z7808,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z88,Z3323,Z88,Z88⟩,⟨Z1155,Z4180,Z1155,Z1155⟩,⟨Z1830,(R (R Z4890 u8 8) u72 72),Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z7147,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3575,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1333,Z4470,Z1333,Z1333⟩,⟨Z1984,(R Z5563 u103 103),Z1984,Z1984⟩,⟨Z2770,(R (R Z7378 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u80 Z709 80),Z3763,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1440,Z4664,Z1440,Z1440⟩,⟨(R Z2188 u108 108),(R Z5764 u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2887 u128 128),(R (R Z7704 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4004 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1606,(R (R Z4826 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u45 Z2394 45),Z6903,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3032,Z7833,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3375,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,Z4336,Z1193,Z1193⟩,⟨(R Z1865 u108 108),Z5120,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2617 113),(R (R Z7231 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z476,Z3632,Z476,Z476⟩,⟨Z1358,(R Z4524 u103 103),Z1358,Z1358⟩,⟨Z2036,Z5610,Z2036,Z2036⟩,⟨Z2786,(R (R Z7545 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z3830,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1477 29),Z4722,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2234,Z5801,Z2234,Z2234⟩,⟨Z2946,Z7743,Z2946,Z2946⟩⟩,⟨⟨(R u84 Z1040 84),(R (R Z4022 u8 8) u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4842 u8 8) u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2470 80),Z6979,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3179 u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1117,(R (R Z4045 u8 8) u72 72),Z1117,Z1117⟩,⟨Z1761,(R (R Z4862 u8 8) u72 72),Z1761,Z1761⟩,⟨(R u113 Z2518 113),Z7044,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z266,Z3467,Z266,Z266⟩,⟨Z1236,(R Z4392 u103 103),Z1236,Z1236⟩,⟨Z1943,Z5452,Z1943,Z1943⟩,⟨(R u84 Z2670 84),(R (R Z7274 u44 44) u108 108),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3688,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1390,(R Z4591 u103 103),Z1390,Z1390⟩,⟨(R u45 Z2096 45),Z5673,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2836 u103 103),(R (R Z7626 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u84 Z921 84),Z3876,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1527 93),(R (R Z4767 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z5870,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z2987,(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3254,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,Z4152,Z1140,Z1140⟩,⟨(R Z1812 u103 103),(R (R (R Z4878 u8 8) u72 72) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2552 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3540,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1299 93),Z4442,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1966,Z5530,Z1966,Z1966⟩,⟨Z2745,Z7343,Z2745,Z2745⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3733,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1413,(R Z4628 u103 103),Z1413,Z1413⟩,⟨(R Z2162 u44 44),(R Z5717 u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2863,(R (R (R (R Z7672 u44 44) u64 64) u108 108) u128 128),Z2863,Z2863⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z3991 u8 8) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z4814 u8 8) u72 72),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2360 109),(R (R Z6855 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3006,(R (R Z7817 u64 64) u128 128),Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3328,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1167,Z4187,Z1167,Z1167⟩,⟨(R Z1839 u44 44),(R (R Z4894 u8 8) u72 72),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2589 49),(R (R Z7153 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3589,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,Z4479,Z1343,Z1343⟩,⟨Z1996,Z5571,Z1996,Z1996⟩,⟨Z2774,Z7383,Z2774,Z2774⟩⟩,⟨⟨Z715,Z3773,Z715,Z715⟩,⟨Z1446,Z4671,Z1446,Z1446⟩,⟨Z2209,Z5777,Z2209,Z2209⟩,⟨(R Z2891 u128 128),(R (R Z7714 u44 44) u108 108),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u84 Z1028 84),(R (R Z4008 u8 8) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z4830 u8 8) u72 72) u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6909,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3037,(R (R Z7847 u64 64) u128 128),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3388,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1197,Z4354,Z1197,Z1197⟩,⟨(R Z1869 u108 108),Z5158,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2650 u20 20),(R (R Z7237 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z495,Z3641,Z495,Z495⟩,⟨Z1363,Z4543,Z1363,Z1363⟩,⟨Z2044,Z5616,Z2044,Z2044⟩,⟨Z2796,(R (R Z7560 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨Z830,Z3849,Z830,Z830⟩,⟨(R u93 Z1486 93),Z4730,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2238 u108 108),Z5806,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2959,(R (R Z7749 u44 44) u108 108),Z2959,Z2959⟩⟩,⟨⟨Z1065,(R (R Z4026 u8 8) u72 72),Z1065,Z1065⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4846 u8 8) u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2493 49),(R (R Z6994 u44 44) u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3183 u61 61),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1121,Z4130,Z1121,Z1121⟩,⟨Z1770,(R (R Z4866 u8 8) u72 72),Z1770,Z1770⟩,⟨(R u49 Z2523 49),Z7049,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z281,Z3495,Z281,Z281⟩,⟨(R u84 Z1245 84),Z4411,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1948,Z5467,Z1948,Z1948⟩,⟨(R u84 Z2674 84),Z7284,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u15 Z531 15),Z3704,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1395,Z4599,Z1395,Z1395⟩,⟨(R u109 Z2116 109),Z5679,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2840,Z7648,Z2840,Z2840⟩⟩,⟨⟨Z926,Z3880,Z926,Z926⟩,⟨(R u93 Z1531 93),(R (R Z4802 u8 8) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),(R (R Z6811 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2991,(R (R Z7798 u44 44) u108 108),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3260 u125 125) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1144,(R Z4160 u103 103),Z1144,Z1144⟩,⟨(R Z1817 u103 103),(R (R (R Z4882 u8 8) u72 72) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),Z7122,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3547,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1317,Z4458,Z1317,Z1317⟩,⟨Z1972,(R Z5543 u103 103),Z1972,Z1972⟩,⟨Z2752,Z7351,Z2752,Z2752⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z3739,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u12 Z1419 12),(R Z4642 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2179,Z5722,Z2179,Z2179⟩,⟨Z2869,Z7678,Z2869,Z2869⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z3995 u8 8) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2364 109),(R (R Z6862 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3017,(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3337,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1174,Z4318,Z1174,Z1174⟩,⟨Z1847,(R (R Z4898 u8 8) u72 72),Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3613,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1347,Z4494,Z1347,Z1347⟩,⟨Z2001,Z5587,Z2001,Z2001⟩,⟨Z2778,(R (R Z7500 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z3795,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u84 Z1454 84),Z4686,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2213 u44 44),Z5788,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u49 Z2907 49),(R (R Z7726 u64 64) u128 128),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u84 Z1032 84),(R (R Z4012 u8 8) u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u80 Z1640 80),(R (R Z4834 u8 8) u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z6925 u44 44) u108 108),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3043⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3437,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1201,Z4362,Z1201,Z1201⟩,⟨(R u45 Z1885 45),Z5176,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2654 u20 20),(R (R Z7247 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z505,Z3649,Z505,Z505⟩,⟨Z1374,Z4551,Z1374,Z1374⟩,⟨(R Z2056 u8 8),Z5622,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2804,Z7583,Z2804,Z2804⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3858,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z4754 u8 8) u72 72),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2298 45),Z5814,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2968,(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4031 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1730,(R (R Z4850 u8 8) u72 72),Z1730,Z1730⟩,⟨(R u113 Z2506 113),Z7011,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z3078 u44 44) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3099 u108 108) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1099,(R (R Z4036 u8 8) u72 72),Z1099,Z1099⟩,⟨Z1750,(R (R Z4855 u8 8) u72 72),Z1750,Z1750⟩,⟨(R u113 Z2511 113),(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3456,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z4370,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1924,Z5428,Z1924,Z1924⟩,⟨(R u84 Z2663 84),(R (R Z7256 u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z510,Z3672,Z510,Z510⟩,⟨Z1382,Z4575,Z1382,Z1382⟩,⟨(R (R Z2078 u72 72) u103 103),Z5651,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2818,Z7607,Z2818,Z2818⟩⟩,⟨⟨Z883,Z3863,Z883,Z883⟩,⟨(R u29 Z1504 29),(R (R Z4759 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z5822 u103 103),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z2978,Z7770,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3208 u125 125) u128 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,Z4139,Z1128,Z1128⟩,⟨Z1788,(R (R Z4871 u8 8) u72 72),Z1788,Z1788⟩,⟨(R u49 Z2529 49),(R (R Z7067 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z292,Z3505,Z292,Z292⟩,⟨(R u29 Z1261 29),Z4420,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1954,Z5497,Z1954,Z1954⟩,⟨(R u113 Z2714 113),Z7320,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3715,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1406,Z4616,Z1406,Z1406⟩,⟨Z2136,Z5708,Z2136,Z2136⟩,⟨Z2847,Z7662,Z2847,Z2847⟩⟩,⟨⟨(R Z957 u20 20),Z3885,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1536 93),(R (R Z4807 u8 8) u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2337 45),Z6833,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2996,Z7803,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3319,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1149,Z4175,Z1149,Z1149⟩,⟨Z1824,(R (R Z4887 u8 8) u72 72),Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z7141,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3570,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1328,Z4466,Z1328,Z1328⟩,⟨Z1978,Z5556,Z1978,Z1978⟩,⟨Z2764,(R (R Z7370 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z3760,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u12 Z1429 12),Z4651,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R Z2185 u108 108),Z5752,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2879,Z7691,Z2879,Z2879⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z4001 u8 8) u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u93 Z1592 93),(R (R Z4823 u8 8) u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2385 45),(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3029,(R (R Z7830 u44 44) u108 108),Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3359,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1187,Z4331,Z1187,Z1187⟩,⟨Z1856,(R (R Z4903 u8 8) u72 72),Z1856,Z1856⟩,⟨(R u113 Z2614 113),Z7177,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3618,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1355,Z4515,Z1355,Z1355⟩,⟨Z2032,Z5607,Z2032,Z2032⟩,⟨Z2783,Z7522,Z2783,Z2783⟩⟩,⟨⟨(R u80 Z819 80),Z3826,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1470 29),Z4710,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2231,Z5798,Z2231,Z2231⟩,⟨(R u113 Z2934 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z1037 84),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4839 u8 8) u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6958 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3103 u108 108) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,(R (R Z4042 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1756,(R (R Z4859 u8 8) u72 72),Z1756,Z1756⟩,⟨(R u113 Z2515 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z256,Z3463,Z256,Z256⟩,⟨Z1231,Z4384,Z1231,Z1231⟩,⟨Z1936,Z5434,Z1936,Z1936⟩,⟨(R u84 Z2667 84),Z7269,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u12 Z516 12),Z3680,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1386,Z4584,Z1386,Z1386⟩,⟨Z2083,Z5667,Z2083,Z2083⟩,⟨Z2831,(R (R Z7614 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R Z906 u20 20),Z3873,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1508 29),(R (R Z4764 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),(R Z5837 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2984,(R (R Z7777 u44 44) u108 108),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3234 u61 61) u64 64),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1136,Z4146,Z1136,Z1136⟩,⟨Z1800,(R (R Z4875 u8 8) u72 72),Z1800,Z1800⟩,⟨(R u113 Z2549 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3531,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1287 93),Z4434,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1961,Z5525,Z1961,Z1961⟩,⟨(R Z2731 u125 125),(R (R Z7336 u44 44) u108 108),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u12 Z568 12),Z3721,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1410,(R Z4623 u103 103),Z1410,Z1410⟩,⟨(R Z2158 u44 44),Z5712,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2856,(R (R Z7668 u44 44) u108 108),Z2856,Z2856⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z3979 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z4811 u8 8) u72 72),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2357 109),(R (R Z6847 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3000,(R (R Z7811 u64 64) u128 128),Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3325,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1157,Z4183,Z1157,Z1157⟩,⟨Z1831,(R (R Z4891 u8 8) u72 72),Z1831,Z1831⟩,⟨(R u49 Z2586 49),Z7148,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3578,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1335,Z4471,Z1335,Z1335⟩,⟨Z1987,Z5568,Z1987,Z1987⟩,⟨Z2771,(R (R Z7380 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u80 Z710 80),Z3765,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u84 Z1441 84),Z4666,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2189,(R Z5767 u103 103),Z2189,Z2189⟩,⟨(R Z2888 u128 128),(R (R Z7705 u44 44) u108 108),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4005 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1627 u16 16),(R (R Z4827 u8 8) u72 72),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6905,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3033,(R (R Z7839 u64 64) u128 128),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3378,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1194,(R Z4338 u103 103),Z1194,Z1194⟩,⟨(R Z1866 u108 108),Z5124,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2628,Z7232,Z2628,Z2628⟩⟩,⟨⟨Z478,Z3633,Z478,Z478⟩,⟨Z1359,Z4531,Z1359,Z1359⟩,⟨Z2038,Z5611,Z2038,Z2038⟩,⟨Z2787,(R (R Z7547 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z3843,(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z4723,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2235,Z5803,Z2235,Z2235⟩,⟨Z2953,Z7745,Z2953,Z2953⟩⟩,⟨⟨(R u84 Z1041 84),(R (R Z4023 u8 8) u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4843 u8 8) u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2476 80),(R (R Z6981 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3180 u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1118,(R (R Z4046 u8 8) u72 72),Z1118,Z1118⟩,⟨Z1762,(R (R Z4863 u8 8) u72 72),Z1762,Z1762⟩,⟨(R u113 Z2519 113),Z7045,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z267,Z3488,Z267,Z267⟩,⟨(R u84 Z1238 84),Z4394,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1945,Z5464,Z1945,Z1945⟩,⟨Z2671,(R (R Z7275 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨(R u12 Z522 12),Z3689,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1392,Z4594,Z1392,Z1392⟩,⟨Z2107,Z5674,Z2107,Z2107⟩,⟨(R Z2837 u103 103),(R (R Z7636 u44 44) u108 108),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u84 Z922 84),Z3877,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1528 93),(R (R Z4799 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,Z5871,Z2329,Z2329⟩,⟨Z2988,(R (R Z7790 u64 64) u128 128),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3255,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1141,Z4155,Z1141,Z1141⟩,⟨(R Z1813 u103 103),(R (R (R Z4879 u8 8) u72 72) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2553 113),Z7119,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3542,Z300,Z300⟩,⟨Z1304,Z4444,Z1304,Z1304⟩,⟨Z1967,Z5532,Z1967,Z1967⟩,⟨Z2748,Z7345,Z2748,Z2748⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3735,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1414,(R Z4638 u103 103),Z1414,Z1414⟩,⟨Z2170,Z5718,Z2170,Z2170⟩,⟨(R Z2864 u64 64),Z7673,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z979,(R (R Z3992 u8 8) u72 72),Z979,Z979⟩,⟨(R u29 Z1566 29),(R (R Z4815 u8 8) u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2361 109),(R (R Z6856 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3009,(R (R Z7818 u44 44) u108 108),Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3331,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1169,Z4188,Z1169,Z1169⟩,⟨(R Z1842 u44 44),(R (R Z4895 u8 8) u72 72),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u49 Z2590 49),(R (R Z7154 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3591,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1344,(R Z4483 u103 103),Z1344,Z1344⟩,⟨Z1998,Z5581,Z1998,Z1998⟩,⟨Z2775,(R (R Z7387 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R Z722 u77 77),Z3774,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u84 Z1448 84),Z4672,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R Z2210 u44 44),Z5780,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2892 u128 128),(R (R Z7716 u44 44) u108 108),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z4009 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z4831 u8 8) u72 72),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2409 109),(R (R Z6910 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3038,(R (R Z7848 u64 64) u128 128),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3432,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1198,Z4356,Z1198,Z1198⟩,⟨(R Z1870 u108 108),(R Z5171 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2651 u20 20),Z7239,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z502,Z3642,Z502,Z502⟩,⟨Z1368,Z4546,Z1368,Z1368⟩,⟨Z2047,Z5618,Z2047,Z2047⟩,⟨Z2797,(R (R Z7565 u64 64) u128 128),Z2797,Z2797⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3854,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1489 93),Z4731,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2239 u108 108),Z5811,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2962,(R (R Z7750 u44 44) u108 108),Z2962,Z2962⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4027 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1712,(R (R Z4847 u8 8) u72 72),Z1712,Z1712⟩,⟨(R u49 Z2496 49),(R (R Z7002 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3202,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1122,Z4132,Z1122,Z1122⟩,⟨Z1773,(R (R Z4867 u8 8) u72 72),Z1773,Z1773⟩,⟨(R u49 Z2524 49),Z7050,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z282,Z3496,Z282,Z282⟩,⟨(R Z1251 u72 72),Z4412,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1949,Z5471,Z1949,Z1949⟩,⟨Z2675,(R (R Z7291 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z554,Z3707,Z554,Z554⟩,⟨Z1396,Z4608,Z1396,Z1396⟩,⟨(R u109 Z2121 109),(R Z5681 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2841,(R (R Z7651 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z927,Z3881,Z927,Z927⟩,⟨(R u93 Z1532 93),(R (R Z4803 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),(R (R Z6822 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2992,(R (R Z7799 u44 44) u108 108),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3261 u125 125) u128 128),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1145,Z4162,Z1145,Z1145⟩,⟨Z1818,(R (R Z4883 u8 8) u72 72),Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R (R Z7127 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3561,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1321,Z4459,Z1321,Z1321⟩,⟨Z1973,Z5545,Z1973,Z1973⟩,⟨Z2754,(R (R Z7352 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨Z671,Z3741,Z671,Z671⟩,⟨Z1420,(R Z4643 u103 103),Z1420,Z1420⟩,⟨Z2180,Z5723,Z2180,Z2180⟩,⟨Z2870,(R (R Z7681 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z3996 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1580 93),(R (R Z4819 u8 8) u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2365 109),(R (R Z6863 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3018,(R (R Z7823 u44 44) u108 108),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3339,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1175,Z4319,Z1175,Z1175⟩,⟨Z1848,(R (R Z4899 u8 8) u72 72),Z1848,Z1848⟩,⟨(R u113 Z2604 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,Z3614,Z459,Z459⟩,⟨Z1349,Z4502,Z1349,Z1349⟩,⟨Z2002,Z5595,Z2002,Z2002⟩,⟨Z2779,(R (R Z7505 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z3800,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u84 Z1457 84),Z4691,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R Z2214 u44 44),(R Z5790 u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2921 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z1033 84),(R (R Z4013 u8 8) u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u80 Z1644 80),(R (R Z4835 u8 8) u72 72),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2435,Z6926,Z2435,Z2435⟩,Z3044⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3451,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1203,Z4363,Z1203,Z1203⟩,⟨(R u109 Z1905 109),Z5190,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2659,Z7248,Z2659,Z2659⟩⟩,⟨⟨(R Z506 u76 76),Z3651,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1375,Z4555,Z1375,Z1375⟩,⟨Z2067,Z5623,Z2067,Z2067⟩,⟨Z2807,(R (R Z7590 u44 44) u108 108),Z2807,Z2807⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3859,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,(R (R Z4755 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u45 Z2299 45),Z5815,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2970,(R (R Z7758 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4032 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1735,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2507 113),Z7013,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3080⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39642 ok39642)
