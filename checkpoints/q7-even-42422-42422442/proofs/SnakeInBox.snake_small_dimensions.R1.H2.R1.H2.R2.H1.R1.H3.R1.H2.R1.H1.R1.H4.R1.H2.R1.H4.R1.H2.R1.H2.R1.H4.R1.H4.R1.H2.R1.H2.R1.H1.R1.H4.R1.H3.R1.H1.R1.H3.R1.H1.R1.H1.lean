import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s33931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 108861583835156) (lf 57349)) (node (lf 86441664369572064459407374) (lf 107214062026798) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325175) (lf 112163071557696) (lf 17114325175) (lf 17114325175)) (node (lf 1843421) (lf 11141341222) (lf 1843421) (lf 1843421))) (node (node (lf 13356032135) (lf 3359035) (lf 12348489776) (lf 13356032135)) (node (lf 3154485291) (lf 9371630615761105649680) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 810742502201393196) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693605) (lf 1071965573368102982) (lf 7315693605) (lf 7315693605))) (node (node (lf 96216999387275) (lf 3195235) (lf 972868787567788070) (lf 96216999387275)) (node (lf 16308920467) (lf 9371954874934276915216) (lf 16308920467) (lf 16308920467)) (node (lf 123709085556881) (lf 8265042160611307880494) (lf 123709085556881) (lf 123709085556881)) (node (lf 13429720636300764741676) (lf 7969876220142187741192) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 47830836371475) (lf 918817891968114712) (lf 1099008060041363564) (lf 47830836371475)) (node (lf 106115288719529) (lf 7896125281440327368728) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116164807) (lf 698136016963354636) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783987) (lf 882782497342357516) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1204363) (lf 3195157) (lf 828743703887020052) (lf 1204363)) (node (lf 10773348927599370608674) (lf 810743601377476654) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953567416) (lf 139652204838996) (lf 12953567416) (lf 12953567416)) (node (lf 17114603743) (lf 16509747227) (lf 17114603743) (lf 17114603743))) (node (node (lf 110512261111943) (lf 3293509) (lf 129754720993336) (lf 110512261111943)) (node (lf 90673421238059478307651620) (lf 6420178585559972954128) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311039013001) (lf 963870387090407478) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986815079) (lf 5460866824533992112136) (lf 7986815079) (lf 7986815079))) (node (node (lf 26939175837705) (lf 3277173) (lf 13959692336) (lf 26939175837705)) (node (lf 103915996881045) (lf 6641539518842936737816) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309182611) (lf 7379562420672666271798) (lf 16309182611) (lf 16309182611)) (node (lf 7449927727) (lf 1098953084459974664) (lf 7449927727) (lf 7449927727))) (node (node (lf 6715326495144419672198) (lf 12080144436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499763) (lf 123155906297886) (lf 499763) (lf 499763)) (node (lf 48934106505241) (lf 1062926485121359884) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577798361) (lf 8707754992490189996044) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 4630814725) (lf 3260709) (lf 10066722838) (lf 4630814725)) (node (lf 1368103) (lf 963877534855512118) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 9371720695450234617886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709958095064) (lf 882796796832153638) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1006739467) (lf 3440975) (lf 15570960488) (lf 1006739467)) (node (lf 61026184060943) (lf 6715389541134645952528) (lf 61026184060943) (lf 61026184060943)) (node (lf 59929625468997) (lf 9371756731943835041836) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577781927) (lf 666607520231620616) (lf 16577781927) (lf 16577781927))) (node (node (lf 82814444134824463330082835) (lf 3539327) (lf 891820486949388356) (lf 82814444134824463330082835)) (node (lf 93694038668630720082395158) (lf 7084324427007554584600) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771141) (lf 9371900858127027437632) (lf 134704738771141) (lf 134704738771141)) (node (lf 130857723298000) (lf 8559955859918876213260) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 48932092846089) (lf 14228676692) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564827) (lf 105564659515436) (lf 1564827) (lf 1564827)) (node (lf 14564368585) (lf 698140415546802196) (lf 14564368585) (lf 14564368585)) (node (lf 16443613373) (lf 101164599672846) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 4764803079) (lf 3211569) (lf 891795198181949462) (lf 4764803079)) (node (lf 101716168335525) (lf 1144026468625399884) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035937878814244998) (lf 9371765731446508404766) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925351) (lf 891813891691561016) (lf 1925351) (lf 1925351))) (node (node (lf 112711552868493) (lf 3277145) (lf 16375611508) (lf 112711552868493)) (node (lf 1071961176664227982) (lf 7822230214356251344912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854109071898132676) (lf 9371909854331165917228) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638241481) (lf 9127854088) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516071190661) (lf 900799095143686160) (lf 972886379753832518) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 7896017195049270280216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254295) (lf 130852286586990) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007283) (lf 130851279847436) (lf 2007283) (lf 2007283))) (node (node (lf 972861642219094152) (lf 810737553727979550) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592311) (lf 100067638165556) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 1071941933398343700) (lf 1810643) (lf 1810643)) (node (lf 1148553160883421374) (lf 972891878251495438) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 548871) (lf 3457291) (lf 130851816718356) (lf 548871)) (node (lf 999886538786652302) (lf 100066832965686) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9371810785588483047582) (lf 139650862661696) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1826911) (lf 12349300792) (lf 1826911) (lf 1826911))) (node (node (lf 40133852274697) (lf 3350935) (lf 14496235568) (lf 40133852274697)) (node (lf 11745452171) (lf 95667175669776) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035271) (lf 1008900885806055468) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709733) (lf 130855843618926) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938911371) (lf 3228009) (lf 1107986671322202160) (lf 96217938911371)) (node (lf 31339638579221) (lf 95667712540696) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027399313) (lf 9371909855430677545006) (lf 14027399313) (lf 14027399313)) (node (lf 15906726061) (lf 7969885227341442498568) (lf 15906726061) (lf 15906726061))) (node (node (lf 87421443301523) (lf 10603749406) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639145) (lf 9371909843336049639448) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 10403020812) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 1044912086343614476) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597587) (lf 3375385) (lf 8560172037099036901396) (lf 1597587)) (node (lf 99517413531813) (lf 900827139535339566) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 774711505488019486) (lf 581699) (lf 581699)) (node (lf 17114587295) (lf 1269888) (lf 17114587295) (lf 17114587295))) (node (node (lf 110512261111941) (lf 3260743) (lf 108864805060676) (lf 110512261111941)) (node (lf 130303739076749) (lf 7379409277394614468624) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560226109437932765320) (lf 954873083440300104) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927751) (lf 630578723212591112) (lf 7449927751) (lf 7449927751))) (node (node (lf 1225005488064806920) (lf 3309943) (lf 7305793459875714990136) (lf 1225005488064806920)) (node (lf 9002857885867424759956) (lf 8264852997332330070040) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158341) (lf 7896107283534492270646) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114718439) (lf 7305550241306580729868) (lf 17114718439) (lf 17114718439))) (node (node (lf 7896026205551489900678) (lf 12885426211) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516139) (lf 12080971828) (lf 516139) (lf 516139)) (node (lf 53332287234073) (lf 698139315632504846) (lf 53332287234073) (lf 53332287234073)) (node (lf 16443580601) (lf 114358605578252) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 130851950936086) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 954870336271843392) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172896167502018) (lf 7895990176750040891422) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843877) (lf 1044926383417786406) (lf 843877) (lf 843877))) (node (node (lf 13624270987) (lf 3375445) (lf 127557845188696) (lf 13624270987)) (node (lf 91276186993368266130636814) (lf 8264916043329066860560) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249124496039062568972) (lf 7527136367765052981292) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1621353597059760200) (lf 8559964864919107715080) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 12013723795) (lf 10939924496) (lf 114362363674692) (lf 12013723795)) (node (lf 101717107957911) (lf 6641611576436974796824) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330671253) (lf 9371864833728054919240) (lf 121510330671253) (lf 121510330671253)) (node (lf 1990771) (lf 7231799293808627335180) (lf 1990771) (lf 1990771))) (node (node (lf 10330573028832560971784) (lf 15033720928) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 855787295240175770) (lf 117659287601196) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101272217) (lf 738675560972320788) (lf 15101272217) (lf 15101272217)) (node (lf 15839494332) (lf 118756785979406) (lf 15839494332) (lf 15839494332)))) (node (node (node (lf 2617434119) (lf 3391797) (lf 1071939183277096982) (lf 2617434119)) (node (lf 128105521160359) (lf 1144030866671910996) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964805) (lf 8265006123018195828766) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990891) (lf 891820486613844036) (lf 1990891) (lf 1990891))) (node (node (lf 918828891648401546) (lf 3473755) (lf 891802894763343908) (lf 918828891648401546)) (node (lf 35737416622097) (lf 7527091316375616405520) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707854109071898083468) (lf 7084369475098456277038) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1908905) (lf 828737101985349640) (lf 1908905) (lf 1908905))) (node (node (lf 954846693886673028) (lf 954870333050617872) (lf 1098987169320435782) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 7527091320773662916632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 698140414741495816) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007269) (lf 6125057699778824273932) (lf 2007269) (lf 2007269))) (node (node (lf 972878684850651272) (lf 878307491057238046) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4228309039) (lf 116560312827956) (lf 4228309039) (lf 4228309039)) (node (lf 1827019) (lf 747682760361295894) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 972855593428254734) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 882786895388868628) (lf 1138821)) (node (lf 303139) (lf 116561320149076) (lf 303139) (lf 303139)) (node (lf 96718788228421268288241712) (lf 123158724870216) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6510338079) (lf 13288824902) (lf 6510338079) (lf 6510338079))) (node (node (lf 9740205143286557491204) (lf 3473729) (lf 16375513136) (lf 9740205143286557491204)) (node (lf 26941055131685) (lf 109960827043856) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 963865989043896366) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 13959913600) (lf 16443613413) (lf 16443613413))) (node (node (lf 783705509597364358) (lf 3195245) (lf 1044942872669356080) (lf 783705509597364358)) (node (lf 64324987297813) (lf 109961363914776) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 9371765743541136310324) (lf 5839167571) (lf 5839167571)) (node (lf 1941709) (lf 1044949471886901256) (lf 1941709) (lf 1941709))) (node (node (lf 100615985504407) (lf 1597608) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973658265) (lf 95668115193886) (lf 101716973658265) (lf 101716973658265)) (node (lf 9076798002144061472918) (lf 828747552983023628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 8707691942095406694412) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 936857584076898324) (lf 1409359877)) (node (lf 125906229502117) (lf 819754099167117364) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 963862689837924382) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 882795697320525860) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261243017) (lf 3457353) (lf 135253084520516) (lf 110512261243017)) (node (lf 1062952877763674252) (lf 810740301567524880) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 630859) (lf 6715398563727063498796) (lf 630859) (lf 630859)) (node (lf 16040927463) (lf 6051198663690790535176) (lf 16040927463) (lf 16040927463))) (node (node (lf 114908697059465) (lf 3219847) (lf 936857586492817464) (lf 114908697059465)) (node (lf 1499191) (lf 819747501359153176) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 9371954895824997842998) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773452463) (lf 81373255860236) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 31337759301653) (lf 13423108168) (lf 31337759301653) (lf 31337759301653)) (node (lf 352283) (lf 13691584588) (lf 352283) (lf 352283)) (node (lf 119311441764553) (lf 747682759824424974) (lf 119311441764553) (lf 119311441764553)) (node (lf 135256306679992) (lf 1062926486464200716) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 11074183301) (lf 3375405) (lf 828744798566744086) (lf 11074183301)) (node (lf 127005875314855) (lf 1144019866924638272) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 7527082316872943042590) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843843) (lf 108856349163547) (lf 843843) (lf 843843))) (node (node (lf 42334217707533) (lf 3490133) (lf 130857453863016) (lf 42334217707533)) (node (lf 91277957943850287122137102) (lf 7379481334988652527632) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323595) (lf 9371810775139363586092) (lf 130306155323595) (lf 130306155323595)) (node (lf 197919140266056) (lf 9127198728) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 46732801122323) (lf 878288798419763216) (lf 1044942874280263748) (lf 46732801122323)) (node (lf 100617327796375) (lf 7527055291976643887128) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406036) (lf 9371900864724097204300) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662547) (lf 9395634188) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715094462601) (lf 17046986878) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074925) (lf 100067235512366) (lf 4094074925) (lf 4094074925)) (node (lf 761939) (lf 81372115238932) (lf 761939) (lf 761939)) (node (lf 115457138711704186634747998) (lf 9530507278) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 13959987236) (lf 10134560903)) (node (lf 128104447385737) (lf 5829855753602429288464) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166964745) (lf 9371846796239801221150) (lf 48933166964745) (lf 48933166964745)) (node (lf 8929278100447367282850) (lf 1071964473856475204) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 25840603766799) (lf 3375457) (lf 1107976775717486630) (lf 25840603766799)) (node (lf 1369129474381414416) (lf 7527136352371890192400) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 6375923727) (lf 9371765740242601426990) (lf 6375923727) (lf 6375923727)) (node (lf 16040960235) (lf 1044909887320358920) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087250813060) (lf 10939990040) (lf 1099005866386817128) (lf 954862087250813060)) (node (lf 35737953558553) (lf 7527136356769936703512) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038939215052822) (lf 828747552714588168) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443547829) (lf 8707601870102859120652) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302683) (lf 954870333990141982) (lf 1302683) (lf 1302683)) (node (lf 8523341871) (lf 105565330604086) (lf 8523341871) (lf 8523341871)) (node (lf 1663131) (lf 891797948437413910) (lf 1663131) (lf 1663131)) (node (lf 3285391) (lf 936831195797438484) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3440913) (lf 1107966880112836628) (lf 1138823)) (node (lf 1400995) (lf 810742501865848876) (lf 1400995) (lf 1400995)) (node (lf 106115624304824) (lf 123158993305676) (lf 106115624304824) (lf 106115624304824)) (node (lf 1040479) (lf 14496522328) (lf 1040479) (lf 1040479))) (node (node (lf 92918464454791) (lf 3178821) (lf 108863999754296) (lf 92918464454791)) (node (lf 59926672416805) (lf 123154966773776) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906181) (lf 1008905283852566580) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 1071984265065775208) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187857) (lf 3342701) (lf 1044943972181000240) (lf 1187857)) (node (lf 134702322573477) (lf 123155503644696) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309199059) (lf 8265060178308352278580) (lf 16309199059) (lf 16309199059)) (node (lf 15906676909) (lf 972852294893371400) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782161559) (lf 11678277678) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526441) (lf 109961766567966) (lf 12953526441) (lf 12953526441)) (node (lf 48934106603593) (lf 972854491231772684) (lf 48934106603593) (lf 48934106603593)) (node (lf 9372058511608756486326) (lf 8707745985290935238668) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2483134469) (lf 3522847) (lf 1044949472692207636) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 954862087988478004) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 46734412161093) (lf 7379472335485979164702) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585337444088905816) (lf 1071946881670430756) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 7379454317793297612932) (lf 3457357) (lf 127556637229126) (lf 7379454317793297612932)) (node (lf 26941189349415) (lf 963862688898400272) (lf 26941189349415) (lf 26941189349415)) (node (lf 1053954476615417994) (lf 9371729710346070769708) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577847527) (lf 7305577260705321746440) (lf 16577847527) (lf 16577847527))) (node (node (lf 114358941237388) (lf 3408255) (lf 972878683172438072) (lf 114358941237388)) (node (lf 65424767508503) (lf 1144006674530418712) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307530437) (lf 7896125303430559924288) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040927441) (lf 7231790286609372577804) (lf 16040927441) (lf 16040927441))) (node (node (lf 48932092846103) (lf 13690830915) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548459) (lf 17047027838) (lf 1548459) (lf 1548459)) (node (lf 14564384969) (lf 114359612325902) (lf 14564384969) (lf 14564384969)) (node (lf 134155989614776) (lf 675618018021261326) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 1105927) (lf 3457327) (lf 8560172038198548529174) (lf 1105927)) (node (lf 8486322024707362447522) (lf 963880284506996808) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 7084369466302363254814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925349) (lf 118757658394672) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 3473751) (lf 15838740588) (lf 95117487743115)) (node (lf 855780147877691534) (lf 8264925050528321617936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724033677) (lf 9371864818334892130348) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257833) (lf 13959757832) (lf 15638257833) (lf 15638257833))) (node (node (lf 83418980840614172431630340) (lf 783705504496336912) (lf 1044949476047650886) (lf 83418980840614172431630340)) (node (lf 135802505322663) (lf 6715425574329711493144) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 85221681618958) (lf 1761367) (lf 1761367)) (node (lf 1108019665060905138) (lf 13959790604) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 119307280490633) (lf 774708756708950046) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058221) (lf 116559910174766) (lf 12685058221) (lf 12685058221)) (node (lf 679963) (lf 891797948303196180) (lf 679963) (lf 679963)) (node (lf 140204243271902) (lf 8560172033800502018062) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 11208351879) (lf 3522871) (lf 11140464678) (lf 11208351879)) (node (lf 1044928033423917192) (lf 6641512492847125954576) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 8265105202209998159902) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 972886377069330459) (lf 7047258181) (lf 7047258181))) (node (node (lf 3154239499) (lf 3490145) (lf 891803994274971686) (lf 3154239499)) (node (lf 12148170899) (lf 7896107262643771342864) (lf 12148170899) (lf 12148170899)) (node (lf 1504262754990112782) (lf 7896071250339426730030) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 1071986469458493610) (lf 936849886690082824) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 30238650343447) (lf 92369916723224) (lf 8707908156658962727000) (lf 30238650343447)) (node (lf 1405158271937314840) (lf 9371810764144247308312) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 122610110881991) (lf 972862740790706184) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 7969741114352389636108) (lf 2023543) (lf 2023543))) (node (node (lf 10551816850382935736334) (lf 1144021518340046878) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575583) (lf 117659958689846) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 1071941933532561430) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 91269397528596) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 13959856148) (lf 155653)) (node (lf 105014031999119) (lf 98967322124340) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 116561118134336) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 393243) (lf 14832804045) (lf 14832804045))) (node (node (lf 1122313) (lf 3391803) (lf 13153894448) (lf 1122313)) (node (lf 11745468587) (lf 86871082516496) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 864785697729937452) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 1098987171132375110) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365063) (lf 3309923) (lf 1071947979370119206) (lf 87420906365063)) (node (lf 8929043885775664726162) (lf 86871619387416) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027432081) (lf 7822338317239982850094) (lf 14027432081) (lf 14027432081)) (node (lf 1941739) (lf 8560172030501967134728) (lf 1941739) (lf 1941739))) (node (node (lf 47832446984211) (lf 954870333587488792) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719513) (lf 7896161310237346398232) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804653068487) (lf 698139315498287116) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880279) (lf 891789696731316236) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1335435) (lf 3277077) (lf 7305793440084505690132) (lf 1335435)) (node (lf 10773348923200854310916) (lf 819750800632234030) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953551032) (lf 123159664394326) (lf 12953551032) (lf 12953551032)) (node (lf 15101321375) (lf 16510050422) (lf 15101321375) (lf 15101321375))) (node (node (lf 84122371432581) (lf 3342661) (lf 134152767569976) (lf 84122371432581)) (node (lf 90673421238059478307651596) (lf 6641539514444890226704) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035209) (lf 1008906383364194358) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274567) (lf 5534653800828964536328) (lf 7047274567) (lf 7047274567))) (node (node (lf 10035244958226898321416) (lf 3162487) (lf 1044953867785797680) (lf 10035244958226898321416)) (node (lf 134702322458773) (lf 7084261376612771282968) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929188018558074372242) (lf 7527136373262611120182) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8523735087) (lf 78074720927756) (lf 8523735087) (lf 8523735087))) (node (node (lf 7895918115861830975622) (lf 12215148598) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499755) (lf 139648580960286) (lf 499755) (lf 499755)) (node (lf 53332287332425) (lf 1071941932861472780) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577798329) (lf 891789700623810572) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 101165136543766) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 1144014371850010678) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115943859833552900) (lf 6715398556030482104350) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709958095056) (lf 891803996086911014) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 80396297311661228071944203) (lf 3457359) (lf 15973613678) (lf 80396297311661228071944203)) (node (lf 25841409253391) (lf 7379472327789397770256) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 7527091331768779194412) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 82472499068936) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 3244417) (lf 972891881875374148) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 7527046284777389129752) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307415701) (lf 8265105220901695832128) (lf 119311307415701) (lf 119311307415701)) (node (lf 15973843152) (lf 666609719254876172) (lf 15973843152) (lf 15973843152))) (node (node (lf 10330428896601853558792) (lf 14362632278) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466539) (lf 109962706092076) (lf 1466539) (lf 1466539)) (node (lf 119311307448473) (lf 9932333076) (lf 119311307448473) (lf 119311307448473)) (node (lf 16376496348) (lf 107761669537806) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 1543626759) (lf 3244337) (lf 1044949472826425366) (lf 1543626759)) (node (lf 92919941079177) (lf 963886881576763476) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 7527136360068471586846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990887) (lf 114361558589496) (lf 1990887) (lf 1990887))) (node (node (lf 774698310208405636) (lf 3359067) (lf 16509829238) (lf 774698310208405636)) (node (lf 8781505959233624260750) (lf 8264952072126085890064) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707800064226900869260) (lf 9371954890327439704108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638241449) (lf 738665114269679624) (lf 15638241449) (lf 15638241449))) (node (node (lf 117108257235077) (lf 900827137522073616) (lf 1044943973791891526) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 8264952076524132401176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003847) (lf 698134917183275016) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443662549) (lf 134149814779916) (lf 16443662549) (lf 16443662549))) (node (node (lf 972878684850667668) (lf 878300893987373086) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362592303) (lf 105565196386356) (lf 4362592303) (lf 4362592303)) (node (lf 1810635) (lf 10066550806) (lf 1810635) (lf 1810635)) (node (lf 70927023611969) (lf 1107999867072856078) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 286739) (lf 3195149) (lf 135249863294996) (lf 286739)) (node (lf 999903581552459926) (lf 105564391891008) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 112163608428616) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 13153894427) (lf 6510338135) (lf 6510338135))) (node (node (lf 9739988966106397196292) (lf 3375425) (lf 15570108464) (lf 9739988966106397196292)) (node (lf 15772016811) (lf 98965710602256) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614601) (lf 819750800967778350) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 134154378502260) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911367) (lf 3260777) (lf 891820483057057840) (lf 96217938911367)) (node (lf 31339638464533) (lf 98966247473176) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206673) (lf 9371954891426951331886) (lf 15101206673) (lf 15101206673)) (node (lf 1941733) (lf 8560181037701221892104) (lf 1941733) (lf 1941733))) (node (node (lf 100615582834835) (lf 13087522846) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 9371954879332323426328) (lf 12416639129) (lf 12416639129)) (node (lf 8191327264458147414166) (lf 738675560435449868) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783927) (lf 1062926485121531916) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 7158066364012550996100) (lf 3408153) (lf 8781532965983954173972) (lf 7158066364012550996100)) (node (lf 95119098552453) (lf 1144009971319816227) (lf 95119098552453) (lf 95119098552453)) (node (lf 614467) (lf 819747501761806366) (lf 614467) (lf 614467)) (node (lf 1144037465621446814) (lf 747687708499165220) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 92919001391241) (lf 3293511) (lf 13960249412) (lf 92919001391241)) (node (lf 846771849111306380) (lf 7822131135164449013776) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262138234951729288) (lf 963880282695057480) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 78074452492296) (lf 7449927719) (lf 7449927719))) (node (node (lf 1225005488064790536) (lf 3342711) (lf 936856486981173304) (lf 1225005488064790536)) (node (lf 9002839869819446395028) (lf 9371657641756916432920) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610181) (lf 7896161326730020814902) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040911023) (lf 7969633027961332547596) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026205551422750854) (lf 12886237248) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516123) (lf 12215189558) (lf 516123) (lf 516123)) (node (lf 12691760790363645214744) (lf 698140415144149006) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16443449529) (lf 8560262104693537964044) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 10000375941) (lf 3227943) (lf 135249997512726) (lf 10000375941)) (node (lf 100617059377319) (lf 963877535526600768) (lf 100617059377319) (lf 100617059377319)) (node (lf 7822338331541218279556) (lf 8264925058224903012382) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 827427) (lf 1071947981182058534) (lf 827427) (lf 827427))) (node (node (lf 13624500363) (lf 3391829) (lf 130856380121176) (lf 13624500363)) (node (lf 91277957943850287122169894) (lf 9371720687753653223440) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124504285601153036) (lf 7822284272944942678060) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 197919140266084) (lf 9076473698983914684424) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 14161207443) (lf 9664225296) (lf 8560262135479863541828) (lf 14161207443)) (node (lf 105015777091751) (lf 6715398552731947221016) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470204565) (lf 7896161336625625464904) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913395) (lf 675616918509633548) (lf 7986913395) (lf 7986913395))) (node (node (lf 84122774184073) (lf 15033172035) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548349) (lf 123156845821996) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 747682760227078164) (lf 14564270233) (lf 14564270233)) (node (lf 134156258083004) (lf 127552879132686) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 91270471270436) (lf 4764917767)) (node (lf 128104447402121) (lf 1008923977362178134) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 9371810767442782191646) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925315) (lf 114362363895876) (lf 1925315) (lf 1925315))) (node (node (lf 918828891447050372) (lf 3490139) (lf 8560262117887677497380) (lf 918828891447050372)) (node (lf 35737416605713) (lf 7822239221555506102288) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449698375) (lf 7527091332868290822190) (lf 7449698375) (lf 7449698375)) (node (lf 15638012073) (lf 882780298319101960) (lf 15638012073) (lf 15638012073))) (node (node (lf 954862087250813074) (lf 963849490866397200) (lf 1044953874765250648) (lf 954862087250813074)) (node (lf 1515577) (lf 7822239225953552613400) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 10402988040) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007253) (lf 7231862344203410636812) (lf 2007253) (lf 2007253))) (node (node (lf 1269787) (lf 900827138461597726) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 117659824472116) (lf 4228309023) (lf 4228309023)) (node (lf 1826971) (lf 85222217875478) (lf 1826971) (lf 1826971)) (node (lf 3195139) (lf 82473304375316) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 972858889278455828) (lf 1204357)) (node (lf 319523) (lf 117660831776854) (lf 319523) (lf 319523)) (node (lf 11806492703664705601592) (lf 139651399532616) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 778327) (lf 1704091) (lf 778327) (lf 778327))) (node (node (lf 9740205143287027277830) (lf 3506497) (lf 16509747248) (lf 9740205143287027277830)) (node (lf 26941055131661) (lf 112159850332176) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013061) (lf 1008901985317683246) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676933) (lf 1044953871208480856) (lf 15906676933) (lf 15906676933))) (node (node (lf 783713206245908618) (lf 3244397) (lf 107760730013744) (lf 783713206245908618)) (node (lf 93089501971846011145191444) (lf 112160387203096) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7718215763) (lf 8265006135112823734324) (lf 7718215763) (lf 7718215763)) (node (lf 1941677) (lf 114358337142792) (lf 1941677) (lf 1941677))) (node (node (lf 118208171548823) (lf 11544059948) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622761) (lf 98966650126366) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 882790748511567884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421719) (lf 7305793435686459179020) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2483101701) (lf 3440927) (lf 7969885233938512265236) (lf 2483101701)) (node (lf 125905692565637) (lf 864790095440904244) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663171) (lf 6420241643651337650206) (lf 1663171) (lf 1663171)) (node (lf 12987084341976450695256) (lf 891802896575283236) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 6198790635083801870468) (lf 3375437) (lf 13154385988) (lf 6198790635083801870468)) (node (lf 8707709974640019669132) (lf 819747500822282256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 614411) (lf 7822203208151649861676) (lf 614411) (lf 614411)) (node (lf 16577798375) (lf 666607514862911496) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697043081) (lf 3416479) (lf 8560181064089500958776) (lf 114908697043081)) (node (lf 31339772796967) (lf 864783497632940056) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 7527172407557188288576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144045712696983726) (lf 6051198665889813790732) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 48929945346069) (lf 13422362691) (lf 48929945346069) (lf 48929945346069)) (node (lf 94905178124558540946620442) (lf 14228455508) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14564384981) (lf 85221681004558) (lf 14564384981) (lf 14564384981)) (node (lf 135256306548920) (lf 81373390077966) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 13221666949) (lf 3391789) (lf 1107967979624464406) (lf 13221666949)) (node (lf 127004935774343) (lf 918844280247222339) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630279) (lf 7822230222052832739358) (lf 1630279) (lf 1630279)) (node (lf 942115) (lf 108862053597232) (lf 942115) (lf 942115))) (node (node (lf 42334217674757) (lf 3359063) (lf 135255500439656) (lf 42334217674757)) (node (lf 91277957943849737030778894) (lf 7527055287578597376016) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886871749) (lf 8265042159511796252716) (lf 130305886871749) (lf 130305886871749)) (node (lf 197919140249672) (lf 101164197019656) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 46732801155093) (lf 774708755769425936) (lf 1062957272789778500) (lf 46732801155093)) (node (lf 135801968418983) (lf 7822203197156533583896) (lf 135801968418983) (lf 135801968418983)) (node (lf 9002984002601856041108) (lf 9371909871923351961676) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662515) (lf 101164465455116) (lf 16443662515) (lf 16443662515))) (node (node (lf 119307280507017) (lf 17046683715) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559221) (lf 105564793733166) (lf 12953559221) (lf 12953559221)) (node (lf 761931) (lf 828743699054944276) (lf 761931) (lf 761931)) (node (lf 115457138711704186634616894) (lf 747675612059320334) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 129753378816036) (lf 11208302727)) (node (lf 128105521160329) (lf 756688309945827344) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 7822338308443889827870) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 1107993270875504708) (lf 1876069) (lf 1876069))) (node (node (lf 2080514063) (lf 3408225) (lf 7969876236634862157862) (lf 2080514063)) (node (lf 1466419) (lf 7822284257551779889168) (lf 1466419) (lf 1466419)) (node (lf 7449665551) (lf 7379562416274619760686) (lf 7449665551) (lf 7449665551)) (node (lf 15906726091) (lf 74775381016584) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 10201096216) (lf 1108013065641574504) (lf 1237015)) (node (lf 35737953542169) (lf 7822284261949826400280) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038389123694614) (lf 882790748243132424) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443416757) (lf 747674507178983436) (lf 16443416757) (lf 16443416757))) (node (node (lf 1269907) (lf 963857187447791646) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 109963377180726) (lf 8523341855) (lf 8523341855)) (node (lf 999920077649821850) (lf 114359612391446) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3293443) (lf 8559964871516177481748) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 81372450783252) (lf 1204359)) (node (lf 1466531) (lf 878307491996762156) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 139651667968076) (lf 106115624304824) (lf 106115624304824)) (node (lf 778271) (lf 15570526312) (lf 778271) (lf 778271))) (node (node (lf 110510650499207) (lf 3195205) (lf 13960151096) (lf 110510650499207)) (node (lf 59926672416781) (lf 139647641436176) (lf 59926672416781) (lf 59926672416781)) (node (lf 119310502109321) (lf 864791195288076342) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 1099005862830047336) (lf 15369543845) (lf 15369543845))) (node (node (lf 9346855575561) (lf 3285391) (lf 108860241657904) (lf 9346855575561)) (node (lf 101716973625493) (lf 139648178307096) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 8265105214304626065460) (lf 14295916691) (lf 14295916691)) (node (lf 15906480301) (lf 1044909888931430408) (lf 15906480301) (lf 15906480301))) (node (node (lf 100615985488019) (lf 11677491246) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526425) (lf 112160789856286) (lf 12953526425) (lf 12953526425)) (node (lf 48934106603545) (lf 972862741059141644) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577896681) (lf 882782501369053196) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 8560262109091584475156) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 963869287243235380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042086981) (lf 7527046288075924013086) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 1098968479434702884) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7379454317793767399558) (lf 3539277) (lf 135253218738246) (lf 7379454317793767399558)) (node (lf 26941189349391) (lf 1008898685172187152) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 6715425585324827770924) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 7969660047360073564168) (lf 16040911047) (lf 16040911047))) (node (node (lf 114358941237384) (lf 3441023) (lf 936857587298123844) (lf 114358941237384)) (node (lf 30239992635415) (lf 6420241640352802766872) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 9371864829330008408128) (lf 134704470319301) (lf 134704470319301)) (node (lf 15906709713) (lf 7305577262904345001996) (lf 15906709713) (lf 15906709713))) (node (node (lf 31337759285257) (lf 13691805772) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548443) (lf 95669054717996) (lf 1548443) (lf 1548443)) (node (lf 14564384921) (lf 972862741193359374) (lf 14564384921) (lf 14564384921)) (node (lf 1040507) (lf 90169483231246) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1006706695) (lf 3506479) (lf 882787998927192086) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 1144024269602144328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 7379517371482252951582) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 127553751547952) (lf 1990885) (lf 1990885))) (node (node (lf 112709673787531) (lf 3490135) (lf 135255903092846) (lf 112709673787531)) (node (lf 1071961176664260774) (lf 9371729694952907980816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306155323533) (lf 8265096202707324796972) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257865) (lf 118756383326216) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516071190675) (lf 878297594512916496) (lf 1107999870830952518) (lf 99516071190675)) (node (lf 135802505322647) (lf 7084360455804573614104) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106587207) (lf 90170356359204) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007157) (lf 118756651761676) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007061) (lf 783715955963707422) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548469) (lf 117659421818926) (lf 1548469) (lf 1548469)) (node (lf 614427) (lf 114359612375060) (lf 614427) (lf 614427)) (node (lf 140204243271870) (lf 882783600880680974) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 13355835527) (lf 3178809) (lf 101166210285606) (lf 13355835527)) (node (lf 8560118005452542083208) (lf 7084234350616960499728) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745161) (lf 9371909846634584522782) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047258149) (lf 972886381565771846) (lf 7047258149) (lf 7047258149))) (node (node (lf 3154370575) (lf 3514795) (lf 114360350408742) (lf 3154370575)) (node (lf 16308936883) (lf 7822338300747308433424) (lf 16308936883) (lf 16308936883)) (node (lf 1504262754990080014) (lf 8265006131814288850990) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 1941613) (lf 8560117987306438590472) (lf 1941613) (lf 1941613))) (node (node (lf 47830836387863) (lf 810737553325326360) (lf 1062968267906056280) (lf 47830836387863)) (node (lf 101717107974313) (lf 7822320290746845429784) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610110881943) (lf 1071941932593037320) (lf 122610110881943) (lf 122610110881943)) (node (lf 69826975260759) (lf 8707610877302113878028) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10551960965571011592206) (lf 94569275613228) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114341567) (lf 123157516910646) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 1098963531296833558) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 9932505108) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3293449) (lf 118757188632596) (lf 155655)) (node (lf 122606218043535) (lf 100066832859171) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 117660629778496) (lf 17114325167) (lf 17114325167)) (node (lf 1810645) (lf 1269808) (lf 1810645) (lf 1810645))) (node (node (lf 13745036271623) (lf 3473723) (lf 13288128560) (lf 13745036271623)) (node (lf 11611234443) (lf 11275468816) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 900814494748966956) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564517) (lf 118761215713368) (lf 7852564517) (lf 7852564517))) (node (node (lf 96216999387271) (lf 3178857) (lf 114361557778480) (lf 96216999387271)) (node (lf 1482805) (lf 11275534360) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 8265096203806836424750) (lf 15101206729) (lf 15101206729)) (node (lf 15906726093) (lf 882780302345797640) (lf 15906726093) (lf 15906726093))) (node (node (lf 47832447049751) (lf 963877532842246168) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 9371900836136794882072) (lf 12953526455) (lf 12953526455)) (node (lf 122609976533143) (lf 698140415009931276) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880247) (lf 114358604922892) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597579) (lf 3162391) (lf 936856484565254164) (lf 1597579)) (node (lf 10773348927598900822020) (lf 864786796906020910) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1597507) (lf 139652339056726) (lf 1597507) (lf 1597507)) (node (lf 17114587351) (lf 16509788278) (lf 17114587351) (lf 17114587351))) (node (node (lf 92918464454789) (lf 3162439) (lf 135252279214136) (lf 92918464454789)) (node (lf 130303739125925) (lf 6715326490739862650896) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 900825489865244736) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274535) (lf 76974940848136) (lf 7047274535) (lf 7047274535))) (node (node (lf 1224988445433233416) (lf 3211639) (lf 1062968266563715120) (lf 1224988445433233416)) (node (lf 6936804533563976614036) (lf 7379409281792660979736) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 8265006136212335362102) (lf 1744981) (lf 1744981)) (node (lf 17114718443) (lf 6051171644292049518604) (lf 17114718443) (lf 17114718443))) (node (node (lf 7896026205551489900690) (lf 12214362166) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499739) (lf 11544100908) (lf 499739) (lf 499739)) (node (lf 53332287332377) (lf 1098963530625744908) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577667257) (lf 972891878117277708) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 108861718052886) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 900827140743299136) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 117111747322053) (lf 7084333437505344225310) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709958062288) (lf 114360350629926) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 9597722763) (lf 3490127) (lf 16510484598) (lf 9597722763)) (node (lf 34637770711055) (lf 7527046280379342618640) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285601153092) (lf 8264961094718503436332) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9076870068535266164902) (lf 7231799291609604079624) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013707411) (lf 3342721) (lf 1044949475913433156) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 7895981166252251250712) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771093) (lf 9371909865326282195008) (lf 134704738771093) (lf 134704738771093)) (node (lf 15973810384) (lf 82472767504396) (lf 15973810384) (lf 15973810384))) (node (node (lf 10330573028832560988180) (lf 14362001475) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466523) (lf 112161729380396) (lf 1466523) (lf 1466523)) (node (lf 14564368537) (lf 10403086356) (lf 14564368537) (lf 14564368537)) (node (lf 16376496316) (lf 108861181181966) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 2617368583) (lf 3326257) (lf 114359276666902) (lf 2617368583)) (node (lf 128104447402149) (lf 1008922877850550356) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575395639430) (lf 7822284265248361283614) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892547) (lf 891820483057057819) (lf 1892547) (lf 1892547))) (node (node (lf 918813498284261508) (lf 3391835) (lf 972867685371478052) (lf 918813498284261508)) (node (lf 35737416622125) (lf 9371756716550672252944) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132620) (lf 7084360467899201519662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638241481) (lf 7969741112153366380552) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136316053) (lf 918813493921603600) (lf 1062958372301406278) (lf 117110136316053)) (node (lf 9076626847213796245654) (lf 9371756720948718764056) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 47834326425623) (lf 698136016694919176) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662517) (lf 135249326424076) (lf 16443662517) (lf 16443662517))) (node (node (lf 7969822186296669536392) (lf 878301993499017246) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362592287) (lf 109963242962996) (lf 4362592287) (lf 4362592287)) (node (lf 1810587) (lf 10067337238) (lf 1810587) (lf 1810587)) (node (lf 211114890362944) (lf 114358739795982) (lf 211114890362944) (lf 211114890362944))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 9933160468) (lf 77978150488493595035746308)) (node (lf 999903581552459918) (lf 107215269986368) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 70922862534705) (lf 116561655005256) (lf 70922862534705) (lf 70922862534705)) (node (lf 794719) (lf 13154607172) (lf 794719) (lf 794719))) (node (node (lf 79791760533807327459983364) (lf 3408193) (lf 15838576688) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 100065222246416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906183) (lf 864786797241565230) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241477) (lf 135253890130038) (lf 15638241477) (lf 15638241477))) (node (node (lf 6420178585566483398790) (lf 3309929) (lf 114362363183152) (lf 6420178585566483398790)) (node (lf 64325255864357) (lf 100065759117336) (lf 64325255864357) (lf 64325255864357)) (node (lf 1008921229187940496) (lf 7896026217641687826484) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 15906676941) (lf 891787501600555016) (lf 15906676941) (lf 15906676941))) (node (node (lf 118207768879251) (lf 1376419) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703129) (lf 11275583518) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798002144061571222) (lf 747682759690207244) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 7231952416195958210572) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1089541) (lf 3424537) (lf 9076680871163843870740) (lf 1089541)) (node (lf 125906229469349) (lf 1144009973803499566) (lf 125906229469349) (lf 125906229469349)) (node (lf 680003) (lf 864783498035593246) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 90170355744804) (lf 1843297) (lf 1843297))) (node (node (lf 110511187435657) (lf 3342663) (lf 118760409858116) (lf 110511187435657)) (node (lf 1062952877763674276) (lf 774711504548495376) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262142083443769480) (lf 1144024267790205000) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986798663) (lf 639585922467348488) (lf 7986798663) (lf 7986798663))) (node (node (lf 79724190736521) (lf 3449251) (lf 8560172056890246201400) (lf 79724190736521)) (node (lf 9002857884217955877012) (lf 774711505085366296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 8265105215404137693238) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718383) (lf 8707502790911056789516) (lf 17114718383) (lf 17114718383))) (node (node (lf 1253401) (lf 12885450816) (lf 1253401) (lf 1253401)) (node (lf 1007679) (lf 12886278208) (lf 1007679) (lf 1007679)) (node (lf 12691792317210304249880) (lf 10403037198) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 15638143161) (lf 8707836057283482812428) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 11074117765) (lf 3309863) (lf 10067378198) (lf 11074117765)) (node (lf 96218610196615) (lf 1008913531800387648) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412634141899923931268) (lf 9371729702649489375262) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876647) (lf 1098969578946330662) (lf 876647) (lf 876647))) (node (node (lf 1155085) (lf 3424597) (lf 135254426697816) (lf 1155085)) (node (lf 91277957880799342247591950) (lf 6641611572038928285712) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12249124504285601103884) (lf 7896071249239915102252) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1621353597059760200) (lf 675614719486377992) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7748434236364146507923) (lf 13087408144) (lf 8707836088069808390212) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 7084333434206809341976) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406084) (lf 9371900862525073948744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986896979) (lf 90169349013516) (lf 7986896979) (lf 7986896979))) (node (node (lf 101715094462613) (lf 15033983072) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575925) (lf 139649520484396) (lf 4362575925) (lf 4362575925)) (node (lf 8265118743802991411352) (lf 81367081902100) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2089087) (lf 129751902421006) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4765048839) (lf 3506485) (lf 11006246948) (lf 4765048839)) (node (lf 101716168319113) (lf 1144031966183538774) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 7822320294045380313118) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 972885282054144068) (lf 1925283) (lf 1925283))) (node (node (lf 918828891648401540) (lf 3539291) (lf 972867688056160292) (lf 918828891648401540)) (node (lf 1369129474381430828) (lf 8264961079325340647440) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5033746447) (lf 7896026214343152943150) (lf 5033746447) (lf 5033746447)) (node (lf 15638012073) (lf 891787497708060680) (lf 15638012073) (lf 15638012073))) (node (node (lf 7822230218758660702340) (lf 963877532305375248) (lf 1071975472529522776) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 8264961083723387158552) (lf 35737953558581) (lf 35737953558581)) (node (lf 103366625961301253300994070) (lf 738675560167014408) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007221) (lf 7305649320498383061004) (lf 2007221) (lf 2007221))) (node (node (lf 253979) (lf 918821190502998046) (lf 253979) (lf 253979)) (node (lf 8523341879) (lf 123157382692916) (lf 8523341879) (lf 8523341879)) (node (lf 1728715) (lf 882790749182656534) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 6051207677487115059220) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3375377) (lf 1044916484390125588) (lf 1335429)) (node (lf 1351843) (lf 139651064332414) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601584) (lf 116561923440716) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 8523604055) (lf 14496235547) (lf 8523604055) (lf 8523604055))) (node (node (lf 9740205143287027277828) (lf 3522881) (lf 1048624) (lf 9740205143287027277828)) (node (lf 33538393350181) (lf 116557896908816) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035269) (lf 900818892795478068) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 1071975468972752984) (lf 15906676901) (lf 15906676901))) (node (node (lf 783713206245908614) (lf 3260781) (lf 114362497417264) (lf 783713206245908614)) (node (lf 93091568025198314593337364) (lf 116558433779736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933395) (lf 8265042163909842763828) (lf 5704933395) (lf 5704933395)) (node (lf 15906480301) (lf 8560262102494514708488) (lf 15906480301) (lf 15906480301))) (node (node (lf 100615582834823) (lf 11543273516) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416622745) (lf 100066161770526) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 891797947766325260) (lf 1777753) (lf 1777753)) (node (lf 140204310323415) (lf 7969876222341210996748) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4630585349) (lf 3473695) (lf 8560181044298291658772) (lf 4630585349)) (node (lf 125906229436549) (lf 900818892459933748) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 6641602572536254922782) (lf 1728707) (lf 1728707)) (node (lf 1585337444088922204) (lf 972867689868099620) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 7379382255801213173892) (lf 3391821) (lf 13960265798) (lf 7379382255801213173892)) (node (lf 1062952877763625100) (lf 864783497096069136) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772262603) (lf 7895990184446622285868) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 6789068426640514777096) (lf 15638257863) (lf 15638257863))) (node (node (lf 79724123619464) (lf 3359103) (lf 1044949475108126776) (lf 79724123619464)) (node (lf 31339772698647) (lf 900812294651969560) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 7822320312737077985344) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040960233) (lf 666609713886167052) (lf 16040960233) (lf 16040960233))) (node (node (lf 31337759301641) (lf 13423370312) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564861) (lf 14362673238) (lf 1564861) (lf 1564861)) (node (lf 119311441764505) (lf 882790748645785614) (lf 119311441764505) (lf 119311441764505)) (node (lf 1108019664322756792) (lf 82472901722126) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 7305793441184017317910) (lf 13221798021)) (node (lf 100617059360903) (lf 918844288233209928) (lf 100617059360903) (lf 100617059360903)) (node (lf 5839069255) (lf 8264952079822667284510) (lf 5839069255) (lf 5839069255)) (node (lf 106994141370981130044981282) (lf 108859906113584) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887652990688889487364) (lf 3408215) (lf 15570305128) (lf 9887652990688889487364)) (node (lf 131403384971407) (lf 7822203192758487072784) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510062301381) (lf 9371846803936382615596) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908967) (lf 107761266884616) (lf 1908967) (lf 1908967))) (node (node (lf 46732801122309) (lf 774698305241579536) (lf 1071964472044535876) (lf 46732801122309)) (node (lf 135801968418967) (lf 7895990173451506008088) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002017000365523092) (lf 9371954907919625748556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880275) (lf 107761535320076) (lf 16577880275) (lf 16577880275))) (node (node (lf 119309428007063) (lf 17047249022) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559213) (lf 109962840309806) (lf 12953559213) (lf 12953559213)) (node (lf 778267) (lf 828747553519894548) (lf 778267) (lf 778267)) (node (lf 115457138711704186097745982) (lf 891790796242944014) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13355786375) (lf 3473719) (lf 135250937036836) (lf 13355786375)) (node (lf 828755251310133384) (lf 6346364587667236257808) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745221) (lf 8265060166213724373022) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 107762542444612) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154255887) (lf 3440993) (lf 882796795020214310) (lf 3154255887)) (node (lf 3691421747) (lf 8265006115321614434320) (lf 3691421747) (lf 3691421747)) (node (lf 1504262754990112838) (lf 7527136368864564609070) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 16040943819) (lf 7231952413996934955016) (lf 16040943819) (lf 16040943819))) (node (node (lf 17044108140563) (lf 13087473688) (lf 130855843397742) (lf 17044108140563)) (node (lf 1405154423445291032) (lf 7896071238244798824472) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 119311441748167) (lf 891797947497889800) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443547861) (lf 7231871351402665394188) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269899) (lf 963877533244899358) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 112162400469046) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 972862741730230294) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 675621316556144660) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 7231952420594004721684) (lf 1335431)) (node (lf 1351717) (lf 900827139401121836) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 117661971955796) (lf 106115624304824) (lf 106115624304824)) (node (lf 8523603999) (lf 15838961772) (lf 8523603999) (lf 8523603999))) (node (node (lf 92919001325703) (lf 3227973) (lf 118759604551736) (lf 92919001325703)) (node (lf 59926403915789) (lf 756691608480759824) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 918834390816620598) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 1108013062084804712) (lf 1892455) (lf 1892455))) (node (node (lf 26939175854093) (lf 3482023) (lf 118761215164464) (lf 26939175854093)) (node (lf 134702591025317) (lf 6346391613663047041048) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 9371909858729212428340) (lf 16309215443) (lf 16309215443)) (node (lf 1957999) (lf 1062924287440945160) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488007) (lf 13087653934) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416524441) (lf 116558836432926) (lf 12416524441) (lf 12416524441)) (node (lf 53332287348809) (lf 972854493581082636) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577896665) (lf 936857583540027404) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 972858891963138068) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 1144013272338382900) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734412128261) (lf 7822194193255813709854) (lf 46734412128261) (lf 46734412128261)) (node (lf 123709890961617) (lf 90170356400164) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7379454317793767399556) (lf 3359055) (lf 13288603718) (lf 7379454317793767399556)) (node (lf 26941189316623) (lf 6420241635954756255760) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710789) (lf 7822230229749414133804) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911015) (lf 8559955857719852957704) (lf 16040911015) (lf 16040911015))) (node (node (lf 114358941221000) (lf 3473791) (lf 7969885260326791331908) (lf 114358941221000)) (node (lf 34638307581975) (lf 6641602569237720039448) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 7896161332227578953792) (lf 117112149942421) (lf 117112149942421)) (node (lf 130857723298000) (lf 936830095748923404) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 48929945329673) (lf 14228414548) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564851) (lf 98967589650476) (lf 1564851) (lf 1564851)) (node (lf 15101272277) (lf 1044920335231418382) (lf 15101272277) (lf 15101272277)) (node (lf 1007731) (lf 91268994875406) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1543577607) (lf 3522863) (lf 936857584211116054) (lf 1543577607)) (node (lf 8486322021408760414342) (lf 954875276826345539) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575462789314) (lf 7527091324072197799966) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876163) (lf 130852286480432) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743109) (lf 3539287) (lf 15972958318) (lf 95117487743109)) (node (lf 1071952929991475342) (lf 6715425569931664982032) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629957) (lf 9371900847131911159852) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638257833) (lf 127552476479496) (lf 15638257833) (lf 15638257833))) (node (node (lf 117108257235091) (lf 864780748316999696) (lf 114362497892422) (lf 117108257235091)) (node (lf 135801968320663) (lf 7527082313574408159256) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 10402881584) (lf 65426915254343) (lf 65426915254343)) (node (lf 64329148440629) (lf 127552744914956) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 119309428007049) (lf 783713201077731358) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548461) (lf 123156980039726) (lf 1548461) (lf 1548461)) (node (lf 104576584825608356753915930) (lf 972862741596012564) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204243140798) (lf 936857583674245134) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 11208417415) (lf 3211577) (lf 135251071254566) (lf 11208417415)) (node (lf 1044936279962468488) (lf 7379382255796850196496) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12101460469257547055112) (lf 9371954882630858309662) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7852630117) (lf 972886379418288198) (lf 7852630117) (lf 7852630117))) (node (node (lf 81604190059559036492267526) (lf 3539297) (lf 8560262118987189125158) (lf 81604190059559036492267526)) (node (lf 12282388627) (lf 9371864802941729341456) (lf 12282388627) (lf 12282388627)) (node (lf 14027432137) (lf 9371810776238875213870) (lf 14027432137) (lf 14027432137)) (node (lf 59930162339885) (lf 7305793433487435923464) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 47832447000599) (lf 878301993096364056) (lf 1071975467160813656) (lf 47832447000599)) (node (lf 101717107974297) (lf 9371846792941266337816) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804250415303) (lf 1098963530357309448) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975031351) (lf 747674512547692556) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960982613777399830) (lf 107213927809068) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 139650191573046) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 82471962238998) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 101165002326036) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286727) (lf 3326217) (lf 127553281785876) (lf 286727)) (node (lf 855771350710796430) (lf 100066833752118) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325151) (lf 123158187999296) (lf 17114325151) (lf 17114325151)) (node (lf 1810637) (lf 1007664) (lf 1810637) (lf 1810637))) (node (node (lf 40133315338247) (lf 3506491) (lf 1703984) (lf 40133315338247)) (node (lf 15772000427) (lf 94567664025616) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013063) (lf 963864889532268588) (lf 119311039013063) (lf 119311039013063)) (node (lf 6778560549) (lf 127557308735592) (lf 6778560549) (lf 6778560549))) (node (node (lf 96217938927759) (lf 3211625) (lf 972878680487821360) (lf 96217938927759)) (node (lf 31339638579237) (lf 94568200896536) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085524113) (lf 8265105211006091182126) (lf 123709085524113) (lf 123709085524113)) (node (lf 15906726061) (lf 936857583271591944) (lf 15906726061) (lf 15906726061))) (node (node (lf 84023517546404981246148614) (lf 10940039198) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107875993) (lf 8265105198911463276568) (lf 101717107875993) (lf 101717107875993)) (node (lf 135804116066455) (lf 9395462156) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 972854491231944716) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335443) (lf 3326231) (lf 7969876226739257507860) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 878307492130979886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 139653010145376) (lf 565315) (lf 565315)) (node (lf 14967038111) (lf 1048603) (lf 14967038111) (lf 14967038111))) (node (node (lf 92919001325701) (lf 3211591) (lf 12349079608) (lf 92919001325701)) (node (lf 130304812884133) (lf 7084261372214724771856) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443769540) (lf 1008911880922333248) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986864231) (lf 7969624018563054534664) (lf 7986864231) (lf 7986864231))) (node (node (lf 1225005488064806924) (lf 3252619) (lf 118755846455344) (lf 1225005488064806924)) (node (lf 9002857885867424759972) (lf 7822131139562495524888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972369477) (lf 9371810780636921724982) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040943791) (lf 7231763265011608305676) (lf 16040943791) (lf 16040943791))) (node (node (lf 7896026202252887867526) (lf 13087719478) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1007677) (lf 11678318638) (lf 1007677) (lf 1007677)) (node (lf 48933972287513) (lf 1107970729880502284) (lf 48933972287513) (lf 48933972287513)) (node (lf 16443580633) (lf 1098992667683880972) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 118757322850326) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 954868679756505152) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840344261) (lf 7822203200455068467230) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709823844560) (lf 972868789379727398) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 11476787339) (lf 3539279) (lf 1704064) (lf 11476787339)) (node (lf 61026049777679) (lf 7822194185559232315408) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052438445024641036) (lf 7379562415175108132908) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1908841) (lf 7969669054559328321544) (lf 1908841) (lf 1908841))) (node (node (lf 14161191059) (lf 878285499884830736) (lf 1107999870696734788) (lf 14161191059)) (node (lf 101717107957927) (lf 9371720692151699734552) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 9371954901322555981888) (lf 134705007206597) (lf 134705007206597)) (node (lf 15839592656) (lf 675616913140924428) (lf 15839592656) (lf 15839592656))) (node (node (lf 10330573028832560988168) (lf 14362894422) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1400987) (lf 116559775957036) (lf 1400987) (lf 1400987)) (node (lf 15101272265) (lf 9933119508) (lf 15101272265) (lf 15101272265)) (node (lf 16376365244) (lf 13959806990) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 4764852231) (lf 3375413) (lf 972859991474765846) (lf 4764852231)) (node (lf 101716168335497) (lf 1144030862041055299) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 7896071241543333707806) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 891820488761327684) (lf 1892515) (lf 1892515))) (node (node (lf 7527046280383705464964) (lf 3440987) (lf 882795695508586532) (lf 7527046280383705464964)) (node (lf 26941189365777) (lf 7084369458605781860368) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854107422429315212) (lf 8264952088618760306734) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908937) (lf 747672313524437000) (lf 1908937) (lf 1908937))) (node (node (lf 810731505810817156) (lf 918841536031588368) (lf 1071965571556163654) (lf 810731505810817156)) (node (lf 9076653869361651826838) (lf 7084369463003828371480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 698139315229851656) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443662549) (lf 9396289548) (lf 16443662549) (lf 16443662549))) (node (node (lf 972878684850667656) (lf 864780749256523806) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8523358271) (lf 112162266251316) (lf 8523358271) (lf 8523358271)) (node (lf 1827027) (lf 738675561106538518) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 8781623034677966864398) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 828743699055116308) (lf 1106053)) (node (lf 8191210140077751713934) (lf 109964250382408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779568176) (lf 117661166649416) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8523620447) (lf 13288128539) (lf 8523620447) (lf 8523620447))) (node (node (lf 9740205138888510980100) (lf 3440961) (lf 15972810800) (lf 9740205138888510980100)) (node (lf 1417261) (lf 105562780467216) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 900815594260594734) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241445) (lf 13959692315) (lf 15638241445) (lf 15638241445))) (node (node (lf 711647915559436422) (lf 3342697) (lf 972885277557686320) (lf 711647915559436422)) (node (lf 64325255864341) (lf 105563317338136) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 8264961099116549947444) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 972891877848842248) (lf 15906676909) (lf 15906676909))) (node (node (lf 87421443301511) (lf 1376323) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526453) (lf 94568603549726) (lf 12953526453) (lf 12953526453)) (node (lf 9076770979996205891734) (lf 85221546786828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 7305739392490930634764) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 872488965) (lf 3359007) (lf 882786899415564308) (lf 872488965)) (node (lf 125905424130181) (lf 1144009971319988270) (lf 125905424130181) (lf 125905424130181)) (node (lf 1614019) (lf 900812295054622750) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450695256) (lf 828752501791981604) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 110512261177481) (lf 3424585) (lf 127556503011396) (lf 110512261177481)) (node (lf 1062944631225090188) (lf 783718703803252752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262142083443753096) (lf 1144037461929738336) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6912794663) (lf 81372987424776) (lf 6912794663) (lf 6912794663))) (node (node (lf 114908697059469) (lf 3187075) (lf 882806690624864312) (lf 114908697059469)) (node (lf 9002857885867424645268) (lf 810740302104395800) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 9371909859828724056118) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773485231) (lf 5534689831825006821388) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13745439023113) (lf 13087801408) (lf 13745439023113) (lf 13745439023113)) (node (lf 417835) (lf 13423149128) (lf 417835) (lf 417835)) (node (lf 123709622509781) (lf 738675560569667598) (lf 123709622509781) (lf 123709622509781)) (node (lf 135256306680024) (lf 972854493916626956) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 747680004737122326) (lf 13221601413)) (node (lf 127005338443943) (lf 1144019869408149568) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670170696942895236) (lf 6715425577628246376478) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942183) (lf 107762541953072) (lf 942183) (lf 942183))) (node (node (lf 24740152582155) (lf 3473749) (lf 14496563288) (lf 24740152582155)) (node (lf 91277957943850287122169870) (lf 6715398548333900709904) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082885) (lf 8265006130714777223212) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621353597059760200) (lf 90169080578056) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1220629) (lf 711647910458277904) (lf 972885280242204740) (lf 1220629)) (node (lf 135802102669479) (lf 7379481339386699038744) (lf 135802102669479) (lf 135802102669479)) (node (lf 8117540287063797563540) (lf 9371954905720602493000) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896691) (lf 91268860657676) (lf 16577896691) (lf 16577896691))) (node (node (lf 119307280507029) (lf 17046683683) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575917) (lf 98967723868206) (lf 4362575917) (lf 4362575917)) (node (lf 778333) (lf 85222083657748) (lf 778333) (lf 778333)) (node (lf 70927023792239) (lf 135249460641806) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 101166076067876) (lf 9597689991)) (node (lf 128105521160357) (lf 83572547584016) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745223) (lf 7896107270340352737310) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990819) (lf 1044942876092203076) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 3318163) (lf 828753594659766310) (lf 1171471)) (node (lf 1369121227842879504) (lf 7379562399781945344016) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7449862215) (lf 8264961095818015064110) (lf 7449862215) (lf 7449862215)) (node (lf 7449976939) (lf 972852292208689160) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087049461892) (lf 1144003925214478352) (lf 118761215492184) (lf 954862087049461892)) (node (lf 31339772813337) (lf 9371765728147973521432) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151126) (lf 747682759421771784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547861) (lf 936838891842076684) (lf 16443547861) (lf 16443547861))) (node (node (lf 221203) (lf 918841536971112478) (lf 221203) (lf 221203)) (node (lf 4228243487) (lf 139650057355316) (lf 4228243487) (lf 4228243487)) (node (lf 1728667) (lf 891795194289283094) (lf 1728667) (lf 1728667)) (node (lf 3260675) (lf 675621311187435540) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3408145) (lf 1071938082557001748) (lf 1597573)) (node (lf 1368227) (lf 783720904101576748) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705568816) (lf 117661435084876) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 6376054815) (lf 14496784472) (lf 6376054815) (lf 6376054815))) (node (node (lf 84122371432583) (lf 3547567) (lf 107764488110136) (lf 84122371432583)) (node (lf 26941055082509) (lf 117657408552976) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455598217) (lf 954862088324022324) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 118757658722392) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206178758790) (lf 3309933) (lf 972886377069330480) (lf 783713206178758790)) (node (lf 99517816152213) (lf 117657945423896) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150867) (lf 7822338320538517733428) (lf 14430150867) (lf 14430150867)) (node (lf 15906676941) (lf 9076770936559321677832) (lf 15906676941) (lf 15906676941))) (node (node (lf 118207768879239) (lf 13087637548) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288604825) (lf 105563719991326) (lf 106115288604825) (lf 106115288604825)) (node (lf 53332287348821) (lf 114359612309516) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310192311) (lf 8560172032700990390284) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 891794098670321684) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 918833290969448500) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 7084324430306089467934) (lf 1613893) (lf 1613893)) (node (lf 1585337444088922200) (lf 1044925283906158628) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 7379454313395251101828) (lf 3440973) (lf 118760544075846) (lf 7379454313395251101828)) (node (lf 1433647) (lf 900812294115098640) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 8264925065921484406828) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 7231790284410349322248) (lf 15638257831) (lf 15638257831))) (node (node (lf 936828446616682632) (lf 3383707) (lf 114361558368312) (lf 936828446616682632)) (node (lf 65424767508519) (lf 963862689435271192) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400518164) (lf 7822338327135587500096) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040960209) (lf 6789068428839538032652) (lf 16040960209) (lf 16040960209))) (node (node (lf 48929945346057) (lf 13691543628) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548467) (lf 15033761888) (lf 1548467) (lf 1548467)) (node (lf 15101272279) (lf 891797947900542990) (lf 15101272279) (lf 15101272279)) (node (lf 135255501242552) (lf 936831195394785294) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 7231862348606289805445) (lf 3408175) (lf 936856484699471894) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 954873085252239432) (lf 127005875364007) (lf 127005875364007)) (node (lf 6912925767) (lf 9371756724247253647390) (lf 6912925767) (lf 6912925767)) (node (lf 1892581) (lf 13959913520) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017446539126980612) (lf 3424599) (lf 135255768875116) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 7895990169053459496976) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 8265060173910305767468) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257865) (lf 108860778528776) (lf 15638257865) (lf 15638257865))) (node (node (lf 10182981044251920580612) (lf 783715955024183312) (lf 972891882009591878) (lf 10182981044251920580612)) (node (lf 105015642742935) (lf 8264925054926368129048) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834291348) (lf 9371909876321398472788) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880243) (lf 108861046964236) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094446217) (lf 107213659291678) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581245) (lf 112161863598126) (lf 1581245) (lf 1581245)) (node (lf 680011) (lf 882790749048438804) (lf 680011) (lf 680011)) (node (lf 115457101795695841518534718) (lf 8781478919489890746382) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134610055) (lf 3506487) (lf 11006902308) (lf 10134610055)) (node (lf 1044936279962468516) (lf 6420151563962208682000) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166948361) (lf 9371900839435329765406) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852597349) (lf 114362498113606) (lf 7852597349) (lf 7852597349))) (node (node (lf 2080497675) (lf 3473761) (lf 936857585284857894) (lf 2080497675)) (node (lf 12282405043) (lf 9371810759746200797200) (lf 12282405043) (lf 12282405043)) (node (lf 1504253957554880526) (lf 7822284274044454305838) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 16040943787) (lf 7305739390291907379208) (lf 16040943787) (lf 16040943787))) (node (node (lf 17044108140551) (lf 878288798956634136) (lf 134154378281076) (lf 17044108140551)) (node (lf 1405158271937331224) (lf 8265006119719660945432) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 119311441748119) (lf 114359612276744) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443416757) (lf 7305658327697637818380) (lf 16443416757) (lf 16443416757))) (node (node (lf 1302559) (lf 1144003926154002462) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 116560447045686) (lf 12953575599) (lf 12953575599)) (node (lf 6510321749) (lf 1044920335768289302) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 90169885884436) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597575) (lf 3522835) (lf 8560117993903508357140) (lf 1597575)) (node (lf 10773132750418740527108) (lf 918841537910636588) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953567420) (lf 123159530176596) (lf 12953567420) (lf 12953567420)) (node (lf 15101321431) (lf 15973179502) (lf 15101321431) (lf 15101321431))) (node (node (lf 110511187370119) (lf 3260741) (lf 127555697705016) (lf 110511187370119)) (node (lf 90671650296583557193433100) (lf 6346391609265000529936) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107668971721) (lf 954863187835650102) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944167) (lf 1108016360619688046) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175854089) (lf 3195253) (lf 127557308317744) (lf 26939175854089)) (node (lf 134702591025301) (lf 6420178589958019465240) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 9371954894725486215220) (lf 14430134419) (lf 14430134419)) (node (lf 8523735147) (lf 1071931486695702536) (lf 8523735147) (lf 8523735147))) (node (node (lf 118209782210711) (lf 12080930868) (lf 118209782210711) (lf 118209782210711)) (node (lf 7084382990303170461848) (lf 117658348077086) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 53332287348761) (lf 1044920335097200652) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577896633) (lf 7969885229540465754124) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4630683653) (lf 3227941) (lf 1098959681529741332) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 864791194952532022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 8264916051025648255006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 91269867372582) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1138699) (lf 3408207) (lf 14497218648) (lf 1138699)) (node (lf 61026184060967) (lf 6641602564839673528336) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551710733) (lf 8264952087519248678956) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781959) (lf 9002677715489687502856) (lf 16577781959) (lf 16577781959))) (node (node (lf 1543675923) (lf 3506559) (lf 8560181070686570725444) (lf 1543675923)) (node (lf 65424633159703) (lf 6715389545532692463640) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237829) (lf 8265096213702441074752) (lf 121510599237829) (lf 121510599237829)) (node (lf 15973843176) (lf 7969660049559096819724) (lf 15973843176) (lf 15973843176))) (node (node (lf 48932092846101) (lf 14227767363) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564843) (lf 100067101294636) (lf 1564843) (lf 1564843)) (node (lf 123709622493337) (lf 1071941932995690510) (lf 123709622493337) (lf 123709622493337)) (node (lf 1007723) (lf 9529851918) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2617319431) (lf 3178801) (lf 8560181045397803286550) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 963882476215304259) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 963880284776317062) (lf 8264961087021922041886) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876131) (lf 882806692436803640) (lf 1876131) (lf 1876131))) (node (node (lf 112709673787525) (lf 3211609) (lf 135256305746036) (lf 112709673787525)) (node (lf 1071961176664260750) (lf 7527082309176361648144) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886822541) (lf 8265105209906579554348) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908965) (lf 135249057988616) (lf 1908965) (lf 1908965))) (node (node (lf 117110136283283) (lf 878307490117713936) (lf 8560262136579375169606) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 7822230218754297856024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 107762542403652) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724904574675183108148) (lf 129751768203276) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 828746454143238280) (lf 878297595452440606) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 139649654702126) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 1044920335634071572) (lf 1827037) (lf 1827037)) (node (lf 140203706269886) (lf 891790800135438350) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 13355901063) (lf 3277113) (lf 11141120038) (lf 13355901063)) (node (lf 1044936279962452104) (lf 7526956208386795044880) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912455614661) (lf 783720904437121068) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693637) (lf 1044943975603830854) (lf 7315693637) (lf 7315693637))) (node (node (lf 87420906365067) (lf 3162467) (lf 8781623047872106397734) (lf 87420906365067)) (node (lf 16308953267) (lf 9371900831738748370960) (lf 16308953267) (lf 16308953267)) (node (lf 15101206733) (lf 7822320302841473335342) (lf 15101206733) (lf 15101206733)) (node (lf 1639370194860933196) (lf 936856483759947784) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 30238650327059) (lf 900827138058944536) (lf 1098997064925085784) (lf 30238650327059)) (node (lf 12416639157) (lf 7822338305145354944536) (lf 12416639157) (lf 12416639157)) (node (lf 119311441649815) (lf 1107970729612066824) (lf 119311441649815) (lf 119311441649815)) (node (lf 13798700558169410289718) (lf 828739301008605196) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10551960982613777399822) (lf 95668787241006) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 109964048269376) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 11007123492) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 107762072190996) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p33931 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd961b283bd06cd4ad6021812d2505490e1089242a55b084c95649278fba1cca409c213057a091c07e884b124e204a959c57f08c54ac6009800f03414abe00781a2a55b1a94034824888bb10c422e52ab84e6129405d432f80f61182195c32f076e0caa8eac08123a94aa60c986270b194a9e2be845ca54b177c951c4010fb906a60d48ffd037a42720d4c1bb038240120d2c1a900360692910c78b24414a861f2861124514a7e94f9005213a06c4823529fa53e3ff40dc8feaa53f06fc0d99042a53b050c0b3529b8a0a171c3225299876a1f7a94bc6a30d9d4a5614082cea5271a6c11f52918a7a17ca947c0c501c508361dd83b50c46083212fc3ff0806097a946c3fd06bd468616787bb23414a2e0688c18a51322244874223842200e414e8222a50f0e4c19352858cc619a43998740a507031407351bb83e246ec2f95281842e49fe360825e8c8f0e6405e46458c8e177c322527d868a24ec439c92d10e549ee1cc8418a4f30314072527783ea039293ac5190eb1247e498891ea4e70314087527184320a14015526f87ee1062936c01d0ce149ae214806d08b12486420891b92362482934c3bb078e0aaa933c2170d7a19c2932c24924c7468c3ff5261829615dc291525f80de04e292ec08f107b20f492dc931100149664848863924e218a92bc6cd048e49568d1890490bf24bc42f48a5914a24bc3ff48cd925a2332929c42f09364946024844e8eab19c43aa85f288230f8c208443f884e10fa927c03900823ce2926c83b249724bc45252498422088a923c07101694916406883e8ea31d442f95243861619ec01e8224a48319e423a86cea47f0dd4423892f10f548f67ac811d1f8d48ee3bb87c682d3050c0b45239896217e426352378326189c10740ed8c52101c3ef40e981d2004407651a987fe46a2914d2290c6548d631287970fb948ce0f683eb02f207f2918c1ed07de03ec0ff522f8dce13f43a3522d87f61e043ee47758eea1d9c338522b8c6a48a620a922791f223ec449420b83e2082a266c621242d132626485d3099948962fb85a30c5d488e302876b0f95485e1fd87dea40315bc211c7f71065108630387c882e31f1c3e4874f0d2219c20b5c16b002605c205ec423076a108205dc0bd001e02ea8f3c0530895473e40087ed801a1fb43f550918dea12e208ac07f0229423e3c087dd0bce1d62820c6350faa20b649a88f088cb24b441641158862161c35f8464810f1a342244085842e0d34134825c800b018409080052109002633d8222800b048402e80052081001e2189200800b0014090811900be016c02c8fbf20f2423c16b8006800b04840029086800f477c3618431022a067c232400588620484042808700be018402c9079042e1b0c902845f08ca47e484590890ab211fc34f9083000e473c004800520da130c292852b1ff64234848814300a21a54191823d02da485c0cc91e6a44310043ed45478a76151c2f951ff8d3e1b42004c009000247fa90fc2ff079148763b987b4a4370bdc1b048e1a40e21f23f8c7f111c216aa90cc143034d21fe48d887e88bf10c422f52178d8610c4090808700b601647df82d7240a47e4232908f2116121c2c3800720da09843db5215885e085402a802aa42714942d552118d261374224520f8906480a906d2090d9d20864988820a41736fc2f95209a40e241a450c69b00aa11320abc8ef1141001629680050002055a903c9311079117e2bf848708bd481624492038d6a47e2900c57f090e118a422c051064605b2003c69f0cf2001c00091cf0d9e034448782230feb1fd442251ff8cf21b3c8e6844082af16ac46f89311042055a8fec91b11c147ee218845ea3f310c423051f18d860b6a417c43123e11fee41c86350ff623f20b1c163105d47de38e82dea3eb13dc8cfc7f91069230e8cf88c2a3e7097c35e86c10fc147c63618460a3df1b0412e51ed842e097a8f5c143034122f645e8163926e23c20aec15d02c600aa8f4c28305bd479e84291df20f14796301854ea3c710c423251e188621b0c23251df842e1b0c12f489d913a2036493880ca3bb0f5c20f51cf8d3e473a8edc5cb0c6d2ce61cc839b1671476649b88bc9047246c4114913924e244a4a1c9271285475e498889aa3ab1b0c12e48d3926e234a3fcc7f91185214e49988528ffb1ff445e84fa91b723ec46d47f78fee235a8e9c8a111de210a8e8c6ed095d473e00480010cf210fc36791cd913624c448351cb83e207d408751c985060b6a8e3c3970831462e1c6918aa38b0e841a251c386d20f0c17151c18432086c1e451bf85060ac28dec3dd0e361f2a8d7c3e1235d46ee0a5820aa3730c544468869926621a28dbc433086a17ca8dac5110add46ce17b828307b20f228d8c2cf075e0d128d7c2f5068946b61c381e6a35705940f451a983e2064410551a78d2e113a8d2c83b234724bc42341138226006408a48ff9282104444ac7fb112921763fd885c8fd31fa447f8654a343466c3ea519f923a24f28cec2cf233724f442cc91d10b1215649b8854a333050c015519783e208328cac5170aa1464e4459191926e20ba8c7c93f106f23ec41b4935926e24d28c6c5d309f1462e1e98418a31310548c3c935126e222a8c2c60d0c6918e60f6861107ca07f231bc0b103d1173e31c85cf0c6d105e1b883e1082d460e37c83c70be5) (ReplayFast.packedGroup 6 0xda29a7c0490d1a11329a6d1a304854d2e1358073016d1b4e2e2844e8da31b4c32486d0a693188c10453478a96469a9a2c07523f524de03a8936a68718a4107533f9c6617ca8e1c3fd23854cde97c8679007e241c8eb8440a6270194989530b8d4a091a97cc6790d994b9e35d8462a59f4b3c96d52c38f721d3c3db52bb8d26113295cc623232d495e2f38550a4a71af412d51f38cf24a5a411c6750d950036411800ca35f1b0c23149378d6a118a3a8d1b70ea1204e0328812926711cc95c49318d4a495a497c6750d9924b624c925290bf01b442f491d842e47ca481c42f267d23ee237930a91f3016c98948ef80be4b5a325c0690c9523b621792c291d701b497348e988524aea473c06d25f10026108800883f307b40fc41ff83da07fa110c2110441089e1088226843f084410f422584220892221c427088523961b691ae840307b410041fd83da07f20fdc1ed03f5090e109824288b310a422c42478426091a122c21304891f5e3dd87d68fa71eec3e947d18f761f423eac7bb0fa9225e23a93368283225c0a04879912e21e241cc8971071207644b881c910723ec44148d191f623e2462c8fb11a1222647d88c490cb222443248079112201a3f9c8ef0fe522ae47788aa901f23bc40740c3923a030a45cc91d117122c648e88b09037247440d48af925a22ba435c92d10d5207e499881e8fdf24cc3f748b5926622d2442c937110921be49b886e901724c440547e7925e1f9a32ac9030ca9177647685dc91c7239c2ee488791d21772442c8e30bb9220e47585dc903f23942ee43b3910e0eca404c88507651fbe44183b28283207c0a040c39012030a006c7ef00191f9e3f3800c8fe71fcc00653418d761172955c1dd25554b6e03692da865f10c4197425f842e097a949c2152525088e3408222a4c310d493052998c424a62927c03d249d48de0f89236a12310cc84852318c3648c28f3c42f23cd117e03f845ea42310bc9084087885e021a003c07f000d05360f9814c851b0864146425b842e096a12cc21704b112e621984b8847f085411f423d842a08f211cc215047108ee10a823a889710bc2254451885e1142231c43108c50c0e10d83028a4710d42914237842a08da104c1f10411083e0f8820e840f07c4103444d885e1132224c42f089147be03e91ee8b0f1afc2c3408580fa021291ac4012469477e04091de914310bc45051bd8c0e46f299fc4d908994cf61e183bf06c14cee015866504b54ce60c4802a856b1b0415a51cd88ea473215ac74f0f3109263528213264e0922157c2af07720ad2998c48523f14b0603a91e2924717741d9933111d51fae23a92c08ca7241c4828931125e1fac491800d0ca61dfa99bc03f25814cd603a93338d7647e2971c69325c546ce1fe91b2a66323ec443532f860a05b2996c4b709c90d1e1a383c8a4af084c15f9256a657069c994c02102211b2633b86c8a39b00fc92091cd25814106307904091af177446b856ea64f49543675325802204428f7c21706ba47ba970c21725c14a9e35f92a6a64714c4990c8f3119724cc465531f860a0562960c4270cf24b0298bc429262d1d463a885f30296148a8f0c08123c14a460a385f28a9315249484441884e110298ec21304914bc610986a525e14c6e08d808ea4ff01f410b835d24fd475610b91d4a63300c40de8090a62f157c22c52c984264b2298ac5dd11af235c49688e6a3ab0d348ea53138d4a4b5a988c679261f1a7c366530d8242023a985c677252d4b8636092e0a513201c94486cca6134a244035307a4b6024297fc1d725fd4c16931808aa56701fc9594587886201fc2c384629257180c2a849018d6a1186218807508c1209e206837680171a9c377877f124a24ac49888891202209c32a800b030d24464988910a4a7012434692530b8a02e2408c92f10214bbe14d867f09864bba981c84705dd4c060ec92ff808a02e296cc68d25b14bf63108642a5b3150c96c4881926e22041d952fb87f6107a96bc21325ad217e2af84290d5e217c97cc33525b54bde10b91d4a5eb1e441b24557839602e22a9c5530bc2155a979c7910b1d113e217844e90bf4b3c22c484790be211a412c92f1049192e325864925e30cd412452e3885e013c971425d915609743bf489b913614b449888df0b594bbe3778700a5db0c7c0b552b38d6a10c424692b2a5d71994333802aa5d30adc08852e788520cfc95d92db259f4b3c45552e588621a24027848325c7137c22643598f0219c21a9c35306b20f22494c9311202195212ec8ef1251025610b825c8127024c0008094a5c30d3c12e52df884e00d42205219839a486296cc42f25b1496e92d889aa5bb00d492852d980a64b6296dc2130d5e0922042c6b701094b6624c844ea4cb084c0da833524ca024a96bc2bd048d4b560258168a5a72414366490f880e18a4105484f921e213a956c335061e48fc95652d1801e007c34b8541089d4b3e477884ca59b17a427052cb8d721e642bdc6690e6515de2bd85770be54b2615f8246a4a3109c341852b08811646218848524a1163e2c785e70b214b1e040882ea58b145c2c652c38e9e1a5c33852c18a5a110295fc6970a82494a8d3c42f234d4af619f92ac921f222448786ca9edf00cc0178f6ea5771ab42b48458a5734a5c030890d256f0244402c8ef10090d9e0e980710171)) (q (ReplayFast.packedGroup 6 0xc4a8f5c34d00fa47aa100c1850fae463c10051f781de47daa66d45f059d532e1c7841c84731a5411c54c98f161f72a2fc83710b523162fe945e90db1c442104867862a219c4368881118a176429a54c787ae4beaa62c60507ae51b245dc8951175530e3969220a98302ac1ce86e904fd52fe25884caa97b172432254bb8c3e190aa5cc50b0c851c1e38787070ce152de1f387d28a031404a2854b5927e234431740d981ba0362a4fc3dd293d52ce2e49496a96321441b240d981b200aaa57c5e909c952b6349844ea9571de40b98364a953038409e54a789621312a52c1650aa1528e3108640a94321cc419549f8c02522a12cc6bd04b1527649a87d4a9370fec310841d0f3e1f72114c229064d526628b858aa92f142c32254958c0251baa49c4b109f152460b28328a91f01e4015548d873602f2a45c7130f9151661369458a9131c5407082b0a33f467c27c54878c4646a2a42c3f5070a1072a41c3d728d551962019464a9030fcc3e9918f03fd51fe35f845ca8fb18642589478a8f71c8c3ea54798faa230c27c547781f613e2a3ac38f017951ce46988b2a8e31db43e34883910624faa37c61f0b6e1902a36c76b0f8d51ae1fb841ea8d3186422a877d0b3214442b554678efa1f4aa2fc61f28bd4f669ec84c4a8c716f4a315465820e4ae2a31c5fd0c8151861cb80bca8bf16bc320545d820e0b7aa2dc85d118d516602380b8a8af236c49f54558ef21f4aa29c6990471514625c85f2a89f0d34105544d8aa2512e2a692bb80a64aea0a3c051028d51261c280bca88f05cc3bc8362a88b092c16c54438d1e08e2a20c07f23f50e0e1fa8382a87f034407882e703fe50f6093943b903620d2452c05f08e21abc04888a508b150e634393b8926f29dc07d8a7090131a3c023823a8967124449b433da79a0c34470433b80b6047c045429583764edc41e80928187084421488010ffe481c8d1924b24924b6c22c829505220cf419d818310121fb425980c2a33301dc8cc54378d5e091aa1ad3b902424972a19c805012550c603c93748a8b15144224147828e059aa17c03302424974a03542d81220014049542b859e216440454298d4a4cbaa13c08f100a243494b5425881a02f465254238c421f72a10c07b2665507e01a81c1260f4c1c928525b80624c6492d87ea8da71a3c02a86d298df14bc63746d389321b4a929d1d700be084c01a86790fda110421f84b30bf613e43fc8886a4831a6c249890290a301e492942c58d4a1b3a161c6a524810a8e33d80330d4a016c40087ff240e468c004822511f24c2c98e82f507a20b0c162888110a20a8aa0ec03108ee4e4aa0dc04d0475087e185821ea7e31a6c9f854198d0a0c440459417907a08929ebc05127ad13a634384e8a82b04ec074541387921d4e3a9830286f310341bc54118d3601548d9540f80fa0d3404a540d80a21a64191823ca81723542b55409809e112aa03c67b2771501634d805508a1500e9ae8092a8034d7404753ff8d4611cc01993fd8cf64fba9fdc6f705194fe601a8090a6bb20149ae520d8cf61a7c90693b8a61f19ec987531b805e016c98d53f782860c6c0b653f584c247529f9c57f090246ba9f8c055089d4fbe944808e8aeb15e42ba85f2a7db201448691fea7d7070404953e988fe240a9f3c67927bd4f96343843f249212ec1479282a7c71a3424a8902a7c301549c6534780a64d1a481c04f12054f7e220843f27bb17ec28893db89964f6645c8886a71b09949c652c98d564b229ebc26f0d1e4f5618d823ca7a7020490753d18d5623ba9e6c30d27994f3e03f9202a7871a1c21f46b58d6a4f0a9e3c6ab005e046c9e353cd8d0a08929e5c4b50df14f2617b836291c323841ba53918a5a4e429e3c2c7278b023c9318246a787122419753c180fa4e329dfc6c304b54ef699280b4a48f074c92353bb80de04b406292e8a77300e414b9248a76f00fc1858224a76b01a419a931ca76715fc9a253b1919a238a9d7c69904794eb690486d0a7574dfc48353a985ee0ff41b1525985de496436853a78bbe16329d2c3d9237d4e8e07084e2a74305948ca418d831a05329cfc2bd191d4e7603881d101714e6e138804700e64e329ccc68f04754cc63619330a72f0104343939306164e5645187f504494e4e2968440a7231a1c92491d308814e3e9068008a71b1adc34791b3812a096c11e91b304754e2e34d823c955305d43f34a7d95f229f40bd8aa8a7130b9453a53878092125c05b53858d3608ea3f8c4190abe1fc44544237808e08da9c1d243270319ec906537fa40e08929bec075092202da9bdd207120e1b2a9bcc049093a02da9bbc36b06ca0cd4650532f8cf61b3a274c04108820894292932e89c7138c2f184e8a6b3468c97492db00424d62974c6af00da468c9748246a6eb0b5c98bc6bd23d9494e16b9252883301ac98b4383870610629b9c63326e3207c479536f85fe49d29b6c28b0ce14dae2a58450913b19fc060803b0536035c44e843ea6d318043e143498692069a978c06925e1226e44d8896828b05141b45367a3ae4d9648386d0a6c7101c9b0c629232d4d7e482929691db1bc4476535d921a1b429add1d7120e49029acc331034d34a60af814c98df1a0c2204c5b98b631bc0bc8d2898b705f40bd8c5aa6af05f422c5355966a32ac0bd8c2ea6a719e44985351876a) (ReplayFast.packedGroup 6 0x37b43e7955d027e28bc51591cea3e30f1c1e081f503e2045c8f8832ea6eb13cc6da52ed9b7e37846fc88f9027e06bc7258187066247b274fce95262239b2003c05b00ba36ec0038daa9b9739b4aaf8e66905f20bc13c434f8a82112218fce051ad60c7ca9d8dcb1c9a4bb41a78e9f26ea4fb692c9070a6eb1b1c2f885eb0bca17bc99f942f241a017c02d805d1d02390c6db8df110a24dd49d6c34d04fd4d9673392591c613a7e72681f303ea4854735802f2a5a39da1a7c31f1b963a14a9d8e05063e35ac6e592ed1c9a4d946ff8dcb2a7638146b5831f25da4eb4726843103e607d410a9215005601441a78e711bae47fc017890d100a3a7a1a7c431005e0d3c486880527da3a7ea16955d035a55cc6f9434fa6224be434e86a1069e3a7a9d6ce4d26ba4eb29f6c1f303ea085401580511bb54eb6017942d2636023c0d6805f00ba55cc6f495511b554d960178297280e50bc41f884300b60174431880505de50b415b81ad2ae654f46d552ed9c9a366c97693651b1600cc9ae9529011e06b402e9366a6cb4bb421881f303ea085434a92150056364c01680511b064d94a94955d035a4d9eab98d84a6cb200440291d7121a31bc98892f91b4a368c35086a50de2369c6c6874f24cd4bb60f981f51b2a4a743518061242a364c01a952a9c9b04846cb4dcb9ad638146e58e4d02423622726d53b0e6e38142f885eb0bca17bc726929d25da4cfc9068e80a5db00bc0309259011e4fb471c529d9b16365492cc06127fd3936a9d873703e607d490a8e4d1b26368c6ca803526220184aa24e4d83ea07cc90a92591ce23a043518e4ca4b307d40f992150d3e3834726c02f25f22434402808f00c238426e5c31f1c2e54ec39b8e05090e372a6fdc11f024236026e5c1f1078e0f040fa91f90d860b6c08b953f17a935c609e91ca8afb01b4498434f8afa478a18fce0503e607d418f8d711ac635cc90a834f1ad935c67028d711b261b44090802f120e24349038805280e50b40478e31038206dc030805f1cbe37b473393f51c8135c670281f303ea48546b88d8b0cf600cc3688907121a481c40282252a520c140d681b7037a36146c18d7d80a64a726b8c34f024207d40f9921526ba00bc0f981f1285a023c0d681c1036e017c7178de72a9238aa1a7d3ad280d0c7e18f8e048647018422c431fa6ba0d3c1919367006a19e421b8897088249442928e09063e0484a16808f035a35c402f8e4d25da372a6b8c31f0242023c030942d036e06b40f981f5042e35c41308d7d1bb2015cabd4d7d83e235f218fcd831b4a0c7c0b581ad039a024402e8d849ae307c4090942d011e06b40db80611ae235f68f5816b063e37ea6b8cdd923aa37021a7c3231ac635c46be869d0d3e1a843528d7b1afe35bc1a792e123da50c413082b71aca35b408e829724b135f601d867903e61b3c8e689071ace475c903844124a250e42928d7d1ada0c7c028816e864719e40f993650d9e4734483890d23ae481c40295791ac6359c01d9439088249446b685251afa0144191816ea6cb4d9435286a303e607d48eb9207112e1b4448688052af2358c6ba8d6f1ace50e410b8d6d00a255ee218802aaaf300d40e0942d2a5155de3789266aaeb1a4cab6557383e607c42bf81a2aae319e433d8e4f00aa38b2ab7c693092655b626b844caad70184ab4c1c101214bae0f981f525d5559e6d984f31cb955962798db2aac71ceca9d5561907a022aaaad5550445557e2439332aabb01740d7808aaab7030408e80d6aab338442358e1aaaaf119c368542780c219d42399426aaab210c402942caaa739dc2388e84aaa307d40f882d7022d2276261889caa9f245c0ab843eaa9b481c43052b1869a4ac2aa5c1f303e206b40dd81af1c5e379caa4c34d0341551e3089500aa8b4c24047552f83ea07c4a9755438582047417755418d6e096aa9fd53f05820af4725553f8be217ac2f285ef1b620afc905553d83ea07c408b553b877617943e4553983ea07c408b91cb056e04649e25537a4c6023aa9ac3e5082554ce32686caaa6304c48e5552f82620432a96c0610d4654ae33c93eeaa5307d40f88093067604640878d80a47718141ed923aa8231b0c0409410aa4f092c1c3827c872305941c881e4aa4b0e7437481e500a209faa91c7050e1a19c2a90c6930d221532a8fc6270f22067c2c6551d8dce1e3422d872b049e1b12a8dc873111d546610c821705b1545e19194f0aa2b0a2416f55138bf252faa88c70b0e0619c28d0c28101ea4682a87c3ff0c4e067c105550d8c16183c6a2550b87fe064410355098c4e064c10455078ff22362a82c6270326082a8d0c2e707e21c8c8d0550387fe067410344e78e22139a40ec81d11f954060ff94ff82c618ca8acc60f0c2231aa788d1451e2211b48ac54fd84960b72a7dc6f3097153e62db9496a9ef14442cd8534a9eb16f432254f3815604f2a78c699047d53be20282e18f1218943ee42dd85c20efc16e54ed8e221382a75c511110953a61258364a9c31cb4a7054e78bf64f6aa72c24b29c74cf416d54e1880a1f7aa6fc93b0fa5537630087c8a33b1c8c8ce87d6a9370f5c300949b0f8d536e02280b687070f5c1c154d987361072a6bc3d70f91080630e83f30efa0802a6ac3f30c3a1f52a69c3fb0839534634a823aa8b70b3ca2d84f8a99f0fdc8c542918522))) (q (q (ReplayFast.packedGroup 6 0x10bc71a847b042e17c40f985eb0bca17bc0fa805324ba00ac99f807d0d46379c0db855f083222a48fe9213295a114426b84acaa7b39d499f553b839602caa98c695055208eaa97c4db24ed54b609680a8aa5707d405492770e2a038aa94c00f008602a2a8bc1bd12654ffe0bf87fea77f0af40da83350676498c121434f8d2e0d3a9c0c04f09b249da9bac3c7077607d407280e9009a0ab29b3c133008602da92ec1f303ea085c040802a8ca31a1c020925d249105fe10988112346091c12180fd0ca205fc3f35309a5d647e2982c61d03fd4c0e0078116a5c32184a958e6a9d2b3a046fc8e4b0fd63a52953d19308254a7609e8112a48b1424089520d9cb611cc72951f388f211ec73651cf81024efa7b7c88d081d37d62d0817b1be93a2e3d587c69ce707c454e83c707820b7c55780fb1b7138f694e8d9e85df501caa682ee9c5f4c244974d6981f630a26b3c2bf26064b220acc33519150036006815894531e242c4484788e2217a3f5c1b70abe229206ac0a91c0a362408e81211b5a01bc6b540a9815203547098e051b12047451440a9aa7603547098e630fd6211c05780a91c0a0f1c0f983bb03ea35a401582150556359c4a94d699c260354423953b1cc61fac057894c948b29141758a1c945354c46d648479c2654ec1dd83c701aa211c02382ab0e6e398c3f58e050782362470f8d6905be0b6c8f8826b1d1a28a26b4c0471bfe0a5ca978dad023a0b046b44a299c3636246ff920d1c3d286e5148a1b08d611d473d4a299cce39bc2378e6c94373a2c73f4847aa76384c39d8d8903ea07cc739802b086254ec06a8e131cc61fac70283bb0782211c39b8a2904ce098c20d8a1b078a35fc14b8e371c5e38f4235840d1489286e6ea8a1a9ceb38e42798dae94530f1c1e082db2a5e54fc4ce48479b1207d40f98e73005610c4a9d80d51c26398c3f58e05078e0eec1e0828f0556098c51488471cce1cdc16d8e712a5e4dd2514c737086239fc1e383c105b63a64a9784f31b79211e21883c707821cdc16d952f2a7e28a42358e431b6e3a0498988472a8539cea9d80d51c2638141e383c1042e1cdc16d952f2a7e2662731c6930092125cab647eb931a0eec1e380d51cc6011c1558045005a39d47398e131c0a3dbc6c48e0d1b8a0a5ca03883f1086218c0ab87eb1c2e12846429559266647c470f95431b593dbe0238dfe9cc707cc0fa8e629d1b55647064e8b88d23a4a73ace1b1ce7558c7094e63932200aa726c46b23e538269c094069bbb367c14b8e36878b0f146c94dd59c5210347044d679ace36226bfc5f10bd617942f78d95052e4cfa6bacdbd057a39226b9ce2b057a36ba6b8ce2b262638da6b4cabd014a31fa6b3c2971bfd358e1e383c11acd0f1614b8e3081ab0f1c1e081f503e235a46bf8e771baa3a2406a82db022e13cc6dc40d59ad235dc6bf8e7700c237747028e4d1b2e035474383c703e60eec0fa82171ae20aac8388297078a09a47318d731aea00ac2178e6b08da358a6bac0611aea014c2368e6a9ae7398c6ed8d731bf7558410f43c5a0e20a5c73b821703e617ac2f781f513fa00ac1e2808525c2164c6f98e8d0ad2321a1e2d071052e39dc03083bb078a398c6ba95530f4e3a2c193830d190135d614b808f286a200434392071cd6087c6ba4d719ad2035474386b71baa0f1c1e0826504b635c416f4ddd83e607d451792151ac93756a9d80d51ad21cd47434d7f81aa35fc70d4dcb8ec21f1a6c1c7610eb135fe37392029af737740e08dd49af3023c93192c89aeb014c6ed4d739bb606ec7314d6f80be4c149644d6d826a2aba6b4c0d52ac6386a0edc1f300a20c6c0ed8166869f124c1a74d6785b654f26b2c02f006a364a6b1c68728692aa692280d6945f00cc0178d8a94570144a8b49558ab20c8a18fc96d0b2e25a206ad53b01aa1cdc18f445f88ce4ccc22f847b08f211cc6e5445f9aea11ac6b9431f9aee0eec1e381f503e60c7c4309215055603542338e0503e211ec2398e4d1d0a365c7b790711cee084414b940728424b9c41d8843026e36e42bf880512aa2a7c060805b1be62aa419d40d5863e07cc0fa80d508be4854430cd7708f239aa22fc0d5063e38146bb81f303ea11ec23c84731c9a39ac7428d971ede3a248388e77085e0a5ca03883f1086218c40282ef057e391410b93f3005637cc029955d1bb5035618f84671c0a54ec22f8a2b08f611e423980d51b36362c6c98d9500661a4c26b92bb089247c46c185411bf636046d2805b283206b40d7936681ab194c70f91f1145e035471a88611b7528be71888611b6903568f8956f00a603546e48da910c30a5ca03954d2a8503561e383c123e20b7c36380d5052e36bc417c2c1105e2e9a06ac121005e21844059207280e36bc06080d490c30484017880110c25574aa182ef1b564fcca9f46538be217ac2f285ef267e194c7404a2b88be38146b18d7b1ada194e34f867b26f6501a22fc31f08ce07cc0fa92151456358c6bd8d730d3e11ac23a8d751af247c46b281f503e60854218802b00a2359c06092151ae600ec33c8427254e117c8fd91f91afe35a42ac86c300c604fc6b786cb067e194a515c1f503e6485410a84671c0a0f1c2f583c108f611e42398e6d1b2639c4733802f024210c401580511bae47c416f8db50182016c16087df1cea10c4953845f1ce6) (ReplayFast.packedGroup 6 0x28163518d5d019a38740f5804f009a393c7168e5709b603a414780091076210c925815708b213bc27593e691db046470e85f10bd617942f7811f11da28149058e892a5e003c8e54a058d463874502818124ee03a4016804f009a0a3c718867b271d28163518061019a07ac0f88035262219e4483890523ae492c21f8459097613bc275927727ce003c9398d5891db38747408e7709b654bc9c080e9005a0134733828f1c664c44904800882ff03f40f981f102fe085c50288ed1d021a7c6b093110cf2241c48691d7100a110404780930a4a016402e81ad1be206841a68e6103764b546ec4d619c3a07cc0fa8e67085e013c015865300b24ff2476c0cd1c3a07ac0fa80610d46023c40087ff100a475c903924b121a11646b48d611af235b473888ed09be002414780ea9adb184c33c8d6d087d35e66b08613019a07ac027804d1ce238e433c93c31adb12c49ef4d699c3a13cc988925911d6013c026936491d706040fa88eb01ca03ac0978a2f855241c2502c2171c3a07cc0fa802d006a00cc476865309e623ac03c802b085e4d9415480eb09b639aa329c5f10bd617942f781f5267e194c73348ed83ea39c43298e3891d707d46da86531b5d20460168810830704bc8e5417f81fa0f1c1e082db02fe394c72e84f3030636ca408c0350066393c716865389be0aa4075418383e2395c097811282ff05fc07e8e1f00be38740fa92c91262359c4268679051e2014047802d01d6060626d84df1cd505fe07e8e1d03ea390c92c8e2b0552013407584db1c8903f670e80a901aa003c02c817f01fa01e403b81810ca620440c18d8d1c8637a401786a3011e39143ff88052496243420c8d752ade391a0c1c0a901fa01e40c08e1d02fe194c408807700b203543528183005e363c6ca8d8511da368c2be92650cee36443cf8da483071a94054807700b2003c06a8e1d011e1ffc40291a3121a4c2c0c182bf1ca637ac3f58e571cb255bc97c8e4e830702a402c86a501aa023c3ff91a3263a492c40083c7078201e416d807701de003c0418e1d03d607c47408df91ac23a5421484590c2615940c18113027a55bc9298e70902302a402c80d51cb6367c7248e99005e35e2329c0a9001e194c4088d6d1cfd204623988108303387437880a901fa01dc03c817f00b2003c06a873711d6281473b8181056e3774054805902fe03f403c80771cee28bc6cf8d8d11da1a8c985874f2346369448286c8945f02a402c80d5005e023c3ff91a3015203f403c80591c364c2c7004a05815203f403c817f003a007c0418e1d0ce21a4c34a84a90ca609e45d748eb9c3a1cdc35c8e771c3a23b40178a051ada39246fb88eb1d392816239940091db367c6c28d8d1b4e11cc475418181fa387439b808303e24a7207ec17f01fa060473f8db71b2a3874408935d2635204673b846708f2554c733418183023874408802f1b0213cc6d187371b2d2046054847300b20354a0047e78cf210fa129c6af11dd06066de95451c3903f60bf80a900b2035470e83c7078207c49348a2f0ca6023c40087ff240e492c476842904a60adc16c825500fa093407e8e5b1c6e367c6de8df7042250d414b80c10fda1924614818108b103f621480d501520164517808f0ffe204492586a308b235a46d78d8b1bce030407e8181030a28143f34d6981aa4962476ce7f1ca635fc0048e3284a735a406a825311da496473a48ed9c3a1cdc9f642538152020c13c825300fa035402c8a2f1c3a05fc329808f0ffe492c4009207003a396c71b8d9f1b7a37dca1c943509e623a473786851d323a744768e9a8ca702a4007920d0ca637762398d6d9bba3a1a329ce7f1b2a39dc39b86529ad349a40bf80a9001e38740f88e132a9a0f146b68ddd1afe36dc6b48c7e9bbb11cc238846d1d2655bc7374d6d81aa05fcaa685f10bd6020c2f285ef1ada54f41e292690152016406a81f11c7a50bc14b8d691b790f16ab38e52858f1cdc70e417f9c26020c054808102fe09e41e0807b078e0b6402c800f1c3a1cdc35582c71c9238ac71f8d8d078a3902355c47f2ae90b1e0548059058e397474c8e391b4639c41e2c479285d0b1e51792690152016406a86ab109a201404793ff058e31fc6df83c508f237726dfce5b08f2393a355c6ab2592091c0edc2c71b6505fe054807b010201fc02c80d501063874739827d02fe1cdc6b281db1cba393c71f8db31cb6363c23c93c683b7076c6ef8dbf1b7a36c49a98db49bbf55643ff8805234624346ba88f927a23a626bace491c964c447204d6588fe554a0edce1d08ce554c6b293ff1aea11e48f98e411bda076c47c8dd7109a2014aae4d75a7fe35946cf8df71c9235d473780c108ee377a9ffcdbd08f236d20bfc0a9010201ec03f8059001e035472b93ff1b72119c0418e1d1d0e218423d8df31b2e3914a568e85005e030415e854302fe376c3ff955c9bbf05fc74987ff03b655746ef53ff80b2020403f807b1b7237cc6cb8e452ab200bc06082bd27fd556698d8d889ce702a403d80d50106556472d9561026e553473955619b1e02a403d8db3010238fc02c8e1d2ac24f1caa68e5caac3119c23c95531c9d556605483c100f60f1c04082d901aa020caa6953f1ad9554e26b88a0aa9b387439b8e12aa93391415e8db8aa8b13cc74c87371d0d54c639b8e56a4270134a9848a98d26)) (q (ReplayFast.packedGroup 6 0x54fc2f88ad115ae11546bf418383ea038c1479277097639ac3438182858f3874a9482c68ca31a1c020882e854719441518075091e54a49844653816a02dc0ee82768547001c6b58e132a52194c1518e1d078e0f04731854b03d602a4039806f05b223b44758e0491db01bc6d648eb80e63a34700939f057a0264568486183ea0aa407141838082060a417cc6f06224e52408d5491cad194e32884a11c2519460038d6a8be303541e383bb157a2abc13882aa8a9704cca97445f80821a1c92443c59ca63974037956485471b5470e87350e76001c15180a9078a117c16380431aed0f166b183c51ac60f1c1e082db015207cc1dd81f51aee54fc021841f0a9609cc6ea8a25144e00aa2a5c1f303ea27fc500802a88bf35dc05483c7078204b413582df04b50a8e70e87350e76001c00782a3058e117c0398d7688bf395c1e383c105b635dc037953f07760f0404c841f0f5a375464642c783ea038c38a80e48547387439a83c10e76001c1e38d6b00de01cc16c925f1d1207c40898db909e639da0f5c1192a5e03520edc01f24d9060e21f91d32491060624a957482ff03f40dd92b71085001e70e80070e76384a07ec687276d0376545815314dd001e0418e1d078e0f0407e800708ce4b8c6df8e1b08e611e443081811cce0374007804d08be39c48f882df105e36d206ec4311c3a07d492e952f01d63904097828f05521a946da8e3111de00cc8d28008800f386c07e80831c3a07d406e8431000e00b401a8033006249740c0817f01d60a8c517400781ba03f470e8007030607ac0ed8e1d0862497402787371cd507ae07e80dd000e060c21881eb24ba013c025804d1c9e194c08c811f239636d20f5c0fd01ba001c0c18e1d03e607d40f59215054641c47448e571c8a19ec2f841eb9c82152c02f8e4f1b6a047c0f5808e85471a4c9f441eb9c9e54fc40841839c3a060406681eb03ea003c02c808100f603ac93b82c7055204643558e31011e357c72082a31b69001e06e80fd1c3a07d421b80070306003c02c807b058e136c39b952f01d6046414782a9011e19447168d7310210b1e72b88eb1c89060e0038e1d0306076e39b8e4500be076c35282c72a7223ae6dc811f2a6e23e20edd5311c39060e0038679086e037421880fd01060f1c1e082db030638fc72b8e5d00be23ac025804d1b9e09e492d8e59090e47c40ed8c8e91d7387426d81f303ea54bc01580eb0232085414786511c59060e2a5953f0306016c40888a9823e023a408c7ff100a468c486930b1ae9060e6d881830be3017c498454b810603bc8e58183023204bc34f8e4500be4b82003c0dd086203f4040925d0096204408c8e05023e001c8e58da8800f22a408c843124ba013436180810cf2047c0c185f10d3e241c4869337240e2014296854b0122472c00348a988624974026804b0102554445488eb1cae047c6dc48eb8232387426d955f01d20a3c475805b023e496c72c48eb9b5e4e446dd48a99b9e047c6d4481181fa0374218925d009a012c33c8e1d102222a46ed93110e6e3782454c0dd0862497407e804b009a19e440880810106387445488010ffe475c90391a3104a2814220889711d65544163907100120a3ca0a48eb810210c492e804d0cf2152c0258083078e0f0447582df239e477c13f8387069a23b472b8e59090e2c42476c6c3000e020421b93111d3e3a2497684870ab246ba475c0ef0be122a6218925d0096013433c88110d860204047809300b606f400395510be34c440c1400780b6001c6dc41838be217ac2f285ef2416060c7444811801e07c4483890d23ae481c4028441011e024c02e81ad0a96370495895731af5152e2a5954a8ca707c47188dd70cf639c434f86cd120e243490388052486024caae8e5f035a4ac46f6454b82a6089214ac679058905fe7188dd70d2a484c154823f063609f206ec0fd1c3a05fc40880dd005a00d401980310ca6020c70e81f5030223ac07582a920e238c46e4869308a255bc2a58e35115238ec6b8925511f5037670e81f501ba0a5408c80e52a5e038c502828f0552228c6ae9070852b037470e829500c2023c40091d711da281625d8a0491db01840478801240e38740fa80eb051e0aa4004873720e10a5670e81f51cee136ca97812f01d636dc14782a900b638cc047883d0011037670e800f0096037414a84bb01be23b48eb8a058fce060206ec04d0096003c14780dd11da481c0048dfe91db23b40f981f11002229c0478091023e06b470886a308b215648e581a31b5206bc6d548ed83ea07c4030805f00b6390c6db82d702190a56026804b009e03340f880e9023223b4400808f0126018402f805d035a399c6ec8e331c8637c433c829525623982476d36523ae19e44768dd91c660a5463788971cc23a0c3d58e7a91db19e421381eb00c21a8c04787ff249611646b687bd0f7e356c10887e8902338740fa8e5300c22814408808f10022014903890d1ab223b40759571252d356670e828f05520024716481183ea2042502c0611c3a07d408c8a05005a00d407284df1c9d281608c8e1d140a35626aec7f50011281608c86a31aba03340f5804f009a55c47278e2d140a03a414780091076210c925815708b210fc258861327cd281670e88ed89b6395a0bfc0fd1c3a05fc08c88ed1ca639740308d59005a28126acd52f1cad) (q (ReplayFast.packedGroup 6 0xb42909c3e106e2104a490c9210ebd24763148407123946c631480ed1436082c8cb871d0ef205cc07791b08fc31e5c3f04e3d8e1638f2906c6fb1259482e1ed886c87470e8c20747058e0a4f2a904c77302ca0caa900c6b90f313a6e2e58e9aa3ef1b9c25651f38e2624b28f8c771045a0caa8f5c715055d23ae076872511d5474e6f580f3287946ee8db8170a35f03cc79151a181de0b22820c0b10a1937a638e87791bd13a7e30c947a9d3b013c2a74e9b8dda1ee274ccde712813a5637487449d27206c448840e9d1b222c8c88dea9d130f946f54e879aea3a168c781fc9d0735d4a2381fc9d03100c91b4e7f8dd21cfa71dc21b1c7539eea6a91f7260939de2ef94ae9ceb0a1c1e44e0d8c3a3832739c18f267139c603780b69a0f340422a8d069cdf1dc419545739cda11542eb85729cdb115427b4e6b83d2078c03880b69ccf0fbc0ff4e4582163912730d0fb20ca0cd489b4e5f80f2044272ec0ef10c1396e8cb80c51bfd2226444889285670f6438782310565396603e825a9caf18a48d44e53a3261052727c44509c5392e6c285529c931bc4156491d923a01e49b04e318dda4e626fad191246137c650d878b1be9111e2238df0970f0f0c1dc83c71c612ca65c381851651391e1e183b9064d3916084802a9c87082c8dd81a69a5b2db4696817b18bd390617d87589c7f00c40dd89329c7b0c9c1948051047538ee17c802a9c731dc43d84e37a4620fbca664e359be2003c02491e3095932261758c889c670b6c71582de9c6347049b683c89c5b0f941f08c5e996f0ba41758cb69c5701e404a4e1d8dce1cfa70dd23d210d385e37387449c2710bc21884a69c1b03c40ff4e05850e19c2700d2a7246537fe105919700ee04426fcd193081d37de02784509beb18a42038a1b0416465c3c48077265537ce01081a699270ba46494df1895e4b042534ded888a13826f5c0f30c3607fa6f4c629080e1f82398c7310ce1379e44a84129bc303bc8cb4ddf907217726eec1850c2e07f26edc1650aa53766338878f04ae0d82114c2f704511e3e3c2878f0ce1375e16788551115375639f8dcf8e4e1cac3384dc987de50fa6e0c03d283136fe3dd90408fd311ac3f441f5894607d26dec05f277d24be352892e9b77017cab44db988e255aa6dbc0392aa936d613293c0913711d444d4a2f8c1628ba3dfc0810f7d060e34281829b670f5ca6c4db18c3246826d7c0312ab9227608e889c89cf181c2734dab8c3a52026d4c02f285908a61ec8228843f00f410f4349807e4e4a0a4c149069107be03292d6828307bc0a04da783624ab26bac61d1ae935b61f68d6c925b0f6c496454b80ea152a6d2c0412785368e03694369b2f0f5ca694d9588ee4b72637c03f18dd36460e691ea9b1f01fc9f948e980d623a26c6c3f92571137634a84dc878b1a5c1e24d8b886249726c2c055270936061eb94dc901309c44044d7f893a4d3a6bdc081235d35e602a92929aef0fe4a824d7587e61f4a6b9c1650eee0ca26b8c24b251935b630a94669ad718849514d698bfe13fc31f4d63879e0bac2074d618c3a464449a81fd06721f4a6afc7e30c1e18ca6aec1790c71356e39680ec9ab348040fe4af98c52101c3f0838b032252c4430400d818200dc0064ad78c2e05ec0fe4ad18b3e173a55ec63314fb20b43e94a2f8b2e46d2513c3fd2889286e31484070fb9177625885fb0bb928163b994a493ff06441ff835e925b1db43e2490187ae0fe4a6c48f985b60b7c062948e88431c6c21048ef880a1cb43ed48ed8c361f743ec83df0e3a467c0ff43598f0e0d62475c4070c5203b43ee872906b121862039342905f0ebc1f0840f06660b2226ec04d055208fa269c4d309ba17ca408c6912aed1fa601a867912661a8c33c9297006a241c48291d7249611042cd83228f7f1b0c8f1862704bf097c10547bd8f7a1efc3f445f1806619ec49945ef80be4c2a2a5c48b26cd13a68eb920709d10f16029936a8783127448042c780e609ac49642a380821a1c22041f58a064d2a0f5c0710286072c0d3418386220892050d327048d027e19a8248812f01dc08b4007800e35ac04f809700de54b204bc2a31c3a025c0f580750142387415181831cda398c74241839c3a0a8c04f809703d601cc04c807100ea07d4731818283eb17ac2f782a30b160f041e382d91cee20446f9855f192107ae233952901524bac2a592e323f239dc73584691d09060e70680a19c2e11a47084097813e54a41518e1d012e02a42a58e12812f0f1c2f583c10bde07c403a809b00e601c404c809705b2162c6479355058d027e70e95292a5607d42339529054638742f585ef00ea01cc050809f00de01c42c583c501aa07ac93b886109be060c83843c587820f1c16c81f1155e29cc54e8ab902f60b1e4178dea83eb0a8c70e83c70bd60f042f782c70152035403a807300de01c416c858b03ea0f144758e531bd639642f8855f15f123ae15182c7015203541e08073078e01bc16c83c503ea01d42f585ef00e2162c70e81f10be220bc55b809d14f920be6f482bd1b5517c650d8e6310210f1603a85eb0bde01c42c581f115a22abc56b8aa1013a37d453b41f5858e02a403a85eb0bde0a8c038858b078201cc1e3806f05b2035470e8735078a54fc0fa8271155d0f1603a83c483eb02a403a806f078201cc1e382d901aa) (ReplayFast.packedGroup 6 0x2ad2646c8d10c69320e61b8c4505ce2a9a55acc8d156a320a63fc2c1057a43fa619cc7f201d2a7ead28c3305d22a7aad2c2e505d62a82872d1251f0e0a7487255a38c220f94acec63502c607faaa3c0c50086039aa80c3ef2a8d441e0908d6e956b0b9c55a50138c220f94a804eef9dd23bbc0dd9012a01f56745574c7f85d60ba463f4ee9a20e3ba40de900eab430ba41758b3aab3f182c2b54df3803237caacec2e51559566e00d800f02dd5666055813a9ba318146e855518eb65542acbc2f52ac106560ca825506c956567468d629a5b094413e4b29965234b2ab1c3eb2ac505fe01a817eab27024441e9248a66f0e24125933d144d31e634a823e821b043499b4b2998f22ca28f8c39323e15646203925d05c2069a371c3e10dc5046e7a88ed102363efa9c9c0112725563e008800f021d0436010801b02191d568db8754ab1b086c013801d03460da2ac5c023021d562638c95878ed21f12ac2c2f5269f0fac9a7555d8c3203d4aae5583873a079aac0c1ed174155fe302854ca8f7062ca3d48ff91fe35b2abec185287d4efe1f693be9c1b0fc4706557b87aa5212abcc3fd05a1514ea2982390f890c561e68314aaeb01441555573879a0f3c65f555585fa5552ab8ce6304f155a63c19568aadb3bbc778846f1dd955ae3c1878d0e0d55a63c6952285730ae41a055678d7e1d52ab2c15329ed558e419887324a54cfe14082e7267d558614083d10fdd494e17a836f24a555763919492aab3195c34a93548af7198c2bd5555871235c2aa8c14f06293a1e1fe824b07e618746b88e8706c110861ee84209b970f746e54df986da37e29e0c023003a4f02a0dc3dd07911b8e1b6941a8db31b8c36c554d873a1ba413e554b8046007408652c58f124b1242bc36f06891756167945b10ae17543f755498e264ce43e255458dd24b5a9f3c3f327cd54fe17f8360a393092c1fe91c89d330f9c74c45218a421d6293ec3ed277e1df40be927caa7b3ea40908f12aa73008400980e4aa6f1c743e855318e3a524a9dfc615277d14de21c8536aa5f1dac8de552d82a6307a115c22b014e09faa95c215042e09daa94c5bb0f221edaa36c60528d95376088820ea38f0fe48e354d985fa0d8a962c5b32589534e1fc94cd87aa107aa64c7110f8552c62e281e4a7f70e241b044e7885e10cc9fd84e689a7134c2a647178c0e1c5aa33c27728ce09f29ffc76b27fd1c5e38b94af8ed21f0a3f0c4010fc152961db8362a8f31daca3c4dd18ed61f0a6e6cdcd1ba21fba0cfc3ff033d5286376827ca91f289c1e18d70a9030a041f182c90fde090417989fea8f70bf46b854798b8a1ee29c8c3e11ac50b5616a9390a8cf011ca7843af875e0c1c14f54478b2a0712a22c21d24d21ec2a1fc3ed0efa49f46b64af98f162be2951d50b03224a8c4ff543b87e637aa741c2fd079139ee347823c8ec70bfc1d4c76324e90b468c889351d060f0c73d42cd85a20ea416654378f22066497a91cf257150b63bc87b69c9f13f4727541b91ca546c207476f8ede1ee2a0cc3e1082539ee1f98e7a9bbb0fac6ee53ff8b8a1eca9e8c6b30f314e2e02a938aa69f061430b8345294207f2435c86b10654ce615882ad009a4eba8c1d18303b54a2e3b693ff07b647cc99c928b1ea24ffc8f9876d07b64ce49458f67269e4f441c98f53081a301a9ffc11927fd4d3e9a7941587ee50061ed94caa7ff47cc90580e88e630f3c150472f8e5e1cc29fec32900a20c9a9fdc025002e038a9f9c61d07e607f23e5c3db0eee18143e54d6187e63582982c3f326094fb62e584aea7cf104c8c9923ca7bf0f8420753d19912329a63cc17d02f231e29e3c71d01de0b722d8c5b10a2e479622291e49d333a643ea53c38432085c16d53c1821e54628fbc5cb23ed4efe3be87d6a76f145c2d8819d8c0611142a6419b833a066c015539fa73201f416c539985be0b6435e8094a72b0f6ca384e5b880e396a9c9c00f02214a2e9458bcaa723031c9fd4e5d82e639729c2d4570ad54e061e78414a6db464442a81f9059205cc120835ea6d720cc23281c4a4ab0ffc92a5361a6c2506c1924e838c3a0fcc8c889351d054d9620094c8a6c30c9434c8328a67f0fc407a87230c3212c4a2d43b38766383265bccb7267e33ea1d9c8370765467630c919ca6bb24fc3eb535584ee09fc03991eca6a750ec091534fa3e61db41ed811917ba2f2c17387c70c0e03a460c934381a23d4299cc60726714cfe17482e7199d4ce638887caa66f01dc0d0532b8b66465298dc627041d4c5e30991d911a6175e27c85d70add4c2e2e586e70f71067e313819f041d4c263748746a5f30fe48c552a3a5460d8a345c6910d161cf2976c7290fb54bae3928704a5c314446acc6171ab1049e07a8126a5bb1864a3c431987860c641564c939926329a743c77902e63a1a96bc7130e7d4b5628e87830eca3902960d07f066e429a95cc5bb0b1d3c1e2358f06a56f0bdc1af52b1841601dc8cb46d98db219c2956c04301694a8e360807904b53a1630b83f31ada06147425215862e0f228cdc3f10e46186490a919b0fad4a76376827aa52701c40d3526d80e60252934c27f04ee49960399280a4bf01cc98b482990de20a292ec78b143546d62cd91b4a4b7215443782cb0f9e0d0a90ac723242949563c8819f06c5494e0bc8344a47b1874919521581ea))))) (q (q (q (ReplayFast.packedGroup 6 0x161c9e9942120ca398487d83751fca017443d82bd26991d2678693d31dce161c76680690dbe1134779874909ae4b9439a87151d5254f478f94d11ace0a5c77147498dbe1d2439c8f128e933bcc77387431e3e4fa435a8503057e3aa475682dd023a2aba25ac467001a10bc227844d0a4a12ec25a84711e423c4c9f181810e723aa478e8ef31e3e0a6c33e86ef0e02245448c891b0fea4ee477182151cf608ec18283d90ebe0ac43a48e04896b003478c8e9700c245bc9f181810e72140c7d7917b224e45f414d8121155a359c27982af22023fa403c93e0801b003478c846d229d003623484711e09000e3d08003001a433c230c4692165076e8b784532bd5061e87390ec801b1acc23384612179000e36f84672bde1e8c217844f089a180c00188e1001a140c0ed818700ea57ccab48023017a20920edc5030c061b7c359871509ca1d0c15784b5042a2aca0c3c79b22d21b7c359844d001a140c227842f2bde20240c3830d0d0a3e8c01c86030a4a4f34420891b0ebe1d245019209017200740ed9523096a1392501ca031902548c14e9164801b1b7c22795ef0f364df49a59379017639c487c8fdf22d23e8c02c8071035a418419a800d1012281a006d5ef066a084c7d186df0f3606b48b4800d047a281e0c38039067900360d68525060a0f640b29491206e282409f800c91c3000c23386df089a4f8c47081871012038472548e188ce000c36f844d09be57bc3cd8a07051e03849be934b26f202ec87c916922ca01c40d6867d061a4184110833511c1281e233800327c6281c725d37d22b9281e36f844d2bde1e8c06d80bd217a209636f844d089e180c217879b0f4201d425980b90f224cac0ae8e4b140e282c1b68a02830f0f04874400380064f8c86340038f421b7c233844d00063ebc0c388250f4245ba559c3591cf64e9439948259cc607d439c912722f644048be829b00da359a0c3c1191ce23fa408e91268007119c36f844d089e1acc3d1879b0f42061c001811926964de405d8e71003a431c7318739099e035416e882502ca08f405e82af156a4252412c60312564cac2f385190eaa4f2c1e183bf06be1f7c3cc41878dbe113403893790a06431a001d5ef0f461acc55990650372157c001833124da3982001c79b0f461b7c55c906522ee57bc0358e9106ea21f443d920723462094473818721f6000c9cd93cd20e12ae6182823d226d2ace36f844d2bde07d439c85031ce22ae4559906909e63ee2559c55f15652ae688184f31fa52ace19a8ab90f222acaafac06f016957ce36f86b309ca51fc90184b50f06076a986c02f261957c602f808ea4d71abc93555ef8f46429aaa7c4c30076553c97755eda26211a489555eba29211a48ae55e98ebe193c9da55e7880e082a646cc8d296d57960be88e4a30317f42a685e70c7d454e8a99180a9b7566ca6d55e387da29f63078a7cabc3180c2a65137a0e245dc1869136abbf35ec3c892f6a2a745ec2959152883b0f4cadc841cabbb17f42a695db8bce1902873d0e908d2439aaecc3d70f8953de2fb860b29ee4c8431855d782f20fac87f51958bfa16bc8ca55d587364c2aa48c2f706fa52428afc5f7152a457cae9c7111ba157461eb886cab9f10143ed558981f6467aaa0c0792a813c26784847908e6442a74dc39d1d3536e60198db8a8f70f74ac44e9f870e51ea290c3f11d3d060e01e818286030c0429043c7878e001c37d83bb0561030e03680c2a6b301dc9ac53e580824f9247cd3c311f14dde0b99376aa4b029ca9255cd982e165c60a55cb87da33a2ae4c60f293b527431955c787ce0f8c1f08cf0ab8b06649794e4b82ca1dcc7259208ab8756b452c859714ad57062e585bb08c548261ca9208ab7f006400780eaab5b16742d18a62a677085c99d418d82b60632ad2c60f0c22182c63d550181e25402899c3e515ad399e0788e66a25b006400780e29e2b53fc31a411b8236569475581211e4537de26f8df69def56b47e34ef59dea11ac77b4f09a22211b488c4f01a25a11b48994eeda27a3bb2778c60f24553bb67808f091e293bae7788eeb08d63bb2adec5ed0bc61542646cc8d127d29f653e8634a93b527447855bb85ce334265cc2e905d632e2adcc3bd076a0c9aad8c2152b6156de2e584acab6b0f9c6df40c7818e0f22ad9d1df04f952c60b294b085f3146c17c515f8bf22a4a8a5c04f089d44f689e914b08da457aad8c21905593c262358f08a27b11cc23c913c9a0717e42fb8d3695a717e42fb8d02953b30b45698a9caad310c435f956908c5063628f818cab5f56bc5e082e9177556be17582e717a52bee2fc85f715f52bc6450844923ce1a5c1954ac5958a2bc26a0d193270134f661085a516352dce6a08b730b3e34f26a0c5a50b2e2dd257bc5a51a812b2e5658adb05ca2bdaad4c5f90bee3052843c3ef19e10c661ec8318957b183c55e4c299852421a270c60709c134a6385871108a1255e10a95a883f718443fd81fa92a734a44ab82e512a534a617582e9142d037e06f802a85f30be4694418d85f20632ad6d087023e3b62ad5c8cb0a6156a610b8274ab4f1a4c2244df78d2637daad2c11f023a3a92a7fc16303f943fe30894ff03f9403e0688b9a813f01a404f4c83953e320a67cc17b208d30a67ac81211db12b4e1758c28958b2b4c1728ac498670b9c67c4ab59866) (ReplayFast.packedGroup 6 0x250e33c847925bd247e967926a921310c4ab348e18d4a017c482890d2346492c40292db08b205f42d647bd8d4a1b222dfc4c3087d16b623c93f8889715fca2043818f1a1622108c48f2765075e35781ef234a117a050c3d70f8d019e39c80670a1613fc47040678702142c27f80e91d4a142c27f80e91ea21ce439b85050c5a4cd4108806700de112c2d680a11f623e847bd8f990cf21ef40eb40a181d216b4037844b0cea16fc7d18f7d1f361a8c03680a10d9a0adc48389050222475c9258011016a24243de8fae92130d2420c8f4303963d2a2dfc67501d216b4037844b0c5a16fc7a781d780de03a435286cd120e241448491d71286247c5018f931f3e0d2479d804503ae02d2501d24b0d4a01bc9748011016a07447ad84191e89247e0748f53081a1f922dfc67501d216b42df8f570f7b01bc35186cd120a4ba400887bc8b7f01bc07485bf1ed2011c3dec5c9016916b6037844b0b5a1ef47bb846b1ee91ef63398f570d4a19d4235884f0f79237e14c92488f7b1a940378da3056e044400880b5248e07747a493b51f1919ce339846b08de3e52339cf9308ea3e7a225c8a100921134225938711be02d434b85fd04ee075caed85508b5b3e84235846f1f32237c7d640678422141499a850b09fe03a47a8873700ce1ef448f8049089a16b43398fa11ef61a8c43e491f9eae11ac7aa45ad8cea4cd42d68f770d4a21f22d6c6a308d611bc2d68f549233006425c45ad8b5a3de443ec84f26251ef6794846b08de3c9c79585ad809216f422540678a1613fc074850500ce19ec2df82ed0b5a3cb22dfcf7b0b5b0a645e1406789fe14140338f7b1e5a3dc417688a10cf23e62033c67500ce3ddc79482ed80ca0bb2033cf230cea019c7a782ed857a0282108c505266a142c27f80e91ea21ce439b887d122a24641768f4d0d4610a407482110cf61b3448389051216475c92587bd23fa2f0c14c8da11e5a019c22c84ed09e216b4020844127ba36922d6c0730c5a16fc7cc8fad0092112c05a8525035a16b2176c9151f463e847948f6d05321b445618c85121203d413388631f1e1034176491980e6247c2ca846f08ea24647c9491f80e63d5c23585bf1f2a2466024844d270e1a5c13387b8922b01cc0238263016d16fe2df80491ea916fe03980b50b7e112c7aa48df809202d42df844a90fb01cca1882d70226521c9de43818a1613fc0748f510702142c27f80e90e721cdc282887d00c2237c48a8a911ebe3d3c33a80a105ce2f0a48ac4ff0a161ce4470c0e91eb9237e2398f5c90fb142c27f80e90e72141443e8f570d764ccc22e8019001e187c84888e11b3e24547d5847711be3e5a48ac63d0ae9238623c847b11c218f42d7844b1b2615d2470c61f1f2a366c46fc44b089a152434b919490fb142c27f80e90a0a2a4408f8f5728423c8a1c0c50b09fe03a428292c71eae13fc28580e91ea2141427f850b0e6e1ce40748f5d08e621f408f838117860bac1738f230a0a0b5c05e8cf287033d7c08f847317860e0413088511e450e06175829905ce3c94a1882d710a20e04679487d88e6496455b887d04c23dc4a13803500623dac7998601268e1f0a43ec473010609fc45080bd15de21f4a1380351f3610347c6487d9f6210347c8487b8fc652da050c6a50141212e30e83f124621c8c41ec83726b9209607995a2901b0f6c30094708feb101c8c5475f87f61f723a4c62307f2082a327c17924660dbc9b5464b806a19fc2204227807a1a1411345838532564a2c0c7f10abe193c2d5875f123e237a2abc071008a155a1bac83d2799076e19a837510f6076c8d1864a83b721f443d891f234657a2001c6e900050566327875e805b07bcaad880d1095003691f92da8007119c36f879b0d661e840018017001e00540068053009200b4aef825b012a16043c7873b0e720a2c9e586f92b7a021a016c7a12bde000c0068053009212d43cd87a300aa0cac027802d001e119c2c1873b0e720abc0ac81db0e923c8478e8ef3061a0a6464047498e9211c4030917f224e40f47d781211b811d2688d90f91f46441c8b34583896a0cac23385810b0e079489b8b2e8b033c4c8b7847122b912d625a8f19037e3b0225ac1c1037640f20edcee321da11c4874400d8006003c35984670f4200348fc818783b64572006c003001a010c233873b008e0abc3cd87a3008a0cac3d08553001e57bc0ac8187096a1604185830d207d160664b8c810532454a25ad127223611a488941598d6647e2006c6b308ce000c00787a1001a05648fc87f480071b7c35984670f42000c2c085830e721e6caf784b502b21fd435a87492bbe161c16e882522aa43d4889905b05820cd4645879128fd209623b80352202449c6de90668feb450423b91608e933fa423b8fda82b31ce4af78f0d0d6a3c7c7798ead0582161c766947f258e1e4477382dd02b1160e789916f08ee45222c0c7a10d661e6c36f95ef000612d4233844d0b063c648b0858720ce06d42c084d722dd160e23386df089a1e84359879b2bde000c25a87490382160426b84df0e6a4574890953d1f5245d49e9802f1ade43ea2c0c6df089e113430195ef0f461e6c3fa93e30e72140c2678581223645947d19167005e0a6c0908d6f21f247bc5568a73055e52c473d45818dbe1acca3f92030f0616042c191828feb457455c91210e86)) (q (ReplayFast.packedGroup 6 0x10e43188e691cca4dc27a1c431085e12c421c8e69110928a62dd8a289e5b22e447b4f2b8c525644af34f2988aa13d2793c59f1dea44ca63fc40518fd3c9691384129e4303447b344e7830e10842734f1f8bea39840c3871109ce0f743e44f1d8a1202b409d4f19880e0b8278ad1911bb93c2e77a92309e073c0c4c84f098052007c01286291ab6101cac894dc9e07191c4d74f018e5a53f2506c02514193bee0a9864e9deb058c3184edda94a52121e9c3d307f6532a756d23109625622730c5f91375376e3b985c51bb5287621c9112941b18a450e4435886210d42dd86271419392e1ee87130f8938de1ee948a830f140c303818683430b8420381a0949329247808efa895302bc25441a1886200a400f8435246a18943c481a10b25384e1728deb850203ec71b46ed8b961bb26efc71329ad31fe39682de941f0f4c5074a558c3607b42888ddf226529362039504895314242544a4b8eda0f6c1944a499dea11cc23c9128948b11b476e4a1f849653a43d0827a871b0e3405e4a1d9ab6101c6ff454f885e10d4302854e941f0fe4a6549e98dce1d1a001c431217a000c23590d4934f23cc45a94a68a5b433c859852d2019257e4d389d51ada271a2adc6090c1e18443058e608983183c43d4433a93e265a0c3c433085e53b2054c0a90dce061a054c6450c02061c05b8431003e10bc012873b0a1613fc054864112c6295470986090c3e188c2588a5b14b2043c4f587bb03da03cc1f98deb1f923f147e18fcd1062156c260881e8cbb09c411e45078c0210cc21a85068153007c00b92770151141e0f88c7e88c33d5c2798f60830f02dc0c38645293e1414285896309fe295400b802501ce28745229342830f02f43228431003e005c21781870956141c1cd83990165061e05b8399141d02de05b8ead08ce523400f80170c8e02e205bc1870cba02dc52685a31d82292205bc461030e292c0c384611c9619742378469143e3ab42338431003e005c2178435004a162c28580b7016a257c0c989e9021e03cc3748fd89c97187c525c455149528360c9858a88c328347258a1f08c202f2506ce4b030e1ba45064e4b885e10c4854865d08ea3c2a50fc65d143e392a532c39d01691186756827314c9061e32e81871e123c0c53284609e27425c20690829e073c4c7814a6588ce3ab400f92ff002e4e7405b865d086210bc3d487a30a16154c2c78a649e2711d42348f0b886242e2784c65d1d5a10c423082731e0611a423a90b89e0710c421790af08de42a2230cf030cba10c485e842f08c13c0e32e84311e0642642178469212d3c0e2068f029e0f446423a910a9e0710bc781846921053c0e2189084830f19740c38a1f886211a485a4187886210bc0c3865d1d5a3c0c7838a1f002e007c75684670cba10c4217939d25fe1ea43d1858f0aa619145324f079e0610bc1398a1f943e10348864f03886210bc89d846f2289287e218842f2bd9197632e86e9143d3bce14c845e98ff188c2f946738806541232ec0170cba19cc11e91f30475287e21790ad143e11ac8644a1f886242da4feca1f222d19ce21890b7085e19cc4fe8a1fa24611ac88749fd8ce627f488e8467002e007c75680b7085e4d9c39d8503055e3e1c8878a1f224927f62338673003e3ab488e93670e764392339c017003e3ab423380b70ce631fc39d873522da1c4c4fe9071052e3e9409684f31fc131fe2178a01a19211ac8564673803e3ab4233842f140231fc9b382af13fa10c42178ef308d619cc14d914c9de743ac14c91789403280439c90be943f130c50f4c7fa28611ac8b54a018e86005c00f8ead08ce02e405b8665086204c422a8a131452571450a809505ba280463f87231fcd3bae0bc817d13e93b9e89e847108f611dc89f4ee388d211bc7814ec18ed629ae21784352afd2996ad68a6b0b322992514c62514513ab62178ead1d8211c42348ed49d9b11d47854ec19d5a3b04218842f08ee42a2760c4311dad3ab6218842f215a42dc2368eda9d5310c421786e70b9602b42554e978b764aa246bc61107d63c52212c403232d002e07989ea800710c485e88d708ce109400f801708da11a486390cf1dc2000c3d387ad21c6438485386830e963a5c39c873b016e02e41b390dd21b204c40d6904d1fa2018c19c856900153a5e853827104d641dc83f92c100824b6c8d293cc9d2311e47834e059c0a431a514c431086a28a2730c431086a27d451489f88ddb10c421786ed016212aa725c42f215538a620394009c2718848db4e059c5218ec31e91b691af10bc85944438a5e110a340c4790cf2235a2c1c6810b051a8635091cc868f0d2c1a34da182a62eca6cfc07325fd364e02e8d929b37468c92593572639364e01981b50121362e31186409acf3c247754cf38eee52422dfc67f0b7d325e64b90450ac242ea64bc55f0aba412a46fc68111bd322e30080a0990301546c59410965f156408c935880e301c4a9d4aef857e17ba561c12100be4f1255cd35b24a116fe01d85be8fe31b9c70941b983721fc20f5c3310ab207aa46bc907120a24348eb924b100a235a55bc63111e24764aae48d78d4600d496f8911064610fc2888613096217ec46b4ab380c200c40dd8090955f13ac4424aad80a24f52539c4b126e12826040955e940f01946b3491180ba06d42d646ff92221bfa501c05127ed) (q (ReplayFast.packedGroup 6 0x114274494d80964f92466c895116f0db4a0c46d98006255c36c487b86e24f9a3e8c07304d64c02376d56111191a56351932e8ccb19fc0208299271d16be09992ac81bf047406f44e786e62542177c5170b5e153206fc29705dd036e00180db01bd10d68218ed3035e3ff2218cda1175100965b98024863f000c34a9576816f004c95740259a7e350c2cd8b76801733742d28b46800700944e6800b0005007e290918f2461005e1be93a88007000c01289cd1c3a005c4788025139a3c0c05b87e3003e259c31a40178862005c7818025139a02dc49a84c10ef2464421a863902e64ae43f180030b9633e418f90ce8007000c4da4435803e262a001c025139a3c0c05b87e3000510be1759380816f005c21a80b70b8a10ba21ac01714b61bb450a442f804a273453485f709ce298400f8967002e02dc2d185bb0c6229b421788f0803f007c7348016863f27042cb89c6803f007c7818025139a261400b8435004a27344dd831f1e0618d4478893513aa21ec3bc895f130606444a38990885f1444218842f087211547328f428a0f11547324433820e542a0c3c8cd116d02a630a87bb0a2217dc31788f1126a234c3e987d10ad60eac557401f803e005a012ca11002d007e0058a12802f005c00f89d71399007e0548187003e009428384330c761992219c601030e10cc218801f236e384470f91cb09e636b2332c10f0cc9005e00b89cd1c0a02a200bc94d0b2a25d42d280171381253678189df132e061c4a6499787ce29ac4cb82eb27023b0644988d10b9d29ae21995451321153e1ee8713244500a649a8520802f00a400b854f14d61ddc0b34ea9879a0dcc2094e198e46572252bc40328b90b4644a83fd2a6a0dac16847f18c4e10920c3c187139a1fc44ebc00b14ae275a3f8c0031c31061e70c80b708ce1804a5c863b0fe2007c00b86e90172061a730c6210fb1387667c831e9c3326d42198a6299f31704760466588661992539c629242d298e2848e1694b3183c31a4a578c8e2642520c81d0c6128a670e850c941b0fcc56b414982920f224f5c6e70f6d26ee307860b14d926be1eb927a876707b43dd83f3076526761fd87da93072754290899c8ccb199486184f31f8d25fe33f954e8cd70fc439180f525b9199621890b48867139c219866b0cca0f5ca3592fb0e6510ce21989ae92fb4c548da443392fa10cc5068a2913aa260c4e687bb0c02260c4e680a90b7a16dc285801f002e009432189bb0c46527c075813d01721ba43f8897e92fb10cc4be8983293e27324bfc9eb14b2295c52a897e941b260c506497d93062734310872d0a1602a4014801f002e00940758139022e101c4be4a299306284e4e68a118b9202a2506c9cd0b8e02a2219c025002e03944c189cd141a25344dd8983139a03442194a0d81523d6431e863b1b1246da4c1c71d09ce277c4c18e6113e226ba4fcc3f923b927d6055954c93e31f8cada49efa26a44ac235913093cb447c886846b2229278e30787d093bf002c4ea49d7935e26163f189d49307002c335866529061cca4bbcf0512ee3c32212c107084925f62e48f1e92ef11ac78d496d819a04da4b4c3e30829259e307861113f1258e083936292a344cc8c99534928f0e24a7447f1886210bc85590b508d643022e8c5d11ab1156e18590ec897b12f49b94003885e000c859431f8bee27020d0c4731dfd061e218842f216a42ac2368ed880173c0c0c3800b14520c7c30681a112da27d407983e503fe4644478855b0b2a171431885f714c5156e05b8a590dda284a18fc187141906860058a29030e007c012810f03420c7c233862d0862115485a84e70a190c7e18f85cb13690c7e76084e7136a398437681ed0c16156c18f896912ce3864318851114e5156e0798fc90b2e28420d0c18712a2009400f810f1e06002c51480290ab6068491081aa83433c0c0c38025003e043c4a8855b001610c40d087f1208a3ed427990488fe327947818187004a007c08789510ab6002c20584310fe2538447785df128e258c9ca89e306da42643cf839d1c962a7484249638abe115427989eb0b96432a4a3c4311f8a157c22a8fc90b9627aa3f8c9e50cca007c4ef91ed01ea3ef419a8fc1073a275a2adc72d12c506862188029003e005c01292210f160e2c396836513be4cec07a86ed1f8a11544f5400b830e3c0c014801f004a068478481a3021e002c2ad87f112a225dc4a3896393be03d44adc2e91f7d251e39688ef24421e944f283711dd6410a3f8cf09004a007c08781a10052068c21887f102f606144a3897d01e61e2c7e285691f9d1fc621890451f6a13cc07980fb20921cb44ad455b801616540c38f09004a007c087860d1e06068401481a3130a25b44fa80f307ca3ed40ff8eeb106a464452087f911e24884318871d2319002e78181a1030e3c24005855b1d8202dc014801f034600943f884fd021e258c4f889f513de17dc2cb85110962386470a93710c61258e4b189471306261407985971f91258e4b1859f19f1258e4b68a6301e616947e447f194b225fc52b89eb0bee3c9a005c0b7030e007c0128f09021e3f1c3f8800b12c5061e0c38029003e3cac7544f1fab22082a754c187034218347818f1f138e25d4793898a830f061c734c5c51d81061e7548a292b86061c7308431085e26d44e389c11376183422a85110962) (ReplayFast.packedGroup 6 0x5ec1848a390b36411a184c601002a009c3b5816714c10c1e3b5932a849318046c540e78c02039c6c589e081cf1804333801d004e19bc0fb946f294628ec0738a3d071628c43cc81ab0efa0614825412383560d6c39d87b681cf1804333801d28de28ec8f1909908aa4a6c51a40e38dd254aa059c7ef1edd003631292c48003046410b8015003a086c10a8023066202cc2488979001a1d6c073830706160d7c091832b01c6072c7a68f4f016a119c34286eb1eba1b44124890700024dfa091c49112f20c1c185821b042e02cc07380831432048c4ff8119002a007418480b48247048c08c93c08247278410d8a2113b20a041f782e702464db440a430b860e039c041800d0eb625e4059821507ea10041ff83fd2b7228cc51e89e113b2288450c82eb26a63832183c97909220c2407389790232085c00a801d0436008c05a89ff021e25e410d8217001a039c08c8015003a02d44ff83070432085c1fe82d8860f085408c954b060e03d407989da860f3f041868fba81cf25e44ab8490801b25e42488217042a0034374827a801b35c4059897913f6282c08c83b50cce085c00a801d004602d46c4800d06ca078c97a879b268e118c183886d01cd0c1e7a78f531eb63d5c7a28f5d1eaa11d442f400d9ae2046400a801d016a06b419880b312f2282c1ff83fd076a199c10d8215039606641928463142e0c1c7a98f311eae3d34185800c942f0464aa58217042a41ec8358fbd142e3fe26c4c217002a1e7492383649ae325e41848490942f0c2c4ec4a0b93f6085c4bc821b06c212443cd952a93f702cc08c80150046038c7b149d993c203c45104979871212464fd80b30432086c2488d8912f2282c1fa83d7079125e605984910b0f0bac7a8449182320c1e00a802301c509161f29594816702cc0688215060e25e2121c72d05b502ce4fd8389016604641218a17048a0ffc4ec954b01e23f02122c217016641ec10a906f13f6086c198836106be091441d92072346241c96d90990b0e119c3759429213d091601c924900121a1484f879b2145090e10a80b320de085c83d89fb04360cc415b83fd1ae20d841218849240e088c76790a084874b6c122824321321a940028587213e12447694ecf842e0864a95873505b502ce0598992936f02c494e40b3816608544bcc97920e60a5c8464979853a0a6c83643078e2226da059c307019a02cc767812118520dac10b82150e7609d483c906d211625e4044898a9d9f085476782971da102ce08c8015003a02d4059836b06131baca95430781a20dac10b89b7060e0c2495b83b3876a21b2184c98d043608541ed83250396255a183c36b042e086c4ff8987023208544cf8f5f076605cc0e581991386185c7b483610ef20c1c184878b13a10c264c381ed042e08643dd83f303fa20c441b893f0fae1c74ab089991e960b8a183c309060e3fda7b4c3b302e60f444c381ed02320f7c20083fd03fa2744aa5899910621eec07882810fde0c247d943b387a2261c1b58119042e086c10a835f251a1004aa5899913a203c41408fbb060e0eca7afc98d06d6255a7a5c01d2b15215e17a88569e931e1c3c089bb1ba13d0e1b695848fbf1c0c7a187df0bbe17a43e483b90df13d0e1da83bf0f92178c37c4f2b8eee4e8278fc24b24353c6e0688bcc9e1b0b7c4ea82d89dfb3b8c77e44a78ce229b435884a69e130b7c9e189de81cb006400780e49e0b1e4499b4f03a54e07f277fcddb11424822775c26324d9394e1f282e91ca6399a76cc61308aa13ea739c28b0e0939c60bd859f21fd39a617481269c8b100c0838206824b12c440d88b90ff2049426384f7010610dc22984aa9c770b942084e1f8bee058ea1d8163230904a640e81289c3b167c31947958c1629aa3c9c7950f2619c2708d2930026491a702c7e31d510a9e3f182a68a6b165c2888631264214d218fc3e71d510aae14191e905b246fc18f82aa9bb311542b64d7d8c421d7a2a6c5511afa15326eac7231b7d00a6014888a8d571beca6b42ef8c02187c31f8dd10ed64654177949900a61aaa6e7c3e526d607f26e5d58924610a9e1f38abc854b0a9415383c88eaf1acc3ab86709b5b0ce419a90f0866f414c19b904e9b431f1c2ef85e50fba47041ac40d78536035a025c0c50096000a6b5c47727d5350e330837f05ee198c32b89cc99f30f746e5947b0f921c243384b878f1635aa3b3c767102122a602d88a892a306bc4a84b7780f647ea557d31324c60cea536c6f10d7619c23edd46d1ba20edc1da908f0fb61ca44dd4a6b8bee18ca534c5110c1615b2530d4630b7a495a474c61129fe18c212ec8e90ad2097252dc12f2505000e0019198942b000c71d419b8006066a509c0031ce52846001956a8e5f000c39749df800639124ebc003170d23ae00188ea91f3000c47c435980060d624eac0032aed204600188108e0f000c38349cd800637624e3c0031b9d27060018dd48f1f000c3c7415d800605724ddc0032a2126d6001952281b3000c06c4997800649c24c8c00324cd1dd6001877482e3000c0b84671800619c2015c0030055262e352805f0cf600cc4c5931d132202441b793ab0589264633d928893171a944c2c67b264d260e31287890fb125d60988e7082b319dc0ac86c892cf01449c6465d808e19724afc43f29ce11024a8c03300ba0242274c1430396)))) (q (q (ReplayFast.packedGroup 6 0x436c86981eb8e724312061c02d21761ad47e783c127c6046c7b28297140e194a016c0c303d600b476f803308da11c486290b1219a4f8c96c8f65201604843d68edf214a06ec39c8d6f21b500b60f5846701861abc03682732162010423490c5219a00b495590a503de2124123d207279a1e9c86f41ef848e07bc9da82b71f9e412c0379325248d09ce86280c300da09ca0f5c0c300da366c76f90c503d642c4139ce6327c6435c7b28223123e20ea0f5c0c31b363b7c86284a3005a114c19281eb214a09cc0e880ba9b37431401980c31b3620ec721c8df1c2f1cec86b4d9b80da247e8d192c90ca71ce486d40c3a1a6194c35790c51c12030a329d0d30d5e0874120846708e611ac2378edf218a42c4866802d01860124329940700de20ec7e791a303dd030e869821d04823d94061846708e611ac2378edf21624334016804309b2039432940c39eca19ec357806d1c42389448f8edf006638348d182530bde3f3c15b812f018a044403b904b1b36030c0484e0d8cf64b4a48fc67b26be159e8d193bb26263f3a0ebc8df0e6a435a016c6af026604c47b28fcf052e00e40f7802d03ae212425d90b1240e35fc00490d283d707ac8058651272e437c3d390cc83d71abc03684e91092229c98e81eb24d50c9685d832504e64aac86685658b1e325c6554325a0961a1c7108e25214a239c19a8849123e475c90385650ace0a8c6d28ef327720c92038c6a31c9a4734482900b249601c46fac419209537b680584e9120d373e0de81b72016012c8254dc98f0a0bfc1b14dc58c0a1dac6e8870b0e061f1c3d783b70daa49d4338476f8dbe1dba29cc4ff0c891356226844f09aa133c29c85f2863b0c749d74dad806a11dc9834d9f88ee507a6c4c013001e069a155c3fd2a320aaa271d38b09c535ce1f28ea885570ff414182d904aa0f7415580d903e63a0a155c3dd07fa0a0c1e3921f05551f6e7a4876b0fb535c61fe83c305fe3c32248c603092129a62cb8a6899e716d479544e7879a139a221c03f08852aa62388ee294d7017c98648238d3e208a3e8c6111b9119be3c5866e8eaf017c964421b84361d5a183c605060d01c60228070894b12943e84a6187b633ca501c2671b3d275e0e68a02844f0c44113468f877e275a32ec68f0cb928f6245933494770b94a404a3987d246c251bc3ed24b520be9588e428ae7184c2b943a1874220ba4e6c3fd139928d612093768dc70f3437146898d1255621d7c3a1075d28ce3098e6c94630fc48ce4a2d807250d2502c5c51409288e1ca8d7294430fac9294a19871654a23c9c6250f261f7250bc3e5085d282eabc8ba693ff0fec17049fba41236146ed49f79e4a18ca3cdc21b042e1e6a4f0cdf511e125c61ee897093b703848f549d98432293a011c0232a69270e98282c129a900761c9801c937b00e4554924893630f3c4c9498785ea55f24bdc0692592436c95e90d092f30f946fc8ddc862b0db417a831492e31c4cad842438c1a48aa10cc2170432090a4abc3e70fc63bc24a9c3e707c628b24a4ca3f07d2289242fc38b286d090e20282428f3756341c5836086f70dec78f46ab8c425382011c88b232224d432f4015802a08540119077212a264c14b82991ece436407584db218d19be10b821b08024fea336c6112465199e172840e8cbf4c149e394d48bd705cc2b6455d8c0e53221c1c2170432100c1c145238b4a29aa231d47508c50cde291855d066e41422aec33f1b5a43ba291d1091b5a414a100c72301f60802280c6111ccd118e23183f707ea0fec1fc83df132627444cf89871346266417a81ed0f765584418948d247a25c2248c4fd1bd9118e10c821b07ae0f242f286ab000d0e0e08382d886bf140c09e430b8bfa528a184c77d269d06061f083e31445043e2828e1681cf1df442b402787ca0f9c4fb401d81ce17244b880e70b9216f42db810f003a005433780270a4605b4300818102a6267a0c0c66d00463714801863b0a01048e30b817b1b9d007607385c71362039c2e480270b7a171c00a801d016a043c33385b708c6197c227816d12e208544cf8153024640042368ffe82473ae475b8eb108d63af43d687a71d6a0c3475f410f81ce16f44de40e7821e25c4013801502ce039c3008309137a054c802859b06bd043e3008d8b0246086410d94a30c8217ac0c0830b07160e0c087849107fa52cc1e4895d07ba0002248ca4f0cda199c00e8023144a1ccc08b872301f63f5a087c18107ca039c1e686011b16048c185838b09220074a3786670c82478c30485eb0432086c011909d2132157c2ae904303fa42948c8835b111652cc1e4840f021e0f74a8c8952892318041afd46f13850c2e300946f13861804a378d8b2946199c3378799004e00740d591e3192e42dc8668569208d06063008d8b130d048e1b581232966180410c821b28de528c32085eb07920f740c08001129106063338015003a009c33781ab0f32078c9ff816e82470dac3008015003a009c1da946d0f9205bca4a86450246078a073c0e706d6180400a946f2946191451e830b1ba21dacaee81810f710c2e30086410c461914304830a864b17ec25893da86170c2c51d8a390a2227841f981ed0f760054013816f03c605cc0fe88390bba13fc51b430b802a0074013897b034605b494f40e7803a009c073897b04922784a4a8a3b0346) (ReplayFast.packedGroup 6 0x3f3c02c90d3201600f424d92bf21be43144ba813104da098c92390a520fa369c825403d8062037c01e406f8222080c063403d801241d49f888a10c0600f43b58550807b002483a93f10a4a00f485d805921a64334237806d1f9e00c4037869b00aa14ec86f86770f6a09b49ce823d0172412c18281ad0b0100f6018800920ea01b47e78e23218a1a6c2c88485114201bc02a89750262133c13680b5268a117c0f185850a2e151c4954031801241d40368fcf00b2434c8058e231dbe00c401e821f2176035c233847b27e2228486290cd0a7e133c2ba8b7681af41f476f90d3218a035c0c186bb21b5087e76f90c500b2434c239803d20fa017c8058031001241d410f82a921ae24bca13890d0242096a154d00b0062015402c90d32ade545c866421f80b2434c0368fcf001241d48058031007a41f40c190db0cea1cdc86b41838d4a017c02a82bf12622b0c33a8f6521ae137c1548a5a807b0164869900b0062002483a803d21ae19d40c190db0d3e087c85d8473284e01843668121121a431412dcf65100a490498c90cc843f01b47e786c3043d060e01e90d700b2434c004907500da3f3c80588510d7a098485281832176087e06b90c4830711cc3518e2f1565035e23f832e807b0164869800920ea00f4402890d218a555caa9403d801241d402a900b218a3594aa9956f2176119c8668061263100260368fcf00b2434c805803d01ae0b1c86b86930306241c903940700123d94147804f09be296c86241839dbe434c10f81832175087e016907d21a60874361821f04b61b0c03c821710a250c416b86f104fe0d2c8f187930e650b1e76f802d20fa434c01e821d11be210c9038805120e060c85d86c3043e4cbc4a8869f2096436c42893ad2861087e233832e830711cc34a40d7805a41f486980d7240e241c0c1821f2175060e03c933081af501c00488df1eca0a3c86b84df256901b606b806d1dbe037e24b90c480db035c233806d20ea00b483e805921a6402c01e805b023e22a4a1780df100220147b290d7240e24346fb818321be1d9c12dd30f21b5035e0369075005a41f4805803d01ae435c46f9207120e016486981eb043f19ec35186ca81bf0164869806d20ea402c01e88df10862014016907d115236bc92c847b209642ec6c790cc81af01b483a802d20fa0164869900b007a035c16090db0d7a0adc33d869325c63d9408e80c1280e0a5c4de884309762014226800f0092096c8f68edf04fe36bc1a6904a81af00b483e80df1eca035c0f5d2c72175035e351867b25c6435c9bd88de80db402c34d806d006e00c47b28edf218a125c481406d8d36015471181eb1dbe035c1318073190201b48d940d783d63b7c34d805921a641f498988491016431424b8e631142240c86b84bb1eca047406080d683d71a6c02a805921a6402c711811f03d606ec0d781bd214a412c866821f20fa4c4c42688052be24314233847309aa42ec2bc9440843f0d3413093f500fa0254036d0bb0d7a01b20f5c1eb043e09be50390ba843f047ca1384f31add07ae557907d023e228496390bb284e435c26b90c480b3402c02c8fcf212607ac85d848307823b7c018811f27a641f4016907500aa483c9f8807f0a4a412c0d7813f1b7a36bc852880104de208498f8e7a83d701647e790c501171ce4036c4f321b50166805806d00ee01bc03d807920963b7c85d907d212600c402c87eb219a126496890df01160c92036d00b1c46087c83a93e120fa483c85d81eb00da433424c93f10a82437c84982c704e209bc76f90a5011700c418790c514ca4f8c7b281210116200c43f837921c50b1e10f907503d64334849849900aa1b4c3d690e30172429405e8edf14ca103459941eba41e42ec849821f20ea0b1c76f8e2327c241f480581bd0062017c23880910ffe468c3ab81eb21b50b1e2ca805504e2127405c865d27e20e543b987b2843f402c43e907d212643149f186b5092a3d9485d82c7219a087c76f826b009225d210fc297007a04840de80611b82022c86f8801240e087c3d490a4858f0a5c01e82c71dbe0484030833d04d242945328dfa867b0b1c76f86b7012a1e9c3d6833121be4294532833c84e709cc8524a65838206ec86692d9201521f6016909289b7072c805445f890a16d45bb402d805a4312061c29921ad00b60618edf005a42ec22f90b10782434c352867b09b621f47e744db81863b7c01690bb08be42c41e08049090a01d410e824112ea04c4532827688bf030c76f845f1f9e4314098845f1f9e01040618edf005a42ec35a8a3d21a6436c26d80091076481c8d1890712f64c4482584750422433226dc28f05320a5c86b8f6509b6551a22fc041218a030c76f8d9b1eca019401690bb147a04cc86d92c91092481c46f845f21ae0a3c26d80e89b3701940618edf005a42eca1c883b23464b2486281ef947a436a061cd9b21a6030c8588033005a42ec0f786ae9b37030c858868700be1a9423c8665126235be86b8985a1b61cdc86240c380be00b485d80c321a61a944c292c92626436c7e79421140f11fc8624985806621248d192071c1a501c46f8467123f3d9497190d68ca7194c85d46af9f9e194e35a90c48187030c86243258f5a42920f7c2bd03de237c86b832521a61cec86243258d4a11e44c285ee84e71eb486641ef80be20ec8d192c92626)) (q (ReplayFast.packedGroup 6 0x280a06fc00921620214825803d113e47f43d687a9219a437c23b81b70a5616aa061c00921621cec8498ef321ad00f600490b10f5a1ea48668d9521bd00ce3d490de805f43140178fcf006600e604581ea805f00bc76f80092162388c03c885112ce424c86d9075218a1ad439d90bb21ae11b403086a91de6493422c4033806642ec24490c4806700bc76f806108ce00248588e23006601e442889672126436c83a86a90d0e116451688a7218a3d948eb9207025e2532019cfcf218a00bc76f8467214a127c86681c100c2002485880351c42389427684f12126047c6b58d9f10021ffc86f91d7240e492ca06832320ea19242c182a32872149c4af402f805e00cc2ab402f805e00ce25190c4805f12948668009216207ac22984690b1e32aa004c00900a600bc76f803921a635fc019907d03ea4312019d0930066002401c90d325b243340178edf093a00f42ab8c970b1e412c016907527ae28d4852403d8072434c0178edf04e2031a01cc02f1dbe037c01c4033805e3b7c1e084850072434a017c03d21a6030c825802f217601fc907402f801200f4869803320ea4f5c8528e2300a6030c8258db520fa050c96c90cd0382085423881831f9e01dc02580031eca03240178da9114a1ffc2ac91a325b60cc40d582050a9205649f84183806641d401e90d31c46002402980c3209636d483e92d9219a11c49eb90a50382424c129811f28662132061c009007a434c96c90cd006641d49eb90a50382020c0b981e7018642ec2c78c97108e41f41328b368187002401e90d325b200cc83a93d7010605cc0f390cd214a070434680530906483c9e99347089e006c83e90df0a4a076c1828166806700f4869803321764f4c02c4033801200f486992d9219a11c403080330186412c0db809110021ffc903924b08321aa486d81d72125030e43e907d001200f486992d9219a021485280c321be4d1c0acc4952189030e34280331b720c34a0b403d801200e4233815920fa00f485d86a303060f1486f90c50926433406190750be223ec0e081b7120a4294825924b00fa0d344aa92188307431401c84670012124c26c84d7219a3d9486b80c320ea36dc0d681b70372412a061c159018641f20acc03908ce00243528159030620043ff9207249607342228203092611fc26c84d7219a42ec7b290d70832088c82589d720e9080e01c81cd088a060c3ff91a30bde0adc0ac80830012014c1019075063635e484994a9262605bcacd93291f9d080e0c18805121a1a9401c8467265d07360c18805121a00e42338009078a1ef486f41838306031a0dcc053088a05a20c1c03908ce424c5358f65030613648624183842a00240ac831b09ba435c33a803908ce424c1768fcf0096412c497890524961a94a028543219a10641374159a12600e423390a50d8e020c00481591eca06e483e827d0d4a262c5359075100a50340c141b98072119c01e90bb00c250bc061907482b300e42338009037200f40ac41b98d8e020c852907d04fa262c83a8215281a437c33b809f05da069e825804b1f9d056606190bb214a085c0ac90db00721b1c041827f10a23f3c08f81a7218a124c86640c3a12600f485d80610d46085c01c846700121a6c06b90a501863d940178121284e023c86b8805121a1b2486f83c50e2a28aa061d0bb0d46020c01c84670d8e073482580c3219a12b426c81b90a4a50120e6c00900a6012c7e7811f034e43342a181cf02d1069e85d86a3010600e423386c7001216540e084ad0126136440283c50307243436490de82b31a8c01c84670012030c86681c123fe2414486924b100a10642798da9209601b47e740d784c22ab2061c03909264312036c04b1ec900f650380398012014c9a390df0cee00f403680391dbe030c83a8033279a481c48380d7295a435c41190db02b24a5c85d80812665056623d8473219a42ec50490c481af030c83a803d00124d1c86f80391dbe00cc9e69207120e210448d830d0a4a150c0ac847b2199030e0049347007a0dac36393f10a861ed201cc06d0012014c039803920ea1a6c9f88263047a059405c403981ae4334036803d00124d1c86f8677030600249a390df061a4f3411080391eca4b8c06190928307481c48388fb03d5035e004934721be00f433b80530a86479c9f894ad212612ec83a90d705320c34110883f240e244c48395330e0101b683e800900da150c9f880c790fa41d2036c03d06d61b1c00493470f6900f6004934721be19dc852806d20ea08549f8803d0a4a150c1368261219a424c76f907d08f6017c1628931120a242c48690db234647f4402931314d63f3c7b294210096373c64b85aa80db4294004934721be19dc029806d018e21f483e826721263b7c01980d70a86479ca5684bb21ae237c14c883f240e244c48387010c9a1b3206bc06d04ce3b7c0199093018e002486680d7209601740db942f0b06247a06bc1431b22073403e834d034e189c06b853d258e162206bc05302d1031e036805904ce3b7c23981ea80db21f483e806d1dbe002402980d7018e150c8f38717089d031e0048053219a031c82591d51b22503c03e834d0cae486422786270a7a0e0206bc1ad0be20e2c97b90ba818f11ec0db8b3480db0024501805990fa41f201ec69b15590026004909280634b1c83e40098062002483a805500da) (q (ReplayFast.packedGroup 6 0x1047b2907504c64314250848b0266433403890ba80730164849890d100a24148d1803f2176002485880391dbe00d400190d311523f3ca10832f21b61b0c577907c807f00fc00490b100723b7c01a800321a619e47108e2500c21a8c49987e91c9a06b48668907120a24348eb924b100a250c3f38323011e14942fd84b10ab2184c28885cd110a43143d5863d1166016ca5f81212125016e37d87c2807f429400490b100723b7c00190d31c42389402c890d007e42ec40289112096112c3db4059801242c400190d30cf24a5c367803d217500fe3f48680807b000c86986a5006100e601f803920fa01cc02c93012016424c01e90bb0006434c00490b11c9a241c8eb8c6f21be1eac852942521c50166849800321a600f485d86a3007241f400490b104c6099c83a90a500b239349c18dec80b3098c83a904b00d6000c86986a3001242c433280410cf238847128e4d120e24148eb920724963694151940708b212c4288861312bd00fe00190d3007a42ec351803920fa002485890cd007e098c1339075214a4e5c726900b120e2414274924b1be900fe866800321a600f485d86a3001242c42b28557239a402a01ec031007300e486b800321a600248588679212600f485d857d130900f6849803f007a3f3a01fc0092162000c869867900ca431449881ee807b01d443e90752126011c00190d3001242c433c942121b624c49888069120e412c8eb8211218a4334098834909b602d201cc87d20ea011c10a800321a61a9400490b10cf21b34483890523ae468c2df8f65007242ec01e826d2126429498992f11f9e412c096804b248e402c44b90cc807b152c8624039801242c400190d30d4a19e4366890723ae16fc7b289050ace424a019c009052a42c2017c1d31c21000e017907d018e000c76f865d23e62022001c003214a0024858802f20fa00e401e900b037a017c6d68032807b000c852802f20fa4f5c063403984e6000e017907d00be002485880351c42389401e90750072000c424884d23ae20144558dbb012243340d681bb036a402c82581432566151485d90df24d61a0c309843f25be12c42fd852912f900e600490b1006a00bc83e846d08ee42ec86690c525661ad401c904a800700bc83e805f001242c401a80031132228c92588071b76024404790cd035a06d408c805920964acc85d926b0ab24d62001c003217600fc825807f240a431201fc003217600bc83e8009216200d486286b50073424c6de8fce800700f483a802f20fa017c00490b1006a388c4738da325b6412c15b8331000622b44038dbb0072024404790cd201606b408c80510286151486f868325be14940b68317064200fc02ccfcf023e424a01fc07700de0432001c02f20fa4b6c1998da311ce00f483a926b0006435c39a90db0eae424a001c61300be0024858803504263884712867f0c9610fc28885fb0962000c47188010fee36ec2b740038962184c8258215001242c42138e211c4a144421d85fb11c61fdc2b78349201600fc02887ed017e03e40018fce807f14540a085dc807b0164017c009216200bc135826504d23b7c83a9093214a00d401e846d08ee42ec86690c525661ad48258fcf036a0cec1238800807b00f48058009216200bc13290750d0e09ac76f8269214a424c10b803f217601845168f6500da2004903805b218901b600490b1006a22a46c981a680b70024858802f04ca41d4849826b1dbe00d4721403f805e099483a803f1002481c06190c4807f0024858802f04d63b7c01a909311521aba01ec009216200bc1358edf006a09a4852909304ca41d40dd80fd1086201419d8fcf0ca600e62368ab2805f424c01f9075007a431401c8edf001242c4017900b023e3f3c35a90bb08da01840bf86510066429201fc03d00723b7c71190930242047c7b28fcf009a01e49c6403d80da00e476f8009216200bc805803f212600f47e7805b1146201c19d405ba126431470b80391dbe00f47e7805b00da00bc80580092162388c33f941d219a1e9c86f844318de3704261846d20ea3d9485d804d01024e3201ed0c500da00e476f8009216200bc805803f0d6e38ac35a8331217611b4030808d1002200c8eb887f00da00e476f803d214a209c871406d80723b7c017900b037606bc8528085209500e6017900b1c464e6c83a80391eca01b47e790c5001242c401f873b21ae130c14e90932ab6022c40790bb122e28f497790da81170a7400490b1098600fc44e955b08d2203c86688430f4e089c86f406d80723d9400490b11c464e6c83a8687005e402c428909321b6431435a873b2176435c261897f25de11a448b90cd02ae1e9c22190de807301cc86284a326cd00be862802f0d6e002485880df1dbe00d401c8467093e122486690bb192e0184042807d214a02540e083310122200c43f837721c61034849403981be3b7c0178559001242c47118d7b217611b401c90cd0f4e437c036904b02b241d44b3807901163f3a0acc009216200d419283751b2501b601c90cd0f4e437c06f8edf001242c401785591af642ec236873b1c46021403e90a512ce41d4186892d192900e606f8edf001242c401785591af642ec236873b21ae085c7118c97010a01f485289670072070483a8fcf1b6e01b206fc02f0ab2129425184b3219a155c64b402f805e431406f8edf0946) (ReplayFast.packedGroup 6 0xed4a36407584464a6c03a896112ca253c6b4861f04c225aa03ac223253601d429c8a5280eb06b4111929b0112096c4f684ff1ad201d430f85a113e501d621384291e1e455c03a9142847b109c21490b7215a11748fd8657001e1132111c26f04c63c64131862129c2088c11e426f84c61884a70822304de08f6a4b823d04e608144c44273847a253c10c895884df09bc131862129c2088c94d8a1b28fe525c4e289b3129610a44df899b0b320ba488b426f84460c2c131c9d304c6088c32242658bfa18fc2f3876b1ba2460495d855084c7088c124850b1312252c1f3820484c3168410f425b87ca0812129c6bf065d084e3dd842d0856084a123d2a90b161e34197420581e6081211ec3e307ca277211bc0f528b507560ea940a844f4ec429942238446089c4a580591311089e2e48595044e527c4ca422781a20bac94d8973136602242138429025611f44578818844716542e485b7044325cc10f89c480eb012403a80b4830f13140c38530843f185c0f584232265086607d8204842f05f4371421585ee4952109c5210c32220a108c1d511aa15b201ec5ff00790816214842b0c3647d40ff4203815a07820cec9b9033a26fa0fac4b700dd07beae889b883d710b4214817b0ad90776306888b1126476446884f90ba618c2059c3e70f760a041e780b280470ff412582db00460f0c1b58e8683b7076c8a8846d22c5076e23c8473228107668c889351385060e0c185d30cd5075e14180791cfe4ce20eac42b085a207a0e6c3fd29c9072e84b909f08d642620dcc6010f561e943e383b52845069e33b8e3e818b0b5c0628e5e8337135cad3418387e237520c0c2e9245505fe2fc8a5882e30f3c4ab416d8e261d0a0aec38f298a05aa0acd101067e419a0abc10705b9050e2e48d8a82833ff4099cbe51622054c606412f8622248411240338cf61b2a000c001006504860008dc4823f00043ed40fd800229b207cc001094d038e0008cf881bf00046a140db80023d2206cc00101b5035e0008754818f000448440c38002066a04ac0011425024e0008a1081230004397408f8002277a046c00111d5022e00091ba810b00041ac408180021c1a03fc001139901e600089c680ef00044e0407180021e3a037c00102b901b600089ba80d700044da406980020362032c0010ee9017e000817080b70004338402b800200aa020c3b70f821d62013cb67167e0b945a5401d892217b48f240158e4637aa000c98d0c8e00044c6801d135627244b889b1132600543f189d101c6010410c836b0726268c4cc899f05ea0b941408e03004d00564b88014804f381c059401d803a038a000c98d12e2118c000802700b60f841f382191485016e2318027147e0fb44ec402783022522000c463000219bc02d83e7004e254c1c1896e80b7257452783f307e2279c1c18a2480b3188c025404188020102025c6012971011e3b593b6808348d43c5925d0f3500fe1e68978807724d48c8861d007607f201ec62309fe190a01dd4ab1ae900e6201941a806b1d1437887468067042c084802b03365552018c6e9005b09f4023827680130d5c1a883c88007000c8698009216200cc23590bb08ce00f433c884f0006434c00490b1006611e476f90c508d642ec01690752126011c51e807508ea433423380310afe412c4bd907d0d862454131832f1dd6473c05c8017055608da018c00321a60024858803308f23b7c23590bb08ce4d12016c035214a00cc23380092162000c869846b217600f423a90cd08f23b7c01681d303b2412c80592431076468c9da8030805b00cc23380092162000c86990c508d642ec23c8edf00ea16bc7b290930006434c00490b1006611e476f90c508d642ec51e90db08ce19e401640358006434c00490b1006611e476f90c508d642ec51e90db00ea11d486684670cf207742d790931eca516483a802da77200b414b883f20fa218c3619543065e3f3a019d093218a00ec76f8009216200d401f890d100a22a47e7800321a6241c8eb87e70976481c01985bf1de63d9483a812f009a49e2019c03320fa00ec76f8009216200d401f890d100a22a47e780790006434c48391d70fce250c482924b042e00e433c8e211c4a435c284873721b61a7c02090bb090e43346ca834921be402c348805902423d94939804b0f7d016601f890723ae0024858800321a619e41a4900b00763b7c01a890d100a22a47e79207006641f410b80931ad6373c8528f6501ae50e483a40418bf600d40308323011e13bc275851102424f6a01fc0030da2434a019c0092162000c8698679058a00ec76f80092162000c86990c5007200cc85d8487219a00b483a821500be241448691a3100a4c4c2d68a6b1f9e373c7b2403380763b7c02f800321a61a9400490b1006a00e47108e2508a61fa42558033120a243447086812346492c402904b214a4c4c191808f03aa2cbc7e74033800600cc869403b8072000c8698009216200fc83e90c5094243341618039218a122c85d800321a600fc83e86a52126002485889050082159c01d8f64807f00e400190d3007e1a8c85d848b218900fe01f80092162000c86986790d9a4314020c0092162000c8698679120e475c2208525120a492c01c84a10916433485d8ab90692106486f900b2096072c2748143108a41d201fc0390006434c00490b10076)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c3818da1010a0ef43ac87d90e5201b2113cdd10b660484385870304331e343c1805a84270a2406142058de61f2203ac7250fbd003603a800d139507560538e9f013a00aa06dc3730489003615180db03aa00344e28597040a26fa006c1d5042652340064205a98a26b43f1820483ab183431a88f123b2086438e8227138a07544c189d283ab183431a88f123b207540778935001a10b421587bb0a4222144cd81ed1d022622113c60d0c6a23c48ec82190e3a07540778935001a036c21485590b2e26fc11383ab03da262407689d30a4235b43e9899b134a1de42b081912386095c12a91e31bdd089e478829d040b047c4e9419d8ef21d7a006c0db0b2a25cc2d2859f137e271428b819d13a60034302876b272a15320cec973033a036c2d489b3085a10ac3dd860f044e08144a5863511e214247478884833b036c2d289bf0b3e271428b85a9136616542fc819c840b036c4b9859f138a08144c48627044e10ac335899b0806098c47891d91bc20752131c22701b616944df859f138a145c2d489b30b2a05fc0cec76b0339089e06d85a5137e1f8c14a420587e60812111c503026d0866214842b0c1a13d2108c5170ed6488c2d984d283d71ca44c140db81b601d44e589c503d60844109c9ad0fc6274c31294e10f12266c50d82191311084606d89c5042227fc4e9421180ea272cae889b9298a56a44df87bb291a25cc10881ed13f22622108c07513961834213842d0856221c11388b902a6131490689a083d701d44e582a303d6084c4d641eb80ea272c108860f03d626243dd80db138a10b421582a726e60aa41b5822312e60b0c1b889a1042a2692111c627032646a46f183391349084e03a89cb23ba0fe41fa8989134a575ca4689728423274c108898901b6271431294e10432266a108c0751396173c47891d926c603bc0eac4290856038e30684f681b7036c07189ad03aa24044c441d581c626b418b80751396182c06d81ed0422274c3dd822303aa0e6c0b981850ef226941fa8edc8423038c4d683fb1b66036a071c31700ea272c305821104c626940f589d324421e2c38e87290e5a4a944cd80e31c2626520f5c7bb0fc607aa108c31700ea272c4c4821313a60b5c10882d311250b5e4c4821313a601d44e5831710b60b4e4688d5e84270c5c03a89cb0c1603b438e82d68423262418b80751396036c4e987bb0fc60f9c108830f0ef226940c8838b07fe0d949e4824113420f34109894b082a0ba44c789471335084e4c489a50322542c72280ef13361c8c10983b105a50c5e03a89cb054717dc15189be861f185421684290efa4e146b6430d8736172c4f542ef82060bba185d50b058e0bbe07f802a84c710b4214826285db0bac1f28e8d2701081e201808f040d089e213842d085617dc11340db81b625ca16bc429085613d445e8630858f040ca8141eb885a10ac0f6937281b707ac4df80db05290846305842d0852567c0ea87f70756537a06dc0db02f626240be89a507fe07ac4df82110c16156416342a9885a10ac31982a911e20e9c1d28884858f05cc487820713a61eec3f182a3084e10b4214842b26e6382c7078e1509022dda162c3e71d823aa2161c3cd06e60aa6216842b13ee0eac1d6937281b708440f580da843f0e841a240db843e10a4216860b0ada1fdc47a89bf298a26b406d89d31abe0a8e2fc95d31371036e4c480db1435087e10f89bf052b53144d6421180ea272a0f5c0751396084414a81eb13590a562fb86150f76109c216842908561f8c1f3863126e623c447983a511a6232c4fb856d036214ca139c7e3082507ae4fc81eb131108464e98075139617dc30581eb131210b42148a1b0ef2567c0f7c7f711ea18c20f5c075085a10ac0f6861702f607ac46e87f7107207f41d688e30bee272a03ad495138a07bc4e98273042201d2139c295253609cc2cc89b2842313341518d7c83df09cc30a87bb052a4a6c0f782a91366166416181f7042213fca5e42c3a53626cc03a842b13120b0c6c688d901de1fe451942a983de0aa2161c075052a4a6c2168429136626242cc85eb0e910aa613986150f7601d414a85252536109c216842b1b021becad382a90b32294c70593d8855301d4645875b1b021bec30a8295084e10b4214842b0a62232446788d3053a22e42b681ed098a05cc3a489ec83df0a542fd81ef00e908464c4897303da0842151c71d0ef20a8a03ac07513590a76216842b0f761854442429580ea0a7452385bd053a01d414a8a510616291a14ed4c5053908460bd8210854710b4214842b0c2613d4a83856a83ab10b421481d4853b0a54a4d8a66852b0a543119463137d0a564c4829529ea26fa14ac3f3040a142c4a54273a92a2712111c7bb0c2a0842110c19b069e1f0a10cc3ef043108462168429042101d603a94b300ea142c13985ff29760a54111822113110a5601e827284c706146ee84230ad9096e3a182538ec201e2111c595292d01d611189b900ea4a6c2de823d89fe17fc38887170c8617a473b914b09c1013e02791a680eb01d4129853904464a6c52989651302297c12d85fd14ba166411e425b8446050c12d425380ea088c30f82531ad2259412dc25b13d9094e30f929b1ad226046c581930bc216342c58253269101d6131807484e7088c4dc426f85de1dac2a642638446188c6b489b884c3) (ReplayFast.packedGroup 6 0x17e42fb83dd0422060c2a7854983ae2f62108cf190c4e07c461082111835151e2a2918511fa225425f8f192a1e2ff40c181d717a115162a28b93104a17e42fb8be72a5e2fa22a2cf1917de060c0eb8bce8a871c7422984fa8a83075c566453f8b66145c30283dd0ed60c1c91191bd289514f63168421095514ee2fb8c02832f16342c48197266514e638e89f08a57183c646452990be1ba450c42478326189c1234039850600e2293c16b01ba4032278cc6d0b4a2c92277c4ef09e211ac52244f1a17211e476b44efa15242bc2398ed481bb037454a44ed81f6404a275c6112b39132627584c9124d04be8b991712072451429786830e9604ba275c6630cd2249a255c50d218d072604181c884f709eca0284aa89d30db44fb44e187ce23c447e8d61112a09ca26fc3c90cc60c0a10ac37f0429136e30689f689b317849d342b38df2016a118c2311c8e0aca26bc3e71c09015e05d805683433c4474881a1227513561f384cd87e2572a157c4cd16de0db45b2423384660aba269c6db0dca016a267c5a90b4a3532266c37106e63442264c3031ce9076e0ed8976898714743ac41998ef20a9a010c0210a3e514200bc199002d06061e68180897f0f3445b44b78e2646fa24ec5f7093912ce229858e894f169486744a586e227da251c3730b4a27da24fc5f70bf231ca24ec5f91aa1124628b860314090d3e1f780fb069d11de1f8834e8883392c0fa871307ae47cc20f842b877e191c99c44138c221fec28043478ef254dc16e426b868e487c03c82da847b2e242d28d5683eb07d411e826a86ef092c1c3953e847b574c94d823c84d707d4a4f8a9708ee11041bb8a9703ea527c1678491085609aca4f82cf08262e7a248cc6708263512220c1f5152e1104a4f8477893a3012220c1f50c460ddc3008c0502862a5ca4f860108ee18fc2e3844088ef2a5ca4f850508832034167849517d62c5c6128c0f06e60f9c749812a86ef2a5c0fa949f059e03a4355847703ea527c30080ed00ce4bf2135cd5318f609a4670423786e20dcc68641f583ea308a0ebc3dd0e26392ca3d876103ad07d654b81f5046e108443683cb07b609ac1bb8c050fc612421bbcb9f06ee110460283e50c2207fc3f191911116103c6128beb06da126e14a8bf8892f1f8c612426b980a1f8c24f423783ea2a5c60287e304d603a4167823708ee1246612848b8e5a1f7ca7085df11de1e1c3c0847f00da52ba23bca9702260f062208f22846f07d460287e3046e356c612423783ea30143f18c2501da1c7454b8c0504d60ddc14a83c1182e2f245ed82810c1a12c411b426b83ea30143f18e370bbe09aca708c2484d72a5c1358e370bbe392c389811308823f348f98c25052a305c2208419091611dc8e98b9e891712fc5f58b9f17f223b41b6879f1f811136a3d808484d7392c6128a1b01da1d3c39487250ed2016a134c0d123a5090e2fc85a3087218c479684c883eb2a5c6028243091612440fa8711152e3094436855d076a0ee4975844d11de1cb43a7909505d60b6c39f8c8704d209ac36c44918916090c6028a97094607d624e8496803b393c248801d225a07d224bc7111ba2125c24d44a38486127e612855d143603b43a787290e4a1c5c02d448b8842090e6028a970486122c241849b093b0bac5e4449b82e22f22245cc050936090e6028a970486126223fc0852b9d090e54b84830e260f748f9947b1c9612543b081d70916023423f82428917120c245449b890656d438e87131452431a24cc0e9059e3d9a226c44d152d125e2fb8c1c892b0f345f5448981da286c38b848889172f6c5cf80f12b4512263c08090890f054c0e2448586fe4ea2241c5f9182d08a61c4876d0451120647e83cd119911b6360879886ef0ddc236424d849a0274aa6447f9a8a0ba46844477980a0ba45ed446d996a0ba466644638ef21b8a22fcdf92461116621c84c6889f064457c878b128d0f061f183c088470e6c937400d88460032226c11308823f42222d27f0f6d110e2ed942a888303cc07a8c48859f305c0688bc8843f087c0fc8779106a4644730885911161c74167421f87ca0dc40bc81f9106a20cc8c8885910e6222c10f441381e6104a21fc0e91ea110b637487b088570f9c1f28c7a88531484612400d801a1952213c00d1251108e00687f2883b00343f6441987ca0f8c624412b811204aa209d43d260910061388746811f0bf4047424392ae34241f1824287830f8467643a387c623c447e8855112a0b3e1d182ce87630ba41f182811bae358a1d3c5f906f10e963f1818287431ba490e438386e238021bcc2eb02e10dde1758c3286eb05e4474435999220b9c64343578b92528a1a8c60102850d3e391947c869b1e1c73042b9906220cc3f7887305710d2e035874686931ba4406824b071209dca33803118f24da219ec2e500290cee307833989620cce91880fb0e46467a197d56324650c961f383cf0a420b948c4432380f20b7a18dc72313e10c5e1f282e51a8248c2187c1131fa10b5e3b6841c85a717e431a407b8d7e01ea161c0ef1d0108d611a8e6e85530f7421084492b4e1a5c3e242a38daa01b203dd1e3022a01ec430429d8ec6016a14ac78b26ca179c13192a524421ca4392806d295e016a131c2ff1b0509562dd92d5125a1db41ca806d0f1a1eca122d395125a0f6c3b685e10bbe)) (q (ReplayFast.packedGroup 6 0xfbc0fd848f246a0b841da946d1a06192c69183751a6d192e3c486250ac118f60fd8b968c071da431e448f96462dc4247833b16f1123e3128b230f121582213c6a70f7622d40f684b101ee1c7c40f874d0efe10f449294a70dfa109a18dc373079a3a62108c31b0c060f943088211091e192431a88f111fa464444a8bdf161214ac91e8ea90ef22f3c5e8876d06fe431c496873b0f6119262fc8bd68c0708440fd8b9086372f4c108c48f03f6084418d801f044e127a18dc22709390846301848f03f6084418d422997722f341148bfc86370c6c5d14603891e07ec30185f918c6007c69d4603891e180c0fd915913c218d221ec43d087600320e4c14f0391180e0fd848f22b218d447889350a4231aa2c9c5f90635123e301848f0b262d4491a82e119d60ed40bc946d15a6235a2c9c48f0c06164c324923513061c74325864d062e330a326c611246605e441a88d70ff2174ca3b464b9c262d0a247c5930c0618442fc863511e246442478d5d0c9648d45e8448f8c96164c30183e50c2217e431a88f1232207f40b988fd112a47643128789246a260c5a5871d097e12c45a484f5272a114c247464b8c0617e410885928c0707ec5c8859303f6192484a82e5171d164e0fd859319ea31143088b4d0bf218d44789191246648d46744593a46a30040fd85930c1a17e431a88f12322180c9198b968c93392ca3d863d8ec21592301d23118b1164e5b88b230aaf17e418fc3ef0aad0af67f290fb057a448215dc2bb110108562fc85f716fd07ee2c98f19063e1f8c5ef8593063e1f8c78c8c1b0b260c7c78c87e303f6085229bc631103a17aa10ac5f907c6183458d82271a7a2f3431883cf05ca23f444a840f06e20dcc5fe821517dd07ee3f181fb0c1a17e42a78b1b1c961c4c8f985f10eb6133c31888f3119630845f78c1302a614da1c0c3e30c050c7e78c85930c4e0c7c5eb8381178a0c9460d438196260f8c60d87230a4227c44a095a9112a3aa41c08be6863f3c642c9831f0bf218f4306863511fa22545848bbb17be0f3c1f38e0504e62f3c1b8821517a118f61f185f90c1a0c6c31a88fd112a2f34301c2e527010c7e2fc8f190b26183431a88fd112a180c58491f317be0c7c5e746038bf2183431a88fd112a0f8c18d8b1b1d5247cc5f745ff97a212fc5e745eb81a20b9c093459398022f4c78c85f9161e189c1138c031812169430684b10f760fc4391863111e223cc47a893523b211943eb85b309ea1de40778453033e2fc42f58be302d6054c1b781c502e64c6c2c9858f076a143c2f08e8b1ba6207a2f8c50913d117be1e78e3a8bd724b496a876d0e161c0c03682190daa1ec41c98bac8bc752d429045adab7633f21e3c0070b5a0f1a1cbc0b10dd60e5a2d7c7470e861b5473d85af0e6516fea6683bf07aa191caa443758b4a0dd2024c04908a116ce30694928b5f0a1c7244397872e09f206ac00701aa16b637d93748b57177c966448f8bc2164a246c48d091e56ca2c8c153161116160fd85850179163610c87b08b0b16143d58e4a8b0b07ec05e947b03f60f541c783990b06377c3898e4b0bc2177c99c87610f521624143805b0d761cfa2c1c7830f1a1e7c2c145678f6e159c3dc458381021f122c0c0f5146115fe9e78588837f06d475741a983523abc76981bf1db507067778ee9038206fc759457d940242da2bcd1df2502163a2bac745006a1cca257cdf7095d15be3088ef50a0115b65a985a3169d159e34c8218840b08643db41fb840a2a3c0fd820528f6392c3b085650fc62a6a266c895081d081610291f30842075c2b684cd18022e5c19d8bd2899b1084102856d0c1e38dc2f185df0bc247cc0eb8e4b28f61c4c2a785670b76064c74b951f0b161de410c84cd08a60a1c37c871d0fae24f43fc84fb09ea03d42588cf48acf05aca878b0f18062fc45f1836f0acd15b6a3d8e4b0ec21594604820583f61f8c8f9947b1c96075c3b08565040a044c5d18bdf01e6256a102c1fb28f6392c3b085651c6e177c2f091f303ae10842a787e3040a16ec0c9951f0b16114c5f783cd2b8e2f7c60d8bfd05d203d41b6840f11121012102c16b2a1e0abc5f78b1b040a159e0a985a51ffa1eac802456583d601d402d4561896203ec476455781f613aa2a8c60519e5152e02484ac86531cfc36a805a802f0bdc3c883fd06fe005c9e4832927fa05a22a4c9912679151e3b886df0f7115061f083e3159d14fe143805a87430e4c1d0453d8d7e1acc256445b8c5a12aa1c0c5b325aa145c3e5853f0102116c1c041fba3e607ea27bcb99173a10e45cd42059e3230820fdc1fb040a2a3a202c60d096213da102c20503f610141e6860d15060f9429e88f111fa464444a8639246207fc25f953502e62a240778a8d06d6523c542453d8c1a457c31a440583f6457c78c8a9b03ae0c6c544420583f60814551915f080a2b9400f8540880b0b842028acd042303ecad1420583f6457c78c8ae503ae0c6c56641fb8a9e084429e85470b7218346018b970bee03cc0b1918509d607ec60488f107d605cc31291d9040a2fc22a3c2111e3230240c181d717a50976356825c8a870ba44b442058f2e1f842a1858e8117081404545458bf22fd2108c54504220f3430685470bee153c5ce8e530a91151e30688250c6a23f444a84bf172a48d45d1818303ae2e42108c5470bea) (ReplayFast.packedGroup 6 0xb440cf87e329de306a0cfc2d1033e005c5498585178a0bac15d82ed1736543c5fa83e10c1a19dc91544a591164644744419f802e03e40cf94ef06ea0b4600b86851801067e07c80170d0a19dca7781d7044e0b44083819f18020aec60d8c1517ea183c1f385a509490b4611380f903ae53bc00b868518020aec5cd8c1b182a184443d852317ea23c416888fc85770f3c5e2415d982a169427b401781f253bc00b8b1b002e1a1415d87e3161d005e07c869b002e05742dc85d90b0a53bc01045d9a9de2a6a2dcc22702ba0aec34d80170d0e03443f185850c5a03a47ac850d0b723d6c2d28c0282bb005c34d858501f253bc5e6869b0d2a0aea010c0d101d2161c604401781f253bc2ec869f0d36161400b80f901d2100c2fc860f00420f5c20d9415135e0574a298a850d4618c42d28bb28d47034447988b50862544c79a82991e65032e38e80ca8d3f1a6c2c2801701f2100c351448786de121a15dc0171e321a6c15d85f90d3e1aa435244a785d6129a354cb1b06f229ba352c69b0b0a0aec583469f85761a7a2bfc60d0afe0b4a253c3e12455116e1e783cd157d0aee34d858501d20aec1138f6708b603442dc84a7178d0aee34d862d044e431c293850d0dce16e415d46a3935e2e92065ca290e85008631381f10c0a032ca6b870300411a6e00b8627084a03e234bc8fd07c20dc46f3429b8bf2529c91c86fb05361cfc3e287a7224d120624082d2802f005c34d8b028d271a4c34b95d88d3703e4a77801716361a6c3f180170d3f2c3c07c83f7135e2c1228ec51d1b051a6e00b86850d36161430885f90c6a23f444a8b0714de285c587469b802e2c6c07c83f30bf236fc275871d14c603bc16e92c709e642f234ac5850fc62f02343c7e3151d19fe1f3842e8cd719ac5414427951a03445df42c18e560b02082c101020a00aa0bac389049602bca50401781f2005ca77868502ea2e5c0bbc7e3174505d630880f929de17e40ba87e3044e34f4318861111e219fc8c887910c7205cc4a38bb882eb184407c85f902ea089c60185a50c6105d630894ef11e246449198bf118124c140778f051759005e07c86850d2a05d45cb865529de23f444a8ba309ae2e3c5c983cf04e60dc411383db0eda005c5ca41758c220b4ca77861111e223f48c88935112a48cc0ba83e50c723aa40b981770cfe2f8432f92d5125a2eac127806c82ef0f94754879102ee55e49d4868682ef0dac1bf9535079e2ef20bac61111e2464491988f3126a53bc2fc855918124c149f994d51aea05dc0ba8bc11352109c1138c028d2b075c07c4691897e2e52346c3cf171d1a1e6048d7317dd1a16a4180f88d070fdc4d78b8c8d0351244d7861105a623c48c89233175519fe478919124662ff2021c1390276010c07541fb81de11da07cc1fb0c8e2e9c07c866f03f503e60fd89ff01f207ec2ecc647177114de30685368b13184475640f983f603e43238bb08b07169477d44f797ce3bec5fa412b8b52290409540f983f60f5c27b83f924f603e42c28ba5267e2a1227bc1fb01f2161405e8399150a2e943e88b8c81f307eca62860f0f9a27e4a24842b0b0603e427b8339160513de26c860f0c6223cc46584b10e46372c5c78b9309ee2e745ca81530cf2176429940f98b7203e22c1c76d25aa24b41c7856d00da1ba43c687b089b316a42d2833b18d910ae1eb8e4b0e2647cc2f8842b1c961d846ef85df0bc251ec8f983d724f6106caa485830f560a1c2c484d90d76016a33cc3f10f76565a065c3d70c4e0fe40f88517247618143e487c70be61c0c25c80c90196067ca094677844e56a2338c3f11c3119bea6295a88cd73d9c334c0d1171d15fe47891d90b65137626e874084ff2ff4aeb8b1a83b709fc45081da8adb0f5c3b6892d23e650041c7854b877a38f226ccddf25ae17842ef857f09b1133e2b685a90b4a33fa228c4cf16fa168c5c242c18dae1d1215fd12705820afc7f49541220103e6a6286e70a1217c4531870b0af603e407e854b08a1199632e8f668cc72a240688bba8cbb3c6c54d46558c1a0b4a2c1c3dd0b0514ae3f1852a84e70f9c13945358c1614d2190c32124290dde1fe83768ca70e748ed42d7871e0b5a328c5970f2905761cd815c81cf0fb407344b787ba12da0ebd1f303ad11062c2844084c71e14131464d8506289a1bdc3fd06f5037e1fe80de81ab046406a464b879e28ea31ec407147114d62fb853481f31bc407c462587ca3c0a054c5970151180e1c48a1e8ac3167ca7b40e782fa039a278c4031e11127630b8f2687bf0f3c4fb43758fc6306a15dc76d25aa24b43d782118f1a01b20fdc21106ea1f8c15d8bdf057607ec91a82e1076a0f7ca368ad316122e4424e85a517b11276474817917a10dd65e982bb842207ec1ba87e30576127411387e31a79127615d8ba3044e1274278449f8fc62c6a15dc62505761e2417083b528da127cad484f10b4a158460a44f18c223c2a24fc7890c4a158458942bb96061e2417083b528da0aec2ca85a909e21b9c30187ae85770b841da946d13061c7491a824502d6183424f8631173a23f444a88f123b20f8c5c98b9b172a16cc1b983cd02a60bd42078dc71b860aea247c60d0c610dd60fd848f0c7a18441ba82271a0634dc2d28f0a86eb07ec247863d06ea0cec69d85f90c2248c48c888f1044e2bdc31843758c7a))) (q (q (ReplayFast.packedGroup 6 0x121e4688630885b167c2fc863111e247645d6800107aa2f4c2848bff08aa12c439184f487ab1ba41c487450e8e00d438580710f621d8440894668783005c09589f9180904ae13f80170256302460284c9172d0dee1ed876d125a0dfc17b870b0e0638f4038842c85af37442e084f6859f01c43d8412b87ae005cad282cf05ae19740748647290652140d28f4507aa04aa16bc0172b4a0b3ca62862d28920b5c1bd849b17450deead28c7b1aae34bc2c18d1c859f0f5c00b837b0c8e520ca4281a5059e04aa1acc54b12590b3e2648b8c825703a42fc8a97059e0d647a28f590256316c92283c086f7531400b862d28920b5c1bd859f09922e745ca8b9302fa039c1c1c829090d0b5ea2494c5282a1db41c782d70ada501437487b90b9a1234254437ba8920694a62816b173e53141ef944906f619342d485a51a9634ac28481791fe109fe1c185f9002e392c2a791f30eb6534ca868b73180a18c447985f917c6232c13f4451984215845f74383802e0e0c22844cf877e55221c1c5f907062e5c60484c98b3e17e42bf43838b3e075c8f98e370c0a5694abd863111e2464443788d309920e0c5d144c9941a2e543be817d01ce46d46294013aaf6392c3b081d723e638dc2f285df07ba1c4c0b693090e8e4804aa485af0d620efc00984c888a31c4c71b860503ae569422085f108a219341558bda88a3133c26c84508c9b17e4318457f82f60fcc474449b8b3e17e40bd88e907d62ff21c1d233210e2b5a16ac71d0399067e3058e1c81f3067c16a80f90bf2005c2bf83cf0706497424d860b0b3e18cc47e88950702484c24c449b97f2183434b82d28707005c0cf80f905aa15fc2fc83830c16167c31988f111fa464444a91330702122c5c84383879e2e7c30683e50706126a2bfc5f91792182c169849d11e223f45c7886f112a497450d8bbf0ef20dc41f0817d238a484a24ccd5b07f349745e842d5845e067a026c04d11f108be03a8e371c96177ca3d844d0ec21f64394805a81f3067c11780f902320af66ad8df0845f08bc1fc8a8e845f067c00b80f905aa30142fc860b0b3e18cc47891d9057902461178090857b182c6ad8bd3143603b438e84b10b6613d4077845510c22ffc93f850905790b5624c819e829318a420392b1121e4d8c0f883d714e6365c16a814889334d8c0778629242e1c742bf40f9833e005c1fc85f9180a122c07c43f9a98e067a1efcbeb02a630721bdc8f123222e7c3368bf8855723c48c882aa857f215c1f48bd2855748c45cf40f9972e03e45e9427faaca300a114c3cf079a3302109cc41070231320cfc213033e17e400b82ab057e08a413f42bf823219740748587179908a6205811903ea2b445dc88f123b2182c1bd8bdf04520afa1bdc64d239203bca9842ab8426067c2fc801705560dec6128bfd179a182c2cf837107c20f7a1bdc017033e084c2fc82ab184a182c2cf863311fa22545e6838117be23c48c8913317460d1e0008bb8855717e4155827fa3e63094305859f04fe0f845fe42ab855608a6198828f04510aae2fc82bf184a182c2cf863311e246448998bdf15362e8c08382aa857f17e41f18c250c16167c13fc63311fa22547548bee8427084c00b819f04fe0afc2fc859f1abe23f444a82a70efa1de41a38bbf079e09cc5d5836b0dd21db43d8434785ee17e42cf82a70ef218b41ed837f0eda4ff4193923b0f661ec471885cc857f09fc0cf8017057e0d1c44988d102fd0d1e5e483cf04e60dc45fc42bf8426067c00b8593057e169491d8c1c857f17e4153877917b60dec5da427fa3e6084e0cf821302fe23f444a84d70bf20de45de817f11fa225426b85f913e21c743898e7f1751084e0cf85f9002e084c13f859f054e1df415f8add068e357c47e889507ce572438e82a70ef2183c55f845b070227dc566836b039a2ac21a3c54f0a4d0afe2fc859f07ce572431682bf0bf2167c6af88fd112a23c449a82a70efa1a143078bbd07022f845e78b931752041c1a342bf8e3a1c4c0eb854f0be21cfc2e686e9057e2f3a13fcbeb0427183c26b889311a20b4a000c389049600c40008a270426523a0cfc3f9033e09fc0748a8f1e422f021fcc017033e09fc0fa859f0c5a0f748f987130a9e05ac86790c70f8a40342e684a10f563b840dd90a684ff067c24c827e87ab05f40bd8c6084ff09fc074866484ff0f5413f83f924f62ee213fc4412af609fc5d1456182a6158224cc19f13f217e400b84990d0a1a04074866a8d03005c24c83d50bf2183c2cf863311e224d4a42869a89332a5c2208498868f092c1a393368ac752d46b6427f8bf2167c13f43f78efa02a214dcd6d0a422f420cfc5f9002e067c1fb950d1812301434a859f0c6623c447988b50d022f048ec89350f7617e4258829b0e3a158a14dca5714c60ee45ff946d053610e46014681a3b224d408384030f7617e48f4871d0962158e3ea89e309ea0eac2b1888487ef005c4fc85f92b4a0fdc2cf863311e224d4a2486830d3609fa1fbc3f70d022e7a33bc26300d9067e2fc8017033e27e46048c0517a6167c338419f8bf2569434a86770b3e512431988f1126a067c34dc6851ada2e5234acc09180a2e5c342c3f31ce119de5cf8c2506762f6a2ecc93528aa04822dccdd109ef0484168c70b0e0601c20cfc27f174503e61f78e70802f005c589801701f2) (ReplayFast.packedGroup 6 0x1eec1ca876d125a4e5412a923b261617d49088c23183e304430a851108720b04258845528d2399498a442d867a09d4216836d17f510b600a8305176e093405594c10dd20e74aa68d79049e10b43dc92c30d3213de0368076885b172cae0842c80bf01d447794e10bbe017a22ecc271ab62e8219ec275002a2edc155c0ab0dd2549a13acbdd002a0cf413a8bcb05ca2fb41ed83950eda51b49858c1115e22edc05586e92a9a477c6b3427597960cf400a827505020b94613845d09ee2fec17a836d06ee28dc15544f785020b941e683e317f62e841b683770bde02444458c2310aa4684a84445d984e07b40598bfa88af03fc055815b03bd0cf600a833d17960f8c13a82e50502309c5d091a92a16182407784b10e46516a19ec27517960cf461342d18716374416893fe885b2924608427597ba2f2c14a8275048a2fb21bbc24113ea2eda13acbfb06da0b9413a83af08ba2e8213ac45717f50656216923081230f9c47f402b87161e2c0ca80ab266e092c74f827506ee073408080910055136677f85c5072a02b48d544cd815604d20adc15b02c200aa264c387291d12a607a80f3163d127658181851619120e208845d91162154437863c88b3184ca75414d829e0532226c5fb096211621a6c61309623ca21a4c3890399005600a86471609005658c949f163200545898b0f160e0d241a682eb14dd0d361a4834c887f563cafa434986922c3a160c2c108b90d2621f94650c0251bc581880d28ca2c5c24e8483081a0d242264483962e2034585848306130bd4184449d9d0a120e586834986922c1221fc6ab1635005600a8b1316122c1c537843f267e2c6a21fcb1309062d045a68a7b01a20b9c21f448389062cec53b95a101a210fa241c2bd0905126e25880f50c26516a241c483163a29d4078811301d20afc791448385ca0d3607482bf1ea1009e394834c802b2c6402c8b1909062c0c584880d002a2d945ad833d16790056587860128de2034285801507aa11341728027168e2d1424cc77d1e85005600a82e51659005659680151635120e4068601170e51bc5848b0f089a0b94583446387c60db417a86ed075d02ce172836d05ea02ca22bd23106da10b2228c2e5007d11365858b0d160600fc58b443b86da2c32160cb7705810dd625c875085bf3bb47738efc85831aec96382dc857f29bc0688b068557222c1d7415d829203e40108017182e300430582450916047c117829517ce2f5c0ae8bc517ea2e6c172817d08c6286a0cfc6df072608b49344149a98e03e2069c2bf0c6102be160814907b60aac07c802101a6182c9ca946d143617d43bc819f11e2234c5fa80af1829052615580f90042005c160814914361de460b8be717ea30040be84bf2a362392160c2ab002e06940108c17209a05f40bd8c5c85570a5407c423797ce054c60a40f98042005c07c8237090656a460d923b0fc62f9c26b889311a22b4211bc0f900420dd407c8021002e305c60d859f033e0f9c15388fd0efa22545fa8ea917ce07268f9837a838f2f5c1c08bc481f303e401089f9180104ae144802a81f3008407c812b28ea318a095c0f901a6167c010817b23e648ec1bd94751a6e348c2888d3b07d61df46ac40f980422e6c00b95a500423004a62944902b9034e00b8021182d02be0be91b480c30dcc1e6840e8043008409585f9002e0a54122848b00c2182c2cf822f015e286c3bc863111e223f4437889501a603e45e7849b17c103e61b983af2bca1262069cbbd2bca2efa057c5f90b3e182c24e863117222e4c5c788fd07c60b941b983cd09990186122811f02d6122c14a807508160f7c11b80611436113405785a5183902be2fc8bdb0c1a2f241d7889511fa18c2030c1f5034a0aac7fe8feb0b520e7c0db8c5b015e3aba010c01701f204ac24b859f0c161f8c2fc863111e223cc47a88fd11a622d4232889508a2008491d876d125a0dec6108bcd0df62ff4a8994a706e205f49c8865d01a610e421d81c5038e29a4609852f00c2115c373850927de45c2010c12b01f21f8c00b84a9092e167c2fc860b0c62114420588fd112a13245f78bcd06e607240108a9a8393100c2cf85f90c1618c447a846511e6232c45a81070392308428881530a66071421c817302fa304c1078bfd0a1217c416085e70ced07262fc86051ba21daca3686fb0e160ee4a8994a705be3c3406684370e6e146409b81c90aa91326264837b179a2ff424d8bde89932fbc5ef84c91799114600b80f90256125c3f18e4b0a9e47cc3ad845089930dcc1d744a9802e03e409587e30bf2309424e8ba289370dc41d7448d81de516a216d193075f0f3c1f18666857f4c5c4784149a9a60522095c3af025627e450d87791ab617e400b925d048a047c5b98c050c1618c4478886f17e22f8c0be82be875f005c09585f9298e3014305859f09160eba1e0c17d02f63162155c5f905550ebe31888f123222e5c56b83ef17a50aae3068bdb055618c213fc17d0efa46d20f7c28110cd04ae13f8017025627e4a8683c1075e48ec1bd859f0bf230246018bf10efa05f40f791b4875f0f042cf801704fe04ac4fc950d0bf210b4074863111e223cc437885318122a3c3dd8bc117c603440738d87175a2fc41c480011ea656bc5e983af07e25582216c3c1002e09fc09589f92a1a167c2fc8c0917c610b45f880e710ee)) (q (ReplayFast.packedGroup 6 0x2a1c1bd824504aa0f3c54d923b03ea1f8c1f1840b054a0b945658ac10efa29f217dc2fb179e2eec122920b17be19241bc42fb8222102c17d83150fc60c9c0fa82cd97de497408f80ed143601d45f08be90e3a1de4ad482cc864f3c645f742cd8b2e0b3218ec5970c610c56174909485f7102c1ca876d05f61f8c9ca923b125a181c37d825503ea182c1228c2118360c5498580d10486304a18accd919ba4c2c32e83138486335217dc245081609540fa82fb061317d49ca42fb8c160ba41f1837b0c6a48ac47883cf126a0bce5e68d6d177d0b3607a82e9091e23c41d18855262e0cd416642f1872a17143b98a2329221ecc3dc82fb27a108c63148395011a1dc472d8230854b182c20a92291116165c49a8aff1ada2baa148c8d1091d044608882910fc60a6415e8b648533091458d429194de2c2c8f995a121290446088840b0c5a49740ae87112416574ca8781f50b3e0a4414bc7e317dd0a46867922f0b990446088815d2416574c14887e30a4d0446088827f179d044608887e304fe0a460ae807517dd09fe905815c82230ba40ae920b022223f444a84170702108465d411182ba482c205827f15a20442147d5d317d104460fa84410c4e574c388860702d621b480683b50266465c95884fd02224e4c947932c805300a42f7428585d24e2213fc5a90b9d09d628180e10e2a138c4ed42598e5a1d1210bc50927d90716769909f212e11e4a0141c394561ee20c5c5092b6d04e60c594d8822f0edc9a8409ba00a3fac0db8eae81330044981408599be166466d403180621084042405587ba038438d91bf237a276ca44850307860efc14293a300aa026418e938b038604f409c93f10136045a04cc3dd29120a1428180e10e3646fc09e81390132045a07ec0fd28ae4efa0e1c3dd0eee1f2c19386fb000e0a92042c03123e6070ca4180310386102c04281ad298a51240b594d3045e10ac0d28b29038a54b41ef8ce71a1e31541008d1e838b0a3c08c8fef1fea1f944a2886505e1070e6038bed010a06b401883dd06e61c4c2a787c50be205aca9682a91832307c60885a70872409c3d5901c810b00c4210803107ba0054042838d28c2133c20f4085806247cc0424157916a1132042cc07042e00c43898e370bc217c40eb8015010a07140ab81c31a32339c6878d150e460cf41998d1a838b00c40eb80850c3a071210bcc070062021400a861903ae38dc2ef91a902ae07160e18d190672339a0e1c03103ae096460c415798d2055c63a418d80b61b64696415784b23152042c031045e02145c5948d1a8d0216018842101090406a84818d05dd021601891f303ae08bc68f82591aa900c6018920b179600c4a3a808481fb185413f4085810a03f4080815700624e542ef892d0e161c0c37d83db28da1db46038c1f084a070c61192d5043201b436a87b107262eda0e1cbdd05ca0a041b883ed0c2a1df40be91b511aa237442988790e620d1410e8bb705e64a1a0abcc19010a03f401887bb125a1c2c38183db28da1db46038ba1183e29545db8c2307261ba42c6410180620dec5fd40fd806200541c680fd180d02160188245184d017e02f86c105b900c601887110a064c245db40758c0e1c443e1876110da0ed438b8075010a4bb402d4031806252346038031035a03f613a8c1881d756fc075806f1d39020e080951480632f2c5f6803113f2152ca6395d1002a309c04183d728d62f72041d5810cf21582018cbcb17da301c184803116320dcc0418227023e51b41dc8bfb05ea308c613877d24fa085c38e82e514ae2f72041c03106122c645fd82f507c254b40b5837303ee0f4460f838f17ba05d4083840308ba30643dd85fb062a0e7c374838318464c6c0b983a9010621a445a82910626176c14c82970995020e4158871038a070c1a283410b2a169c0418779048230443d781570be2142425687690ec203f21d4c2f507c20dcc20783770dc6223c3ad877908ca511c3d7438381ce05f42cd8382862b0dcc18a438f87a20a0417283af1b9a2232184cc07006238b41d4848b02ea00541b9854b071e089c6138ba10612308a1c7c2f506e656040b5952d071e371c61382910ac320c491e8ba085230f4443482910fdd152e0188bfa88c71c0c385806d043214721d4d5810752152cac08227165206946f28bfb08c62f722a5c38f05ca2f721d4c54b16ae0b94703431582d654b47fe425ba47a21ac18a4031a89200c20bac6070e22140c38b825b0f8504c61fe8dd128da1c0c3858d71077201c41d48f0c80632edc2b0824b07121ba40ba803107aa09f4a33827718f204c43dc8dd11e0a17322b0c56107aa140c00a856d180d15862b0838907aa140c2849081180e15fc163950f23f642642c182e51a0d160e669845519bd15fe5ee82e5187e335c30e8338871f05ac1c7456d86e62fb22b0c2951a8e2e2c6858ce31a3e0b941b9838921010e3ea968ffa86b30e3c1eb94010eda0d622aac0ab2359152e5b68b5708c62d8a297d45f252910b63b0908e86ef0dcc8dc8060842f2fb4611821717f5096613a825900290cf69df88c306990cce2dd8247848e542212cc7131c6e177c2a785f1055208bc5ee8c1f1822309c21c84b10e460ccc5d091a917f60db41bb82591e260e745db4259a2aa44bc87a839d04b10cce30c833284eb005413a833d085a122c5fd8c2717da) (q (ReplayFast.packedGroup 6 0x69c0f4815b05120c84a6041a780fe100c722818f2a0a0e5415084cf23c6062408384cd01b204640d685cb039e502437484cb038a3b8480690bd21aa069c870416180fe042c15083951c8a063c0c484330806041c11e81e902c204aa11ec07f02160a841ca8e450866100c08381cf273e0ee411e42a19c8a063c0c48433020e100c05180ab025508f69cf83c30269042e905876d00fe0e54316930b0955037e2fb86510a224c8a03fd1f3060a074c245807f2416057418281d3282a127c587407fa4760c140e9848b2416057410a801702160c140e9941500fe2cac5bc8b89047a0f9487f818506f62dba03fc10b2416057410a807f06f6005c2328b1680ff482c00b810b2b4a18cc478893502ba0c140e9816916063a141f990ff1aea05cc3bc8485161901ae03c82f706fe037c03f806b0d1e4f2a11ec2a1047911962cb846489b70f8426d44e39d0a3022196cc211d0a2fda11dc3e507d62d9a0b4c017162d042e18281d303ae48ec9058017060a074c271810b0212100c1ed876d06f61f1c49685df0e16082c6c48169142a292c11d832c8a8f0c14a0a81d289c70c140e98403232e177c9ca44d98bf22c4a16fceed05be3b9c5548ecc899f093c36e827c89971dc43b2868f00f2295a1c9c59f072512b623687b6837f06c40df42f985f22de21c9c5970b3a2dea11dc393047504ae095939887870f0c9b044a98cb6195c3cc449d8b2e2dfa248c4a9126d11962328b2683a751d413f849d03a6127413f8171046a0404256923b048a0f8c8f9837b09221192256c235093a09fc0b88101095a48ec59344ad8ca223f444a838123e62c7224ec27f161d12462fb8597093a43fa232cb6b1d0a2e1222ec5a30bc5115e9e5805a82e351d40b844478dd21ee2215c5a507b30fc4391833882e308d41ec8c05085647cc1228bc90bf20b940b88c248857482c1ec8c16883f05745c04417815e2e021ecd20b04aa005a1e9c59317450ea600f8c1a822b1b9c2e580ad2b6e1edc08a81e4874b30f42d18c388427148410943a38d1a48a21d0c5f717390d2e2cb834a846b2f3c088c111291a08d21c8c5a30c610d66323835886bf0fac1a5c18511d10d16a628bd8865717140b28395092218dc77f418b97aa02b4373818b23be27d45d34327a41217146ed8d85074227d4055927f072108d68f98111020208d45c842fb8dce062a11ac235048a0a665e982778fc62f7a11ac25506f609145ed823197be3a145e841fb8bee2f620a4d5d1029104465e79475022209fc5a681d38fc60a62088c32716110406088810103a607eca468ce483f7283c5e941d3820207ec3148231046a38a405e8b4902ba074c50d4235846207ec080811105f62d32118c2bd03f704040fd8a0f1692574407c41fb8202044467283451699074e28192170e5248b43d1834a833f07eca84415fa72657d2080c111020227e45f1402d84ee00b463c41018202057c11a810102be08c4080815f0fea0444080815f149a0e5404686df0ee2151c71c930b00f6243c0e781d323e20cac55a8d8506bd057e080811102be0f4c17d808d24ba286c0cf8b3285f70bec0ae438f8dc2111a1afcd6719490ce617382810c1a03d494a945b10b6174c148415f857a0406088835f071e4be419c8bf10202301460483950e464efc49d87f702be1db4601930b28d22ffa1c7c35f0222283c1ca8a8f0eda482c91d930b1802300c8f98bff15e22f0407495af087203447c0438dab5623521bec5970b3a34d21afca0f06bd04a607a8129091d0d7e0888b0f068b482c07c4327a41602ba17ccd6d16cd0a862cf85971709044608882a1179d044615083450222243c0b9936301de293403a80ed14361c743bc8be717d616cc08f88c1064e2fa2165c90f26c603fc04a80a30312101c31492b101b20d7a088c2a1052e0be41a282a102220df45f7860d0a421c8c49e893f10b223445f385f90c5e0b2c5de854f07072fac2cb8be885970f8c1728281059609044fa8ba885e31424178437daa122fbc0fd8be6868b0a841a2815d16150d161a282fb02210d1615082f901f22c2a17cc2a1052e0a845f7832508422ef2150c2a10222482c17c83410c920ce426c823517b62f445ec8bdf0c16165c3f185628683057458442f98202005a178c0ad23ed08d620386290469057e18a83d905e1052e17c815f029624aa19ec2e524550ce61ff82f72a160df40c892a3058e115a150c245054108d69b1890f256203fc0ad8095011a0e5411a42fb8a06023436f870d0e8d0a8608891f305420f6c17d87e3247621b460d8c210eda0e549858af1182610e478942fb85420bec9058bcd18360b943b68395062a4c2c6108af1143a304a17dd20b064a0bea150c2a10fc60f6c436815d05310a86150920b066b02bc58d42a186f6482c3b680af002e24b45838b0d162e1bec1e782e5050235b40488939160a0dac42986e9288a0a82199c5032b310c9e3fb8a2e862b0e546ed92090b8a46ac0558d84820316ec08042fb8b262f12080c10102c204040c980a303c10b365a18593168d0a96ad48c2106f22f1a088c111054a0b348f98acc859b044415291f3084208bc56f859315c90a9608882a523e62f3a152c44123e60e9416641118222102c17d82a5159a0dec122825522be15045678adb247607d43be87e315aa165c55e42a585f60444545840b22be) (ReplayFast.packedGroup 6 0x4ee1c58158826b01440c5806588061094722810708660192095cbdf01d70cc40c580510107100c2128e45020e019615085e70bbe063c0c485c5027604d40758011010604ac39587270e720e7403287b881c7038c1928d2081171afc045418baba601420a5c517048d038e2ce8670819b0d0c12089f480a3062c0a580e3031601440668bc7152a2f641c08891103617ac03a8c148317062c78c8050831706740c589011781062e48080e3033a062c02880cd03ea2f4c2cb925d17e203b41f4871d0671077e6ad8100833b033420581f50ca223f444a818b00a2067408083cd097e150c1fc419d819a102c0fa865111fa22544798511031617dc028819d097e077c2278bbe83bf12fc066840b03ea182c028842f07560eb440f844f096212245fa419d819a102c0fa865111fa22540c5805100d62ef421783e1089e2f820c5c051080e18a40668a970ca223c4469818b151e082c0b9819c8317033454b865111fa22540f180e39ab6014602880cd178e308454a818b1aee300c1f3842f1116224c49a91d911a213043bc83210326100c91b80ef230a173c2e985950966038a0c5c0511842033454a8bc70316300ca4183208317014460e8c21019a2a545e3806b17d20f9c0a6842f17ee222c49a84c1064206443bc818b176501460ef8051019a079c48083151811079e4808a8e83c72a1c1c08a8883bf01440d58101079a102c2fb80cd0c1a067cad7922a83570f8c1f38bde833f2a6c54383251511062e1c394e881530bcc0f1819f04250146066867300a224040fa40518bee19cc30680cd0806088c31988fd112a23c449a81ab032201444808c0901521de44a38bac80a30334035818b079a01445438bcd12ae000600081a680a301ac066818b079a0644306863311fa225402883e7054e09cc217877906d60756a748a8480a3542c084819117723a7c0ea8387040e077c0f380510c05062e0c58bbc835717dc03582f3035636cc109cc091ada2fc20f1cbef1ada2f820d5c18b033f12fc546867f17f9062e545837917dd03360c580cd178e052c4b18bd91cae2fdc1788100831724040668a4d12c6040472b818b17b62f245fc82f11809062e2fb80cd12c60b2c185415987fe084a0a6cd6d230e12fa066c0cd029a2f646108bc7064a052a0a6c0cd00d619cc722843302e62fa46108bf7183a0bd4a1f836d0297300ca308bb28223028c17740d98c1a2f6c60b8429105a0b4a066d48d01b203342fb860d0296542ca87819101de0974088414b81b203342fb83090356056408885a32a1203bc0c5814b08ee30020a5c325033d036606680d903c604466028bdb184a0c945e440d9819a17dc2cb85110ca223c447988fd126a232c44a811123520b1c0c885030e2217a42ef85e70b56139421b80d90a660bf40a641118ab2044414d8c0907022f7a066c9011c8a06240c786730c1a10cc08382a100d6052c11680cd180a2fe42408c16864336c45ec4315978236c45e942f187a20bc2185c60d121e05cc9b180ef1cae0c2c18a890118010c2e487817326c603bc18583158b2e12c431788f123b2234c27c8de9145d0c2e08083cd17ae2f145fa82f185ca0db4241409186da024212ec59705e21eec2cb83310c5e23c4054877b0bc647645eb84050962116422a825d1bf90bc660d84b10c5e23c48ec80e308a611541788c12833f2f140cf8bc882b318340ac85e317a1056630684d50c5e23c449a87d30bc61de45ed8193257216ec8ef815883571834184806b045a30940d5950903261654081857913ea2ee2184c06b045a165c30581ab296a0a6a0d5cbcd17fa30245ef836d035617ba066c60d2b52165c09d81350a12033431788f111e624d445a824d1ada2fd42268bf2849b306c2268c12845b04045f7867308662fac1fb8be08447165c6d981f4842706442aa81e72546028c17e830a833b067451741e3876654120d5d2270c5d05961728ba482af18bc9128597181d052e06c822282230bcc5e4409d82ae23ca035c30902960c1403f839500d605c4080876d013a16742cb923b261631b204ec30502ca02740a5806b02e2182c08081110c66066647e889507022e5a04ec245013a052c182806b02e20404088807f02ca30dc0cc83271879066632888f111fa24d444a8212813b0c140358111029604040b28c3707c6320c03f839502e2182c3b6809d26160e941d14165a91a01fa0a5c30906b20c14035811107de01fc1ca81710ab248ec12282a306f61de4196859725c20c540c28bf0821737748c9838080d701fc0cc89fb241208b42e28773072a0594085832b049a194c0f18eff029624ac0d5851900d502762a88a610c0a05941ca85c5140a27ec28d91ab03c602740d542f79996165c666421b8cba33620ccc10b00fe086c1d08b9d0332165c12a8b9e8333042c03f94cf172e0e5412282a303322e8a10dc3db00fe0bdc1ca876d04aa0dec905824505461f14ad4877909521c0c10d83158c2218cc15388f1184a3c545fe42f780fe533c12a837b048a30142718bf0843716543dc86e9043638f202fc72d00be573a151c3db0eda1f1c2f087c50f623904151423d89a61ed20f4c60f07ce0e8a08ac5090229073e69c85971a6d058e41281631811071617592a0834f0bac5d241618cd2403c61d415b830a1892085c07f03e2100c0858e45031e0a841ca831502c2))))) (q (q (q (ReplayFast.packedGroup 6 0x30dc62280d918c5031e01d811f018d04ee5c880d983321952063c00101ee00ec31680d9015a142430285c30242374411391f70a7a51b438587030c56478c1dd8919018d04ae5cd83d31721036609d80f70076089c16880d9025608c42ab83a882570004054812a827700ec0988c7f05161cb42e294e10bce177c23f86df2a421cfa098cf1d007603dc30285c5024237443b58131044e12a4a3683b507723c3428c944c825700040358b93019a04aa07bd5d3007503365cc859d044e2e7a054c5f9173500ee0548c030076168c054806b17fe1b9c05682171af2018ea608bac807702a460180a9027614ec06680a902b604ec308853b0c6630044788935232200ec02f8c0907e64c149f994d5157a197c0b980630ef21a9c3dd89a911e622d4478861103da12c407b871f08b2221460285150a26163c21e92c7098e02b4284896c82b702a409d86110a7618cc478919102ea063a09dc001172d033618f8bd2815300ec05480cc826f007c11a40a980d604dcad480a9178e04ec2d18bc3015a1b9c10b8d7929822e9209dc06b177a0f341f2861121fe27dc950863302e60db447888fd177e2e948c888950992062c09d8bba82970db40ad40a9862e04dcad486110ff604dcad48611015223c431a40eb8bfe0f545d340a98c7205cc30881372b5202a431a83cf11fa2254a9a836b174e02aca6086e903860792054c611015204dcad48635126a18e40b983cf07ca184403588fd112a54d49c084bf06d6062c07584c917fa1f4c374942c815304dcad483e50c2201ac5f480a902e643fc0fe85a323222f9428481e2815301ac5f3865511fa02a444a8381046902a60358be911fa075444a8509033a02a42d18be4826f01ac2818137177a052c44584bf177e0f545d2414ba32205d49188bba826f04dc2fb814b11160e040ba8bd8829746440ba814a826f04dc3088634829748c45ec413783b20f3c28183e50c2201ac47888fd00ea24d444a9535270212fc1b580eb0156052c09b816f0fa90766281861100d62fa40f1919103b1078e2fb806b11e218cc2d18ba917ca02aca608d7923a107669188175046907561e788f111fa2254a9a8ba909922f846b08bef0dd20962066c00100d62e7406685a3173202b437382171af253045c640cd812200045cd806b17260e8409581d90ca9024603a8001171e2e8c1928175172100ee01d80cd2b5216540008b970c2218cc4789191031e00ec0668c012b5200045cb805f18121654308863311e21eec0f68c03096211642dd8c0480770334ad4859500d60244308863311e223f48c888950076062e02f9231052a17fa01dc1d507ca56a43088595079a27dc1b592a10c6623f444a84bf21fe05cc478818b01d6142405584ed03c613245ef8bd500761ba496381da83c702ac1b58bf30b7627d437491e103b507562ca95a90c2218cc47e889503aa06760358bbd070206720eac5950151024606680010b2a02440ea85cf03b32e3c0cc805f17210756ad485950255067611a805f98fe0ee402f418fa4622f4a066c0750199062e1f28611079a01ac950863313ee23c41b5836d01d602ac09b814b2b9205be38e8159a9821ba426e414b87aa2ff2095c3cd00022e3c5d1860f07ce07a44fb82e506da2e345c880e385562e52066c0cd01c60ccc5d640e3879a16542e788fd112a038c1f284152a6a0dac47884bf0a0601ac075817502560e0409dc1d9179904ae05585bb2a9a172ca6086e91af62f546bc81a081d72ee40b28a0b1755038e0008333171903360358be30b2a000404880a987ca18442e788fd112a23c40358be9177a2fbc2fb83cf070227dc270823506d655e45f0409180d62e4a045c16f03e64a42037cf3d06223e9a000c06f000101463b7808c800324040004029844e07d2000c029000207d411380508003022c0c58bc5179a17e40148a87291a01ac5de8bc1079a05344ab8bbf000256ba045d48d0052062c028806b0122022c1e885c50c1604843bc82d1015203346008bf10bf2578a066c14d0a8a0de2054cc1b18122ff42fc84a6811700a40458a9a81232a2c5f38be3074e2fba045c06b0052182c8af863511fa22544788935151e02a42958381071606443bc81d5151100762e1801c8107197457e4029805201be08f805080cb542408180ff00de064c2da8203029500a6032805100521714048822717f101960c58029010601442e28091177e01940454091886604ea045d4c517e1019602885c508160f3c032813b17a22fd4172876b0bf204843bc84c112822254071841106d64c2a041c02900a2171409582b702762ff2014c05101220334014808b298a020c666408b8c1e03ac1f680510b8a12fc2ec888a805302440288029298a3014041c2612a0900a60c58091019a03ac198805106da020c01485c503e2022c5ed40eb80d604043f88bea819b014404885c503e23094045c6272a0a064c28b858b255218141da808b0be5024602880eb056e04040ac818f1ada24ec439877d05ea0fa4a628bc1079a02441b680cd02c9063e0ac8d6d12721eec07582b702020bd41f48e272ac1056602880eb056e04042e294c518120db409095ef28f204d61ce8bb881d704ac075813500a201ac6b6893b10e61df42e28525068a2f4c47281731ba22e9ca928c79298104d6198818b00a2020c080412b80a21714095813519e2) (ReplayFast.packedGroup 6 0x6645a5834b16a507f63058b6903e62daa012c15b0ab20664316802506be2d9a0f9c59703cd07a607693630e3a12320f3c5f91e15078e30581e311b21fe42d984fb08aa34ca0f1c37d0c1615c451784551a69076e149892282df1444258860b0f76207c45f88d5029714442cb834d08aa1f3cacf4137832604dc0a581db02de041c5c98bef0d0a1c446e885f717d1076e083814b02ea04020cec19d0b3e182c31988fd112a1a1426b8b9683b3140c0eac71126122eb20cecc0909ce2e8a09bc0eb029601fc09b8b65032701d40834137820e05d4075814b026e05b20a5c0eb00fe041c21081070a061564075862d0e22181cae9813d02d61f0c3a393090b9a0e4ca2187a9207a156c89c413d8e2248ba070c50301c21c544ed8275080204f2085cddd1619041e085810701d602bca4194c702c6052c11a8b5d069e2d920a5c10b01d6520ca638107002e02bc0a58b55033a0d3c5c4414b821602f41b591dd07ea03aca638107015e191c59c89871661042e075810b015e064c0a58b4c832703ac057810b16e2155c083410b8216052e2458192821703ac0838017015e042c5aa85570339042e0ea80eb00fe064c08380af052a052c11a8b3d02162d620a5c1070c220f340a58193015e03ac14a8b0c83ab08bc0c9c19301d60cd20c9c19301d602bc5874193815e03ac589819301d601fc0578b0b020e0fcc07585f909d603bc0ed419383260762083c0eb015e2c0c4fc810701d602bc581410781d601fc05781d51616356c07580af161e041c07581db802e02bc58b8b1b03b6053438e8b0d29fa2c120edc18f13e22c6a0eac0eb015e05b40c980af01d62c3c0ea83cd07c602bc306818f067a2c1a0ecc0eb03aa02bc306818f0c6a23f444a8b0f015e0e0416641d5815e2c220e9c14d1619064e38980eb00fe005c057862d0a9e05ac2f8900d0b9a0aa409990cf0a5a16745c14189897220ba0b6c16302022c8208ac4210001044611780008207075c000409787ba47cc389816d1c9651ec98487470af64ce436a853e80d316ec123950900d2147c088403ba61602b401d83c50229022e26a8cfd07d2349a034c5bb048e5414a84862700ca025c2f085ed0a3e0ed41df8103011601a4aba40978326078204ac095012d03ae000822f01d5055e0469363121e040c07f870f03120254034823281d7523400083dd0e26108491185f12b5203ac05589f5073a1ba496381db0e7e2ffc29c8c1281d71834000871307ba1f143b087c90bbe1784911947b084256a48f981d702620a1c02d86d50e7e1c7435c81d301d62ee41f887d5127a24fc3fc88d10c5e16540cb8157181a0d3460e40eb97a62f7c07581ab2939074e30695a917ae306c60a845d1815037e2cb80de838f005c20f41c38bee0e420d3c3fd29c5067e65c85ac81ef574c07b4149835a05220cec017082d00761f2801c8333085400a418f82b6136201cc1f10071062e3c1851c82e308d4673416f835a09fa0b1c30503a50576182817081f306b407c40af835a02ba010c4bb0041056e0d6815c82b30ff4135413b87d20ae2098c3dd2a9104ae249822081ef16f413240eb97b2168c5ea40e3983602445ef40d9aba21a4c22440cd884e2fd2000d48d0001031e2cb8b9c80bf12bc09e403b8dce085a015c60f07ce27da00ec3f307de33f2000c01d00760004015805e812317e4209405f8226122c5478b9701b2056a015c001003a2e5c01d80ef0056300402f85f9063e13ac5e983eb29862fc202fc01d1812000400e8b9707e600ac60085f9007603bc275402b803a00ac03a8c088057000400e8b97007603bc9828837127e14840ba8bd2804702acac1401d807603bc000806b003a008c015861107ca07fc8c88837111624fc0638091178900ae074805f1505008e00e803b01de008c30883e503fe4644445802b038e02462fc95a28057184407783e503fe4644478888b012219540358be7097e2ec40158bf4812318441f281ff106e24fc8c888f1111601ac32a82bb17ce306ca9a84bf1b5653541b58bb117ea1de416a4023803a00045c78b9b004604ec5cd806b1726195447e94c3112a1a42011c001003a2e6c095800100d62e4c32a88fd112a2e3425f80e2803b00ec077806b0122007430883e503fe464441b888b127e031c5438bbd079a12fc20a8bbf2b5e069c01194c31799031e1e78a17150a0e04a9a8a8b15120db4546802329862a6a00ec07500022e3c00e80918076024403a85030c2203bc1f281ff2322222c0ba80c7179a007c5dd40c780d60e040754023a9aa1c7401140a982b253ca02fcb8f02c2161a01dc0010076031c02f80e9151e2f045cb8c0101a246ba02fc131018e00ec05480cd22be0c7c02f8a88815300045418b8f01520f3c07b4131818e000401d813102b72a3c5cb8c010bf2058a098c0010076031c09880cd07ca01ac8af819f08b62a6c549865509c236fc546871d29fa2a12098ca8317462e3c0548378818f01d406340f78c1a2e3c175922b07c60f845c88b951e022e32063c0010076031c5478b9701b3058cae9853a818f000401d80c7150e2e3c066c0f31fa1031e01d801d05da00ec0cf86070e2221b438b87c3076a0ee43b08322803b00045418ba307ce0de421783a111261c44468801d019a173a01dc0c7023e00ea063c0c7000203dc0988c0901b22f4c19d8c0081b3)) (q (ReplayFast.packedGroup 6 0x18342a08afb007e2a84567834b15a900fe2a08093007e2b1464182e503ce165c563403f95f600fa049caa515d607cc574403f879a0db401f840f1556024c449407b801a122c117807500f60af40ad95a1022612447df407b801a018c0fa8075052a08bc245862d0156023450d80ed123a1c2c3bc871d015a014402f8bd080a3023436f807b156a1d1c028850c80bf1b8c72e805e815b0f8c17480f500be2efc140849b17e9017e305836d00be0172055c00d00c607d403a8295023e08bc24580ab15a602b46218cb119d60f941758268815b0f840568185007e23a41758597196502b61b68a9f188e01742cb8291112502ae006848b0226018c0fa8075052a08bc07a80ab0159034e2cb8536815b03a40668f2281570ba41b6803f00ba224440d81611cd1024e2cb8486811703d414082e70886175202fc6e31116017c0ee40699cfe0e7a032c6ff120d014604686e9073a172c058806500a209ea032c65709fa172c1c7405f8abe1ff202ec3cd27bd008e87e90f308f23b92006c023001a5234ae88016801b0174011800d291a574407c8b1680bb01d402e802313fe003407f405da91a008e011817500be1f8c02e8135002e16ec0328bb880bf008c006817500be008c08585bb175a01964fa839d29821ba412792c30ace01b432c807680bf005c056402380be1f8c09a8023002e140c02e80d280bf008c09a805f002e00340ae850301c20f545d6405f97a600340ae8be300460174045800d02ba04d400b80e10a06089c43687110aba0f2c984875b17721eec64d82f50a762c3c6018bc100760dbc2d281ee8047017401187e317be017401187e3001a057409a806500be038429485bb00d227d41ce94c10dd202ac8ef87b705f6024c450873f05be1c746a4858918e101a6006815d026a01942dd8e4b0e2638dca3d81310ec217c42f085df00d1019602e80230fc604d4294800d02ba16ec0328bb880d30a1c02d82190daa065c39f406593ea0e74a6086e90f6e1ee4940800f29e1008e09a85bb175a27d41ce86e9088a008a02fc06500be01a209ac00d00ba125c085c00d18090176245800d00ba01d403180ff82b62c5a056cb75004234e202ec00d02ba01740318bea80bb00340ae805d045e0a540318c05092a10645cf8bdb17922fe4172845e80c707ac17083bd076a062c23195870ac901760068f1902ae497450d890f123a1de40b989f5180a2f6c5fc81650dc5010629d860b172e300c103831c804b179c020400d801a52342a3800d291a57444fc944902b60094a41822f16362c0c5868201161100960069483001a52344fc94492ba219bca6280250a120e4c0ad860b00ba18c2012c00d291a5124ae8815b160a0e6437493090e8a00b435e802480bb23c48c8810b160500969aa802d0d1208fc00791ec801b00343b6923b241656a40ad8559004a1f8c6008b0f18060e5498582a315e22ffc21c947f0a0e05ba012c00d125a1bec3b6923b241656a40ad80250c16308458d8c1b0b2e0e549858c130872269c318400d80c61f8c012800d2ba6056c58d800d1ba21dac2a795d30c0a018c01285c505a204842e286fb0fc608a4305855917de306c5e68bfd0bf20f8417a805d0a12304ca26947f0962167422a850f1cf2445c73e81db27b501763f18bef06da04d484d400d80c61f8c012800d1636056c28180d2801b009403187e3001900de2ce85971a9900363058bef1842273c2fb85970a2202b428485030c62304c60d88f111e623dc258843908aa476446988b5119622c426284c709ea1014534856b0a6614c423e867d0dde00dc35380c100ba04fc3ae800c815b2fbc05680d38e224c245dc40ad984214442cb85f70c16306c0568c13026a034a056c5f7087218c447988cb0a6614c41889071280a42aa031c063015a574c07740ad80c602b428481d501df056c58740ad815a140c07740ad83aa03ba054ce9b1759018e03180250152374439d9479073a2eb2031c1d901de142437380ad27da501403140ef86fa14ec012860b1802300c6048bff0c6223c48ec88d3029502a604b8bad13ea0f54acc94310151025e0eb809681a714442cb86e7015a172c98595b70f6e4fb43ad84530ef210dc1c6959e8077054c60140258076034c0fb807f0ab2122c03a811f052a056c11d8025034a080c0fe81851bca2c2c6ee818503da0f3401f836d05ea04ea069c03b01a6122c1178075023e0a540ad816d0c162c2458a8b0716060f8c2cb82e503c5034e01d8b0f00ea056a063c3b91c65028e2888455089a51ccacf403b848a122c1178075023e0a5401d80a3018e165c2ac838317ee2f1c2288bd8818f0f94ad4860b0c6223a44788185232248c45e840a3ab52082c04ac597180500ee03a811f2b520a54117848b048a182c01d80950146031c31840a391fa22545c78b91172a2e4c1b683ae812b01d408f848b0ab2286c0769363121e01ec3bc871d01de03fc0b9809501460bec0f495a901a507a62ce85971819034e30580d283c7243c0b9936301de03b438e8a1b0ef2078c4728bbf17ea2f4414084b103d1078e43a88770ff2236c2eb403b823e01d42ac81e3015a0bec01d839d185a01ee03d8a1a83c72e5c50d80ed26c6243c3bc871d01de05cc0f1420b8c1618c447891911bba348c0f38ce8840f23c48c88ddd17e1017e28486e7015a172c02f85f08407) (q (ReplayFast.packedGroup 6 0x140c140398eb61f1a01bd1f300d50036002800d00ea02ba006c00d000a00dc0c982bc806f0014088400d800a064c245800502220032010c005002e16140004013800a0004587400d800a124418740058026003401b8051241648ec0028021007200fc3f1807f0eda24b41ca82550df64c2c0fa860b008202a466c831319b9010601b803f0fc60144905804100fe1db41ca930b000a008401c923b18360a940688092807f01440028021007200dc90580f92476004c3b6892d0df6022c0548cc9007e334466583950c1e4c2c1218cc6811701443b68037241603e491d8041002600346008c03161e03441ca825505464c2c0fa877906fa028c5ff40399c961c4c18c8038804300dc010817701190016028923b2416010401b8021000a0034080809d0fc6022c63b409d800a0404046c02100262e5a028c037019d010604680378916001411a8245001a0014010809d006e004c117811f00ea018c61a8c53015a314406981f4806f091455140218042004c00680e1247601fc0e4876d04aa0e540fa82a326161de400980410fc600dc0288bfc808307dc02040e18042033e0098005052e2f8a046c01301190086122802100260014006822f0916047c03a8063046a07d42808835103602b42b785971a2e17ac65e40ad8bf217dc68b4021848a18440098005001a122c08f807500c608d45708adf03e607d2009d475298e574407c800516165744a63800d0c5a004c01080ad000a57444808c5107ae108c11a94c718ae4cfc61a4021815a5744002800d0042240455140ada8ea531cae880f9000a523400b8b6516ba2d841f985f9298a2d7c2cb88e9030a51245ac40138b0a004a010c005001a29e40108ade813b00140ef409587120b3a045c5f717be2e8c60d856f0fa2165c2208bcc807f075c0454005813a00fc00287e301c202b2002c09d012a00fc00280f9161d001604a80050e22157438b876100f239fc5d640a9801a2f043f1821a813b00fc04e800503ae02545e087e31799027607f800d000a075c07080e9012a02a4ad4810b0fc6183c6008c030962034404e8bff0dce172c06781f5024a2eb204ec09d038504961ce8e9b2a3a4b0c3b484f68217038405495a9007e025407f800d000a075c0748c0905d6308460d860d01a212c404986e70b96033c0fa8a1917fa01741f0889123a604941618ba2819f165c288848f1b3236749b840938c1a093460988b5012502a601f809501c203fc0068dd10ed6089c16886fb03ea042c3f18c0101a2033c2ce80a917fd042e60482eb18362ff42fc80d1297e22ec02e40ff807e025404640e1800a1c442ae87170ec201e47398328819f17e4a898f2d091d0256a418004812723cc0e14005807e038414c8005007e024c04a87e3084202b2049c00d000a11043058093007e02543f183cd07c60ba47258e3708421d6c2fa86051842306c2cb85110a6a18c40a788f311fa232c44a8531081e10e45dc836b23b6304a04ac00d000a110430580e1012600fc71b84210bea18146048c030b2e2adc6004005807e001413b809480bb0db402e409581c200145e9408b96821f8c5a3400581c200143f18bc1011600143f180e1012600fc58780f92ba610ac601408b800a1f8c0708bc1000a1f8c070809301164cfc600408b81c20f4400283f10fc61eec049800d2ba6300c1ec87230b2e022c0fa82f50a522fc2002c005007e0254056c0f9163502560028093007e03840cf8c091636574c0d580611a7a308444985f70521001601f8bcd012600fc070819f07a200146048c1b035603442fc828101ea17ac29b8815102e206c42a91d910a622d444882c9080a0a7c91c83af048211a410e8bb906d626dc6094005807e038460481ab2ba630844e7855d0eb621b41dc87170126067c00680f5000a07d429485bb17fa0db41d88bb90e3a1ba41ce87050409001607a860d0bee0a0429a859702aa05443188095067204a447888fd019e1c840028855112a107416483af10920db498e405f8aba1d8443683b90e2e574c38886110a02017c8c8871d11e21c1402d8c210daa070c39e84fd1825004eabd8013299a0efc09880ad0a19038632380e081db1ee43db946724d2499493f8a2b03c903865d3864707ae00fcae880f9060a038409883bf08360e6c58240e1807e574407c8b0512022e34a2495d1012600fc280883101c21f445d240e183da306c5e2867917e902b618695d5056a0e5a04ac127103a123a049c03f01260254046803f01f200344808a6e81570e2c03887b6812b00fc046803f012603e4006948d14ee29c453f833b1501024e01f95d1011b00343438a9a80f73f8c7db85691fb9017e28080f107de14ba028c3eb030a1744474403fa98e01446ad803f001a018c117811f00ea07d45e98a8f0a76183402f80950c61017e47b881b178217ac6004051807e0034031848b045e047c14a807503ea340c02f8051154e2b9c579859706bd017e6818c4519ee165c105405183ea340c028820b05ee1f440e740519a06319463180d3186d00fe01f80ed0e3a286c3bc8d5b00f600343168063045e0a5403a808d03ea24740ad870b01262b3c53b805100bd024e316800d007e018c11780751ab60a5448e815b011a1c2c04981f500f603b438e8a1b0ef2017c54640939ab60144142403f80f60034031848b045e047c14a807503ea) (ReplayFast.packedGroup 6 0x13e000804d0efa309a026c00117f5011e30985110b323762018c00100610106a2091fb268a566c0f0403f8ed651346e840398e2215742d5804f1ced00de0008c88803f007c015c001196d00a6000957280430004653401f80022bd456482e515b100361ce86e9001a519c96184ac802f0e2c12586e928ce0032009c2df194900361ce844680170004945400585021602000c001000a00da000c005012202b4005860f00022f8c1f3800d000200fc58580f9151600140208bbd085e224c4688523051d002e000800d17dd0006056800b000a017c009801f0042000401f802903ea005c1e6860f000a014474c871d0e2201a48534029807e00142cf81d28003008400f801300022c3c2cf802a800300340028001012e165c1098c03127e54bc468817f180100860108028805700ac602402980160ff400f80130b2a00a404b844103ea005ca8786070f2200ac01c8517060e1dac9db95e10a9a014c9798167258e051201cc0390b4a2a545e380db173900e60028a6f1606387c58a402b802e2c3c2d285a90126300a014c0130b3e165c2ce803f162a0b5c588401f8026007c006800517fa302417a83cd097e0db44468869007e34f458d80f90b3e16a461280a31825007e009800d003e34f458d80f90b3e16a40148c24803f00340028001012e0f742cb859d1842304c1c5876b24461c64384807126de007a014c0471825004e00980218016001402f4013804253140108039005600fc006804d011600fc0148005161a0534009404d888254bc00280af03a60272015c021298a00fc01c80212ba60014057818f00562c3a01cc021001a00e40458b1a80730034002809700d623c447e82d1126a22545fe84bf298a084a010c04d000a01540468021012e00e41e680511d8209ca028c373087500e60268055011a008404b816b00725744002807e8073002ca418b0e804300e4002814d07ce183c0058bf70bee008404040398c0e003400280a911e223cc49a80511196084c6b68b0d07ae2fdc2fb80388153001432895d11805023602a804d011a10840028001005617dc1628b1480570f9c1e6800b000a0a9c01595c90ef20dac1b982d516090236046816b289202a201cc0392ac902a60028b0f00ff00ec8064055801a01fc02a83cd019602a404b82af001a001426d8bfc81530f3403f80050c1602a41f084e8819701541e6840b00fe032c22081f52a1e00340028a9b179a07145d140cb80aa102c03f800b001a00140468b1b068e0672046c0510099015602695d100a90136ad48005015e002c046860f0c6623c449a80cb1ada033c1e683e7054e00acae487790e3a0134040c1d700022c32026c36b000a02bc00581cd160a069c12b83fd000a000409c83dd05060f1c90f80810562013415640cf811a56a4002860f0c6623c449a80cb1ada002c067948317e1033e00280410002512407740cb800a02bc04b8168815b0f5ca35800a811b0014057800b02060232054c00d17f9023e20180c304ae470c0478368814716c4aa893b6813b003400282f916e220b40bf40918016017e0ba81068083075c005403f80160014081401f8b8208f2005c00b029200fa005c01f007e002c080804100be135c002860f11262344291809117b1017e00f8bd2807f00fc02f8097800a00040758440807f007c01f948d161100fe04b801f007d025e002813700be00042108041003e07ec5e98bd90e260f9c002862d0b2e032cae44041803e010202fcb09003f001400f818300bd01ae00285ce80bf017c0a4805f003e183c0058101000a025c035800d03b203e204bc05f003e002c08080050a42250444a84d7151d024e0238bfe80bf002c4fc801f000a060c02f809d0126028c00f800d000a140c1928097160d028e02f8a6f013b007c028800501d6164c549405f80be2c3a049c005020e29ba02fc00501d62a3a00fc093003e06b40058101060a05ac006805f02a63082049c01f01230034045d5d301f1007e006801f00a22c6a02fc005201901460028114803f002c0808005020e023400084410116182c02f8005020e007c028408b811602360068b1a81170154480800a80bf00342fc8c1a80ab0034604401f800a0f8c0c0400b803e2e4402a80050016574c083405580be015400f8005001603ac0b183a107e2183c5c98b9d0042022c5cb406b8e460c6a02fc01f001600140758b0280ab017c00fc06b00aa007c002800b020e574c0fd83f3046a18445ec802102922f4a035c01f000a002c0758b0880ab010400fc005003e001400580eb02c6041c0068b1b17de5744604805506e606545e64021879a0082005c00b00d62e42045c149160501ae03580050016060c541406b8016017e0068ba2808300345ef403f800a574c2a780010681002e002803f0002002cae980af01d23d9c15f8b12807f153c0054021800a128a005c00500420104005842100d600040b5900d007e08d42c88bd880170034ae88421033e2f7c002800100fe0034a80805f001501fe00685f7184101060108005084201ac000852680430014057802114de0d040488041038d0086ad4861103da0014000844107ba1c4c03f802101161eec3e2875b21b22f5c5ec85970a2212f406f408b801a00140714021800a56a401080912b9a540203fca89000a007c028c00d1535010600280af0332024424e9500807f)))) (q (q (ReplayFast.packedGroup 6 0x2c44066860128de303c4068be5181a00dc01f8bfe809f01640664037819a20340b58b110c0251bca2489f9030d00ae27f8c0a8053114c4fe846908de4442006c04d00c23c8a005c029020202b4031800d0016574443683b52a0a15741ce86e9006e01d4210920b28ce04640fa802b0482013c067919b0145002e006800b006f1c4437487170aba1d8403b400b801a10840318119001a57440058711022601347e680db02b612ec015839d0dd201d47e08fcb006e186c0ff883510b2028c02e929501c603e41b6811080bb19d437780651045013607980f5029500de09380ef012e045409280b302950036031800d073a518408c8091006e03a4072953924e60f7438981d702320f1c0058409009a3bdc28686eb045609f44cb84df23d901361e380a70162265c28683c9055a0c0c1389284806f046401b84b70226386c820811a806f5184005805d009a00da048c00b02320244117805d00c2122c0898f2301e603ec04e836d024d024608c822f01d1018608c809080bb046407480911ea500de08c803701250136069836d01850036031806101a6032c0b88119073a01341b6805d1116476405080e902a600341758f7e8143075c11780a32aba033a02ec36d07c201746b182e901be0032030c3d7238d00a601880af01a2018400580a101860134069803100520004ae9809280530bd41f0800b005200c41bb875b0aba024a050c00b0186002c0d6854f02d60282068c06101a2034c17480df83ae028a068c0d305d60032054c10705d60442050c0011ff5027607a809c806f04ec17580f8804300dc010409381d23d44048c15301a203aa030c06113f204a2031c031015d0186030803100c618740f6948328ea013491988310b7e024407f814d0cf20422048c5bf0f9a5744048810b02060442048c5bf01461874919883103da19e40b7406383ee06b4048817902ba018c09c40918c8e02a4323816101e6037c1f5800b03f220cc43980e107f628843bc899d0fba1ca42ef94d701421d8403640618062018408f809103ae02bc00680d306e24e444459191247a033a048c091001602ba048c11f0126089c06181ad02d605e40fb836f00023ff47f5839f021a1ba47d980910c3a0cbc32787790b2a1ebc051875b01e2096c0a4409387d607d456b883310e6030c07380ce8123024c0788090823f05e40d681f7023e09142458063022605ac0d28fb51fd6000407d4061827607dc0a7800b027e0dcc0aa84a500c2358c174800d03ae05120c5c7a70e79060e0c1801480bf017c4f74187834a04cc62d8fea830705ac0d44181907a4c120bfc4c30602068a0b8c00b0185040e081933f02e1034605780d1019505d60ba8c0a82ef05dc0de81b31d4505de79781b71d4105960b29023206a11d4819417582a62a420b2c165207611a4814416588de05920b9cfab1f2a11ac7cf416d836e11ec0de8ff282cb11ac8134163a2b645cc235914680bf05b402f90250362415a02fc46b00be06c482e40578472015a0a9c0d10019014e30f85b700a5048e22583670341026e04d8123035e06f482341239db606cc76140db82aa02741f78114819314440b2407f901a16dc300851704dd011eab68047222e11ec88c404788e211cc891403f8b3601fa01ec5bd0bfa518c32285e709fe00fa00bc6230c02190c2db87ab07123a2c9b483b5041a20bc06484d129f5003600b80db001a09245c7401781b6005c2e48b06802f06b400b830501b600345c7862328c600f494d8601178e05ac5e28bc30c86054c21c812b1ffd005e06d880d1779003606d880d177a011c58385c902de2f041f294b302462a1c5e6861b1d1220dc49f8ba50dd20e743db92c30ef21f5c425871d177639fc00b82110019048e06d86ab1776011c58394b3150e0ba45c38bbf094a0172023c1ad008d01fe1b981530245011e06d8b07008e2f244628bc702e62a1c0fb80f30b6e2a1c58380db0c8a14145e180890b4e3b6c21f8fc8808f05cc543816f178207dc06d817b226620d4419929b00fe1fe43fb8bc3179a03cc2b985a11db2011c0b1417381b6142c3228173008e2f220b9d4f901b5011e0b78bc101b605ec89988330fee16f494d8bc7008e2f0a03fc0db0c424d945df8b8f0d562eec03f8bc102df191c5d2416da0c644d40d8903882d310d476181bb1fd503ee09280fb02e1059625885fb0872061a0b1c7cf219d0006000952c810b00040424161800232ba00ac001002905760008b2882b70004ac041578002324a0aac0011c590546000889a829f0004576414d80022b620a5c001189505260008af4828b0004677413f8002343a09dc0011a4904e60008d30826f000469f413580023412094c0011741049e0008c5e824b000462a4115800231a2088c001197d042e0008d188213000457141078002344a081c0011a3d04060008b1881ff000456440f980023312077c001187d03ae0008cd681c7000466740e18002326206fc0011945036e0008bca81a7000460340cf8002309a066c0011821032e0008c18818700045f640af80022a62056c001176d02a60008aba814700045ee409d800233ea04bc00118f9024e0008b0081230004685408d8002353a045c0011a0102060008cd280ff0dc40bc83e505d203c410f406b8212030a034d02500bf40e4235903080ab12d481040538c0218fa028c1190199) (ReplayFast.packedGroup 6 0x1c2c381807100021d843e0806d02b20a24047403587720ffc08b806b05c500ce0748ab52036405c80c8f350f9e020a018c01b00b20024388871306a2072401b89f90e161c0c03887b70f62171c3b0806d003e0944016401f803e2a12013c0e91e6e3ad480f901d004311e40ba401f817603a400a816b003a10c479b8eb5011205d200ecba906e62eb200dc03100121c44389870b0e0601c414a800101d202bc03080031ec23d9c3e780ce803305ac07484ef026605d4798400980021cfc37480090159003e36a86df0002157443687610772115a004c0010e7e1b5436f860126d21f243b087a70772016c002c6f90bd21902000c00900021ba40564001800200143a340018012002c018870b0e221c4c381807128920004a36829d015e03a403086bd00410006000800900165124385870300e21c4c3888031000a0e2c3d8805d015e03a4030801f1f090006004800b28921c4c38881c900620002004c0050c8a002439a87a726d100262e3800500a64d04015800f0b92171c2de80090aba4da4ad38005101a05ac00a843100d1003e30080090f8e0ee41da85bd0b8e15749b495a70e061c2c2e4880d02d60054645800500a6527c04a800f00f20b0400c81a1003a006c01381f501d205f402f87a502c615a48188f9d00a20372013c5c7058206842e485bd02d6005402f80a50f4a099c180810505b100760d28059005d00662e380050b7a1724406816b0266400a007c00926d21c2c38180950c021f1c1da83b70b7a171c2ae95a70b9220340b5801519160014029949f0032003c0d08133003a009c35e89d5085a1cca013c27918f236247f8401d97e6316c0be805903e9003e6bd92e704f2003c63c4019a93e00249b4880d0e161c0c04a925f005a06e413685c90b7a05ac2ae80151916171c0028053003a00640998bf30aea1a740138059034a316c7f78ff31e5e38247f6402783ea05d4017817d1e5d00662e385c9004e057c00e800500a64d0430080090f8e0ed42de855d26d2569c645949f101a00bc92f802d0f4a06e42ba869d0032188c107401983ea05ac00a803f0032037403d80c11e79009e00e800500a6171c9a080090b7a15749b495a70e161724406816b293e0f54052925f047e00b483887a50372493c2ba869d13ca04bc019867b120e481c112940700dd007600280530b8e4d042de80090aba4da4ad385c9101a05ac00a949f0c0203a4096811900b20f5497e8043030e069492f92cb0aea02fc34e801907be400a00cc16313ca01ec00c801ba0c6415c235905c803305ec2b4881321ed0026004800500a6171c3b0876926821eac3ce875b0b7a1724a4f880d006a1d1c4c886fb0e22569c016802b0b2a068405d8059003a0d9419b8c9f193a03246504009800a014c2e387610ed24d043d5879d00ba16f42e4949f101a1c7401a874700b6264437d87110f82569c0168027000e005400481a10176016400e8365008e02e400c801b051a1d4c1e480bd0811011e00880990085007605b8122801332ac6478ca9195a321407e82e517e6512465240058e6e1ce44968dd1009e1da402e8005001613fc285949f0a0a019c2248175001216dc2e487ab268213bc92f94670175002639b8005001613fc285949f0a0a019c0ba86011ba2013c3b484491b0201744968739008e0b7c014925f156a519c1ce816b02ca56bc06e4005809e1d843b4805d0e6e374449687390e3a512414a80050c0213fc285949f0a0a1f240338449076e0ed41dd8175008e00240148ab507121edca3387790f220d740fa804d06a2320c30b801d158a2b2c4258662803b00740cf811d0301013600a816b253d00262db8008808f51bc9a0402980523c1c4fe400d8176060a004c63b0f3a1eac1b0836313221bd43a84005852a512402787610ed2017439b8dd1125a1ce438e80310012108409e886d0c0e007c1db83b507760034002879d06c20d8c4c892610dea17cc2bb862b03221732002c01f015e1edc3bc879128fe07d40028047009a03d422a81350b32445a026c1f5003e115476c8e551ca2445c7ea88bf118e02142cc811302be217409a864b026d00160458081000a0232006c38b07121eac0b580bb21123fec8458ed108f604ca004c0310e6e02bca24804f00ba3744496800d002a05ac004838902ae10c47fd40098e6e24b46e89449001a00c40008e370bbe0f740b58015015e035402787610ed2143402e873900c612843ce806502620ac4004818d04fa039406284350cc2097c0268fb5036a3aaa032c6f70a9100261ee8131001209f2031c7b7253e01c41aa835b1ce90036018804f0ed214342338737015e0354a24805d125a1ce41c58a190b9602ac3db86f700ca03a40318191248a0032032c13107ba02c41a9954c80c707d4057801f00c203a47c48f8b1efe3d1c7c38675013e157c7b991e11f05013e39b8dd1125a5764725855d26d200c4005800107164c2c027400181d202bc030801502d63cc40498001015100861da83b7015e4fec0108f5080bb1da4129404f8aba4da4018850c807f04640748e1b087e30a201bc5bd0b7100ae0668601101a2f9401e802b1732188c4fc81430c822ffc588816b06e6050400b8bae805700fc54880cd0c0251bc607803d181a14440f68617006e0d5c2e48c130c8a1eeca1d88390bba00aa01fc0cd007a013c5cc94b3006f)) (q (ReplayFast.packedGroup 6 0x2a740b280070af90016008800f0032002c30080030b9252cc1a8949f101a00041ab803d28de003496187b90f6e1da4a3f846d08920024a46802d03ea00cc16f800529b60b74ac78e6a801b006400580030b92180432085e90c8a000436f86d50e7618040064011801e006400580030b92574c27f80391ad100369b487c90ec20ee415940078b32001c0c28bf6800f001c82c846920bd001e0a8846f20a900160768ab50051000e00c800b2536006400586010006001464587ab003e527cae8879f0f52191ca6289f9101a0364a3780bb034a00c400692f705bd001600180190016527c406860100020e7c37480050aba4da43e39299001e001c03f80f70b7a0484a2685190a3611b40088553028e059c0228278802335e4ab8400f80324a6c00540078032002c406801f000e0374a4f80050aba005411b815326d21c0c38580e900060e7c37484490266003c3d2821903ea51fc2d08172801f0064005880d000a157400a8007046e007c06e81330112527c0a980e900060e7c37487af1d4a006400585b7101a007c00380dd293e00142ae8015046e054c30087c707720ed40748003073e00041338e9505b618ec00d8113268a118479140078032002c406816b0002180400287c725324da4385855d002a000c1cf86e9003e527c00385c70b6e1e94224802b002e003c9a2843f0039003e074800f1d5e0224041801108f2401a008d02b205a1f3c817400f9e723d0423c8ea0800f0064005800526d21c0c385855d101a000c1cf86e90f5e086400384491a520124282853d1c69001e00c800b000a4da43858703101a000c1cf86e90f5e08640b58001021e51fc0b2802a800b0064005880d00060e7c374801f293e00043b587ab02d60014133873f1d2a043c388819b258e03a416f813302ea3ce479f8f411d421fa479d40058032002c30080030f561d843b48001000e01b402d87c907720012003c01900160004001879f0c021eac406839f0dd21b146c58006801b00540b5800d001e00440b68ebd08ea3ada008d03b1d7611e4813400f81d2005406e8089001e008c78b8ea71d8e0cfc028400f83663b2476286a11d950036074801502d604cc0ba81771e7d001e00c800b0c02000c3d5880d0ed605aca37929b0c8a06949a284ff01360052001c00f005e006400584ff002a141400f949f101a18040b580bd0006004c00685b70c76009c37d870b0e06001c01a8021017600b4127807300da02d43b080110f6212e406b4035834a37cc2018188804f003c01780bd0006004c000873e80270064005860100021cec36a86e90f920ed4063400d801e00bc00c800b101a007c27f85050002004c73f800c8027003c01780190016141427f87b90ed211243db92c3017a000c406816b002a007ca4f870300da086416086c128ce02ec21881c10026009c2068054805f0064005876b0b7a374439d87b88007000c00c800b101a05ac00c800b0c4607c400784ff002a141400f860128de190400d80211be637fc1da87c90f8e1c0c1ba4021886a06fc0b4401b805e057c10440038032002c00784ff002a141400f949f101a1804000946f007a07d40d2816b0062008405d93450dd24a7c09581cb0e7e00b4932801b000640042b48fea804310d40b483c102fa05ec1b98c4e803b40047d984f32011003e0008e95001d006e00a801b06e600ea00dc01517c20dc45f1400f801e005400f80190016527c40680210b8e16f405d801b13f200d401b801d02d6005401380dd0266022477c4037803e0064005801b293e003c0748021006a171c40685bd02d600dc02b860113f2005400086d50f4e1e8403687c706020ee42788ab5003a441201bc019001600040c59368801f0004388800f0e7900d600c800b0b7a171c00084492b4e1a2c9b4403397e632946568c95093230ba00dc0190016014c0d280210b8e16f440686010c8605ac01c801b002900c60b580e9002a069462d813302ea3cba010c0190c8a002a00fc0190016142c32280190016142c3008001003e1f1c3d38744803f0064005850b00021d1400c800b076e1b543d387a126d201b43ac85e70095006e2188ff1003630ac0be8c30803705ec0bc8ca080330024385870300e2006c3008021003252cc00f80310daa1e9c3d6806d0f8e0bfc1da836106c601f40bf40318032006c28580010e89007e00c94970035006601f80090e161c0c00d8031006a1c4438980e9004200dc03881c9052a000400c801f070a00cc94d81130176046a00fc7b70b8e512400f403f80121c2c381801b006201c40008389012a1edc3b0929b00da0944362844b06c90066004870b0e06006c018803500e200041a48018806b1724055401980121c440188713003600dc30081c900021d1494d946f033602ec16080188063006c30080090e761b5403682630bce190a010c01b006e1804004870b0e0601c4389871103920004311835100b20ffc0b580e900421b9c39d86d50dd2021c31f806d00ae1e9c3d683012a7e37243e38e59077213c2010c0090e22006c1a88015039200dc0b5805913f21c4c0008031071200d455a8745021e066c05d843101d2405479a901100423aca019c16b01ba00ca01ac0310712006c02c80090e221c4c07481c9006e0d440b583ff0c461804385870300e200043a2810f0336015c01f87c7289e00d201fc1f10012) (q (ReplayFast.packedGroup 1 0x9431f4001800600141ce839b001e006400586010b9252cc1a8880d00020d5c01e946f03ea010439f800b293e19140cd8033035a0b7c01494db03a2) (ReplayFast.packedGroup 0 0x190016180400185c9000a000436a87a30f524da43e3873b00da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33931 : (runProg 6 (evenMask 217) (s33931,get4 s33931 0) p33931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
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
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h40 h62 h78 h80 h88 h103 h120 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have good : Claims4 f s33931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R (R Z7193 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z750,(R Z4260 u20 20),Z750,Z750⟩,⟨(R u93 Z1592 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6298 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u65 Z130 65),Z3589,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),Z4750,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,(R Z5314 u20 20),Z1846,Z1846⟩,⟨(R u49 Z2529 49),Z6586,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z329,Z3767,(R Z7617 u128 128),Z329⟩,⟨(R u93 Z1299 93),Z4897,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2071,Z5546,Z2071,Z2071⟩,⟨(R Z2757 u56 56),Z6841,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z525,Z4087,(R Z7847 u128 128),Z525⟩,⟨Z1444,Z5023,Z1444,Z1444⟩,⟨Z2229,Z6030,Z2229,Z2229⟩,⟨(R u124 Z3026 124),(R Z6972 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3413,(R Z7247 u128 128),(R u65 Z28 65)⟩,⟨(R Z905 u20 20),Z4370,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5177 u14 14) u78 78),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2411 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z177,Z3639,(R (R Z7439 u16 16) u80 80),Z177⟩,⟨Z1117,Z4770,Z1117,Z1117⟩,⟨Z1862,(R Z5357 u20 20),Z1862,Z1862⟩,⟨(R u49 Z2577 49),Z6714,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z365,Z3847,(R (R (R Z7666 u40 40) u88 88) u128 128),Z365⟩,⟨Z1350,Z4924,Z1350,Z1350⟩,⟨(R u109 Z2128 109),Z5653,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u39 Z2806 39),(R Z6882 u128 128),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z559,(R (R Z4139 u14 14) u78 78),Z559,Z559⟩,⟨(R u29 Z1469 29),(R (R Z5068 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2251,Z6081,Z2251,Z2251⟩,⟨(R u124 Z3086 124),Z7004,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u1 Z45 1)⟩,⟨Z936,Z4492,Z936,Z936⟩,⟨Z1736,Z5221,Z1736,Z1736⟩,⟨(R (R Z2484 u80 80) u128 128),Z6410,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3683,(R (R (R Z7462 u16 16) u40 40) u80 80),(R u1 Z195 1)⟩,⟨Z1158,Z4801,Z1158,Z1158⟩,⟨Z1941,Z5442,Z1941,Z1941⟩,⟨(R u113 Z2616 113),(R Z6763 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z429,Z3886,(R Z7740 u128 128),Z429⟩,⟨Z1381,Z4955,Z1381,Z1381⟩,⟨Z2176,Z5737,Z2176,Z2176⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6911,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z585,(R (R Z4164 u14 14) u78 78),Z585,Z585⟩,⟨(R u93 Z1491 93),(R (R Z5091 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 Z2282 124),Z6170,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u126 Z3202 126),(R (R Z7071 u16 16) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3546,(R Z7369 u128 128),(R u1 Z92 1)⟩,⟨Z1017,Z4620,Z1017,Z1017⟩,⟨(R Z1814 u103 103),Z5257,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2511 113),Z6498,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z289,Z3729,(R (R (R Z7487 u16 16) u80 80) u128 128),Z289⟩,⟨(R Z1199 u88 88),Z4831,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1971,Z5498,Z1971,Z1971⟩,⟨(R u120 Z2666 120),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z499,Z4011,(R Z7781 u128 128),Z499⟩,⟨Z1408,Z4985,Z1408,Z1408⟩,⟨Z2199,Z5939,Z2199,Z2199⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z6942 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R Z613 u80 80),Z4202,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5115 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2314 109),Z6218,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3263 u125 125),(R Z7145 u40 40),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3366,(R (R Z7198 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z772 u80 80),(R Z4267 u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1604,(R (R Z5147 u14 14) u78 78),Z1604,Z1604⟩,⟨Z2382,(R (R Z6306 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z159,Z3613,(R (R (R Z7427 u16 16) u80 80) u88 88),Z159⟩,⟨(R u93 Z1082 93),(R (R Z4754 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1850,(R Z5322 u20 20),Z1850,Z1850⟩,⟨(R u113 Z2549 113),(R Z6614 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z340,Z3795,(R Z7641 u88 88),Z340⟩,⟨Z1310,(R (R Z4907 u14 14) u78 78),Z1310,Z1310⟩,⟨(R u120 Z2075 120),Z5576,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z2769 126),Z6849,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z539,(R (R Z4123 u14 14) u78 78),Z539,Z539⟩,⟨(R u124 Z1448 124),Z5046,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2236,(R (R Z6042 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u124 Z3031 124),(R Z6976 u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3432,Z7251,(R u65 Z32 65)⟩,⟨Z920,Z4384,Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5193 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2424 109),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z183,Z3647,(R (R Z7444 u16 16) u80 80),Z183⟩,⟨Z1140,Z4774,Z1140,Z1140⟩,⟨Z1867,(R Z5375 u20 20),Z1867,Z1867⟩,⟨(R u49 Z2587 49),(R Z6730 u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3856,Z7688,(R (R Z378 u16 16) u40 40)⟩,⟨Z1356,Z4932,Z1356,Z1356⟩,⟨Z2144,Z5666,Z2144,Z2144⟩,⟨(R u120 Z2818 120),Z6892,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z563,(R (R Z4145 u14 14) u78 78),Z563,Z563⟩,⟨(R u29 Z1474 29),(R (R (R Z5075 u14 14) u20 20) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2260,Z6102,Z2260,Z2260⟩,⟨(R u124 Z3093 124),(R (R Z7015 u40 40) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R (R Z7303 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z960 u20 20),Z4528,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1759,Z5229,Z1759,Z1759⟩,⟨(R u49 Z2490 49),Z6426,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3707,(R (R Z7468 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1169,Z4808,Z1169,Z1169⟩,⟨(R Z1947 u40 40),Z5455,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6773,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3978 u14 14) u78 78),(R (R Z7747 u40 40) u128 128),(R u65 Z446 65)⟩,⟨Z1389,Z4966,Z1389,Z1389⟩,⟨Z2180,Z5760,Z2180,Z2180⟩,⟨Z2893,Z6922,Z2893,Z2893⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4170 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5096 u14 14) u78 78),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u124 Z2287 124),Z6178,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R Z7075 u16 16) u80 80),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,(R Z7394 u128 128),(R u1 Z102 1)⟩,⟨Z1024,Z4672,Z1024,Z1024⟩,⟨Z1820,Z5263,Z1820,Z1820⟩,⟨(R u113 Z2515 113),Z6535,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3738,(R Z7538 u128 128),(R Z297 u78 78)⟩,⟨Z1209,Z4840,Z1209,Z1209⟩,⟨Z1976,Z5521,Z1976,Z1976⟩,⟨(R u124 (R u120 Z2672 120) 124),(R Z6818 u88 88),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R Z507 u78 78),Z4024,(R Z7795 u128 128),(R Z507 u78 78)⟩,⟨Z1412,Z4993,Z1412,Z1412⟩,⟨Z2209,Z5966,Z2209,Z2209⟩,⟨(R u126 (R u124 Z2983 124) 126),Z6946,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R Z617 u80 80),Z4212,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5120 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2319 109),Z6242,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,(R Z7157 u128 128),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,(R Z7228 u88 88),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4288 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1628,(R (R Z5152 u14 14) u78 78),Z1628,Z1628⟩,⟨(R u45 Z2386 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3617,(R (R (R Z7431 u16 16) u80 80) u88 88),(R Z165 u20 20)⟩,⟨Z1096,(R (R Z4758 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1854,(R Z5334 u20 20),Z1854,Z1854⟩,⟨(R u113 Z2553 113),(R (R Z6626 u40 40) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3811,(R Z7646 u88 88),(R Z349 u103 103)⟩,⟨Z1327,(R (R Z4911 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z5597,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u126 (R u120 Z2774 120) 126),(R Z6857 u40 40),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨Z544,(R (R (R Z4128 u14 14) u20 20) u78 78),Z544,Z544⟩,⟨Z1453,(R (R Z5059 u14 14) u78 78),Z1453,Z1453⟩,⟨Z2240,Z6058,Z2240,Z2240⟩,⟨(R u124 Z3035 124),Z6987,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,(R Z7257 u40 40),(R u1 Z37 1)⟩,⟨Z927,Z4422,Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5202 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6362,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z187,Z3656,(R (R Z7451 u16 16) u80 80),Z187⟩,⟨(R Z1145 u88 88),(R Z4786 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5419,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2602 113),Z6750,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z386,Z3868,(R Z7697 u40 40),Z386⟩,⟨Z1360,(R Z4940 u20 20),Z1360,Z1360⟩,⟨Z2157,Z5701,Z2157,Z2157⟩,⟨Z2831,(R (R Z6902 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z568,(R (R Z4150 u14 14) u78 78),Z568,Z568⟩,⟨(R u29 Z1480 29),(R (R (R Z5079 u14 14) u20 20) u78 78),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2270,Z6118,Z2270,Z2270⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7030 u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3527,(R Z7332 u88 88),(R u65 Z69 65)⟩,⟨Z971,Z4551,Z971,Z971⟩,⟨Z1763,Z5238,Z1763,Z1763⟩,⟨(R u49 Z2497 49),(R Z6457 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z263,Z3713,(R (R Z7475 u16 16) u80 80),Z263⟩,⟨Z1173,Z4816,Z1173,Z1173⟩,⟨Z1953,Z5463,Z1953,Z1953⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z469,Z3984,(R Z7758 u128 128),Z469⟩,⟨Z1400,Z4970,Z1400,Z1400⟩,⟨Z2185,Z5801,Z2185,Z2185⟩,⟨(R u113 Z2927 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z599,(R (R Z4186 u14 14) u78 78),Z599,Z599⟩,⟨(R u29 Z1505 29),(R (R Z5103 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2298 45),(R Z6187 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3232,(R (R (R Z7081 u16 16) u80 80) u128 128),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R (R (R Z7403 u16 16) u40 40) u80 80),(R u65 Z116 65)⟩,⟨Z1031,Z4734,Z1031,Z1031⟩,⟨Z1827,Z5276,Z1827,Z1827⟩,⟨(R u113 Z2521 113),Z6554,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z308,Z3758,(R Z7576 u88 88),Z308⟩,⟨(R (R Z1227 u20 20) u56 56),Z4850,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u39 Z1995 39),Z5531,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u113 Z2708 113),(R Z6823 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4050 u14 14) u78 78),(R Z7805 u40 40),(R Z511 u78 78)⟩,⟨Z1419,Z5003,Z1419,Z1419⟩,⟨Z2214,Z5986,Z2214,Z2214⟩,⟨(R u124 Z2987 124),Z6954,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4228,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1568 29),(R (R Z5127 u14 14) u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2326 109),Z6258,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3324,(R Z7180 u40 40),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3394,(R Z7236 u88 88),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4318,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5160 u14 14) u78 78),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6323 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z173,Z3632,(R (R Z7435 u16 16) u80 80),Z173⟩,⟨Z1108,(R (R Z4763 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1858,(R Z5347 u20 20),Z1858,Z1858⟩,⟨(R u113 Z2557 113),Z6658,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z353,Z3817,(R Z7654 u88 88),Z353⟩,⟨Z1342,(R (R Z4916 u14 14) u78 78),Z1342,Z1342⟩,⟨(R u109 Z2115 109),Z5620,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u126 Z2778 126),(R Z6868 u128 128),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z548,(R (R Z4134 u14 14) u78 78),Z548,Z548⟩,⟨(R u124 Z1457 124),(R (R Z5063 u14 14) u78 78),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2244,Z6073,Z2244,Z2244⟩,⟨Z3051,Z6996,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,(R Z7266 u40 40),(R u1 Z41 1)⟩,⟨Z931,Z4442,Z931,Z931⟩,⟨Z1723,Z5212,Z1723,Z1723⟩,⟨(R (R Z2461 u16 16) u40 40),Z6386,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨Z191,Z3675,(R (R Z7455 u16 16) u80 80),Z191⟩,⟨Z1149,(R Z4793 u20 20),Z1149,Z1149⟩,⟨(R Z1920 u103 103),Z5430,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2612 113),Z6755,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3882,(R Z7717 u128 128),(R (R Z403 u80 80) u88 88)⟩,⟨Z1370,(R Z4951 u20 20),Z1370,Z1370⟩,⟨Z2164,Z5719,Z2164,Z2164⟩,⟨(R u120 Z2872 120),Z6907,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z575,(R (R Z4155 u14 14) u78 78),Z575,Z575⟩,⟨(R u93 Z1486 93),(R (R (R Z5087 u14 14) u20 20) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2276 124),(R Z6138 u40 40),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7067 u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3540,Z7356,Z88⟩,⟨Z984,Z4568,Z984,Z984⟩,⟨Z1789,Z5247,Z1789,Z1789⟩,⟨(R u113 Z2507 113),(R Z6466 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,Z3721,(R (R (R Z7482 u16 16) u80 80) u128 128),Z276⟩,⟨(R Z1195 u88 88),Z4821,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1963,Z5480,Z1963,Z1963⟩,⟨(R u120 Z2661 120),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z483,Z3995,(R Z7770 u40 40),Z483⟩,⟨Z1404,Z4979,Z1404,Z1404⟩,⟨Z2189,Z5883,Z2189,Z2189⟩,⟨(R Z2942 u125 125),(R (R (R Z6938 u16 16) u40 40) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z606,Z4194,Z606,Z606⟩,⟨(R u93 Z1531 93),(R (R Z5108 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2308 45),Z6198,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7131,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3579,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z126 65)⟩,⟨(R Z1038 u88 88),Z4738,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1834,Z5298,Z1834,Z1834⟩,⟨(R u49 Z2525 49),Z6573,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3762,(R Z7604 u128 128),(R u39 Z316 39)⟩,⟨(R u93 Z1286 93),Z4862,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u39 Z2001 39) u40 40),Z5536,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R Z2731 u125 125),(R Z6831 u40 40),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z518,(R Z4058 u20 20),Z7818,Z518⟩,⟨(R (R Z1439 u20 20) u60 60),Z5011,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2220,Z6002,Z2220,Z2220⟩,⟨Z2999,Z6964,Z2999,Z2999⟩⟩,⟨⟨(R Z745 u16 16),Z4252,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5132 u14 14) u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2331 45),Z6278,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3335,(R (R Z7189 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,(R (R (R Z7194 u16 16) u40 40) u80 80),(R u1 Z5 1)⟩,⟨Z767,(R Z4262 u20 20),Z767,Z767⟩,⟨(R u93 Z1593 93),(R (R Z5141 u14 14) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z141,Z3591,(R (R (R Z7424 u16 16) u80 80) u88 88),Z141⟩,⟨(R u93 Z1070 93),(R (R Z4751 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,(R Z5316 u20 20),Z1847,Z1847⟩,⟨(R u49 Z2530 49),Z6590,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z331,Z3773,(R Z7629 u128 128),Z331⟩,⟨Z1304,(R (R Z4904 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u120 Z2072 120),Z5552,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 (R u120 Z2762 120) 126),Z6842,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z528,Z4096,Z528,Z528⟩,⟨Z1445,Z5036,Z1445,Z1445⟩,⟨Z2232,Z6034,Z2232,Z2232⟩,⟨(R u124 Z3028 124),(R Z6973 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,Z7248,(R u65 Z29 65)⟩,⟨(R Z906 u20 20),Z4374,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5178 u14 14) u78 78),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2412 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z178,Z3641,(R (R Z7441 u16 16) u80 80),Z178⟩,⟨Z1119,Z4771,Z1119,Z1119⟩,⟨Z1863,(R Z5358 u20 20),Z1863,Z1863⟩,⟨(R u49 Z2578 49),Z6715,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3850,(R Z7667 u88 88),(R Z374 u16 16)⟩,⟨Z1353,Z4926,Z1353,Z1353⟩,⟨Z2133,Z5654,Z2133,Z2133⟩,⟨(R u39 Z2807 39),(R (R Z6886 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z560,(R (R Z4142 u14 14) u78 78),Z560,Z560⟩,⟨(R u29 Z1470 29),(R (R Z5072 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2253,Z6086,Z2253,Z2253⟩,⟨(R u124 Z3087 124),(R Z7008 u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,(R (R Z7296 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z957 u20 20),Z4510,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1737,Z5223,Z1737,Z1737⟩,⟨(R (R Z2485 u80 80) u128 128),Z6414,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z218,Z3684,(R (R (R Z7464 u16 16) u40 40) u80 80),Z218⟩,⟨Z1160,Z4803,Z1160,Z1160⟩,⟨Z1943,Z5445,Z1943,Z1943⟩,⟨(R u113 Z2617 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3889,(R Z7741 u40 40),(R u65 Z434 65)⟩,⟨Z1382,Z4957,Z1382,Z1382⟩,⟨Z2177,Z5738,Z2177,Z2177⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z6916 u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4166 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5092 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2283,(R (R Z6173 u16 16) u80 80),Z2283,Z2283⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z7072 u16 16) u80 80),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3547,(R Z7371 u40 40),(R u1 Z99 1)⟩,⟨Z1018,Z4652,Z1018,Z1018⟩,⟨Z1815,Z5259,Z1815,Z1815⟩,⟨(R u113 Z2512 113),(R Z6502 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3733,(R (R (R Z7488 u16 16) u80 80) u128 128),(R Z294 u78 78)⟩,⟨Z1200,Z4833,Z1200,Z1200⟩,⟨Z1973,Z5502,Z1973,Z1973⟩,⟨(R u120 Z2667 120),(R Z6805 u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z500,Z4012,(R Z7786 u128 128),Z500⟩,⟨Z1409,Z4986,Z1409,Z1409⟩,⟨Z2203,Z5954,Z2203,Z2203⟩,⟨(R u124 Z2975 124),(R (R Z6943 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4204,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5116 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2315 109),(R (R Z6233 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3274,(R Z7150 u40 40),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3373,(R (R Z7200 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R Z773 u80 80),(R Z4270 u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,(R (R Z5148 u14 14) u78 78),Z1606,Z1606⟩,⟨(R u45 Z2383 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3614,(R (R (R Z7428 u16 16) u80 80) u88 88),(R Z162 u20 20)⟩,⟨(R u93 Z1083 93),(R (R Z4755 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1851,(R Z5328 u20 20),Z1851,Z1851⟩,⟨(R u113 Z2550 113),(R Z6618 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z343,Z3797,(R Z7643 u88 88),Z343⟩,⟨Z1321,(R (R Z4908 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u120 Z2076 120),Z5580,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u120 Z2771 120) 126),Z6850,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z541,(R (R Z4124 u14 14) u78 78),Z541,Z541⟩,⟨(R u124 Z1449 124),Z5050,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2237,Z6046,Z2237,Z2237⟩,⟨(R u124 Z3032 124),(R Z6977 u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3433,Z7253,(R u65 Z34 65)⟩,⟨Z921,Z4417,Z921,Z921⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5196 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2433 u103 103),Z6350,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z184,Z3649,(R (R (R Z7445 u16 16) u40 40) u80 80),Z184⟩,⟨(R Z1142 u88 88),Z4777,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1868,(R Z5376 u20 20),Z1868,Z1868⟩,⟨(R u49 Z2588 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3857,(R Z7689 u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1357,Z4936,Z1357,Z1357⟩,⟨Z2150,Z5687,Z2150,Z2150⟩,⟨(R u120 Z2820 120),Z6894,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z564,(R (R Z4146 u14 14) u78 78),Z564,Z564⟩,⟨(R u29 Z1475 29),(R (R (R Z5076 u14 14) u20 20) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2266 u60 60),Z6106,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3094 124),Z7016,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,(R (R Z7305 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z967,Z4532,Z967,Z967⟩,⟨Z1760,Z5230,Z1760,Z1760⟩,⟨(R u49 Z2494 49),Z6434,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3708,(R (R Z7470 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1170,Z4812,Z1170,Z1170⟩,⟨(R Z1948 u40 40),Z5457,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6777,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3979 u14 14) u78 78),Z7748,(R u65 Z447 65)⟩,⟨Z1391,Z4967,Z1391,Z1391⟩,⟨Z2182,Z5768,Z2182,Z2182⟩,⟨(R u49 Z2895 49),(R Z6931 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z593,(R (R Z4171 u14 14) u78 78),Z593,Z593⟩,⟨Z1500,(R (R Z5097 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u124 Z2288 124),Z6182,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7076 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,(R (R Z7398 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1025,Z4676,Z1025,Z1025⟩,⟨Z1821,Z5267,Z1821,Z1821⟩,⟨(R u113 Z2516 113),(R Z6538 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3739,Z7546,(R Z298 u78 78)⟩,⟨Z1215,Z4842,Z1215,Z1215⟩,⟨(R u39 Z1989 39),Z5523,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2673 120),(R Z6819 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z508 u78 78),Z4027,(R Z7797 u40 40),(R Z508 u78 78)⟩,⟨Z1413,Z4995,Z1413,Z1413⟩,⟨Z2210,(R (R Z5970 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u126 (R u124 Z2984 124) 126),Z6949,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z618,Z4216,Z618,Z618⟩,⟨(R u29 Z1565 29),(R (R Z5121 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2321 109),(R Z6246 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3319,(R (R Z7173 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R Z7231 u88 88),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4292 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1629 u16 16),(R (R Z5156 u14 14) u78 78),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3618,(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z166 u20 20)⟩,⟨Z1098,(R (R Z4759 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1855,(R Z5335 u20 20),Z1855,Z1855⟩,⟨(R u113 Z2554 113),Z6630,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3813,(R (R Z7651 u88 88) u128 128),(R Z350 u103 103)⟩,⟨Z1328,(R (R Z4912 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u45 Z2089 45),Z5603,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (R Z6862 u40 40) u128 128),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z545,(R (R Z4130 u14 14) u78 78),Z545,Z545⟩,⟨(R u124 Z1454 124),(R (R Z5060 u14 14) u78 78),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2241,Z6062,Z2241,Z2241⟩,⟨Z3037,Z6992,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,Z7258,(R u1 Z38 1)⟩,⟨Z928,Z4426,Z928,Z928⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5208,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2458 u16 16),Z6366,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z188,Z3671,(R (R (R Z7452 u16 16) u80 80) u128 128),Z188⟩,⟨Z1146,(R Z4787 u20 20),Z1146,Z1146⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5424,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2603 113),(R Z6752 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z392,Z3875,Z7699,Z392⟩,⟨Z1362,(R Z4941 u20 20),Z1362,Z1362⟩,⟨Z2158,Z5708,Z2158,Z2158⟩,⟨(R Z2839 u103 103),Z6903,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z569,(R (R Z4151 u14 14) u78 78),Z569,Z569⟩,⟨(R u29 Z1483 29),(R (R (R Z5081 u14 14) u20 20) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 Z2271 124),(R Z6122 u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7038 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3528,(R Z7341 u88 88),(R u65 Z70 65)⟩,⟨Z972,Z4555,Z972,Z972⟩,⟨Z1765,Z5240,Z1765,Z1765⟩,⟨(R u49 Z2503 49),(R Z6458 u88 88),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z266,Z3716,(R (R Z7477 u16 16) u80 80),Z266⟩,⟨Z1174,Z4817,Z1174,Z1174⟩,⟨Z1956,Z5468,Z1956,Z1956⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z6782 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z475,Z3990,(R Z7762 u128 128),Z475⟩,⟨Z1401,Z4972,Z1401,Z1401⟩,⟨Z2186,Z5806,Z2186,Z2186⟩,⟨(R u113 Z2928 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z600,(R (R Z4187 u14 14) u78 78),Z600,Z600⟩,⟨(R u93 Z1527 93),(R (R Z5104 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2299 45),Z6189,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3234,(R Z7106 u128 128),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R (R Z7406 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1035,(R Z4735 u20 20),Z1035,Z1035⟩,⟨Z1828,Z5278,Z1828,Z1828⟩,⟨Z2522,Z6562,Z2522,Z2522⟩⟩,⟨⟨(R u39 Z309 39),Z3759,Z7590,(R u39 Z309 39)⟩,⟨Z1254,Z4852,Z1254,Z1254⟩,⟨(R u39 Z1996 39),Z5532,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2713 113),(R (R Z6828 u88 88) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z512,(R (R Z4051 u14 14) u78 78),(R Z7806 u40 40),Z512⟩,⟨Z1425,Z5005,Z1425,Z1425⟩,⟨Z2215,Z5990,Z2215,Z2215⟩,⟨(R u124 Z2988 124),(R Z6959 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4231,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1569 29),(R (R Z5128 u14 14) u78 78),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6262 u40 40),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3325,Z7182,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,(R (R Z7237 u88 88) u128 128),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4328,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5164 u14 14) u78 78),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6326 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z174,Z3633,(R (R (R Z7436 u16 16) u40 40) u80 80),Z174⟩,⟨Z1111,(R (R Z4767 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1859,(R Z5352 u20 20),Z1859,Z1859⟩,⟨(R u113 Z2558 113),Z6662,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z354,Z3823,(R (R Z7659 u88 88) u128 128),Z354⟩,⟨Z1347,(R (R Z4920 u14 14) u78 78),Z1347,Z1347⟩,⟨(R u109 Z2116 109),Z5638,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u126 Z2780 126),(R Z6873 u128 128),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z550,(R (R Z4135 u14 14) u78 78),Z550,Z550⟩,⟨(R u124 Z1458 124),(R (R Z5064 u14 14) u78 78),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2246,Z6074,Z2246,Z2246⟩,⟨(R u124 Z3080 124),(R Z7000 u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,Z7272,(R u1 Z42 1)⟩,⟨Z932,Z4446,Z932,Z932⟩,⟨Z1729,Z5213,Z1729,Z1729⟩,⟨Z2466,Z6390,Z2466,Z2466⟩⟩,⟨⟨Z192,Z3679,(R (R Z7459 u16 16) u80 80),Z192⟩,⟨Z1151,(R Z4794 u20 20),Z1151,Z1151⟩,⟨Z1924,Z5431,Z1924,Z1924⟩,⟨(R u113 Z2613 113),Z6757,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3883,(R Z7733 u40 40),(R (R Z404 u80 80) u88 88)⟩,⟨Z1374,Z4952,Z1374,Z1374⟩,⟨Z2170,Z5724,Z2170,Z2170⟩,⟨(R u120 Z2878 120),Z6908,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z579,(R (R Z4156 u14 14) u78 78),Z579,Z579⟩,⟨(R u93 Z1487 93),(R (R Z5088 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2278 124),Z6142,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7068 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3542,(R Z7361 u128 128),(R u1 Z89 1)⟩,⟨Z985,Z4588,Z985,Z985⟩,⟨Z1799,Z5248,Z1799,Z1799⟩,⟨(R u113 Z2508 113),(R Z6470 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z277,Z3722,(R (R Z7484 u16 16) u80 80),Z277⟩,⟨(R Z1196 u88 88),Z4825,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1966,Z5489,Z1966,Z1966⟩,⟨(R u124 Z2662 124),(R (R Z6786 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z488,Z3996,(R Z7774 u40 40),Z488⟩,⟨Z1405,Z4980,Z1405,Z1405⟩,⟨Z2191,Z5899,Z2191,Z2191⟩,⟨Z2946,(R (R Z6939 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z607,Z4198,Z607,Z607⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5109 u14 14) u78 78),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2310 45),(R Z6202 u40 40),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7136 u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3581,(R (R Z7412 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1039,Z4740,Z1039,Z1039⟩,⟨Z1838,Z5302,Z1838,Z1838⟩,⟨(R u49 Z2526 49),Z6574,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3763,(R (R Z7611 u40 40) u128 128),(R u39 Z320 39)⟩,⟨(R u93 Z1287 93),Z4869,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u39 Z2002 39) u40 40),Z5537,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨Z2734,Z6833,Z2734,Z2734⟩⟩,⟨⟨Z519,Z4070,(R Z7826 u128 128),Z519⟩,⟨Z1441,Z5014,Z1441,Z1441⟩,⟨Z2222,Z6014,Z2222,Z2222⟩,⟨Z3011,Z6966,Z3011,Z3011⟩⟩,⟨⟨(R Z746 u16 16),(R Z4254 u20 20),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5133 u14 14) u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2334 45),Z6282,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3339,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R (R Z7195 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z768,(R Z4265 u20 20),Z768,Z768⟩,⟨(R u93 Z1594 93),(R (R Z5142 u14 14) u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z146,Z3594,(R (R (R Z7425 u16 16) u80 80) u88 88),Z146⟩,⟨(R u93 Z1076 93),(R (R (R Z4752 u14 14) u20 20) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,(R Z5317 u20 20),Z1848,Z1848⟩,⟨(R u49 Z2531 49),(R Z6602 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z332,Z3793,(R (R Z7635 u40 40) u88 88),Z332⟩,⟨Z1307,(R (R (R Z4905 u14 14) u20 20) u78 78),Z1307,Z1307⟩,⟨(R u120 Z2073 120),Z5567,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2763 120),(R Z6847 u128 128),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z531,Z4100,Z531,Z531⟩,⟨(R u124 Z1446 124),Z5041,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2233,Z6038,Z2233,Z2233⟩,⟨(R u124 Z3029 124),(R (R Z6974 u40 40) u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3422,(R Z7249 u40 40),(R u65 Z30 65)⟩,⟨(R Z907 u20 20),Z4378,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1659,(R (R Z5182 u14 14) u78 78),Z1659,Z1659⟩,⟨(R u109 Z2420 109),(R (R Z6343 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z179,Z3642,(R (R Z7442 u16 16) u80 80),Z179⟩,⟨Z1128,Z4772,Z1128,Z1128⟩,⟨Z1864,(R Z5363 u20 20),Z1864,Z1864⟩,⟨(R u49 Z2579 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3852,(R Z7668 u88 88),(R (R Z375 u16 16) u40 40)⟩,⟨Z1354,Z4927,Z1354,Z1354⟩,⟨Z2136,Z5658,Z2136,Z2136⟩,⟨(R u120 Z2815 120),Z6887,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z561,(R (R Z4143 u14 14) u78 78),Z561,Z561⟩,⟨(R u29 Z1471 29),(R (R (R Z5073 u14 14) u20 20) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2255,Z6090,Z2255,Z2255⟩,⟨(R u124 Z3088 124),(R Z7009 u40 40),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R (R Z7298 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z958 u20 20),Z4516,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1749,Z5224,Z1749,Z1749⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6418 u40 40),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3686,(R (R (R Z7466 u16 16) u40 40) u80 80),(R u65 Z221 65)⟩,⟨Z1165,Z4804,Z1165,Z1165⟩,⟨(R Z1945 u40 40),Z5449,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2626,Z6769,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z440 65),Z3892,(R Z7742 u40 40),(R u65 Z440 65)⟩,⟨Z1383,Z4960,Z1383,Z1383⟩,⟨Z2178,Z5742,Z2178,Z2178⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R Z6917 u16 16) u80 80),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4167 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5093 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 Z2284 124),(R (R Z6174 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z7073 u16 16) u80 80),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3551,(R (R Z7376 u40 40) u128 128),(R u1 Z100 1)⟩,⟨Z1019,Z4656,Z1019,Z1019⟩,⟨(R Z1817 u103 103),Z5261,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2513 113),Z6533,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3735,(R Z7505 u88 88),(R Z295 u78 78)⟩,⟨Z1203,Z4837,Z1203,Z1203⟩,⟨Z1974,Z5510,Z1974,Z1974⟩,⟨(R u124 Z2668 124),Z6811,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z501,Z4015,(R Z7790 u128 128),Z501⟩,⟨Z1410,Z4990,Z1410,Z1410⟩,⟨Z2204,Z5958,Z2204,Z2204⟩,⟨(R u124 Z2976 124),(R (R Z6944 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z615,Z4208,Z615,Z615⟩,⟨(R u29 Z1556 29),(R (R Z5117 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2317 109),(R (R Z6235 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R Z7151 u40 40) u128 128),(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R (R Z3290 u56 56) u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R (R (R Z7201 u16 16) u80 80) u128 128),(R u1 Z18 1)⟩,⟨(R Z774 u80 80),(R Z4272 u20 20),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1624,(R (R Z5150 u14 14) u78 78),Z1624,Z1624⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6310 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z163,Z3615,(R (R (R Z7429 u16 16) u80 80) u88 88),Z163⟩,⟨Z1091,(R (R Z4756 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1852,(R Z5329 u20 20),Z1852,Z1852⟩,⟨(R u113 Z2551 113),(R Z6622 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z347,Z3799,(R (R Z7644 u40 40) u88 88),Z347⟩,⟨Z1322,(R (R Z4909 u14 14) u78 78),Z1322,Z1322⟩,⟨(R Z2078 u103 103),Z5592,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 Z2772 120),(R Z6855 u128 128),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z542,(R (R (R Z4126 u14 14) u20 20) u78 78),Z542,Z542⟩,⟨Z1451,(R (R (R Z5057 u14 14) u20 20) u78 78),Z1451,Z1451⟩,⟨Z2238,Z6050,Z2238,Z2238⟩,⟨(R u124 Z3033 124),Z6982,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨Z35,Z3434,Z7255,Z35⟩,⟨Z924,Z4418,Z924,Z924⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5197 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2435,(R Z6354 u88 88),Z2435,Z2435⟩⟩,⟨⟨Z185,Z3651,(R (R Z7446 u16 16) u80 80),Z185⟩,⟨(R Z1143 u88 88),(R Z4784 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1869,(R Z5381 u20 20),Z1869,Z1869⟩,⟨(R u49 Z2589 49),(R Z6747 u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z380,Z3861,Z7691,Z380⟩,⟨Z1358,(R Z4937 u20 20),Z1358,Z1358⟩,⟨Z2151,Z5693,Z2151,Z2151⟩,⟨(R u120 Z2822 120),Z6896,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z565,(R (R Z4147 u14 14) u78 78),Z565,Z565⟩,⟨(R u29 Z1476 29),(R (R (R Z5077 u14 14) u20 20) u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2268 u60 60),(R (R Z6110 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3098 124),Z7017,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,(R (R (R Z7306 u16 16) u80 80) u128 128),(R u65 Z67 65)⟩,⟨Z968,Z4536,Z968,Z968⟩,⟨Z1761,Z5234,Z1761,Z1761⟩,⟨(R u49 Z2495 49),Z6438,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z247,Z3710,(R (R Z7472 u16 16) u80 80),Z247⟩,⟨Z1171,Z4813,Z1171,Z1171⟩,⟨(R Z1950 u40 40),Z5458,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6778 u128 128),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z455,(R (R Z3980 u14 14) u78 78),Z7749,Z455⟩,⟨Z1394,Z4968,Z1394,Z1394⟩,⟨Z2183,Z5773,Z2183,Z2183⟩,⟨(R u49 Z2907 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z594,(R (R Z4172 u14 14) u78 78),Z594,Z594⟩,⟨(R u29 Z1501 29),(R (R Z5101 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2290,(R Z6185 u88 88),Z2290,Z2290⟩,⟨Z3211,(R (R Z7077 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3569,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u1 Z104 1)⟩,⟨Z1029,Z4692,Z1029,Z1029⟩,⟨Z1822,Z5270,Z1822,Z1822⟩,⟨(R u113 Z2517 113),Z6542,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3741,(R Z7551 u128 128),(R Z299 u78 78)⟩,⟨(R (R Z1223 u20 20) u56 56),Z4844,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u39 Z1990 39),Z5526,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 Z2674 124),(R Z6820 u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z509,Z4028,(R Z7799 u40 40),Z509⟩,⟨Z1414,Z4997,Z1414,Z1414⟩,⟨Z2211,Z5974,Z2211,Z2211⟩,⟨(R u126 (R u124 Z2985 124) 126),Z6950,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4219,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1566 29),(R (R Z5122 u14 14) u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2322 109),Z6254,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,Z7174,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3392,(R Z7232 u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4312 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1630 u16 16),(R (R Z5158 u14 14) u78 78),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u45 Z2394 45),(R (R Z6321 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3619,(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),(R Z167 u20 20)⟩,⟨Z1106,(R (R Z4761 u14 14) u78 78),Z1106,Z1106⟩,⟨Z1856,(R Z5342 u20 20),Z1856,Z1856⟩,⟨(R u113 Z2555 113),Z6638,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3814,(R (R Z7652 u40 40) u88 88),(R Z351 u103 103)⟩,⟨Z1330,(R (R Z4914 u14 14) u78 78),Z1330,Z1330⟩,⟨(R u45 Z2090 45),Z5612,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2776 120),Z6863,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z546,(R (R Z4131 u14 14) u78 78),Z546,Z546⟩,⟨(R u124 Z1455 124),(R (R Z5061 u14 14) u78 78),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2242,Z6066,Z2242,Z2242⟩,⟨Z3042,Z6994,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,Z7259,(R u1 Z39 1)⟩,⟨Z929,Z4430,Z929,Z929⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5209,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2459 u16 16) u40 40),Z6374,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨Z189,Z3672,(R (R (R Z7453 u16 16) u40 40) u80 80),Z189⟩,⟨(R Z1147 u88 88),(R Z4788 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1905 109),Z5425,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2604 113),Z6753,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3880,(R Z7706 u40 40),(R (R Z400 u80 80) u88 88)⟩,⟨Z1368,(R Z4942 u20 20),Z1368,Z1368⟩,⟨Z2159,Z5710,Z2159,Z2159⟩,⟨(R u120 Z2867 120),(R Z6905 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z573,(R (R Z4152 u14 14) u78 78),Z573,Z573⟩,⟨(R u93 Z1484 93),(R (R (R Z5082 u14 14) u20 20) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2272,Z6130,Z2272,Z2272⟩,⟨(R u124 Z3102 124),(R (R Z7053 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,Z7353,(R u65 Z71 65)⟩,⟨Z979,Z4556,Z979,Z979⟩,⟨(R u39 Z1770 39),Z5242,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2505 49),(R Z6459 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3718,(R (R (R Z7478 u16 16) u80 80) u128 128),(R Z268 u14 14)⟩,⟨Z1190,Z4819,Z1190,Z1190⟩,⟨Z1961,Z5472,Z1961,Z1961⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z6783 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z479,Z3991,(R Z7765 u128 128),Z479⟩,⟨Z1402,Z4973,Z1402,Z1402⟩,⟨Z2187,Z5810,Z2187,Z2187⟩,⟨(R u113 Z2933 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z601,(R (R Z4188 u14 14) u78 78),Z601,Z601⟩,⟨(R u93 Z1528 93),(R (R Z5105 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2305 45),Z6190,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3235,(R Z7109 u88 88),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3577,(R (R Z7409 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z1036 u88 88),Z4736,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1832,Z5280,Z1832,Z1832⟩,⟨(R u49 Z2523 49),(R Z6566 u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3760,(R Z7596 u128 128),(R u39 Z310 39)⟩,⟨(R u29 Z1255 29),Z4854,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u39 Z1998 39) u40 40),Z5533,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u113 Z2719 113),Z6829,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z513,(R (R Z4052 u14 14) u78 78),(R (R Z7814 u40 40) u128 128),Z513⟩,⟨(R (R Z1437 u20 20) u60 60),Z5006,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2217,Z5994,Z2217,Z2217⟩,⟨(R u126 Z2989 126),Z6961,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4232,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),(R (R Z5129 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2329,Z6266,Z2329,Z2329⟩,⟨Z3328,(R Z7187 u128 128),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,Z7238,(R u65 Z26 65)⟩,⟨Z883,Z4332,Z883,Z883⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5172 u14 14) u78 78),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2398 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z175,Z3635,(R (R Z7437 u16 16) u80 80),Z175⟩,⟨Z1114,(R Z4768 u20 20),Z1114,Z1114⟩,⟨Z1860,(R Z5354 u20 20),Z1860,Z1860⟩,⟨Z2575,Z6666,Z2575,Z2575⟩⟩,⟨⟨Z356,Z3830,(R (R Z7660 u40 40) u88 88),Z356⟩,⟨Z1348,Z4922,Z1348,Z1348⟩,⟨(R u109 Z2121 109),Z5642,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2787,(R Z6877 u128 128),Z2787,Z2787⟩⟩,⟨⟨Z555,(R (R Z4136 u14 14) u78 78),Z555,Z555⟩,⟨(R u124 Z1459 124),(R (R Z5066 u14 14) u78 78),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2247,Z6075,Z2247,Z2247⟩,⟨(R u124 Z3081 124),(R Z7001 u40 40),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R Z7277 u128 128),(R u1 Z43 1)⟩,⟨Z933,Z4466,Z933,Z933⟩,⟨Z1730,Z5215,Z1730,Z1730⟩,⟨Z2472,(R Z6398 u128 128),Z2472,Z2472⟩⟩,⟨⟨Z193,Z3680,(R (R (R Z7460 u16 16) u80 80) u128 128),Z193⟩,⟨Z1154,Z4799,Z1154,Z1154⟩,⟨Z1930,Z5436,Z1930,Z1930⟩,⟨(R u113 Z2614 113),Z6758,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3884,Z7734,(R (R Z405 u80 80) u88 88)⟩,⟨Z1377,Z4953,Z1377,Z1377⟩,⟨Z2171,Z5732,Z2171,Z2171⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z6909 u40 40),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z580,(R (R Z4162 u14 14) u78 78),Z580,Z580⟩,⟨(R u93 Z1489 93),(R (R Z5089 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2280 124),Z6146,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7069 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3543,(R Z7362 u40 40),(R u1 Z90 1)⟩,⟨Z986,Z4595,Z986,Z986⟩,⟨(R Z1812 u103 103),Z5249,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2509 113),(R Z6478 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z285,Z3724,(R (R (R Z7485 u16 16) u80 80) u128 128),Z285⟩,⟨(R Z1197 u88 88),Z4826,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1967,Z5493,Z1967,Z1967⟩,⟨(R u124 Z2663 124),(R (R Z6787 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z489,Z4006,(R (R Z7775 u40 40) u128 128),Z489⟩,⟨Z1406,Z4982,Z1406,Z1406⟩,⟨Z2197,(R Z5907 u88 88),Z2197,Z2197⟩,⟨Z2956,(R (R Z6940 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨Z611,Z4199,Z611,Z611⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5110 u14 14) u78 78),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2312 45),Z6206,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7137 u40 40),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3582,(R (R Z7421 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R Z1040 u88 88),Z4741,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1840 u40 40),Z5306,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2527 49),Z6575,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z321,Z3764,Z7612,Z321⟩,⟨(R u93 Z1292 93),Z4875,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 Z2068 120),Z5541,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2753,Z6839,Z2753,Z2753⟩⟩,⟨⟨Z522,Z4076,(R Z7829 u128 128),Z522⟩,⟨Z1442,Z5020,Z1442,Z1442⟩,⟨Z2223,Z6018,Z2223,Z2223⟩,⟨Z3018,(R Z6970 u128 128),Z3018,Z3018⟩⟩,⟨⟨(R Z747 u16 16),(R Z4256 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5137 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2356 109),(R Z6289 u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3341,(R (R Z7191 u16 16) u80 80),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3359,(R (R Z7196 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R Z771 u80 80),(R Z4266 u20 20),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1595 93),(R (R Z5143 u14 14) u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z148,Z3595,(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),Z148⟩,⟨(R u93 Z1077 93),(R (R Z4753 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1849,(R Z5321 u20 20),Z1849,Z1849⟩,⟨(R u49 Z2532 49),(R Z6606 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z334,Z3794,(R Z7636 u88 88),Z334⟩,⟨Z1309,(R (R Z4906 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2074,Z5572,Z2074,Z2074⟩,⟨(R u120 Z2764 120),(R Z6848 u40 40),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z536,(R (R Z4122 u14 14) u78 78),Z536,Z536⟩,⟨Z1447,Z5042,Z1447,Z1447⟩,⟨Z2235,(R (R Z6041 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u124 Z3030 124),(R Z6975 u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3430,Z7250,(R u65 Z31 65)⟩,⟨Z908,Z4380,Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5186 u14 14) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2421 109),(R (R (R Z6345 u16 16) u80 80) u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z181,Z3644,(R (R (R Z7443 u16 16) u80 80) u128 128),Z181⟩,⟨Z1139,Z4773,Z1139,Z1139⟩,⟨Z1865,(R Z5368 u20 20),Z1865,Z1865⟩,⟨(R u49 Z2586 49),Z6724,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3854,(R (R Z7672 u88 88) u128 128),(R (R Z377 u16 16) u40 40)⟩,⟨Z1355,Z4930,Z1355,Z1355⟩,⟨Z2138,Z5662,Z2138,Z2138⟩,⟨(R u120 Z2817 120),Z6891,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z562,(R (R Z4144 u14 14) u78 78),Z562,Z562⟩,⟨(R u29 Z1472 29),(R (R (R Z5074 u14 14) u20 20) u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2257,Z6094,Z2257,Z2257⟩,⟨(R u124 Z3092 124),(R Z7013 u40 40),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R (R Z7300 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z959 u20 20),Z4527,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1750,Z5228,Z1750,Z1750⟩,⟨(R (R Z2487 u80 80) u128 128),Z6422,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3688,(R (R (R (R Z7467 u16 16) u40 40) u80 80) u128 128),(R u65 Z232 65)⟩,⟨Z1167,Z4806,Z1167,Z1167⟩,⟨(R Z1946 u40 40),Z5454,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2628,Z6772,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z441 65),Z3976,(R Z7746 u40 40),(R u65 Z441 65)⟩,⟨Z1388,Z4965,Z1388,Z1388⟩,⟨Z2179,Z5746,Z2179,Z2179⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z6920 u88 88),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4168 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5095 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2285 124),(R (R Z6175 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R (R Z7074 u16 16) u40 40) u80 80),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3563,(R Z7382 u128 128),(R u1 Z101 1)⟩,⟨Z1023,Z4671,Z1023,Z1023⟩,⟨Z1818,Z5262,Z1818,Z1818⟩,⟨(R u113 Z2514 113),Z6534,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z296,Z3737,(R Z7530 u128 128),Z296⟩,⟨Z1204,Z4838,Z1204,Z1204⟩,⟨Z1975,Z5516,Z1975,Z1975⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z6817 u128 128),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R Z506 u78 78),Z4016,(R Z7793 u128 128),(R Z506 u78 78)⟩,⟨Z1411,Z4991,Z1411,Z1411⟩,⟨Z2207,Z5962,Z2207,Z2207⟩,⟨(R u126 Z2978 126),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z616 u80 80),Z4210,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z5118 u14 14) u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2318 109),Z6238,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,Z7154,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R Z7227 u88 88),(R u65 Z19 65)⟩,⟨Z776,(R Z4276 u20 20),Z776,Z776⟩,⟨(R Z1627 u16 16),(R (R Z5151 u14 14) u78 78),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2385 45),(R (R Z6313 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3616,(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z164 u20 20)⟩,⟨Z1095,(R (R Z4757 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1853,(R Z5330 u20 20),Z1853,Z1853⟩,⟨(R u113 Z2552 113),(R (R Z6625 u40 40) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3800,(R Z7645 u88 88),(R Z348 u103 103)⟩,⟨Z1323,(R (R Z4910 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2083,Z5593,Z2083,Z2083⟩,⟨(R u120 Z2773 120),(R Z6856 u40 40),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z543,(R (R (R Z4127 u14 14) u20 20) u78 78),Z543,Z543⟩,⟨(R u124 Z1452 124),(R (R Z5058 u14 14) u78 78),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2239,(R Z6054 u88 88),Z2239,Z2239⟩,⟨(R u124 Z3034 124),Z6983,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R Z7256 u128 128),(R u1 Z36 1)⟩,⟨Z925,Z4419,Z925,Z925⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5198 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2456 u40 40),Z6358,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨Z186,Z3654,(R (R Z7447 u16 16) u80 80),Z186⟩,⟨(R Z1144 u88 88),(R Z4785 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1870,(R Z5411 u20 20),Z1870,Z1870⟩,⟨(R u49 Z2591 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z383,Z3866,(R Z7696 u128 128),Z383⟩,⟨Z1359,(R Z4939 u20 20),Z1359,Z1359⟩,⟨Z2156,Z5697,Z2156,Z2156⟩,⟨Z2828,Z6901,Z2828,Z2828⟩⟩,⟨⟨Z567,(R (R Z4148 u14 14) u78 78),Z567,Z567⟩,⟨(R u29 Z1477 29),(R (R (R Z5078 u14 14) u20 20) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2269,Z6114,Z2269,Z2269⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7021 u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,(R Z7320 u88 88),(R u65 Z68 65)⟩,⟨Z969,Z4550,Z969,Z969⟩,⟨Z1762,Z5235,Z1762,Z1762⟩,⟨(R u49 Z2496 49),(R Z6454 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z250,Z3712,(R (R (R Z7473 u16 16) u80 80) u128 128),Z250⟩,⟨Z1172,Z4814,Z1172,Z1172⟩,⟨Z1951,Z5459,Z1951,Z1951⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6779 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z459,Z3983,(R Z7753 u128 128),Z459⟩,⟨Z1395,Z4969,Z1395,Z1395⟩,⟨Z2184,Z5782,Z2184,Z2184⟩,⟨(R u113 Z2921 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z595,(R (R Z4185 u14 14) u78 78),Z595,Z595⟩,⟨(R u29 Z1502 29),(R (R Z5102 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2297 45),(R Z6186 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3216,(R (R Z7080 u16 16) u80 80),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R (R Z7400 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1030,(R (R Z4733 u14 14) u78 78),Z1030,Z1030⟩,⟨Z1826,Z5271,Z1826,Z1826⟩,⟨(R u113 Z2519 113),Z6546,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z300,Z3756,(R Z7567 u88 88),Z300⟩,⟨(R (R Z1224 u20 20) u56 56),Z4849,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u39 Z1994 39),Z5527,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u49 Z2682 49),(R Z6822 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z510 u78 78),Z4046,(R (R Z7802 u40 40) u128 128),(R Z510 u78 78)⟩,⟨Z1416,Z5001,Z1416,Z1416⟩,⟨Z2212,Z5978,Z2212,Z2212⟩,⟨(R u124 Z2986 124),(R Z6951 u40 40),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4220,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1567 29),(R (R Z5126 u14 14) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2324 109),Z6257,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3323,(R Z7176 u88 88),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3393,(R Z7234 u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4314,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1631 u16 16),(R (R Z5159 u14 14) u78 78),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u45 Z2395 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z172,Z3620,(R (R Z7434 u16 16) u80 80),Z172⟩,⟨Z1107,(R (R Z4762 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1857,(R Z5345 u20 20),Z1857,Z1857⟩,⟨(R u113 Z2556 113),(R Z6650 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3816,(R Z7653 u88 88),(R Z352 u103 103)⟩,⟨Z1341,(R (R Z4915 u14 14) u78 78),Z1341,Z1341⟩,⟨(R u109 Z2110 109),Z5618,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u126 Z2777 126),Z6867,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z547,(R (R Z4132 u14 14) u78 78),Z547,Z547⟩,⟨Z1456,(R (R Z5062 u14 14) u78 78),Z1456,Z1456⟩,⟨Z2243,(R Z6070 u40 40),Z2243,Z2243⟩,⟨Z3044,Z6995,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,(R Z7264 u128 128),(R u1 Z40 1)⟩,⟨Z930,Z4434,Z930,Z930⟩,⟨Z1712,Z5211,Z1712,Z1712⟩,⟨(R (R Z2460 u16 16) u40 40),Z6378,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨Z190,Z3674,(R (R Z7454 u16 16) u80 80),Z190⟩,⟨Z1148,(R Z4789 u20 20),Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z5426,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2605 113),Z6754,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3881,(R (R Z7711 u40 40) u128 128),(R Z402 u88 88)⟩,⟨Z1369,(R Z4946 u20 20),Z1369,Z1369⟩,⟨Z2162,Z5718,Z2162,Z2162⟩,⟨(R u120 Z2869 120),Z6906,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z574,(R (R Z4154 u14 14) u78 78),Z574,Z574⟩,⟨(R u93 Z1485 93),(R (R (R Z5083 u14 14) u20 20) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2274 124),Z6134,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7060 u40 40),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3538,(R Z7354 u40 40),Z87⟩,⟨Z980,Z4564,Z980,Z980⟩,⟨(R u39 Z1782 39),Z5246,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2506 113),(R (R Z6462 u40 40) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z270,Z3719,(R (R Z7481 u16 16) u80 80),Z270⟩,⟨Z1193,Z4820,Z1193,Z1193⟩,⟨Z1962,Z5476,Z1962,Z1962⟩,⟨(R u120 Z2660 120),(R (R Z6784 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z481 u14 14),Z3994,(R Z7769 u40 40),(R Z481 u14 14)⟩,⟨Z1403,Z4974,Z1403,Z1403⟩,⟨Z2188,Z5842,Z2188,Z2188⟩,⟨(R u113 Z2934 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z605,(R Z4192 u20 20),Z605,Z605⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5106 u14 14) u78 78),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2306 45),Z6194,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3237,Z7124,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3578,(R (R (R Z7410 u16 16) u80 80) u128 128),(R u65 Z125 65)⟩,⟨(R Z1037 u88 88),Z4737,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1833,Z5297,Z1833,Z1833⟩,⟨(R u49 Z2524 49),(R Z6570 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u39 Z315 39),Z3761,(R Z7597 u40 40),(R u39 Z315 39)⟩,⟨(R u93 Z1281 93),Z4858,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u39 Z1999 39) u40 40),Z5535,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u113 Z2720 113),Z6830,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z517,Z4056,(R (R Z7816 u40 40) u128 128),Z517⟩,⟨(R (R Z1438 u20 20) u60 60),Z5007,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2219,(R Z5998 u40 40),Z2219,Z2219⟩,⟨(R u126 Z2991 126),Z6962,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z724,Z4250,Z724,Z724⟩,⟨(R u93 Z1581 93),(R (R Z5131 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2330 45),Z6270,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3333,(R (R Z7188 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3410,Z7242,(R u65 Z27 65)⟩,⟨(R Z904 u20 20),Z4336,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5173 u14 14) u78 78),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2409 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z176,Z3637,(R (R Z7438 u16 16) u80 80),Z176⟩,⟨Z1116,Z4769,Z1116,Z1116⟩,⟨Z1861,(R Z5356 u20 20),Z1861,Z1861⟩,⟨(R u49 Z2576 49),Z6694,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z359,Z3843,(R (R Z7661 u40 40) u88 88),Z359⟩,⟨Z1349,Z4923,Z1349,Z1349⟩,⟨(R u109 Z2122 109),Z5646,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u39 Z2801 39),(R Z6880 u128 128),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z557,(R (R Z4138 u14 14) u78 78),Z557,Z557⟩,⟨Z1460,(R (R Z5067 u14 14) u78 78),Z1460,Z1460⟩,⟨Z2249,Z6078,Z2249,Z2249⟩,⟨(R u124 Z3082 124),Z7002,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,(R Z7291 u128 128),(R u1 Z44 1)⟩,⟨Z934,Z4470,Z934,Z934⟩,⟨Z1735,Z5217,Z1735,Z1735⟩,⟨(R Z2482 u128 128),(R Z6402 u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z194,Z3682,(R (R (R Z7461 u16 16) u40 40) u80 80),Z194⟩,⟨Z1155,Z4800,Z1155,Z1155⟩,⟨Z1934,Z5438,Z1934,Z1934⟩,⟨(R u113 Z2615 113),Z6761,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3885,Z7735,(R u1 Z408 1)⟩,⟨Z1380,Z4954,Z1380,Z1380⟩,⟨Z2173,Z5733,Z2173,Z2173⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6910,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z581,(R (R Z4163 u14 14) u78 78),Z581,Z581⟩,⟨(R u93 Z1490 93),(R (R Z5090 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2281,Z6154,Z2281,Z2281⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,Z7364,(R u1 Z91 1)⟩,⟨Z988,Z4599,Z988,Z988⟩,⟨(R Z1813 u103 103),Z5253,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2510 113),Z6494,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z286,Z3726,(R (R Z7486 u16 16) u80 80),Z286⟩,⟨(R Z1198 u88 88),Z4829,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1969,Z5494,Z1969,Z1969⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z6791 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z495,Z4008,Z7776,Z495⟩,⟨Z1407,Z4984,Z1407,Z1407⟩,⟨Z2198,Z5915,Z2198,Z2198⟩,⟨(R Z2970 u60 60),(R (R Z6941 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4200,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1553,(R (R Z5114 u14 14) u78 78),Z1553,Z1553⟩,⟨(R u109 Z2313 109),Z6210,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7144 u128 128),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3585,(R (R (R Z7422 u16 16) u80 80) u128 128),(R u65 Z129 65)⟩,⟨(R Z1041 u88 88),Z4742,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1845,(R Z5313 u20 20),Z1845,Z1845⟩,⟨(R u49 Z2528 49),Z6578,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z328,Z3765,Z7614,Z328⟩,⟨(R u93 Z1293 93),Z4888,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 Z2070 120),Z5544,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z6840 u40 40),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z524,Z4084,(R Z7831 u128 128),Z524⟩,⟨(R u124 Z1443 124),Z5022,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2224,Z6022,Z2224,Z2224⟩,⟨(R Z3023 u60 60),(R Z6971 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4258 u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5138 u14 14) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2357 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3351,(R (R Z7192 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33931 ok33931)
