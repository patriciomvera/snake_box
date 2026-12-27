import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s40746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 138004682096678) (lf 57349)) (node (lf 125905692598437) (lf 11275624568) (lf 125905692598437) (lf 125905692598437)) (node (lf 40136939708425) (lf 100067101294636) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 8855247897879028072492) (lf 7047274567) (lf 7047274567))) (node (node (lf 1188959098322862084) (lf 3342691) (lf 140754334580840) (lf 1188959098322862084)) (node (lf 61026049777679) (lf 918841538581725238) (lf 61026049777679) (lf 61026049777679)) (node (lf 13624729743) (lf 13691191372) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 1144013269855338548) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 918823943845543952) (lf 9002983966861419020308) (lf 9731956871)) (node (lf 65424633159703) (lf 85771570872336) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 7822320292945868685340) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706416615636) (lf 1062934733338279944) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10256632915856606773254) (lf 1335416) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8523341855) (lf 864770301345923088) (lf 8523341855) (lf 8523341855)) (node (lf 6510338135) (lf 918828893258481708) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099734106334) (lf 85222083575828) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1204363) (lf 3440955) (lf 1130537659237564472) (lf 1204363)) (node (lf 101716168319113) (lf 963864884029186092) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906183) (lf 116559910174766) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500738633) (lf 6715425586424339398702) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1138699) (lf 3285391) (lf 140753864188020) (lf 1138699)) (node (lf 7583834129) (lf 1144021520621748288) (lf 7583834129) (lf 7583834129)) (node (lf 5839167571) (lf 1015904) (lf 5839167571) (lf 5839167571)) (node (lf 17114718443) (lf 954868682172563520) (lf 17114718443) (lf 17114718443))) (node (node (lf 1140957193) (lf 1143993478645571600) (lf 972878680487821350) (lf 1140957193)) (node (lf 66524816023605) (lf 139647641436176) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287348809) (lf 810740302507048990) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975031351) (lf 85221546704908) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 237595) (lf 878296495806578716) (lf 237595) (lf 237595)) (node (lf 17248559295) (lf 1143993478646038544) (lf 17248559295) (lf 17248559295)) (node (lf 193520556818520) (lf 1080959579355742254) (lf 193520556818520) (lf 193520556818520)) (node (lf 3260675) (lf 140754333892628) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 1130538759554515012) (lf 4630814725)) (node (lf 15772000427) (lf 918829986596020270) (lf 15772000427) (lf 15772000427)) (node (lf 5167996939) (lf 12080611380) (lf 5167996939) (lf 5167996939)) (node (lf 8855486620552901755048) (lf 7822320302841473335342) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 1153029265873731592) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 112161125761100) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 8855148809891132719132) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363561) (lf 963882478765523020) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 82814444134824463330082835) (lf 13087653934) (lf 9003083065844430651448) (lf 82814444134824463330082835)) (node (lf 94905178124558540946620442) (lf 900812294115098640) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778315) (lf 774706005648179230) (lf 778315) (lf 778315)) (node (lf 66528440393833) (lf 1107970729880502284) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10551960982613777399822) (lf 878300893987373086) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926090784102505085681668) (lf 139648446742556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 954873083440300104) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 140754333909014) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 1044953871208480856) (lf 4764803079)) (node (lf 129753983303844) (lf 918833290969448500) (lf 129753983303844) (lf 129753983303844)) (node (lf 13758931085) (lf 12885688384) (lf 13758931085) (lf 13758931085)) (node (lf 68727060930605) (lf 1144009971320455214) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7526974222789667537028) (lf 3539327) (lf 8560262104693537964044) (lf 7526974222789667537028)) (node (lf 101716973625493) (lf 1080981571400237142) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834291348) (lf 7527046286976412385308) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9224480056519836713138) (lf 698140414741495816) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626117) (lf 13690830883) (lf 9003056061838852423768) (lf 99516339626117)) (node (lf 4094074925) (lf 8855220860888101011472) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956932425629850) (lf 900806795214782494) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 972862741193359374) (lf 2089211) (lf 2089211))) (node (node (lf 303139) (lf 89620801880094) (lf 303139) (lf 303139)) (node (lf 56630687899719) (lf 11544100908) (lf 56630687899719) (lf 56630687899719)) (node (lf 6778560549) (lf 131952670539872) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 1130537657895387172) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3178801) (lf 17181925414) (lf 286739)) (node (lf 125906229502117) (lf 139649252352126) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 116559775957036) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 7527172396562072010796) (lf 7449927719) (lf 7449927719))) (node (node (lf 1188989885118226436) (lf 3228009) (lf 1130537662727225452) (lf 1188989885118226436)) (node (lf 1071961176664260750) (lf 100066497855542) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1071978770662473870) (lf 14227865684) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826572574767) (lf 9371810780636921724982) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96217938911371) (lf 954870333050617872) (lf 1153055654958497812) (lf 96217938911371)) (node (lf 135802102669463) (lf 95667175669776) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 7822338307344378200092) (lf 118211661586583) (lf 118211661586583)) (node (lf 1103514964915290292) (lf 1098963530357309448) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118209782145171) (lf 1335420) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114341567) (lf 900799098364952592) (lf 17114341567) (lf 17114341567)) (node (lf 6376054815) (lf 1080958479844114476) (lf 6376054815) (lf 6376054815)) (node (lf 141304358904001) (lf 1130511268542185492) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1597587) (lf 3408193) (lf 1130512371275055172) (lf 1597587)) (node (lf 101166412497032) (lf 1080971124496269356) (lf 101166412497032) (lf 101166412497032)) (node (lf 15638012101) (lf 11677925422) (lf 15638012101) (lf 15638012101)) (node (lf 13282160193960349040712) (lf 7084369475098456277038) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476770955) (lf 3482023) (lf 7969624018563054534664) (lf 11476770955)) (node (lf 1369155863667114000) (lf 963880284506996808) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 14295916691) (lf 139654083887216) (lf 14295916691) (lf 14295916691)) (node (lf 16040911023) (lf 105561438748736) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 13087506460) (lf 1108015258624950310) (lf 9731956877)) (node (lf 101717107974313) (lf 6420178585559972954128) (lf 101717107974313) (lf 101717107974313)) (node (lf 66526963769429) (lf 954855490583167006) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310421687) (lf 891797947766325260) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269907) (lf 900827138327379996) (lf 1269907) (lf 1269907)) (node (lf 565315) (lf 95667980976156) (lf 565315) (lf 565315)) (node (lf 843843) (lf 819754099502661684) (lf 843843) (lf 843843)) (node (lf 3416479) (lf 882790749182656534) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 1130522267014070342) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 95668451147822) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 112162400469046) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 8855355985369596788782) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049483) (lf 3375485) (lf 8560262102494514708488) (lf 95118293049483)) (node (lf 64324987412517) (lf 1144026466477916236) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007239381) (lf 774711505353801756) (lf 134705007239381) (lf 134705007239381)) (node (lf 16175177961) (lf 116556555026516) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013723795) (lf 13087703092) (lf 8560181070686570725444) (lf 12013723795)) (node (lf 2056383) (lf 1144006673993547792) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 7895990176750040891422) (lf 1810635) (lf 1810635)) (node (lf 66528440295481) (lf 698139315632504846) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12819095695) (lf 878307491057238046) (lf 12819095695) (lf 12819095695)) (node (lf 117111747322053) (lf 98966650126366) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 1144024267790205000) (lf 1990819) (lf 1990819)) (node (lf 3244303) (lf 882795697320525860) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 1071975468972752984) (lf 2617434119)) (node (lf 1433647) (lf 98966986031156) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 139650862661696) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016382146554406048989228) (lf 819754096281436212) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7527046286980976582788) (lf 13087408144) (lf 9076861010750892507148) (lf 7527046286980976582788)) (node (lf 828761849185206420) (lf 131952334995552) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48934106488855) (lf 6641611578635998052380) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306159669) (lf 85221278269448) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 810733704834072708) (lf 14228414548) (lf 1153051261475323992) (lf 810733704834072708)) (node (lf 8389107757) (lf 6715425569931664982032) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 9371900839435329765406) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347516) (lf 1062934733740933134) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351843) (lf 94569275613228) (lf 1351843) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 12886278208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 139649252049016) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 138001057775654) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 1130512370469748792) (lf 1138821)) (node (lf 8412490009117514285188) (lf 878297596391964716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12101532535098123534404) (lf 11543707692) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040927463) (lf 918828888426643500) (lf 16040927463) (lf 16040927463))) (node (node (lf 110512261111941) (lf 3359083) (lf 1130538762238869612) (lf 110512261111941)) (node (lf 3154485265) (lf 1144021519950659638) (lf 3154485265) (lf 3154485265)) (node (lf 1974473) (lf 139652204838996) (lf 1974473) (lf 1974473)) (node (lf 13503521126143666995246) (lf 9371846809433940754486) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10671480967) (lf 107212048171024) (lf 1153055655092715542) (lf 10671480967)) (node (lf 9076653869361651925142) (lf 109960827043856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 9371864809538799108124) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440377399) (lf 140747891343368) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 118209782145159) (lf 17046986878) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819226783) (lf 954842293893496848) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 810743601713020974) (lf 14967038111) (lf 14967038111)) (node (lf 141304291786944) (lf 1044920335634071572) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1130531062973005892) (lf 1409359877)) (node (lf 127555698237576) (lf 107213927448620) (lf 127555698237576) (lf 127555698237576)) (node (lf 128106595131529) (lf 105565196386356) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 8855256906177794457646) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7453250302387237781643) (lf 3162487) (lf 675614713446580232) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 109964250021960) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929188018558074372242) (lf 756691609286066204) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946281) (lf 918844283468480584) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731940489) (lf 1376419) (lf 7969876246530466807864) (lf 9731940489)) (node (lf 101717040857256) (lf 7822131135164449013776) (lf 101717040857256) (lf 101717040857256)) (node (lf 119311374647496) (lf 1144006674933071902) (lf 119311374647496) (lf 119311374647496)) (node (lf 140204310192311) (lf 1044920335097200652) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164998020038606860) (lf 963859940924637212) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1614019) (lf 109961632350236) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 98967321804852) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 1044920335768289302) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3490125) (lf 1130533262130511942) (lf 11074183301)) (node (lf 7315234829) (lf 95668451377198) (lf 7315234829) (lf 7315234829)) (node (lf 1679437) (lf 131953610063926) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 9371900848231422787630) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293082253) (lf 3473789) (lf 9076861008551869251592) (lf 95118293082253)) (node (lf 64324987297813) (lf 1080980471888609364) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 963862689703706652) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913395) (lf 131949717815408) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004465171) (lf 12885426211) (lf 1153049061109858372) (lf 29139004465171)) (node (lf 1400987) (lf 7822194185559232315408) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 810734802667208734) (lf 1827019) (lf 1827019)) (node (lf 66528305946681) (lf 85221680922638) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12953313425) (lf 954849988058832926) (lf 12953313425) (lf 12953313425)) (node (lf 117111747289221) (lf 112160789856286) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 963886879764824148) (lf 7852597349) (lf 7852597349)) (node (lf 3211543) (lf 972867689868099620) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 140754334449752) (lf 10134560903)) (node (lf 4228243495) (lf 98966986260532) (lf 4228243495) (lf 4228243495)) (node (lf 1663119) (lf 131954818023496) (lf 1663119) (lf 1663119)) (node (lf 132507057627309) (lf 8855301945472603127860) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 25840603750407) (lf 92369916657680) (lf 7969822180245194080270) (lf 25840603750407)) (node (lf 1098979476296204436) (lf 13087244384) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103367511432038939215151174) (lf 8855220867485170778140) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727597867061) (lf 882790748243132424) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7822230220957683957892) (lf 1335392) (lf 1153056759033544792) (lf 7822230220957683957892)) (node (lf 4362592303) (lf 810727106085814288) (lf 4362592303) (lf 4362592303)) (node (lf 8389369933) (lf 1080950780309930014) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 1130537656418992142) (lf 2089087) (lf 2089087))) (node (node (lf 55528894275589) (lf 98967322124340) (lf 55528894275589) (lf 55528894275589)) (node (lf 118210990497927) (lf 14362673238) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676901) (lf 7527055302971760164908) (lf 15906676901) (lf 15906676901)) (node (lf 3227941) (lf 138001997414438) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 1062950677531951160) (lf 1138823)) (node (lf 10847144912193109418018) (lf 918828887084204067) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 110514274869385) (lf 100067235512366) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 8855401020266358947884) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454313395251101828) (lf 3309933) (lf 1108016360619688046) (lf 7379454313395251101828)) (node (lf 7583686673) (lf 963875879145463872) (lf 7583686673) (lf 7583686673)) (node (lf 13758963857) (lf 14362312790) (lf 13758963857) (lf 13758963857)) (node (lf 132507192058031) (lf 963870384137617462) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187857) (lf 107212048367632) (lf 7969822192339821985828) (lf 1187857)) (node (lf 1515577) (lf 9664462864) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1144000075715772444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975260759) (lf 1130484879725854732) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 963870385950048390) (lf 878288799225069596) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575929) (lf 1080943083460100112) (lf 4362575929) (lf 4362575929)) (node (lf 1585320401457348696) (lf 918829992770109486) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3187075) (lf 1130534358286712852) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 1130534361507938372) (lf 2483134469)) (node (lf 7181033515) (lf 819750800632234030) (lf 7181033515) (lf 7181033515)) (node (lf 128107668906121) (lf 117659824472116) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108474212521) (lf 7379562416274619760686) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 42334217707533) (lf 3309943) (lf 7969822176946659196936) (lf 42334217707533)) (node (lf 12282388627) (lf 112161125564492) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610133) (lf 7379409283991684235292) (lf 64327403610133) (lf 64327403610133)) (node (lf 1657386792662171752) (lf 109959485259848) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1204243) (lf 13087637548) (lf 9076770962947600744504) (lf 1204243)) (node (lf 499739) (lf 774711504548495376) (lf 499739) (lf 499739)) (node (lf 14564360392) (lf 7379472335485979164702) (lf 14564360392) (lf 14564360392)) (node (lf 1144050111280234678) (lf 1071941932861472780) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 990878240020267148) (lf 107212853706780) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 10469769244) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 100066833399862) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 1071941933532561430) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3359063) (lf 1130537660177088582) (lf 1105927)) (node (lf 130303739125925) (lf 819754092724666420) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249052438445024641036) (lf 109964048269376) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129722712141) (lf 1080959576402952238) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 112710479093893) (lf 3383707) (lf 7969876222341210996748) (lf 112710479093893)) (node (lf 134702591025331) (lf 116561319788628) (lf 134702591025331) (lf 134702591025331)) (node (lf 8117540287063797563540) (lf 1144006674798854172) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662515) (lf 698136016694919176) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981059645083369476) (lf 13422362659) (lf 1153040265150922822) (lf 10182981059645083369476)) (node (lf 4362575925) (lf 6715398548333900709904) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 819742001653530654) (lf 2056403) (lf 2056403)) (node (lf 13872496543862660726840) (lf 882790748645785614) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12886196380) (lf 1080950779504255006) (lf 12886196380) (lf 12886196380)) (node (lf 8412634141899923931268) (lf 131951999451166) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 1144030864859971668) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 1062939682415673380) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 1130534363923857512) (lf 13355901063)) (node (lf 7449468943) (lf 878307492667850806) (lf 7449468943) (lf 7449468943)) (node (lf 1958111) (lf 116561923440716) (lf 1958111) (lf 1958111)) (node (lf 8855504637150434525356) (lf 900818889574252596) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961448981879765196810) (lf 878297594512916496) (lf 9076861011850404134926) (lf 9961448981879765196810)) (node (lf 31339772698647) (lf 10939760760) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415315) (lf 6715425576528734748700) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329169461) (lf 972862740790706184) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47830836371475) (lf 16107462768) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228309023) (lf 819734305340571664) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 783720904437121068) (lf 14832803997) (lf 14832803997)) (node (lf 14093884496544365527102) (lf 140754333843470) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10773348927598900822020) (lf 112163273637964) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466154191170060422) (lf 1376380) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 9371729710346070769708) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162407) (lf 138004279394342) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 134150821412902) (lf 90117)) (node (lf 99517145063557) (lf 13087604856) (lf 99517145063557) (lf 99517145063557)) (node (lf 57730333745223) (lf 105564659515436) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 810742499248603180) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205138888510980100) (lf 3457381) (lf 1071986464089030764) (lf 9740205138888510980100)) (node (lf 104465350082702) (lf 963877534855512118) (lf 104465350082702) (lf 104465350082702)) (node (lf 16040681615) (lf 13691224140) (lf 16040681615) (lf 16040681615)) (node (lf 69826572574827) (lf 7379562420672666271798) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 96217938927759) (lf 918813493921603600) (lf 1153040261795479572) (lf 96217938927759)) (node (lf 93696104730989123407855654) (lf 86871082516496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 8855337961075482624028) (lf 119311441649815) (lf 119311441649815)) (node (lf 134706416615604) (lf 1130533257969762312) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10256777044238822162438) (lf 983107) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953575607) (lf 864770301614358544) (lf 12953575607) (lf 12953575607)) (node (lf 8523620447) (lf 954857690277511212) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099733975230) (lf 137998641709076) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1335435) (lf 3522875) (lf 1130538758749208632) (lf 1335435)) (node (lf 128105521160357) (lf 94568939520044) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502125705) (lf 117659421818926) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642313) (lf 7084360467899201519662) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1006739467) (lf 3309935) (lf 140754334679156) (lf 1006739467)) (node (lf 1369129474180087824) (lf 918844288233209928) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 5704933395) (lf 17046683744) (lf 5704933395) (lf 5704933395)) (node (lf 140203773485231) (lf 954868682440998976) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1224988445433233416) (lf 1144021517400522768) (lf 1098979471933243430) (lf 1224988445433233416)) (node (lf 1405158271937331252) (lf 6420169578360718196752) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 66526963769431) (lf 819747501761806366) (lf 66526963769431) (lf 66526963769431)) (node (lf 113039213253971786519593014) (lf 137998104838156) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 253979) (lf 878297595318222876) (lf 253979) (lf 253979)) (node (lf 17248559289) (lf 86871887822876) (lf 17248559289) (lf 17248559289)) (node (lf 193520556802136) (lf 95668786888750) (lf 193520556802136) (lf 193520556802136)) (node (lf 3293443) (lf 85222217793558) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 140750642962500) (lf 9463472261)) (node (lf 11745452171) (lf 918841538044854318) (lf 11745452171) (lf 11745452171)) (node (lf 12175328511995280900106) (lf 139650057355316) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1049465172316979368) (lf 8855337970971087274030) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 7969885227341442498568) (lf 81000834017446539126980612)) (node (lf 31339638579221) (lf 112163273244748) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307530389) (lf 711654511084814364) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175194345) (lf 1144026463994839116) (lf 16175194345) (lf 16175194345))) (node (node (lf 10134659219) (lf 12080021539) (lf 9076897063737167347768) (lf 10134659219)) (node (lf 1564851) (lf 963862688898400272) (lf 1564851) (lf 1564851)) (node (lf 104576584825608356753915930) (lf 9371720695450234617886) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440393817) (lf 1130538755796418572) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 86441664369572064459407374) (lf 819744752982736926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681079912863791333380) (lf 11275583518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 109962437853256) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 90170355662884) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543626759) (lf 3391835) (lf 1130531064315183192) (lf 1543626759)) (node (lf 129753983303820) (lf 954862087988478004) (lf 129753983303820) (lf 129753983303820)) (node (lf 15906611405) (lf 131954281152576) (lf 15906611405) (lf 15906611405)) (node (lf 62129722466349) (lf 7084369478396991160372) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7527046280383705464964) (lf 9663963152) (lf 8707836057283482812428) (lf 7527046280383705464964)) (node (lf 134702591025317) (lf 117655797940291) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 774704905868115996) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 1130485978969063432) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670533) (lf 13691543628) (lf 1153049062452035672) (lf 117108525670533)) (node (lf 4094074909) (lf 783705508053106704) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 9371846796239801221150) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 1130522263255973902) (lf 2056435) (lf 2056435))) (node (node (lf 319523) (lf 107212987924510) (lf 319523) (lf 319523)) (node (lf 12027736550504451858498) (lf 11678318638) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 107598678076773038304034852) (lf 11275272288) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522845) (lf 1107975678689460260) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548883) (lf 3211569) (lf 882806692436803640) (lf 548883)) (node (lf 125905692565637) (lf 783720896249823267) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 117659287601196) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798663) (lf 7822320301741961707564) (lf 7986798663) (lf 7986798663))) (node (node (lf 92918464454791) (lf 3260777) (lf 1108015258624950299) (lf 92918464454791)) (node (lf 130854635823246) (lf 107214598504502) (lf 130854635823246) (lf 130854635823246)) (node (lf 1679561) (lf 131955623329876) (lf 1679561) (lf 1679561)) (node (lf 69826438324271) (lf 7896107283534492270646) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10671480971) (lf 963849490866397200) (lf 891795194289373206) (lf 10671480971)) (node (lf 135801968418967) (lf 98965710602256) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 7896125283639350624284) (lf 135804116164759) (lf 135804116164759)) (node (lf 134705476960436) (lf 1130537656016338952) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 100615985488007) (lf 1015875) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819292335) (lf 7822338300747308433424) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 94569275260972) (lf 8523603999) (lf 8523603999)) (node (lf 17249059056) (lf 891797948303196180) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 972885282054144068) (lf 7158066364012550996100)) (node (lf 127555698237604) (lf 94568939716652) (lf 127555698237604) (lf 127555698237604)) (node (lf 13490495625) (lf 11677958190) (lf 13490495625) (lf 13490495625)) (node (lf 13282196222757368004680) (lf 7379517380278345973806) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13624254603) (lf 3195253) (lf 1152998479547695112) (lf 13624254603)) (node (lf 1466419) (lf 1080973874818842696) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 1015928) (lf 16309215443) (lf 16309215443)) (node (lf 17114718383) (lf 1144019866925072448) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956873) (lf 10940039198) (lf 1099009158747635750) (lf 9731956873)) (node (lf 106115288719529) (lf 6641539514444890226704) (lf 106115288719529) (lf 106115288719529)) (node (lf 66526963769417) (lf 1080956280149770270) (lf 66526963769417) (lf 66526963769417)) (node (lf 135805995245751) (lf 1130512367516958732) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269899) (lf 918823944650850332) (lf 1269899) (lf 1269899)) (node (lf 581699) (lf 98966515908636) (lf 581699) (lf 581699)) (node (lf 942147) (lf 918833291304992820) (lf 942147) (lf 942147)) (node (lf 3449251) (lf 1130511268676403222) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 1044943975603830854) (lf 10000375941)) (node (lf 1417261) (lf 1080959575597277230) (lf 1417261) (lf 1417261)) (node (lf 1925323) (lf 116560447045686) (lf 1925323) (lf 1925323)) (node (lf 7315742795) (lf 918829989817319470) (lf 7315742795) (lf 7315742795))) (node (node (lf 112710479093899) (lf 3391869) (lf 8781623031379431981064) (lf 112710479093899)) (node (lf 31339638464533) (lf 1144026463994478659) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237781) (lf 783718704608559132) (lf 121510599237781) (lf 121510599237781)) (node (lf 17248952557) (lf 1144030862041350228) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161207443) (lf 12214255651) (lf 1153030369411907652) (lf 14161207443)) (node (lf 1466539) (lf 6420241635954756255760) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 7822230222052832739358) (lf 2056413) (lf 2056413)) (node (lf 66528440164409) (lf 698140415144149006) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 8191210140077751713934) (lf 900827138461597726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 100066161770526) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 1080976072030158924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522833) (lf 1130511269615927332) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 1130534362850115672) (lf 4764917767)) (node (lf 3154468903) (lf 107214464090164) (lf 3154468903) (lf 3154468903)) (node (lf 8707854107422429315212) (lf 112163608428616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873069) (lf 819754096549871668) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171471) (lf 878287698908119056) (lf 7969660050658608447502) (lf 1171471)) (node (lf 1098979476296319140) (lf 131954482479200) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65426915254295) (lf 6715398554930970476572) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329415253) (lf 137997836402696) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 954848892909928580) (lf 14227767363) (lf 1153052360986968152) (lf 954848892909928580)) (node (lf 8389107741) (lf 7084360451406527102992) (lf 8389107741) (lf 8389107741)) (node (lf 6510321693) (lf 8855401012569777553438) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675216444) (lf 1130533258372415502) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1400995) (lf 107213927809068) (lf 1400995) (lf 1400995)) (node (lf 12027736550504384708614) (lf 13423149128) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241445) (lf 139649252049020) (lf 15638241445) (lf 15638241445)) (node (lf 3490079) (lf 107762541953062) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 972878680487821339) (lf 1204357)) (node (lf 8412526037914533249156) (lf 810742501865848876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 11543740460) (lf 13490512069) (lf 13490512069)) (node (lf 16577798375) (lf 918828890037256236) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261177481) (lf 3391851) (lf 140754334613612) (lf 110512261177481)) (node (lf 7583686701) (lf 900827140743299136) (lf 7583686701) (lf 7583686701)) (node (lf 1646737) (lf 14362083414) (lf 1646737) (lf 1646737)) (node (lf 16175194347) (lf 918834387595395126) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 1080943082922860560) (lf 1153056754604359702) (lf 11745222791)) (node (lf 1107986675685277846) (lf 112159850332176) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9076798002144061571222) (lf 954848891231698972) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827109511255) (lf 140754333794312) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 819742003734659206) (lf 17046683715) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325167) (lf 954842294161932304) (lf 17114325167) (lf 17114325167)) (node (lf 2089183) (lf 819750800967778350) (lf 2089183) (lf 2089183)) (node (lf 141304291786944) (lf 1130531059751780372) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 1062957274601717828) (lf 2483101701)) (node (lf 1044936279962452104) (lf 1144008874291871788) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15638143177) (lf 109963242962996) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404841) (lf 819750797746552878) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155085) (lf 3211639) (lf 7305586267904576503816) (lf 1155085)) (node (lf 12282405043) (lf 1144024267454660680) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 6420178592157042720796) (lf 1744981) (lf 1744981)) (node (lf 7584211053) (lf 954873080219074632) (lf 7584211053) (lf 7584211053))) (node (node (lf 9731940489) (lf 11543085091) (lf 7969885253729721565240) (lf 9731940489)) (node (lf 105565532897448) (lf 711647914015047696) (lf 105565532897448) (lf 105565532897448)) (node (lf 14564376788) (lf 6420241643651337650206) (lf 14564376788) (lf 14564376788)) (node (lf 135805189939383) (lf 1130531059214909452) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10537312397) (lf 1080971123422527516) (lf 10537312397) (lf 10537312397)) (node (lf 1630403) (lf 112160655638556) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1144013272673927220) (lf 1990885) (lf 1990885)) (node (lf 3383707) (lf 1130531059885998102) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 3391829) (lf 1071965573368102982) (lf 13221666949)) (node (lf 59926403915789) (lf 107214061666350) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 12214796342) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 963865985822670894) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479126669) (lf 3506557) (lf 7969633027961332547596) (lf 112710479126669)) (node (lf 93091568025198314593337380) (lf 116559172272212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 1080956280015552540) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852679219) (lf 85221278965768) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190509587) (lf 12886237248) (lf 9076861041537218084932) (lf 46731190509587)) (node (lf 2056363) (lf 8855211853688846254096) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 9371756724247253647390) (lf 2056415) (lf 2056415)) (node (lf 66527500640313) (lf 137998239055886) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12953297041) (lf 954870333990141982) (lf 12953297041) (lf 12953297041)) (node (lf 125908377182341) (lf 116558836432926) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258181) (lf 1080980470076670036) (lf 7047258181) (lf 7047258181)) (node (lf 3277079) (lf 1130522264732368932) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 1062977065811017832) (lf 13355786375)) (node (lf 3154436111) (lf 1144013272338382900) (lf 3154436111) (lf 3154436111)) (node (lf 1827015) (lf 13422755912) (lf 1827015) (lf 1827015)) (node (lf 130307497500845) (lf 864790092555223092) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 81604190059559036492267526) (lf 107213659176976) (lf 8560262105793049591822) (lf 81604190059559036492267526)) (node (lf 1499191) (lf 131954482544752) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 783712105122873372) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528306044981) (lf 1130511267736879112) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 954862087519248516) (lf 786499) (lf 9076861061328427384936) (lf 954862087519248516)) (node (lf 4362592287) (lf 9371756716550672252944) (lf 4362592287) (lf 4362592287)) (node (lf 6241755165) (lf 9372026940224896368670) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902529118) (lf 1107970730014720014) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10773132750418740527108) (lf 100066833752118) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503909063) (lf 1376352) (lf 15503909063) (lf 15503909063)) (node (lf 16443547845) (lf 8855220876281263800364) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 118757658394662) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 1130533261190987832) (lf 1204359)) (node (lf 10847144907794593103878) (lf 918828892922937388) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564270279) (lf 105564793733166) (lf 14564270279) (lf 14564270279)) (node (lf 16577781959) (lf 1080958476622889004) (lf 16577781959) (lf 16577781959))) (node (node (lf 900812293645844612) (lf 3162479) (lf 1130538762373087342) (lf 900812293645844612)) (node (lf 4362444817) (lf 107215269593152) (lf 4362444817) (lf 4362444817)) (node (lf 16174915729) (lf 139652339056726) (lf 16174915729) (lf 16174915729)) (node (lf 17114734831) (lf 9371909859828724056118) (lf 17114734831) (lf 17114734831))) (node (node (lf 9346855575561) (lf 89619862355984) (lf 9002839860469435924516) (lf 9346855575561)) (node (lf 35737953558581) (lf 131951059927056) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 1144000075715805212) (lf 1777753) (lf 1777753)) (node (lf 69826975260727) (lf 698140415009931276) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 963870386419851398) (lf 92369916755996) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1441187619047702584) (lf 1080943083728535568) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 954858789789138990) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195139) (lf 1098963531162615828) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 1098986071620747332) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 900827139535339566) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262138234951729288) (lf 12080382004) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 7822284274044454305838) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 42333143932933) (lf 3342711) (lf 7305793433487435923464) (lf 42333143932933)) (node (lf 16308953267) (lf 112163273048140) (lf 16308953267) (lf 16308953267)) (node (lf 64327672045637) (lf 7526983236581629083676) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192107241) (lf 1144024264971583560) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1543675923) (lf 11677319203) (lf 1153040264211398712) (lf 1543675923)) (node (lf 516123) (lf 783718703803252752) (lf 516123) (lf 516123)) (node (lf 778333) (lf 7527046288075924013086) (lf 778333) (lf 778333)) (node (lf 1112522164304265398) (lf 1130534357749841932) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1302559) (lf 1144003926019784732) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 131951865233436) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 100066833432630) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 1130534358420930582) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 1107994370387132486) (lf 1006706695)) (node (lf 130303739125901) (lf 864790088998453300) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124504285601153036) (lf 112163071557696) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68726792478797) (lf 9372026949020989390894) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552835717) (lf 3408255) (lf 8707745985290935238668) (lf 112711552835717)) (node (lf 99517816152213) (lf 1144030866671910996) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 6420241642551826022428) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880275) (lf 1130481580922486792) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626131) (lf 13423108168) (lf 1153049061244076102) (lf 99516339626131)) (node (lf 4362575917) (lf 7084333429808762830864) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 819742001921966110) (lf 1728667) (lf 1728667)) (node (lf 1024123) (lf 1130511268139532302) (lf 1024123) (lf 1024123))) (node (node (lf 105563720745104) (lf 1080971123556745246) (lf 105563720745104) (lf 105563720745104)) (node (lf 8412670170696942895236) (lf 10604183582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 117659019444310) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 1130533259848810532) (lf 3391773) (lf 3391773)))) (node (node (node (lf 891795199122014343) (lf 3228003) (lf 1099005862830047336) (lf 891795199122014343)) (node (lf 25841409253391) (lf 900819991971561526) (lf 25841409253391) (lf 25841409253391)) (node (lf 1826959) (lf 117661435084876) (lf 1826959) (lf 1826959)) (node (lf 1080994218401956012) (lf 900818889842688052) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 9961448981879765196806) (lf 810727102260609040) (lf 9076870019049658892302) (lf 9961448981879765196806)) (node (lf 65424767508519) (lf 13087244408) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748119) (lf 7379508363183486566428) (lf 119311441748119) (lf 119311441748119)) (node (lf 112434528969722038816768052) (lf 1130522262853320712) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 30238650327047) (lf 16107044931) (lf 30238650327047) (lf 30238650327047)) (node (lf 8523341879) (lf 9371765723749927010320) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 810742502201393196) (lf 14832738461) (lf 14832738461)) (node (lf 141304358953199) (lf 1130485979774369812) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88255274414894044026257412) (lf 116561320149076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 17047027838) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 7527082324569524437036) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 129752774836262) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90119) (lf 3195179) (lf 138005084799014) (lf 90119)) (node (lf 125906229469349) (lf 11275624572) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933166964745) (lf 109962706092076) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986864231) (lf 7896026213243641315372) (lf 7986864231) (lf 7986864231))) (node (node (lf 1188989884648439812) (lf 3178857) (lf 1130534364192292972) (lf 1188989884648439812)) (node (lf 130854635823274) (lf 100066497658934) (lf 130854635823274) (lf 130854635823274)) (node (lf 14966907023) (lf 139651667968076) (lf 14966907023) (lf 14966907023)) (node (lf 62129856929839) (lf 7822284278442500816950) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10671497359) (lf 918841536031588368) (lf 9076861015148939018260) (lf 10671497359)) (node (lf 93696104730989123407855638) (lf 11275468816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 900805695434719260) (lf 135804250415255) (lf 135804250415255)) (node (lf 134706416484532) (lf 1071941932593037320) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 100615985488019) (lf 1597560) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575599) (lf 9371810759746200797200) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 963864889532268588) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099197104318) (lf 1130504671472320532) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1597579) (lf 3350935) (lf 140754334187576) (lf 1597579)) (node (lf 128104447385737) (lf 107213927219244) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 11677728814) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487820872) (lf 7527082325669036064814) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5033287691) (lf 3342703) (lf 140753998405750) (lf 5033287691)) (node (lf 1369155863667130412) (lf 954873083104755784) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 14430150867) (lf 16107110512) (lf 14430150867) (lf 14430150867)) (node (lf 16040943791) (lf 1080969471739166784) (lf 16040943791) (lf 16040943791))) (node (node (lf 79724190736521) (lf 10940022812) (lf 1071975465952673830) (lf 79724190736521)) (node (lf 1405189058262908980) (lf 9371648630159615164432) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 66526426882121) (lf 900812295054622750) (lf 66526426882121) (lf 66526426882121)) (node (lf 113038991888536552793096246) (lf 828747552983023628) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1286299) (lf 819744752848519196) (lf 1286299) (lf 1286299)) (node (lf 140750441922744) (lf 11275567132) (lf 140750441922744) (lf 140750441922744)) (node (lf 843877) (lf 95668786921518) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 137998775926806) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 140754334285892) (lf 10000343173)) (node (lf 15772016811) (lf 954870335063883822) (lf 15772016811) (lf 15772016811)) (node (lf 1679563) (lf 105565330604086) (lf 1679563) (lf 1679563)) (node (lf 1080992019110232232) (lf 900815591039369262) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 81000834017453136398098442) (lf 3187075) (lf 8560181037701221892104) (lf 81000834017453136398098442)) (node (lf 64325255864371) (lf 112161125793868) (lf 64325255864371) (lf 64325255864371)) (node (lf 117112149942421) (lf 711654511353249820) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248952559) (lf 963886876543598676) (lf 17248952559) (lf 17248952559))) (node (node (lf 12013707411) (lf 12080930868) (lf 1153055657374416952) (lf 12013707411)) (node (lf 1564843) (lf 1080956279210246160) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 6715398556030482104350) (lf 1827037) (lf 1827037)) (node (lf 66528440393785) (lf 140747891376140) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10671546511) (lf 878301993499017246) (lf 10671546511) (lf 10671546511)) (node (lf 97926681115941660810297348) (lf 94568603549726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 1080973873006903368) (lf 1925283) (lf 1925283)) (node (lf 3162383) (lf 137999715450916) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617368583) (lf 3440987) (lf 1062968269717995608) (lf 2617368583)) (node (lf 1062944631225090188) (lf 963869282075697204) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906480269) (lf 12885884992) (lf 15906480269) (lf 15906480269)) (node (lf 68726792429613) (lf 7379517383576880857140) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7527046286980976582794) (lf 10939924496) (lf 8781623033578455236620) (lf 7527046286980976582794)) (node (lf 134702591025301) (lf 117660831416406) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106587207) (lf 774704906136551452) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867123) (lf 738675560167014408) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 117110136348821) (lf 13690830915) (lf 9003074076237361938520) (lf 117110136348821)) (node (lf 8389107765) (lf 783705508321542160) (lf 8389107765) (lf 8389107765)) (node (lf 6510321749) (lf 918821193724297246) (lf 6510321749) (lf 6510321749)) (node (lf 2056427) (lf 1044920335231418382) (lf 2056427) (lf 2056427))) (node (node (lf 352291) (lf 1144001175226966046) (lf 352291) (lf 352291)) (node (lf 12027664485213765386246) (lf 12080971828) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906709733) (lf 131952670605424) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 140748495478820) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 1130511270958104632) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 783720904101576748) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259970569) (lf 11543511084) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 8855337969871575646252) (lf 7986798631) (lf 7986798631))) (node (node (lf 110512261111943) (lf 3309929) (lf 1108015261108060268) (lf 110512261111943)) (node (lf 1071961176664260750) (lf 107214598537270) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1974477) (lf 14228062292) (lf 1974477) (lf 1974477)) (node (lf 69826438291503) (lf 900819989085880374) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745222795) (lf 963877532305375248) (lf 1153040261929697302) (lf 11745222795)) (node (lf 855785096552530070) (lf 100065222246416) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 135804116066455) (lf 918820093944234012) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 1107970729612066824) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532423) (lf 1597564) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292319) (lf 918813497142902800) (lf 12819292319) (lf 12819292319)) (node (lf 1827031) (lf 94569275293740) (lf 1827031) (lf 1827031)) (node (lf 141304291786944) (lf 1130512368053829652) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 1089541) (lf 3522881) (lf 1130522266879852612) (lf 1089541)) (node (lf 127554691563656) (lf 107213927415852) (lf 127554691563656) (lf 127554691563656)) (node (lf 128107668906181) (lf 139649654702126) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196226605860044872) (lf 7822239238048180518958) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 11476787339) (lf 3277173) (lf 7969633025762309292040) (lf 11476787339)) (node (lf 3691421747) (lf 109962102505544) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 17046683768) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017710) (lf 1144019866925105216) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9731956873) (lf 10603749406) (lf 140753461166118) (lf 9731956873)) (node (lf 106115288703145) (lf 6715326490739862650896) (lf 106115288703145) (lf 106115288703145)) (node (lf 12691900403601495457864) (lf 92369580916766) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 140204310323415) (lf 972862741059141644) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1286173) (lf 918841536836894748) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 100066027552796) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 954862088324022324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 1130512368188047382) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 1130531063107223622) (lf 11074117765)) (node (lf 3020201997) (lf 1080971124630487086) (lf 3020201997) (lf 3020201997)) (node (lf 1663115) (lf 117659958689846) (lf 1663115) (lf 1663115)) (node (lf 109412288176133265261412394) (lf 8855392014166615818286) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112711552835723) (lf 3416479) (lf 1153040260990173192) (lf 112711552835723)) (node (lf 64325255864357) (lf 1144026468625399884) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771141) (lf 900812294920405020) (lf 134704738771141) (lf 134704738771141)) (node (lf 17248952553) (lf 1144031961552781398) (lf 17248952553) (lf 17248952553))) (node (node (lf 7748434236364146507923) (lf 12215148598) (lf 8560262135479863541828) (lf 7748434236364146507923)) (node (lf 1466523) (lf 6715389541134645952528) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 8855247890182446678046) (lf 1810587) (lf 1810587)) (node (lf 66528306077785) (lf 1130485979371716622) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10671595665) (lf 918821190502998046) (lf 10671595665) (lf 10671595665)) (node (lf 125907571875973) (lf 105563719991326) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 112161461305420) (lf 1876069) (lf 1876069)) (node (lf 3424531) (lf 891802896575283236) (lf 3424531) (lf 3424531)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 1130537661385048152) (lf 4765048839)) (node (lf 3154468879) (lf 98966986227764) (lf 3154468879) (lf 3154468879)) (node (lf 1663175) (lf 116561655005256) (lf 1663175) (lf 1663175)) (node (lf 130307900154029) (lf 7379562419573154644020) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25840603766799) (lf 711647910458277904) (lf 972855590743490574) (lf 25840603766799)) (node (lf 1098979476296319124) (lf 10939727968) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 65426781003799) (lf 7822203199355556839452) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329415221) (lf 828747552714588168) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 954862087519248530) (lf 14228676692) (lf 9076897081329353392216) (lf 954862087519248530)) (node (lf 1564735) (lf 7822230214356251344912) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 963857189998084126) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050138345532) (lf 1071941932995690510) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1466531) (lf 95668787241006) (lf 1466531) (lf 1466531)) (node (lf 14430052551) (lf 13691584588) (lf 14430052551) (lf 14430052551)) (node (lf 16443613413) (lf 6641611587432091074604) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 138001863180326) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1130522266074546232) (lf 1335429)) (node (lf 8412526040113556504708) (lf 819749701120606252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502125765) (lf 139649520484396) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257863) (lf 918828890305691692) (lf 15638257863) (lf 15638257863))) (node (node (lf 756683911430455428) (lf 3195245) (lf 1099009161364930670) (lf 756683911430455428)) (node (lf 4362461201) (lf 918841539252813888) (lf 4362461201) (lf 4362461201)) (node (lf 1974417) (lf 131955757547606) (lf 1974417) (lf 1974417)) (node (lf 132507192090799) (lf 8855401025763917086774) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11745353871) (lf 1080971122617221136) (lf 1071946878649942052) (lf 11745353871)) (node (lf 1107989974287310998) (lf 116557896908816) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9076770979996205891734) (lf 963856090486456348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827109511223) (lf 698136016963354636) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963857191810515078) (lf 17047249022) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17114325151) (lf 9371900831738748370960) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 864786797241565230) (lf 1826975) (lf 1826975)) (node (lf 17248944320) (lf 1062934734143586324) (lf 17248944320) (lf 17248944320)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 1130533261996294212) (lf 4630585349)) (node (lf 1400875) (lf 1144021519279570988) (lf 1400875) (lf 1400875)) (node (lf 14564270217) (lf 112162266251316) (lf 14564270217) (lf 14564270217)) (node (lf 128108608430249) (lf 819750798014988334) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 24740957921293) (lf 3252619) (lf 891787497707978760) (lf 24740957921293)) (node (lf 12148170899) (lf 1144024269602144328) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 6641539521041959993372) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584211049) (lf 954873080487510088) (lf 7584211049) (lf 7584211049))) (node (node (lf 1187981) (lf 11544059948) (lf 9002902921859335503928) (lf 1187981)) (node (lf 105565532881064) (lf 711647914283483152) (lf 105565532881064) (lf 105565532881064)) (node (lf 119311374647496) (lf 6715389548831227346974) (lf 119311374647496) (lf 119311374647496)) (node (lf 1144050111280365782) (lf 1062934733606715404) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 14832345237) (lf 89620667629596) (lf 14832345237) (lf 14832345237)) (node (lf 1663171) (lf 116558702215196) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 900819992307105846) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 1062934734277804054) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3424597) (lf 1130534361642156102) (lf 13221798021)) (node (lf 90673421238057828838834188) (lf 1144009973803499566) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 12214829110) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 963865986091106350) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552868493) (lf 3539325) (lf 1152999579327774732) (lf 112711552868493)) (node (lf 93091568025198314593337364) (lf 116561319755860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 92369446699036) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 698134917183275016) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004465157) (lf 12885450816) (lf 1153051260133146692) (lf 29139004465157)) (node (lf 2056347) (lf 9371720687753653223440) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 7379517371482252951582) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466164312) (lf 828747553117241358) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105563720745104) (lf 963857187447791646) (lf 105563720745104) (lf 105563720745104)) (node (lf 8412670172896167502018) (lf 117658348077086) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 116559507816532) (lf 7047258149) (lf 7047258149)) (node (lf 3293463) (lf 1044925283906158628) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 1130533264412213352) (lf 10134610055)) (node (lf 7449468967) (lf 1144021519816441908) (lf 7449468967) (lf 7449468967)) (node (lf 1958087) (lf 13422788680) (lf 1958087) (lf 1958087)) (node (lf 1080994218402152652) (lf 864790092823658548) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9961376916589078724614) (lf 774708755769425936) (lf 8781623034677966864398) (lf 9961376916589078724614)) (node (lf 31339772796951) (lf 131954482577520) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215151126) (lf 783712105391308828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528305913909) (lf 891797947497889800) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237015) (lf 1597536) (lf 9076870070726705397868) (lf 1237015)) (node (lf 8523358271) (lf 7084369458605781860368) (lf 8523358271) (lf 8523358271)) (node (lf 8389369885) (lf 1144001175227400222) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902529086) (lf 1130538755930636302) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10773348927599370608674) (lf 107215269986368) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14430036103) (lf 16107503728) (lf 14430036103) (lf 14430036103)) (node (lf 16443547813) (lf 783720901215895596) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 138003205521446) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 1071957876786708536) (lf 1335431)) (node (lf 10847144912192639614982) (lf 918841537910636588) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638012103) (lf 109962840309806) (lf 15638012103) (lf 15638012103)) (node (lf 1108016365787996358) (lf 94566322470956) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 900812294115631238) (lf 3211631) (lf 140754334629998) (lf 900812294115631238)) (node (lf 7583834157) (lf 105561438314560) (lf 7583834157) (lf 7583834157)) (node (lf 16174882961) (lf 16107044960) (lf 16174882961) (lf 16174882961)) (node (lf 140203907735727) (lf 900825486644019264) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1140973581) (lf 79173159247888) (lf 1153040262869221412) (lf 1140973581)) (node (lf 66524279136309) (lf 9664659472) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348821) (lf 774711505488019486) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975162455) (lf 738675560435449868) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7896026205551422750854) (lf 107213659275292) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575609) (lf 79173159682064) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348696) (lf 963865989043896366) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3219847) (lf 1130537656821645332) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 1130537660042870852) (lf 2483200005)) (node (lf 11745468587) (lf 918829986595848227) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 131953475846196) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 864786794288775214) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217805837) (lf 3424633) (lf 7969876220142187741192) (lf 42334217805837)) (node (lf 16308920467) (lf 1080976068271767587) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 7822131141761518780444) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 1144024264971616328) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3422724115) (lf 11678277678) (lf 9003074058645175894072) (lf 3422724115)) (node (lf 1007679) (lf 819747500822282256) (lf 1007679) (lf 1007679)) (node (lf 761939) (lf 8855211861385427648542) (lf 761939) (lf 761939)) (node (lf 1144050110474928310) (lf 1098963530625744908) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10551960965571011592206) (lf 1144021518205829148) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 55530505150469) (lf 10469965852) (lf 55530505150469) (lf 55530505150469)) (node (lf 1892547) (lf 105564391342144) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 1130537656955863062) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3490135) (lf 1130538759688732742) (lf 1543577607)) (node (lf 130303739076749) (lf 878307492533633076) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 116561118134336) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478765) (lf 95665834098734) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112711552966797) (lf 3441023) (lf 8560181039900245147660) (lf 112711552966797)) (node (lf 134702322573477) (lf 117654187327555) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 6641602571436743295004) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 698139315229851656) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670547) (lf 13422362691) (lf 9076861042636729712710) (lf 117108525670547)) (node (lf 4362575901) (lf 7379481334988652527632) (lf 4362575901) (lf 4362575901)) (node (lf 2056395) (lf 7822320294045380313118) (lf 2056395) (lf 2056395)) (node (lf 1040507) (lf 891797947900542990) (lf 1040507) (lf 1040507))) (node (node (lf 12886196368) (lf 86869472206878) (lf 12886196368) (lf 12886196368)) (node (lf 8412670172895966150788) (lf 10604216350) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 117659019477078) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 1071946881670430756) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 3260771) (lf 1130537662458789992) (lf 1122313)) (node (lf 61026049810471) (lf 900827140072210486) (lf 61026049810471) (lf 61026049810471)) (node (lf 1958031) (lf 13690994764) (lf 1958031) (lf 1958031)) (node (lf 1067481769849749676) (lf 7822338320538517733428) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 87420906365067) (lf 878301992559493136) (lf 1153052356020912142) (lf 87420906365067)) (node (lf 65424767508503) (lf 139648916504700) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881991) (lf 7527091322972686172188) (lf 122610110881991) (lf 122610110881991)) (node (lf 134706483601589) (lf 1044920334828765192) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47830836371463) (lf 16107724912) (lf 47830836371463) (lf 47830836371463)) (node (lf 4228243487) (lf 7527136352371890192400) (lf 4228243487) (lf 4228243487)) (node (lf 121510263619740) (lf 819749701456150572) (lf 121510263619740) (lf 121510263619740)) (node (lf 141304358953183) (lf 738675560972320788) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 99517413531813) (lf 13087604832) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166964805) (lf 95669054717996) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449944167) (lf 7822230229749414133804) (lf 7449944167) (lf 7449944167)) (node (lf 3227943) (lf 138004547862566) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 548871) (lf 3457325) (lf 138005219033126) (lf 548871)) (node (lf 99517413499013) (lf 13087604860) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 112161729380396) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 819749698503360556) (lf 7449927751) (lf 7449927751))) (node (node (lf 1188989885118226438) (lf 3211625) (lf 1099008061853302892) (lf 1188989885118226438)) (node (lf 130853629149326) (lf 1080963973643788342) (lf 130853629149326) (lf 130853629149326)) (node (lf 16040648847) (lf 117661971955796) (lf 16040648847) (lf 16040648847)) (node (lf 69826572574823) (lf 864791192335286326) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11745239183) (lf 954842291477438480) (lf 1153051256911921172) (lf 11745239183)) (node (lf 101717107957911) (lf 94567664025616) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 900805695703154716) (lf 135804116164807) (lf 135804116164807)) (node (lf 1103514964915290292) (lf 1130534357481406472) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171532435) (lf 1015843) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575583) (lf 7822320286348798918672) (lf 12953575583) (lf 12953575583)) (node (lf 8523604055) (lf 94569275064364) (lf 8523604055) (lf 8523604055)) (node (lf 9408965512754617893054) (lf 882790749048438804) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335443) (lf 3375425) (lf 891820488761327684) (lf 1335443)) (node (lf 128105521160329) (lf 1080958479508570156) (lf 128105521160329) (lf 128105521160329)) (node (lf 14564270277) (lf 131953073193006) (lf 14564270277) (lf 14564270277)) (node (lf 13282196226605860044900) (lf 810743598491795502) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9597722763) (lf 3457393) (lf 140754334695542) (lf 9597722763)) (node (lf 1369155862459154448) (lf 954873085252239432) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 16309199059) (lf 16107143280) (lf 16309199059) (lf 16309199059)) (node (lf 17114718439) (lf 1080969472007602240) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956877) (lf 10469531676) (lf 140751984590886) (lf 9731956877)) (node (lf 106115288719541) (lf 756691608480759824) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287332425) (lf 918826693564137502) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310421719) (lf 882790748511567884) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1302683) (lf 878301993364799516) (lf 1302683) (lf 1302683)) (node (lf 1597507) (lf 94568469331996) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 1144009974139043886) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 1130504671606538262) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 972886381565771846) (lf 11074084997)) (node (lf 15771984011) (lf 963865983540813870) (lf 15771984011) (lf 15771984011)) (node (lf 15772262603) (lf 109963377180726) (lf 15772262603) (lf 15772262603)) (node (lf 1080992018976014504) (lf 7822338317239982850094) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 95117487743115) (lf 3219847) (lf 1153030365385375752) (lf 95117487743115)) (node (lf 29140480991253) (lf 112163273277516) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510599237829) (lf 9371657643955939688476) (lf 121510599237829) (lf 121510599237829)) (node (lf 141303419347177) (lf 1080980467123880020) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161191059) (lf 12080144436) (lf 7969885260326791331908) (lf 14161191059)) (node (lf 1564827) (lf 92368641392656) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 7379481342685233922078) (lf 1810643) (lf 1810643)) (node (lf 66528440295513) (lf 140754333827084) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14966579351) (lf 864777994370547742) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115943859833552900) (lf 95668115193886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 109962438082632) (lf 1990851) (lf 1990851)) (node (lf 3211535) (lf 1130504672546062372) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 1130533263338471512) (lf 4764852231)) (node (lf 129753983254668) (lf 963877534721294388) (lf 129753983254668) (lf 129753983254668)) (node (lf 130305886822541) (lf 12885917760) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 7896026217641687826484) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046286980775231620) (lf 9664225296) (lf 1153040261258608652) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 1144031961552699459) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 9371720694350722990108) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528306159701) (lf 1130493675550572552) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 117110136283269) (lf 13691805772) (lf 9076861052532334362712) (lf 117110136283269)) (node (lf 4094009373) (lf 9371729694952907980816) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 8855392005370522796062) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675347548) (lf 1130531059349127182) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 417827) (lf 1144021518340046878) (lf 417827) (lf 417827)) (node (lf 12027736542807803314182) (lf 12215189558) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443580645) (lf 11275305080) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 140754334023716) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3195187) (lf 891813891691561016) (lf 1106053)) (node (lf 6641602578041397330052) (lf 783720897659125804) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57730333745161) (lf 131952938975276) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 7822338316140471222316) (lf 6912794663) (lf 6912794663))) (node (node (lf 92918464454789) (lf 3342697) (lf 1108015258960576620) (lf 92918464454789)) (node (lf 4362461229) (lf 1144014371850010678) (lf 4362461229) (lf 4362461229)) (node (lf 1679505) (lf 14228095060) (lf 1679505) (lf 1679505)) (node (lf 13503584177088541573222) (lf 900819989354315830) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 96217938911367) (lf 89619862126608) (lf 9076861016248450646038) (lf 96217938911367)) (node (lf 1107989974287311026) (lf 105562780467216) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9076798002144061571270) (lf 918820094212669468) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440377431) (lf 1130538755527983112) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 118209782210711) (lf 17046683683) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325175) (lf 8855391997673941401616) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 1144008874627416108) (lf 17114587351) (lf 17114587351)) (node (lf 17249059008) (lf 1130522263658627092) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 872488965) (lf 3547567) (lf 1044942876092203076) (lf 872488965)) (node (lf 1044936279962452104) (lf 94568939749420) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119310502109321) (lf 100067638165556) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282196226605860028488) (lf 7896026214343152943150) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 13624270987) (lf 3342709) (lf 1152999579059339272) (lf 13624270987)) (node (lf 3691405331) (lf 109964249989192) (lf 3691405331) (lf 3691405331)) (node (lf 16309182611) (lf 17046683772) (lf 16309182611) (lf 16309182611)) (node (lf 1974385) (lf 8855355999663247949896) (lf 1974385) (lf 1974385))) (node (node (lf 1187983) (lf 13087522846) (lf 140753863868454) (lf 1187983)) (node (lf 105565532897460) (lf 7084261372214724771856) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311441764553) (lf 92369580949534) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310323383) (lf 1130522263121756172) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10478164998020038606868) (lf 954852741669879836) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 680003) (lf 105563585773596) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 98967321575476) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 1130522263792844822) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 1062958374113345606) (lf 13221601413)) (node (lf 7315234853) (lf 107214061633582) (lf 7315234853) (lf 7315234853)) (node (lf 15772246155) (lf 12214599734) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 954858786836348974) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743109) (lf 3441021) (lf 1153049057083326472) (lf 95117487743109)) (node (lf 64325255864341) (lf 963886881576763476) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307415701) (lf 918826693429919772) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011731837160) (lf 1080981566635507798) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1220629) (lf 12214362166) (lf 1153040265016705092) (lf 1220629)) (node (lf 2056371) (lf 7084324422609508073488) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 810734802398773278) (lf 1827027) (lf 1827027)) (node (lf 66528306077753) (lf 738675560569667598) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12953313437) (lf 918841536971112478) (lf 12953313437) (lf 12953313437)) (node (lf 125908377247941) (lf 109961766567966) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 112161461338188) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 1130512369127571492) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 1130538760896692312) (lf 9597689991)) (node (lf 7449468971) (lf 107214464286772) (lf 7449468971) (lf 7449468971)) (node (lf 1958091) (lf 117661166649416) (lf 1958091) (lf 1958091)) (node (lf 132507057823917) (lf 7822284277342989189172) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 25840603750411) (lf 878288798419763216) (lf 140747018125326) (lf 25840603750411)) (node (lf 1098977826827436180) (lf 10939760736) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65426780905495) (lf 783712103512260636) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867093) (lf 1130504670667014152) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954862087049461892) (lf 14362001475) (lf 1153055659521900632) (lf 954862087049461892)) (node (lf 4362592311) (lf 810727105817378832) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 9371909846634584522782) (lf 6241820701) (lf 6241820701)) (node (lf 114852565098911132447113276) (lf 1130534357884059662) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1351717) (lf 107214062026798) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 14228455508) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 6715398563727063498796) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 108862053597222) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1130531062167699512) (lf 1597573)) (node (lf 10846928735012479320070) (lf 900827139401121836) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128106595147973) (lf 98967723868206) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 954857687324721196) (lf 16577847527) (lf 16577847527))) (node (node (lf 900799099506311300) (lf 3244397) (lf 1130537662861443182) (lf 900799099506311300)) (node (lf 7583834159) (lf 954870336271843392) (lf 7583834159) (lf 7583834159)) (node (lf 16174915785) (lf 14362280022) (lf 16174915785) (lf 16174915785)) (node (lf 16175194343) (lf 963870383869182006) (lf 16175194343) (lf 16175194343))) (node (node (lf 6420178585566483398790) (lf 79172890812432) (lf 140748494520356) (lf 6420178585566483398790)) (node (lf 1107989974220161174) (lf 117657408552976) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061472918) (lf 85770229448732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440148023) (lf 698139315498287116) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963870386419851410) (lf 734173611149213724) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1581121) (lf 8855401004873196158992) (lf 1581121) (lf 1581121)) (node (lf 17114587295) (lf 900815594260594734) (lf 17114587295) (lf 17114587295)) (node (lf 3162371) (lf 1130533258775068692) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 1071964473856475204) (lf 1409392645)) (node (lf 3154485291) (lf 810743601377476654) (lf 3154485291) (lf 3154485291)) (node (lf 15638012041) (lf 116560312827956) (lf 15638012041) (lf 15638012041)) (node (lf 132506789388457) (lf 9371765740242601426990) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 42333143965709) (lf 3277175) (lf 972852292208607240) (lf 42333143965709)) (node (lf 16308936883) (lf 954875276826345507) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 6715326497336932417564) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194665) (lf 109959216627784) (lf 7584194665) (lf 7584194665))) (node (node (lf 1187977) (lf 11543273516) (lf 9002983986652628320312) (lf 1187977)) (node (lf 516157) (lf 9371657637358869921808) (lf 516157) (lf 516157)) (node (lf 14564376776) (lf 7084324430306089467934) (lf 14564376776) (lf 14564376776)) (node (lf 1144050111280365750) (lf 1130533258238197772) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14832345229) (lf 89620667662364) (lf 14832345229) (lf 14832345229)) (node (lf 1728707) (lf 117658213859356) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 963870387090407478) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 1130533258909286422) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7231862348606289805445) (lf 3539285) (lf 1098987171132375110) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 1144021519413788718) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285601153092) (lf 139650191573046) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1941613) (lf 1080959576134516782) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049477) (lf 3359103) (lf 972854491231862796) (lf 95118293049477)) (node (lf 101716973740197) (lf 116559172304980) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406084) (lf 92369446731804) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662547) (lf 1130480481410842632) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801187861) (lf 13087801408) (lf 8560262136579375169606) (lf 46732801187861)) (node (lf 1126004372394033306) (lf 6641611572038928285712) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1728715) (lf 7527091324072197799966) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466033208) (lf 1130504671069667342) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10604478608) (lf 89620801650718) (lf 10604478608) (lf 10604478608)) (node (lf 7822338331541218279556) (lf 10603986974) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852630117) (lf 116559507849300) (lf 7852630117) (lf 7852630117)) (node (lf 3326231) (lf 1130531060825522212) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 1071984265065775208) (lf 13355835527)) (node (lf 4228243471) (lf 864791188510081078) (lf 4228243471) (lf 4228243471)) (node (lf 1630351) (lf 139651399532616) (lf 1630351) (lf 1630351)) (node (lf 1080994218402152620) (lf 9371810779537410097204) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9961448974183116652550) (lf 878296495001272336) (lf 1153040261392826382) (lf 9961448974183116652550)) (node (lf 65424767508531) (lf 1144046259834699888) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311441748167) (lf 9371729701549977747484) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329300533) (lf 1130512367248523272) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 30238650327059) (lf 16107044899) (lf 9076897092324469669996) (lf 30238650327059)) (node (lf 4228309039) (lf 819734305072136208) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 1144001175227432990) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544902398014) (lf 140747018035214) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10773348923200854310916) (lf 112161461657676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503777927) (lf 1376376) (lf 15503777927) (lf 15503777927)) (node (lf 15369543845) (lf 783720901484331052) (lf 15369543845) (lf 15369543845)) (node (lf 3326245) (lf 127553751547942) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 1130534360702631992) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 954870334929666092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512009) (lf 112161863598126) (lf 13490512009) (lf 13490512009)) (node (lf 1908841) (lf 1144008871808827436) (lf 1908841) (lf 1908841))) (node (node (lf 900812294115631236) (lf 3244399) (lf 1130538762775740532) (lf 900812294115631236)) (node (lf 7583670289) (lf 107215269625920) (lf 7583670289) (lf 7583670289)) (node (lf 131955087179920) (lf 983136) (lf 131955087179920) (lf 131955087179920)) (node (lf 16175194287) (lf 918839885421969472) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973577) (lf 107212048400400) (lf 9076861023945032040484) (lf 1140973577)) (node (lf 66524816023607) (lf 9664692240) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882133) (lf 783718704742776862) (lf 66526426882133) (lf 66526426882133)) (node (lf 69826975162423) (lf 1130493675819008012) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1269787) (lf 774708756574732316) (lf 1269787) (lf 1269787)) (node (lf 141300197744825) (lf 1143993478646005776) (lf 141300197744825) (lf 141300197744825)) (node (lf 193520556818524) (lf 95668786692142) (lf 193520556818524) (lf 193520556818524)) (node (lf 3227907) (lf 1130538756333289492) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 1107993270875504708) (lf 4630683653)) (node (lf 11611234443) (lf 918829992434565166) (lf 11611234443) (lf 11611234443)) (node (lf 7181279307) (lf 12080578612) (lf 7181279307) (lf 7181279307)) (node (lf 1080992019110461608) (lf 9371810776238875213870) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 8560172030501967134728) (lf 80999653353768227677749252)) (node (lf 8929043885775664726162) (lf 1080976073842098252) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 711654509474201628) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194349) (lf 954875279510765644) (lf 16175194349) (lf 16175194349))) (node (node (lf 3422740499) (lf 11677491246) (lf 9076861034940148318264) (lf 3422740499)) (node (lf 417835) (lf 864783497096069136) (lf 417835) (lf 417835)) (node (lf 778323) (lf 774706005379743774) (lf 778323) (lf 778323)) (node (lf 9372058511608756486326) (lf 1130537656284774412) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10551960982613777399830) (lf 878296495940796446) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115943860034904130) (lf 10469998620) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 918844286421270600) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 1130538756467507222) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 140754334302278) (lf 2617319431)) (node (lf 95119165653132) (lf 900827139937992756) (lf 95119165653132) (lf 95119165653132)) (node (lf 15906480325) (lf 117660629778496) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930637) (lf 1144009971320422446) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6346382602072256233604) (lf 3506559) (lf 1153030365653811212) (lf 6346382602072256233604)) (node (lf 134702322573461) (lf 1080981565829988419) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 6715389547731715719196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16309182643) (lf 1130484879457419272) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136283283) (lf 13423370312) (lf 1153055658313941062) (lf 117110136283283)) (node (lf 8389140541) (lf 7527055287578597376016) (lf 8389140541) (lf 8389140541)) (node (lf 1663131) (lf 900806794946347038) (lf 1663131) (lf 1663131)) (node (lf 1007723) (lf 1130512367651176462) (lf 1007723) (lf 1007723))) (node (node (lf 12886179984) (lf 107212987891742) (lf 12886179984) (lf 12886179984)) (node (lf 1630279) (lf 139648580960286) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 1144031964371599446) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 1098968479434702884) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40133315338247) (lf 3309923) (lf 1130538761970434152) (lf 40133315338247)) (node (lf 34637770711055) (lf 918834390481076278) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040681671) (lf 131955086458956) (lf 16040681671) (lf 16040681671)) (node (lf 1080994217999302828) (lf 1144013269855305780) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9731956875) (lf 864770297789153296) (lf 1153055654555844622) (lf 9731956875)) (node (lf 65424633258007) (lf 139651063988348) (lf 65424633258007) (lf 65424633258007)) (node (lf 122610110881943) (lf 819740902410338332) (lf 122610110881943) (lf 122610110881943)) (node (lf 134705544077493) (lf 1130531058946473992) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47832447049751) (lf 983075) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341871) (lf 8855301925681393827856) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 864785697729937452) (lf 1826911) (lf 1826911)) (node (lf 140204310388959) (lf 1130493676355878932) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 95119098552453) (lf 131954482937968) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259987013) (lf 98967589650476) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 7896017206044386557996) (lf 7986815079) (lf 7986815079)) (node (lf 3260711) (lf 130852286480422) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p40746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13341ed52fda5be021297dc83b118a4be63da8084a5ef08bc5f552f5899e05aa979c2e502dd4bc64338800a5df185c3bd928525db170435644ff8b9e18aa27dc4ff09f61582975c62b25d30f9c973d24511094b9613a821aa5c7170438052e18752177425a83c4a5bf1ef4928c825108a0f9a1f2c3ab07c9145e1d9841924a1145628a854f0a2d4b762528512a5b712dc1e252d98a720fb429952538be6133492951858762461296bc03501094b5602581b325014b4e18092c6911f20944478626a5a3182c27783e8a59f4a9c030888d010a1eee43387baa59b01c404d43158c3601cc1fc431386260d0c18a52cb8086049494652c98bce190a91ec1e124794b1e0f192b6a58b011c039809aa58706640cb8013020a025a960c7fd0f9322d43e452bf8a060fe295ec013001e064a95dc1e304364ae69368084a56f180c034821ca56b078c09d82f9043a4ace0c192b18ffe1f4e45087d2a55f089c21c809ca55b068c3ae858307021ddc8bc81bea55716341f6850ea3af164c34d87808e170e4c8eb419b885217a431e41978336006c0cb4705828605a233fc70b0b661c1233dc67f0b6219ea954c8d1100f22a44034ea38de21bd475152a78c0218aa952c5f7042913162628560a547029c06f52a18daa1c0a94fc6d5253b17cc381529b87160c3294cc5af0b621ab294bc825111d4a56462883b07cd07de0f0803904a607da949c14302dd4a460b282eca51f029c08b528d814e038a39ec7610f1d1ce639c85bb0e794a2e1c291de91c32384411c341105e208a944c8dd102f22fc40b52878e2e1c4c62b52858c2e1dec39b528384c2099c11f80e0a503029c070527f83560694070527d894e1b8293dc83d1157231c455527983d608fc015525f80c2497a93bc2fb043945b600e85caa287183c1f3c3ab07cd44e68a1874f0e9a44e28a1d1430ea645b293ac3ab00da0fa2456c8a1115949ce1598356a4e30d4412f526f843a49b641687b496e301bc91d4b6da4da2dc43778b6ca4db1bc437a8b92a4d7020c3f7c7ef24d3231c3db480d916a2032933c62924cb086c931c82d110949864628808a4bf0eac1f3925d8106496e41d88c50f69496611e8282a4af40841658f9ca4ab12fc4678855917e2152929c3b1085e494602483daa49f172c3b186db0ac14936216863c9197184431f47a991961ea4435859ca4970d741cd48bd919e1d5c3d5c7ab117949262b4876687870ea41e143e387560f8a923c7ed248b231441d524385f636d2920c1e103ed1da63ad8768a47f01c404b47678eb61d9a36bc7630dae158291ec2cb0baa00f40fc48198ba610243154325864a1fe44628818a47708f40568116a473050c0b540e98b2e0e543c240e581ca004407452378ec2163c3988782a46b1d743898772a4670da4333876ca46321c4439882a89eb0e243c2417389ea471c3f4416d82da004c0b9409f83d2011c2fa82e30442084a04ec09f001e0272917c05307ad1e7625684770a211e6e006879d0f3548b62cf87792457235c43452218a064882914c3930f0d43ee2fe85ff21f5489e35a85fd0c5948962ea81f6a3f70ecc8fd52238a020fe2910c41b0a6d472600380012391487e15d8356a43b0acc1875219838a486408b521b80a605ba90cc0210329485e4628884837306940dc5215828606623c3c7610f0d206e450881aa41f0ec49075213876207a402a802aa42312942b0520f87ba122c1ed520d8aee1582905c23d04bd482634888851137231444d520788da11cc284c5090ac148167b78f6d0ac1480e8fe8886a40317dc02a83d8906f219c41b51ff838a064c0108116a3fb231c3f751fb8a06106c1fc51f9828a0d5a3fbc14300a20b9c0b747a78f4e1fda058c1ab016147262e9862b237a0f1242fc8a110bd1f968e487e4a3e711dc8f951e7a3ce1f928fbc68105111ece3f287b323eb21a42cf51f388ea0a228f8c149032547be22f8262a3db050c0c951eb8d5647a608a8288a3cf236443451e582c6057401551e38b821c0a8f0c11523bf08f414451dd8aee13628edc48b176147668e5859ea3af1d842c986ab0f09475641a87c3916a1f0a3e7c8a10f9d225e45a8896a3a71b5438051d1918e20ca8e7c897116a20d242cc86911b221628e6c7db10d5472e8bf886aa3932364464485d90e621728e3c7ab10b547165ef91c398d2073c5e051c1906e219c3fa47dd902622fc3ee51bf847a466a8dec833118e221a71cc37506fe38e28ddc6f106ca1daa8dcc813117e233a8dbc23d050946d6309863c8c8f16bc39b46458c8a16bc32351b384be0d5c0f782ab05a546c62d188d2a35f02cc8d6c6572345229e30b87368f5b1eb4453519186ce46428d5c8d7119146a68bf91a186c646828d3c6f1186546960f581ed06ad468e11e8262a30f1d6c8c351a18eb615d4378876aa33f46241cd519d90521f6e46687daa33707f412f5199876a0edc2b051978a3e1284260519587a200aa8c9c14f0dc6136a8c8c5750cc21db28c7c2b3231b08f41ab518b834215d40d75189a2fe20a28c3c5750ed546162f983da90ef1fb4416c8c50ff11ec63d8882c8f331e6443b85aca307050c0155181840608ba8bfc8cd119545f6413917b91b21f928bcc8df0fd721cc3f548d791b2235a3f0c0b304c51ebe46b88d9104d168e3d787e08b43068c2c28373037d14ee2d1853b0b41) (ReplayFast.packedGroup 6 0x1acc9b7488380be4c22440c06d266921fe1d592d090fb01b49af487b83c24892439c75b246521c62c3923490cf17a492641af834206ba0e0c1a303811dbe3ad876e83eb07840fa41fb83c207ea0f9c1e103e507e60f081f8836306840d843bf87520efa1e0c3a907810f1e1d483c68387068c0e141bf834606fa0dec1a30379087e0f1821e842f078c10b43e987560fa210dc1e3043508660f182188eeb1d743ba47778eba1dda3b9c75d0ee5218e3ad919090c31d6c8dd476b8eb61daa1f5c3ab07d51db63ad876c8ef31d743bc482f88124ed23f1c82f0fc51f2e41787ca90a321cc438482590e621423d2c8250f491ef641287bc8f47219c3d1484390ce210a3eac8670fa9178e45485e2909f22a442748479152211a0a0c8bf0281204e45f881290932334424480f919a203a3e6c8cd0f992136466884c8c9b2364326454391b2150a40ac8d910291e8645087a09097228445b4443916a110a158c8c7056108ee463823a8f83231c3e04805918a20123cbc8c50f2d1936448864c9093224c32645e39106178a2d6c8810b59208643f85ac903f21f42d6481190f616b22a1c8610a85203e43185428887212c22148059092110a1a0c82106811f3640f83408563203c15847a190220ac211dc805047505063e68140801b1e84006479f8f3e00323cbc79700191e8e3d1800c8f4b1e94006532b80ce4caa9ddc07126994c36036930c862b0ecc18a5325880a4c92952c1e9254949f63b1927c83ef176c0fb51d78ec2475a8a1c06d228548be1d8922e89eb1d8427a51fb80f247ea0a6c1a902991b863b186e0849307ac12447818ec21e023c1c7610f051e163b08784842b07a410a421383d2084a108c1e904210f5e1d883d687bb0ec41ee46558eca19521fcc3b307f10afe0f682be89630edc258420f83d2083a0e5c1a703954ee61b5918687b30ec41ec43d587620f529c2c59327094de630d9378a46f0e3c91b40e98ec203a2900c3b124014eae23083d8a6730d2c1a2830ea6471024991421d8c06078c9d5821ca5e7050c97952b78d621892958c06903c64ce495892b6a5b7102496d53b7814603da9dac03f25b5485e21183b30a020c523fcc6010ff2485c95353318bde4cc28c7c38b231d20ee160816e9007209440147f983c60eac3fc883b043a4c4c1f453b3852a30a2932c1e3244e09d493253b1874607723ebc6d109de0c043eb53a38c2e4e8a933c1e304ea1ad493353af809210bc96652518c024942991c03f103246f496d47d783061c9499187d6a75b1d2493b93aba4c618aa9d4d2e90c514e9e2ab8518a5cb21ac429c8cd10a54b6e1d485d325b5134e1d592e4898b134c26243c587520f129d2c1e304394d260f1860326914c1e0f1932b05024c1a9d1c77b0e694e8608d8082a3a717b48e9539f8c020f9a9cec00301054e6e2e8874d254d4e660188084a72f043401552e589d20fa2432c1e325c914d6267853490b713c42a1885b117e21929cac3a306694e4e3019308815702ac2b053918ba617f435a8628a71f0484041538d8c024ba298dc6d50be64c6a9c5c6510ac14e263278674a52f1ef494b8628a70f4a5c3de53858d5648a29c1c6b70c514e0640185ad104a220295fc079257d4dfe3fc88c526fb1ed404044c3898615829bdc4850ac14de61d980790a1a0fe244ec11f010121e634885ad113a231c43c52b580d24ad29acc05f0c1a1d149ac522d8b0648b29bbc2cf187d4dd62938c8c8013181400441d5872e075244ac8c711294dce2228560864b0bec1929276a6e303dc3e2c8c50f89227e45a889ea6df09442ec845526814ace030813b25654db693082a6a5670c0427792b326194dae022809aa6d3133429a48a58d22200c41288a4916717a445948af90061bec41288aea6cf04ac04b530b8092025a45dc593233122ce267930a903b236440e83408013192439288b31176231c41288790fae16b40048182a62f185498b536583c6047c139808724da085a9b1c4b90a594ae695c930983c64c229b0c6d50e694d7e17c930ca6bb011404b535ba58203da9acd2770da21c94991880289c3011404a44dd89ba151c270534380da4d0a1edc3b107b54d5e1f3935581ee1f2441f53538aae1544287535188aa4d3e1288c06a69b010c0988094a4c349843fc534b808604c404b531d88624c729a4c2f904394cc61d8804f26614d1e19681d4a68b0c241995343a6064bc493bc1e324ed4d063248668a67f0b940b6533d8366038299dc4e30e714ce609d8182a57f18541d98421257d4cde2548560a66b0eac18092d1261a4bc69788842a6670184042533188ce0f6298bc5e9262d4cbe0e28196a65b16342b052fba5f6450a911c3b30c261084911532b8c0e0f9a994c1b300960382928d25110054c9e03083e6a64b01849815323904a22ea990c8c710f216b2458c8c511614c7e30a8417263b17a4321531b89aa0b94383531983c6017c93bc60d24ed02263278678810f021c0008088a62f105c31e5315875200d41e2531389c60bcc0cc530b87624c2a988c60f24bd4b8e9718674a4d309141ab4833a4d220ca987c03525c14c2e029930aa61b078c307821ca61710b41ed526f83c60be49378086a61309cc10d530790864bc410d53058366012c91c53038756182c27383e8911f223c401530185f21d3c1678325258d4bfe007801f0be6)) (q (ReplayFast.packedGroup 6 0x4c3417992192617138c1f552eb80d20be49d25267a25210c430192eb22ba108c933941d0c4e22144169393261643e40348487221e45d4281827504320bcc90c541d8862174c2e89417a2a6494c8bb530b8c064e4c10d90f904ea505a975d1290c0610c403692eb22a6494c21791770ba204dc985942700de20b487c88850c4e1abc24f846121d25066051811d24c94bae894806d0c06174c1ff92eaa7bb04dc04b532d826e4d72989d1fd110e18a2218c13708614bce252932c890b089c04d4431a2ce4f748ae9421223e10c40168049008a010c8a9910521d20ff425b824d287110c62428071283a459c24293dd22ba50849799173223e01c421885e1283110c69799173223e01c421894332626454c0a18041220a50dc41c87a703f20b2ca16809488634bcc8b9911f058210c2a1ec06d0c1e2192a1bc4b7078910c60388097086244a48a9804103f250d69f087eca62701c4a1a87fb107a44a4036860f261a4c4c1f4543580e24744a1a9419a832454aa1ac041078a12cc25b816f220950ce03894198862025a979d11f0c02100c2ea941925e644fc3a9862b110e22148e891fd248a48f488281431076454ca1982c1059a05bc26a9176a86707e400083e6a83300b402480450086454c88290e9096e0934a1952f38baa100c3008071012e44a403694190e9a45dc979842b22a54bcea1a84b3096e4bcc882543580821754a1983c510624744416888704360a4c314541980da100c300807108561fe48a98143283150869ee915d090a459c023942122e650d489f822127e150d689480470ea6100c038806d286a44140a180970ff210ac2e99152a86b011c300875300e24c8c8a9842b012d50860238485044a4fc29eed16727ba00b40248047008a010c8a9911f220a43a425b824d284209342f09439248250dc3f887f521f2203441b8475023a0f1c8ba845104f20a9c357849ea8671024a1c542187f650e29eec485083e48fa933c6b5284949360d981d6890b12148ae841f090a457403993dd0fa643a2242d10f090a43e49ee90e922ce508489484e900c6010c139860f249a45cc93384e907d20ff4a17d1530bd222d2926c60f080649341f45421a21e13a487c806307f610dc8b9860107d221144019349a61244a2242d3dd21d2010c037809527ba43a48879167269244a41fd943300d2121488f9421044e45cc2ea9191278f11f48ba5349a7ba43a403787d38086025a28bc611278d1216053806f212242341108225227e44a48b980690c064d2417c87530ffe20b43e988851032454c2fb92130272060c274915d0832145c2408485240215dc99b53dda21e459ca1790f9286a01bc9ee930b22a54f7604e806f016650dca1e824d223e088411293dd227d50f604b8c052877011c13353dda2524f748b954398bc249048e083c4a86f0ff4a0d543587f6443c8b3841f086e10ac8ae851522e6454c03584e90c0200ec2e983e9107a210c8e8888d078a18ac2948c92a867107c8ae542fa85e04748879167083e457428a93e8a86317dc109542f823a02cc8b3942f0a2a01cc04b8047223e099c1268b06a85f2c4458b8525163950b6113913ea8570a3c58354298bee0842a13d30b269201c4887542588ea45d2a11c58d0a1d508628d817507be14542749129227e0c4c17c8c4ca83f011c04a47f380de025a3e7c7cf0fe536de18c831305f236da9eec06905f24f72a0ec3fb012d506e23b915ca8334c8c8825417890e45d241dc041078a07e4259883aa82b017c9cc439f8f2a1e2c1cf8786a827183c036827525a14fd601f93f4899712bc36e814c8987132c26154118966503e160816c89a701ac269540d87060e92a03c59d101e21aa2d3c5a7280d4d56033932b04f24d52a05c2b305d1091612285caa8131114226933c81f746f431640f981f6001407c540784f21a42a02c4d507b9500e30085d325d550062ca81caa7ff46f431253fd994a148c64a51d58bb2028c01d8251018647541e153fb8c0649929fcc4d702dd4fde30885e50d7618fa9fac4b707814fce1c78356a7e301c404a53ef8bde19d29f6c5ef07b94fae0349348a7d313a458b53e78a462c5a9f2c1b302d94f8e17e84eb18994e8e36a93a2a7c349148a153df836e15829eec5d30ea608729edc15f02994f662e8874f0c554f5e2ee83c4a7ab4e9497883e8a46746443fe85a724654f4e26783daa7a3174c8c853cf8b2a0e340e552358c1e09cc91a462f8c5e03da932c27324c94f364428626a797184c32153c9856a05329e3c6c10c794d863099360a78b0ae40a6479f8b4a0f0a317c7c90f3d18b631785a50c594f0e4428624a30b13548c253c180e648929dfc59703954ef622480b0a76b3f347e78560a75b4e6c2e9803f110e47441e24c6f8a4631ba9c9c06527254eae301821aa737174c314536f8c320fe2960c06504e6086c96080faa6bf450c9acd2f126194cd62f2863ca60f019c95d52d1a49a450a967c5d10e9e18ba961c5ef07b14aee8a1860f24cf09cc926526581ee4b0410d524d908a200c10d5235a6b6087a006c7cf001948ce44f8690a44b18541fc521980ea4b0a8ffc05f257546ee20392cea323180c93348d98b9e4e0a466c60324c9231e30193ac918b181c983432580be0c9245fc07523fd22de03a9218916b0ec49d548a988064e6a450c05b2725224e17d93589123) (q (ReplayFast.packedGroup 6 0x1edca328082818310c4868802f0f8247f406081f9035a503a157c3fb225210c486890f9028245cc301827fa2ea1ed44168882828343e421890d1023600bc882912900b622cc8b3946f22ba183c202814124ba4d6a0a0d1051166459c21890d128de457420291290c1e0eac2f490f90236028c0178053029e078c02d908b211e0f6422891750f6e1ed43e0879b105a491406180c104364c3426983e906ce09ec13f82af09ca05041a0547f8062102ca1b547d809a0842882d10508624344894803121f2016c001811f01021ed441693090c1e5182a0dc5f7283551ee361819aa8ef177c1689476a89f0144a27483b8bc220eaa3cc6d9057d4d6e21890d100b6105c1fd935aa8ef07e4a3ac7f50f7602029e9c0510bea0b9c1094415882a4f4aa39c11f24bd51c6218808721a151be23a8002a8db1754a0b546b8bee01541ee54698c02101c01985d509f9519e1248356a8cb101ca30c47522b94e862ea85fd0d6a4c4ca0b5175805e016c9d0400380061ed441691750862434489485a780be2192001c0030b4e43a421890d128430484043541b80aa0f6a9adc3e722b913f694b80828007169c874800322e610c4868840722ba506c8ba8477225243e402f828101464d6ca3144f789fa13dc2b0541b8862434408d94208b4f000c8b9843121a2169c1fd8407081e10348ae916722a6013c230945d24020f5c2e685af0be6447c25984cf23f645dc0199105221e0b4409d87cf8f9e07e299ec4510785169ea30843121a24cf487c805b010a4cf487c9175000645cc2fe87b50f76226c44686b50b4e18a299ed33d2835518e14093aaa8c34cf48ae843121a200cc01a911f22a617dca2e545f84ae0d5aa2ec41328ad4dee1708168a67b45d400191730bfa10c48688061267a04641f3925f108600b4446937aa67b10c4868806122ea000c8b985fd267a013c8a985d32752000c8b986b522e94cf621890d100c245d499e90f92656211442187bd111a02149bdc00322e610c48688033006a00c488f9153220a17dc230945707ba109c26a9167115245da99ec0a7086243449bd80350062454c882846126794dee00191730862434403091750bfa4bf2848c4b30a71000e21890d126f60484874945b22a600d4001847722ba4244030945d01094a5694a87eca8bb10c4868800308ee4574030945f22e9516e2f4842928ad4dee8ba843121a24dec8ae806128b64244a2e945f8f6a20b44329128a8bb10c486890e9005e0202a2dd17526f64574a099128a8b3014c8c25457809e22d29bdc47700051206240937a90cb182443252a38366049c9514003800643e2a28c13501bd513e11185eb26e30b8410940038862434408f917528a243a4a27802d000600cc01a911f22a617ac9b887b5010e0fec45a53718862434408f827900b64dc2a27c43121a2047c8ba805b289e1ed4416912928ab1824441544b859a512aa29c5e70c79514621890d1023e45d413c805b005e028c90c944f88620204868544d8bc20f0aa20c609005e046ca20544b8bbe07e2a24c40107cd111e2238654a88f0acc18847cf8f9e0562a22d3e10f69424621890d1212210040279152a8870be46da5441850250fe041926d043550ce2198644a85f210c1f3542188ee43e29e3c6150842190a90cd3710f69424621890d107f61004a17443188624864848915d00e6108c9a55091a122183c8945091a43210c4848913f278e45cc09892aea78f48640218431212244fc9e3801900de44a487c93930ff647f421a8133013a088488f942107fe454c23083d701c6133c1259105007a21eaa10c431278e44a403790f9272610d4400884300b250941f453c7a8424866a199091227e44a490c910f00d2089c8b986030442447c8748039049a21ec3f6882d261243e410d8275278d50ce218942d886a499aa13c7970f7e030a9f2c12b01394866218843521d24864933c13701394866848913f0442089c88f91732252175430194170fda20b49c990f9086210d4096921928352f9e17c8be6a12344a4218926708724f94848908d284e43e403293091002210c29b853909c616341f5915d257e11b488784c3256a4412a13d1290862499c21c93e508ee11f48ae917500da09d410d880110860faca12c4e30a6d499e9339128a83b0f0c8de8628a4cf499c8b984310e9e45dc9299153283a0164039806f22ba43e41ff92baa83b499c8b984310e9e45dc9299153283a5084874942522ba0ffc036919122ea11f495d90f8a84b4f9423b90f928330194a0c5421886210d49a553e5a7ca44a2933d12924ce4f963078609284a4572933d26727c9505e01c824d2481499e2189267223e177c2f09416a4cf499c8b99129063210c41129433221e0c4c17c8db8a7cb499c8b9912906325084887831305f24bac3fd91fd27ca447c1128db8a7cb499c8b9843127ca454c92988b322ee44141679426a7cb10c4020943f03f2490488282c1059a09348bb90e909a24f92a10d26722e644a421892bf22ba01b4a1090f926121fec8fe942d22a650cc88f943f008244140fc804502860b04166816f09a245daa1fc03f059607e2a19c439008e0894966542da4ce45cc218925311664ebc8bb9105044a0b3c88f9427807a07e2a10d26722e610c495f915d087244a4095921980da01c404b802d008e010c88f90e9049a49043f6882d248a) (ReplayFast.packedGroup 6 0x16dc3618a27053223d4249863caa3706a40d5821103d216d4015551986e60e6a50dc1a90356286c50e802aa85f0d4413181a903563feca17802b2a3240cc23a904f0c1e3cd40f48fd9049a27a40d2899f007216dca8d8a1b07b202dc1fd88f524be024c780551b9e6a07a47ec824d091e11f447a811d1ed154667fd81e91fb23cd48b387ed105a545ea8b8475209d545e307806d2a2d50be1a882631ff63cd41d883b32066413c01d860f00da50bc7ec824d0bc249043f6882d2a2f4c2423e8f68a85f3fec1d9904f0c1e0ec4819803b0b6a084410a942f20e6089478081212a27100492f542f9ff60ecc827806d0c1e0ec481983ff2a2650bc036860f0356069c400939304363da41349515825a045aa89c3b120660ecc82783ff0c3e3fec036803b1e0208c409082e105c6020c7ca90870f6e474484755118c02497aa87d31310f5543679c8f350b9e0d4413181a9068e06ac790828504ea28341278f1d03d2484c0158f2707663ca4508c06d07fe4642506c1a903562844506802aaa17093c78e5509911a1eeca83c085113a018478a84771e51541605e81b09713149c2948b88aa070edc1d98510aa0317bc2f684d6a9ff15a48cf876ca9fb061c0c6802aa9f7160c3ae81a10ad6203aa7cc5150a32129429c54f7894a14bc26c54d985ce5362a7ac243051153ce2c1934929e348ac2ce54ef8ad653729a4c37b269153b62b594dd239a1672a75c56b29ba47342cf47cb8f9621d2a74c5f328b20f6ca73c0d9037153960e094e3a3ce1672a70c8d722f60e04a6681c10d0203ac24453a78b1a4e9c24454df894a16341f6852f25561444956c70d02ea4ab2a6ec367016a06c2044c6bf0111536e2b892c32965070e1c081c2a9b317d410a54d58b1a0fd4244428b8d560a1e1458345050d3a36083869f051121ce2b387a910e539e634e94d49ccb3a3473c831f1cc93a36190831b1d19535e99c8284a9ab0e4c3c254d38ad22182a68c4ad0299533e9bc830ea99b0e042c58778a997163c27a54c9889a02c2a63c5f1042152260a79488a5db16ec97654c58ae21db2a61c2e50e0523863ae8715055a23843bb54c18db612c2a5fc8bd2771070e8bc81c2a3ef03ac8fb54bd8b2613d2a5dc6890ee952e63bd830ea96f15942948598a96b053c26053498b064d22a59c6670ae21dbaa58c57110e551be37c946ea95f147c377875681ff113407f80b08f471e8c41054ad8cde19ac2e554918b0e5242a55c3750eed52a646a93d4a94f0d9437c876a9183214446054a1819e5282a52c23d020e1aac1c98288a9471a243bc54a1818e00aaa4fc1fd0451527615982eca9371c340ba8312904b162c9ad4457904a115a944c30525121ddaa37c36528de1daa3f4c8170fd1526634e83930509525e46b8778a92b0ae4a49c4a90299215e3f1885691871ec446154918e261ddaa47c36b0aea195c3b6548d83fa0baaa45c4a50a2133ee4308cfaa9131b8c17654878ce20354131548586fe0e046a354838a4614eaa40c3810eee45e40e054718cae098aa37d1b905a9519646d9461a2fe2182a08c34b04c1503e2b686ef0ed54f5e2a0845aa7ab1bbc9dc53c1a3561daa9ccc7210eed4d6e1bd93498e2a1dda96dc2ad10390b26164825488b3116442787de90bb217446f4825904a234a8b2c6ef22c94b0e468884f08b5496e12f9185848219d28c1c053258545de2f687030b8219d2885c4d10cfd42d6028820ea16705d43868310a163442c859806d00d642c2859d10b216a01a4859510b80ba017c030910aa2e7017c202860f010a496c1f451678bc2505a8aec5eb22a7011c1084425884a4f0244ec05b113944fe03a9182a253183c10d511fa82e04849354145828a0afa887c033024249aca3651058d86190287cc031273220cc96d50d1838a0672847c4bd27ad10c627182f327a9030608c925e8007000c23e80c0855f17dc213945682831b0c46540c1828210c486890f900b603048a98035055e020c3da882d2252423c98450e9858207e2847d08f028210c486890f900b603048a98035055e020c3db91fd23a2441489485a50c060f148b984b3289e447c0fc82c102da505c0d990e8a11f050421890d121f2016c0609153006a0abc04187b5105a44a484782f304e6085a847c1410862434487c805b0182454c01a82af01061ed43e287b723a24414887908f037644fc2d283c509664c1487480a301e944fe0a0843121a243e402d80c122a600d415780830f6a20b49a4510fa27e050421890d121f2016c894910f05f24d92847d1050286050421890d121f2016c0609153006a0abc04187b5248a44a40c9819700f2138c8ae860f07d113961e2941103f10abe27290f8828303048a9800308624344200946081834414894843121a243e402d80c121d205048b388b3099e45cc157911f00660d04272808307f6422e230922e89cb10c408f90d086831ed441688a0855f44a488280530282459c26790f90bee10541ed915d07f64c1a0a0c0c121d20504a2d9172828310c486890f9081e047ca3891290862434487c87b5105a0504450917282830304a2d90e881834414029912921f210c4868814122e6180c157918522ee17440609167081e1d348ba93870c5503060a09173220a014c157918522ee174421890d121f2046c051802f00b6000c26783db07ae17dc228911f0182)))) (q (q (ReplayFast.packedGroup 6 0x3bc40f781e100a607dc23a8ef50756475423e8ed90146047470a51d580ce3e6e23e8ed89c2b3b741a687ed0fe21e5c3e180bf02a605446048bff099a0bba513c1a5034e04dc0eb4867805a3b540248047008a3c9ca858f1d10ce3cc45138611086e384e3619452944f3c5c78e8f270a9a0d342ad8f3d05de137c51348678bb21adc43d91fd110e11d479483ff0c0218a225cc1d50972219c6fec4751e51219e25c81d511ea00b423e8f15023e13f479886111bfa10042028f271e5a1b0c4334dfd805a047c03080830f6a20b4790860f261112e60ea88f5005a048425c8dfd1c2613f423e8f6489fb018435b85cf080e180427e4e1380c204840168e131c2a40bc02a8fd528ea07da70ac121080237c2709c6b70b9e101c300929722e937f60168475209637f43db847d113a3d726fec5cf0abe06a42aa854d0ab606ac8e891fd03ee4ed4909902708aa10341e148338fea1eeca1044b99066176ca0b87f50f76075447a802d08ea12e488f917500c228ee23e8f5c89731b0c51d85db282e1fd43dd8611024200b425c8061010137ee23e8f588973176ca0b87f5106e0944016835104c6415c25c855f0a9a219c235902708aa0f1c70986ef1c2912e682b81ef0a9a0d342ad90470816409c02982ef1f16136c16884b91bf928ee2ed94170fea1eec3f887c3024209440168a3b005a37ec707c61128f537ee22a85db0c221b0ca2983fb083a447c030902690670754308812104a223d4016835104c6157c0d4854d0ab606ac8ea8833242601442f58203044611ac6fd8c0708aa402c7f586c300be02043da882d24ee40fc36a87070c7a10cc26c4dfb8a9a157c23581a50ab6137c9308dfb19c2385470786f902ae3e6a930c455201640ec7c386c3059e380432f8e0290670944016835104c63f0c02f88331fbe4984308807d0abe15343619351033611aa9a8ce151c26066c37886ef00ae37ec0b38e0e906704842f392610c221b0c0cd863d1f920fec2ec83c31066020a930c61108aa51ec7e451d5824209440ea835104c6475459c86110abe15346c68fe50d82362432f8d8108d612642f48640a3ab09440ea835104c6157c0d4854d0356484c2358d811b1a197c3618d889be311548ea41d586a20d1c14281d49133226441b83c2944f12f41688dfc91ef47f440548a3914601540248ee491473bc40238fc88553210c45141d591ee07541548df11dca0d4413188f5144e1acca8581ab034e4d443dc880d1f0249847a7550d8b0a53929a8c121005a157c2aa854d0ab622740408f4f00c211dc9da52bba70e020a154cdf103aa0d4413188f511ee289c359950b0356069c0fb87f1101a3e0415492611db10aa66f8835104c623d447b8a272a161acc0fb87f1101a04841548397034a069c0ec5261825e045a6f8c1d506a2098c47a88f7144e542c0168f1d1daa176c92087ed105a169c79041d586a2098c47a88f7144e542c6f88f1d0bb61acc01681a5034e49043f8880d24c23c5413c82a7054a04640ea52618356069ca8a4df18a9a157c47a804908d60d4413188f7144e1acca8581ab034e37c40fb87f1112e20344488f812a2a3d627c0c279023a0a9a6f8c0490356069c7e484551be2360413c808f022e3d3a513d50b1fba3ce401681f70fea1eec51380491e0a0484526c55f0aaa15342ad889d01024814030847720a528ee06180050101289e79c855f0a9a11ac81b89a388aa301a47bc35104c6157c0d4854d0356484c23588f7206e4d4479c48f78a9a157c0d581a9242611ac47a804706a2098c32486b3134623dc1288a2708aa3602513c2511fd6283613a8d7893471acc0288047035606a4909802d0406268c1288a0d1de204847f582750c12017c15392610435286e9c39420941b09440d284550bb222446f88ce11bf6226413a8837078e055c7c049a38d66192402388f79daa3c8413a860900be2296452821a91eb0d4413181a9068e06ac47a92bb03d2484ca8d802b076623dc4d182511e723c9c7948f212a1a0a1435982751e622934112863b1daa100451d49a38a9a157c2358351034a0d1c79a9083050a3fec13a8a43017a268a47bc35104c64aec0d581a903d200ac2a6855f242611ac47a81a5068e286c4d08a271e6a420c05b88f72a3a28340978288aa3b09e40978f68944f0d44131854d0abe06ac0d492bb242611ac47a8347050a289ca8e52bb91ea0d44131834725760a14a858a0d2a3a289c84182751ff5289e5068a1b08aa289ca8f552187661222513c1a90356069c08b84950926548c01585b7144e0f64a905523876228a4a90c6b3206d54765068f3904ea3c82a85d5212a163cd295dc8f506a2098c1a382852576547c50695212a3a3cd2a90c24d04a23f62a8fd51f04f209cc7ff551f8abe15542a6855b1ea250be13a9204a57706ac0d3848f022d23d61a882630abe06a41a3854d035650bc23e828311ea07a4909951b005611ac1d9951f1e423c547938f2900ca4aec1ff84011e62089476a551f84a2547c50648f5868e0d44131847d050650bc2af81a90a9a06aca8e825111ea283401583b108d6547e50d84551fd609cc7ac551d9e423c5478e8273049e283247ac34706a2098c23e8283285e0944506951d2a3e123c24688f50532289aa8fc1a504a2267c2db8a1b08aa02dc47a8493092a0f6451386b7205d54761288a0d0b7e) (q (ReplayFast.packedGroup 6 0x268e0a986bf035206ac90989a31e4e3ce479480352722018495d49a3835606a490986af134640dc82986011da5268e0d581a924261abc2fe8ed3204e268c6fe8f589da700bc9cd888d0f7645d404180611bfa3d7270ac1530d7e1abc4198005035206ac70a8f2d20d217f49d08fd1242640ac9cd888d0f7645d423b8f609c2b054c35f84951c2311dc20d8351068e0a24707951f16b9383e08f81211e2920ce0028351068e3b5477c88331e0a383c7088dfd08363b64144811d04f212545ae4e119c1e20cc78286b5000a3be420d84771e0a0d441a38ed9051209e47214e0f90663c1476a8ef513463b646fec1a5034e37ee09781d699c301b48c849a3814604749aa483382a63c444198ef11daa00ec23a8ef50c02286478686010d7a193c2e9847d13463b643a080671e120f9c2f6883d0cea474499e4a198d7a193c30b877b08fa1ab476c8269014604740339356934711f4a0180671db120ce76a815306a206a40d58832800b054c1a881a90356268c0028ed51de220ce2f7921304be3b949d08f050c9e3c4435e8676800b20cc0028f271436489c81b904314321ed49228ce11a0311d48134ce18c024c944548e0b207e40ec27193a2943345d46fd400582a60d440d481ab2426097c0028f1d006654240d581a924263c742ea9227254e37f479c40058bde00140d581a9242617bca1087bb111a489c7ee80c388be0222002c121005e0934a36910f27421fc43fa91fd000a01843e187bb110e030c31684510d5e19e4680864f20a520ce28d815306a206a40d587530e9a1d1c50c921304be33844198f3d1fbe443c02f900299c33d047f1910f2742018402d909920b6121c7b94833a3a606ac0d4921319c23d144198fe499c31b2c6704d3b8612064a419c83328d933862f783b1035206ac33b867b0b8a465250cc54d0ab6402c81d8ce1207d268e28d8153077228643a9874d0e8e268c2a6855b1dda3c247868ce18bda474c36a94c309b1268e0a98a190ea600d44d18ce1106247444168887272234ec9cd8e0f1a024ccc7f74e0f80be086c14c80829a77054c50c8753134633848e888872722180469d49a3806a1d1c3a685d30f6e1eec8e8888d078a4e44259851f1c22383c30089a30d7a42948e990a09c1f1eec44687b5248a4e6c70586af1c1d384684c91d32129383e3dd888d27221edc8e889a38ba6268a705c06107d134ee3018fef1a0311d423b8f3922ea3db2670c0350ba620bc1e292e109663384792812122ea020c7aa806108ee403a670d421034a3c5c99f8f3c96a306a40d2805102d528662e981a9034a28643159323110e22348e891fd0f76340476a8edd0076459c1e292e11dca12cc784805102e30b9c0b84a198bfa18045a887b719c2340450c4b518c0647445a8862d111a1eec7748d01806a5084a834ce19e0a508479c4b518c0217fc2fe85d30d5e268c7828a1988ea3bd24d1c035261e0f0c1e284510966268c50c8475212928662f691d3271242624d1d05b23a6415a47ac5ef0bb5228e2ff87470c5521fe92e887e90cf06a40d385030329192e2f784270bb7117c1ec44a387460762216c5b90cf910862f286c9086618f220bc2fb1b510f2e273917283ab10b4321419f88ee3da20a9c153033e289c780419f82a60d4413188f5033e40cc79a802d024207547ec8051082e41cc21083cb081a5442210c15306a2098c47a819f206600b479a81d51fb2014420b9073081a3da48ba87b5105a4e4c7fd4417a066048420b84010816413c832861508ea11dc8fd90831ed23ed4051827900b6486425c4417a06607547ec84170f6e1ed48e8882d248a176c210904f22863fea210c5eb0c2a128c21092230c86000c1118ffb24ee4062251cf95206606942a6855b20ca13649fa84b7083a382c05e8d00882f048425184b9010641947da8061257e413a0ead1670fea1eeca10889d0802105a0cfcf35005a0154024950b1fb23c04090819f03aa02042edc05f1ff512e602e80808947508444e8405082f3da41e5c477209d07563db87b523fa20b492081f30b4a177c1609087079641940ea904f1ff6017c98488651ed2121c84143cb899a19fa0eac4051809067e0248f01024201547ec802d079a0f2c0cf87b70f6a47f4922924103e651b42ef82c120e6421c20b842d209e419499287070daa42320cfc3fb010d054e47a835104c6075425c819f09461534024855f08d6219c12889a30ab61534024804509b200b44518f8703c2094423a902703ee0eac3f687f10f8604dc23e8f590146047403380bf16a2054c3cb44a3833e0d4413188f503aa12e44338ef908ea3bd4251845511463bc42ed81f723fa221c7078efd0d6e18042018628894712e40ea88f506a2098c433819f094611d477a8ef904a200b432588a303ee1fc43e18f9b100b028c08e80c28c97157c2a683b907fa11ac70444a391ea075425c835104c6219c2af854d0c960ee422a846b0945192e1fd88a31de2176c21484131dfa3bd435b8601262607da251c8f503aa12e41a88263269e219a0cfc4b906a2098c47a81d5144e3b4c28d886704a200b42af819f034a15340d38e1507720ea42ec845508d628646708d3b08fa384476c85850ad6166c051811d10d2030c3df87c308ea20d477a83c723aa1e5c25185430c96201270ac35104c623d40ea84b9144e219c128802d1146) (ReplayFast.packedGroup 6 0x3c446f986b308ea3c12788c6cd1e2140fe80785e5107e3bd430a902b883a1b2431e500f800a3ba476a80a31c1a01649fd8efca017094435b82a6a007092c801483f87be3b5405180eb1c1a001402c81a71dd201ec139860f246a03dc17987c9032e20fc9855003849a531c7724f81835206940188a4d26f63c5a7b9c8651ec311f47824e0d834a04647064f55808e4f727a5c06524c9176e2f780490856176a002ca2700093c9e798824d1fa93b7676e8f269e93157c2aa854d0ab63ca412693b49e3b3d941398ff69e2b3f0c1398f4e9e133f0c9c98fd49de31a7c1424edd849a3f22724c351068e06ac0d38117090e0a12405c5e50d76202a272c7b723a247f42724e258b165202505c6c71e211ee6041926d10c9190602f937f10c9022623b8f64800b00143208efd1416022423b8f311eca028c83b827900b6048401780f70f921ee444e4a0b800a19040448351068e412c1428a0a941b109c81f4a0b8112001432090770c0e3bf40308f31024200bc1a881a903563fdc13a821b10021eec0418401205e484c12f8fd5045a093450646419c4a02242af85550c82185424446419c4a0d440448a0b04be054c36485e51a0607a40d481ab0766107401581ff0c81390e01780351e4d38960d5835101120d1c0d3812f1c2b0a1408b4a0b9416383e0d28e0d834e075a681c55f0aaa1222505c48f14152d865b08b53169e0a4c5bf4b53851e0a5c5a94b619696340c5b04e01a3c619da505c1530d921794044855f06a215541a386790b7218f420e828514161222681c29d16b5282e0d581a70926045a433c877043502260a986bf141602244334d0187f618f2591cb23080a10048154b23a04e102c8234a4d806600bc78e40898bca0224308848b0c79219e0a98a0b018600147988efd205e00bc09088671faa459c2f087f50f76290488f917500c22c8a520c4011499219e77e86bf0be2219c520806100b62c8e82584871ec929062f8808908a2030c81780830f6e47441e185a508ea497c8254a3d80a25362505c153000a0d4412f8a0b147a3cc435f85f110ce048423a8a412095293623a904a948300bc03080830f6a49148a18ff6947b054c1a8825f0c2217c435f864f0c7a28662458674941f11f41414a0b800a054c35f835104be17c44338ed51dfa11d47748ef50c2217c435f863f0c1e268c77c82231dda4d0c7868a191e21268e308842090cf06ac0d4921307f611d4433880b1df9219e1fd88670802202c825486787f640bc405c6110c7900160a98351035206ac002880b1066484c12f80c2906711d4419840d080e3402419cef507fe3bc2405c00507f6054c1a8886704be268c207840d080e202c7968f1d1e4e3ca401985ef08be460c1ea84771e2e13347078f151e7a016ca3b480b805e048450d880b1fba51b43fa87bb1499202e23b86b51416202c7e888331ec1282e35a8fc910663d62405c6b508ee0d342f7864b08be014c1ea84cd05de202c7be8f4910670934a3688f71f01202e35a8351068e11dc1448121005e0694405824d1e9e028c02d8279141e02f47128a0b1065283e591849519e1282e05e8151147a29043cd480b8d6a0484017880b0f8247f4a368f4f0146016c13c80bf1416283c6f681510f35202e090880b2a3e0a9a50dc1210abe15542a6855b276a414c126946d0d6a1fc440682a704ea3fba4d1c35110ce097c00283fb02a60d3476a8f051dca1ad4126946d0fe220347c08ed908ee3bd420183ff1df23bc42f7864b08be014c1ea8edd099a3c2417782d11e221b2c7004867800a0d440d483470356484c4338ed51e0a3bc435a83ff1dea11dc76c8289023a09e40d581a903d20ecc01581a5134636845b08cf103fe37cc05e848f1c91268e0d581a903d20ecc01581a5092a123459d8b2316be07fc05e8b4a90cf06ac0d49213081a101c7939037204e04842fe84771eb2028c02d92651fd520ce3db8080800b00144198d031c1a00bc0908e1510ce544450d48679c2a20cc0028d031c1a06ac0d49213134604841a8834708ee47cc43387b50f7620b44468f4b0836390c7b688a11ffd390e35a93911c8609e47ac4f4ba0d24e448154867805e45d40418f6100ba219c7a54a1b835606a49099053204e286c9c84e15906600146818e0d1c2a11f423a8f5d1d5f45d43da882d11423fba70ac833000a340c70681211ea938360d581a924263cb47938e151c1a3ce270ac1ab0352484c79380350ba61ad42fe93911c2a22147948e11a48a4c9a706c0351c21340e4198d030d6a383478e8f390066384623a8f291c225442061c5ef0185384623e8e0e9c1b340c35a8833000a00bc090900b0abe15542a6855b1c1a11d47088fdd221e016c09792049a07268c419800502a6403c01781212086400c6818e0d9ee63f42681c35104be069423a841b1c22340c70680bd091e3aba821c60100c23b4c0418fd10f762234314939b0b9a17447e48fdf084e117c81fc4cd07a9403e7968f1d0baa00cc70a8f290c0201849d44e1588ea3ce470885fd023218a49c38e14a0175444801c55f0aaa15342ad93b5221e3f8e02f8fee9f37409c7698fc89ee7443c9d0805b20d2121c7b04e15810601744338f1a934720cc70a89a31bfa383a4d1c1530d7e1abc2af85550a9a156c4d18f451eaa4ed49d090529eab00bca884f459e3a3ca4769c06128d1))) (q (ReplayFast.packedGroup 6 0x27c80c875302e24c8c7ca41718352069417381688183020481985d303d200e41fd81a9034a06ac01a80c1209e0ecc20d802b20ca016487c8f95010a1edc8e883c5261e12cc0b89086818300e40408601206600d41fd80c11c1d02060408f35026a3bb2040c03908563c040178413209e018421490730c020fec97e403990ce003c5ae903304fe00e47b4807700de01d48278f011f6a101c202907320ca516c2f488b325fe3cd41ed8f95210e020401784b302763f642ef82d10f9d00e67fd827f16ba40cc433800f06a20d1c1a680eb00723ed403880791e02413c203840520e64194a2d88b325fe3e5484380811fb2099417782d1050609cca858dec810322cca2d83510102098ca14408186a20d34111826305da4a9201ccb5d2066219c007808100723c04019802f1fb23cd42fb88b4807302045ae903310ce003c1a88797011604cc79a826300722d323cbc86700e6413c0408e0d02ea2d74819800f0aaa156c7768f35006e3e5441f87968103383451380808f2f419428893e881032d748198dfd1dda3cd4051817501d63fec43380591e0201ec04087b51db21e5a040c86700b202026fecdfd1ff62d74819886700b2003c0458f011c263cd405182731dcb1e5c9be4e13a8b622d42fb822c9bfb384c5ae90331bfa046408d8eed1e693b661408ed89bfb03ac7fd8b5d2066219c0078351068e0a0c1398b3b026a098ca14950b1af109fe513886704fe3da403b80751bfa3ed213fcffb144e3c045ae903310ce3b947da8079209e183c13f8eed1e6a00bc08d925e84ff04d413f8f349dcb03ac7fd8a271e02219c02c817500f63b9408c81351e6a09cc017917501461e5c3da4ee5944e3c045ae903310ce01647768f3528823b6623a90829c27499c7804b5d9c26219c02c8ffb144e3c0401a8b5d209e183c76c8dfd82ea37f403d4b5d9ff6289c78080351c26219c02c8351068e01dc03c8f6905063ed4139811f01062d743da81350f2e028c79a4ed99f6a01d495c8f689c27289c780840d080200d42059073209e41947098fd90bc2219c7fd8fd900f23ed403b8f6900b20d44130811f04e63b6479a80a3282e1e5c3f64ed990ce003c7724e1390ce01e47da8ffb00ee3da402c85eb1c26406411193c69c2709cc17c889d24da085a433c86702a528362f98a0c90cf04d470990731dda40cc2e98ed9209e11d48418867005a010c780840d1dea0f0c2288ee89deb3bb481991d1110e4e42433ce1320e63b648278475210617f41d98eed2066174c0d481a50356037c015847704963fec0f48f691fb20194140804110cd3bb6027846124fd3b6670990731dd2118481983ff1dd2118481984511c2641cc76c87d31e013b662e98601006a3b641e14ee986a206940d580e101ca01341304ed980c220c492294489c27054c7098f011db23b82709c15328b640cc0d380351c263fec02f8ee9209e100430791431a4a497c42281191006086c13480ed251e3da2774cffb06a206a41a3834d03560ecc23b84750c2a3da4841828d050227b4015804d00964b247ec8f95210e0bbc1688d909c273fec1a881531dda3e5477482611fb2516c819805f1c263bd4418882d10ca545c8414ef5a8b640cc2f08035034a51fc8328ef5209e1004307925f289a046422880e49deb11dc95f8f691f6a047c25c4e1380be178401a87b70f6a47f441681f910ca0b4484190870c22384a774d45b206600d40d481ab03d201340158ffb0766017c7744eed86a206a40d2804b1dca09840fe81689dd3413c20092fa9dcb06940d594509dc304cc02180989db30d440d281ab044a001413081330086037a251c1a5034e128a76ac5e1008249ac920486790ce49023cbc1e30f8a20b410d821701e616a40bb8796972f162c0e04b4da8523f62505c5cf0c51268e2ba836b0ed923de8be839a907f06a40d292f485473d147984159a8da23dc1534101800a20fc76c8ee900ea3b840ac82a31346088c77682f91daa0404780825106a2098c1a68347061a38340978b4c9347001441f8ed9020201647808ed51dd23b940fb87ed105a3dca151c3510202098c7808ed504a22f82080c159000a20fc76c80771dea3ba430780751dc201641a883470bca040435789a31e0a0a1413a82a30c2618f421083fb1df2219497884d29347193c0ac81010d5e1794002883f1db20d444d193f70446097c33b49a380ea3b8477480771dea3bb417c935f07f6202a080c159000a20fc76c80771dea3ba403a8ee11daa003c2aa8347069a156c080824d20063b941118eed061a0be450586bb13463be428884e91d29282e7748351068e3c141428275141638c2080c159000a20fc76c80751dc23ba403b8ef51c1a01642aa855b03b63c1435d89a31df214442748101172d268e4d1815883b709d49b6886482b3001441f8ed91dd2383476a815904ea3d820acced91dfa0564118812f03b50a8e7708ee91dea15541a3834d0ab63c3418b851909de0c0471741db9db20564774805900ee3bd4307821b0ffa20348058f010ff647f4a368ee50be2003c0d281a703b6092c9a3821483b73b64774805900ee3bd4307821b0ffa20341518397034a069c0ed41599dd2016403b8ef50c1e086c3fe880d20163c040079003054e1ad47b0400d801a056241fc83f1dea3ba4139834701d60d441418ed5201e40fc1318f0104a2) (q (ReplayFast.packedGroup 6 0xd0601c81a50356013c23380e724fe092c12e8fd51fee00cc08c805f01061edc3da91fd105a49042d2888302523d92043c0c300fa00e40438341005a00d401980310a9a0f6a1a0c08708ea030c04383dd068200e42a68feb0946017c7ac811f09aa020a2a6c5ef28b91356a8f84d4868300e4232800f00b201dc93f811910ce020c7f583411eb10f7604380c3007206940d583b907ba003c02c807708ca11d406080e70232092c12e80831daa3c5426a43dd810e11d42e983b9010e030c251951f07ba016c26a811f010513563da87bb105a22349d58b4c87bb3d441ee805f2321128e0948e4887bb157c2aa854d0ab611dc90243db9f923e1c2f8817104ba08541708230810f030c01c83db010e00b401a80330062128c01c81a5035611943dc80e704ba3f247be85ef07ba192c26a8fd11fbe3c2493188a8810f00e404386790e0f04640604679810e544401c81a503561194060812901ce3d74125825d00b63f3404187ef10f5021e01c864f0cf211940434679809a157c2aa854d0ab6092c33c91fd10f64ed4a88811f08fa3d3a33cc6790f6e20f4041811f273e28ea043c04d0096013c0d280e50232021c3db80830cf301847f14087807247f40438f871f363f2435785d503f219e416885ed2075021e8fe91d10072174c1e284b32a223e2c7e6908f03f2415c16085ed010e1c1c33c87bb0daa1abc446905b0bfe4e6a1edc0c307b6046401c81a5167201843008b5108ca0304072802d009a092c7ee929510f52d463008039034a1ad45a8846524fe0394016804f009a092c7e485d52a1d2d46300806125d24e4259cc039034a414c23280c11dda0394016804d204e092c7e69391240621ea450c24b01cd1ee623281a503561ee409480e08547097415144a38abe06942aa854d0ab606ac9da84a3204d1ee60d281ab1eb23d3c251c46704ba039a1edc3db0c06030c25190530f721f3e016925e8f73128c02f8039034a06ac23280c101ce04a412e8f6d1fba00cc1a080828947180c02f82750d6a48cc43243db818600e40d281ab1fde3ffc35a8ed31f86097402682a388ca039a061c039000a3834007805907b60a8c03a8b5101861ee42518f211fde3e8c017860101061ed43dd9245111a134c5a6864b1fe5128e00282a316a200e41ed80c30f7201d402c8e0d0c06128c721802f00623ca478d88a11e723c5c670926f0ba23c9498d8f3c8947001402c8e0d01061ed441693ab04ea001402c86031c1a020c3da882d274a0bcc922834700ea15548298fb911020fa4937909909c6407439c84a30f091ee600280591c1a3cc47fb9077005e1ee2061c005001e030c59c87cf20952ce62038b3896a311f415148a19e623c6c7908f41080e2202151c3db00720a8c450904b1eba3ca47578b3987f6103427290269143001402c8e0d1142180420392df010d29362288a1b8ba60f0a450c00500b2003c70680391e623d9401787cf01061ed44168ff70c1e220a41fc64f0ef61af435642a386a20d1c14182a300fa08b2061d271000a003c3e7904b1e52103481380c314351f3e203840508024184325902e85470f6c68183db007249c406186bf1c1a0a8c59d8d791e923b7420084931b2d0a8e9388e0d034a1f3c41f82a31b12334c05e848f1b9520fe1498be08f9f2ce41498b4487b701f400283db045a0d1c03b835105060164007803908ea219c3e78ff71f863c8441f8fea90cf104c47a47cf800a01643e790771fba3ce481b883f881a443a3e7ca4d24e2001402c8e0d10ca20043dd808310ce0a046bc8edd081a3c9a1edc00500ee01e402c800f1c1a01f401c83db046211d445a883f0f9e3db47b28f5127a23d623e7c7cf0f6a1eec416888d169a2284a2a9076969b3fdc7ff93911fd522d620984e4907f00e41fd84e51c86219c41f840d1fd63ea445088010f7612e241fc8671c863cc47d88ff71e3a20fa433cf65081a3d6241fc0a31dc91f3e04191751f011e5e8ec876c89cb117c90043db800a01dc1ed84752a3d0f6e1a3800500ee0d441418be284ff0e8c3c94171809a05c20cfc46701cd02fe3e080be82e317c412e821082a7184c98e40c188ca49fa040c6c9286500e601c81531e02107c827843720e6180421a9065010240cc0608fd90bc20fec0d481a702e220c48e89245110e134c45192a71f6a42343a980711a7640620b8c03902a63c0421a9065010240cc0608fd90bc201041fd81a9034a0f14a1b84b31f2a01140b54153810240cc0608fd9008200e41fd8153209e383c08c8171086654448394171810240cc0608fd90bc2010401c83fb02e21edc8e883c509661ed492291fd02a6413c03e906508764c3c9929087211a179c36a90e90e0d05c6707811902a6413c0308081206603047ec804100720fec0414153810240cc0608fd9008200e41fd8153010a05c47ca80c11fb200e404090330bc201041fd81a509c905c601c841d20e6106c832808120660fec87c815380b6067a060c0c1001e01340a940c1810240cc01c83fb018241cc21b841d1e02413c01a8061010a51147fd40c1810200e42a6855b01823c0421a817109ae2d4401c80c11e0210d48328171210e1d340409033096a156c2a684d7083e413c30085d303d20fec0d481ab1f2a00fca1b8831248a134c7da807115aa00aa0b8c03901823c0420f904f0c0210d483280812066) (ReplayFast.packedGroup 6 0x91282bc34b05d50426084802aa0a70ed4a90504f856e1b82575c2eb05da01441084a25944628942e54ae995d22bac2e5504b8d560774823c39323c119562258654a0870ad40154a2786d215d45138f90a07f15ec0dc503b8dc60bba7eec72f1fb91b6e1ca81dc8a0f1d8491485610c361b6c283873a848b46941228356a06f07f41165033856e0d5a817c0ed038116ce2d985af0e753e067c082eea05715e40dc502786ae469412085caa03b08241335019a33249e2807c0210331402e36d85caa00701bc4624fff815a09227fdc52f29153fde10382669fe709847f7c2d706ad3fae2cb83950f0d3f8e0b281b89fbf0a846f04fdd8e52172a7eccd0303b9111e12084469fab0dbc8cf4fd18f620e6a7e6c58903813f263ed88f49f8703741314fb9871a0d5a7dac1fd16a20ba27d8c17f0b1206fa7d4c16501ba06e27d1c65f29893e6e10282329f2b090c69d4f918aea53727c5c8630aea46c4a6e4f87856652327c0c34b04c93df60d982e88d271a4c34b85ca9ee707f41194699841208f413046958d2a1a642e54f6d8eba48b2441c3ff1105202e207880a8cf3183c33c4a0b8c06282a7b4c35f29fd3d9602f80849ec310149994f5d87fe500a7acc05f26c93bd62f98ef48f3f0dfca5145df8bfa1e7a2a6c5d10a9913562ef84d496a70a545a94f5180c2512225cc031097137c608e8df083ab17a40ea4f4f881e50527a4c04b28113d1602f94629e830104a1c4f3d807e50da637c52b18dd1d7e03293088c9b1d7c32648498ebe21223d0c1e70f410ac60f382b08477079411d4443875a110a786c3671e193c062c58f009df30dec77c4a4186d629023f7c0730fdd3ce6020944c907f185c41f4f3580da44a2798c56d294d3cb6205930e9e5300fc8474f2786d252ca20ac05308293c9632486909e4344e43a087490e8e44da772c5951dc922862f888a08f7317cc3dc4f1d80aa50a278dc22522b93c5e02a92a49e2b0e048bd88d70b163c040df870d02ea144a788c5670b3d3c362b995049e134804998825e82c7058c0dc4f0584f25332780c3810eed3bf61b585750fb645fc0d7948927713be62c393989deb0f542bd94e89ddb162c8bd88d7037e0bf43bb48f58ae623d2772c391022a072a76ec5830b393b663c484f49da71e543854eaf834a03448c7854b037139263ca80e89c8716042b5859c9c2b3cbc79685609c27063c9e7417382e606fa006c0a3006e00326fec5850eba167c91688690d0245ec94580eb038137ee2ce8dcba4561dda69dc38b0505340e2cb83950f05334e918859e96bb1a6c0744b51869607f41304b4da8220baa59cc1fd28225232591c35f281d29062ba81b0947706c4513c7e311aa1db250cc7b3038123d605b81b0918b0e549df48a1809a097410a4883806a174c300808523761edc3da91d1248a0f1428f8e0a90ef049c96a483b806617548dd483380be4eaa405c5d3261e1d349ff47ef883e3b823e7d1d123fa20ea3dcc05328091e7e2e792b68e0f15dc22292f28d7701c490a467989a64bc497544a3835206ac25145a58a021ce22afc5ed25c515362ff87410c55135616881f8883b12f41edc2d11b590d1e3a6862a85470be410e419d88be19d2080c075033903062f080c0807300e45138101026a383a061c06d0839030602084d4811301b446240878082178492040398072021c04483fb1016030c0d281a71bf6340a044c039010e179436480c10c2a0222060c54d0072021c1a383dd204e03041518e0d000a016404187b5105a157c82988651fdd030601c81a503561194060812901ce04647ae825d00b63f3401980830f6e47440d281ab1daa0f6ca26455f8abe202a2a6c347010e00e42a682a3806600d40d281ab07ba390c1518fc88aab007c8b6454d8072021c2aa854d0abf179432786bb1431155601c808710161536706931124be181c7ff44d58786470492043dd885223d21edc45111410d1e1ee80c30072021c1ed800f000a013c7f58fef080200b47ff83470c0e51cc7a843dd8186003c002804f010e00e402f83dd16460f6c1a3951f09aa1ed441688650436183c82944d5805a02121edc00f07b600121eec0c300720f74043441d8c1e4b421eec00f0abe1554210861109120d1e1a88347050a00140d581a70252045a1edc5e50c9e1aec33a80db0ced0d0658581571601030e04380390c2a17948154089883a18f2043c07d0072030c04383fb26620224203840d08ca409c1a0802d106640dc23b8f59023e19047f54341807206940d580c101ce3fac094824b04ba180c7ac8fc9110600cc43b887a8113021c061803907f64cc48178401209600d40448a4120ee19047fb408786a20d1c0d581a7010e3fdc1ee904b0682003c1ed8119023e3d9423e8e1487b7183c3e74341810e3fdc02f80c3068240bc01a807d00721c1c1ed80831faa1edc2f8817104ba08548e8823105c20b8c7c8908f20f50f760438ff700be030c1a0902f006a00e40d281ab07ba003c03b870707b63d940418fd50f6e1ed412e91d1105a039c98484510f3d0f761d98087018606a40d583dd1faa128e0f4804d00550f7606180871fee017c1a0902f006a022404187b723fa474403e81a503de17841ed822d078a07e40258f9102ae2e92044c11f01110f6e1a0902f0bc200d401c81a503561c1c0418ed50f6e092c8e8933d01cd))))) (q (q (q (ReplayFast.packedGroup 6 0x45b62c78786947b3f8c0b2947284ab50a4a4682550d3e25d4a148385147a07b49118bf2947b25d4a1482ed05d605840ad81e925fd0956a14869f28520e1483d948d12ea029ca14838517e648a412a816502b628f48b694a90b9216dc38054a98056090c142516da2da0a1a954c2e928d2084212ad48d014e3034a5982e903de50a41c286e306d20a14a5482350ed24aa412a54b3816602e40dc857b18f952a6a14948d070a0a141219229014e303408c866718fa15ec0dc848d01c5529e2f88676a447529c1a582b5051244e40b09222a94f48a4176815b25ff44e414352698eca49a2352c6a50d52172a17fc8d725fe1d741bc81a322f6235c5cb82ff01d6207411a8288a947062c0c2802aa91b5234a40940885ff0dec2c58f0105fe06faa46d4290d3e50a408c81d7291304541435481853e3272819c763206551fe025804d05e137866c3829f1bc148462bb9210a007400c04b510f8af6443aa3dc14d1ff5191e36a86470e01217642e84f0a8ef12b42b0522982c248a2a3ac1b30daf0bb4a3486d70e012ae655c8abb005551cea34947d05d142ce2c5838121655126a248c24a16745ec46b90b2a8d30ba42fa82eca8cf1c3428c5463892214e2a2ac44d0911514603c8198a56f0e3495b4fb985663ee2a26c369281d51266518c9f189e2f5c38a80ed1c4951162468c7ca8830e941c381d6a87301d40c9481582be419213ec37711ae205413e881ca86f16440e55429814e505e61282911819505630d8736a813029c60650e9871245d27c8d0e91f211dbe3f1876ea8070e24a0140af8aba02bc2259466a80b15642a584d8a8071e248ba534f8b2e46628cec611269d3f7e8ce839a82e716240b94dbd9fbe36f295dd37b00864aea9ffc1c70316061480c53fb912e22229fac06f05050b761a582dd04c14fa612e81b8a7a321dc14153cf993a4f1e14c8c24a52b0e1494a477586ee1dd23ccd3f10f3202529e1c2d726f94efe1039270a427162c1c082b3061e4e64386817524254ed606480b0a7570dac47a52ff8d025332968c36b2315029e97f80a7073a029c1c38345068604649688bf2a74752b432ac6550b954b460fe92d0a4070e042c5920329994e5e15b8736814f4bfc9cb93ab064e029c8db86ab27454eae05383a5236e1aac34f878aa7474e8c6515179870245e29d1cc4f27462f5a9d4c4870a294e8e1bc9178a7330acc1865397814e4a5611e92f4814f4a540538c60a00701c4801503b86d640ea053d37f014d4e1e91d8356a6ff0cb45f94a3b86d615d451d476f91aa1dba9bec25906ad4dee0218094814f4a540538c609ff74194a00477d8e761df47fd536d8232075a9b2c1cf17714d5e2a2854909114d5638082eaa4df111424451cf86ae33be2ae8488814f0e94650811917e607f4114822b24de075c8e780a719dd473e0fe836b239e523417486e3029e4ee48d8918aa39f15d41b5834b16a2466c32b91cea4df49bc0fe9357291a0ba42f381b302ca056c8cd82670e0207ac11f86c70b76171c9aa5357a4de07b41a582b516a2466c2f286c701ba032433a85c30b724d56015808d0c794d460388192814f2fcc0fe822924de08ac1d28119034e073c9a880a7291a0ba48dd85e726aa007c00d801d00de05ac46286fd0f1618cc2e553558232025c31d846985323272053c1a703da0d2c1a782b516a2466c363878b0b2e231403780a7250200ac2349198a6a307f4114926f045604640388437012d4d3e3098786a68f48ec9478262a4df07f4022804324dd3ea62bc8fa8a5734ae45eb533f8c261cda99ec36b23161f8ca5453338022045a258c4b10ac14c9e2c483811df205fc901531d86fa4ae298dc37f29214c4e16d8356a623081c0b082e8a61f01c40cc53098c2e4bb439b52ffa52a318297dc04304bd4bd608a8282a5e301d491d5179847a0a0c8db80eb0d0245e45cb52e384122d3296fc07127e24b560098198a5a30ba4926919aa577006407052b98d1240bc8bcd17929994ade0c5830ca52b0e5c94a905aa54b08f48f452978722463234cc66f0d314a5608c926b047a07748f4c39123d149c606b825ea4df466c936c34b05d149ae14a8c249fc715e47f1479980de500238fc58d071e1cc491a471b8e361c7c3cc93c2a4cb04640ef503ba3164ee40a7903aa4c7124404e526186960bba92fc35f0ed549763988786a46b1a6c3c352339efa0d5a8f4c69f23d11dd638a94ba84fb09f43ba522d83fa099a914c20305d1488e10182f0a2eb1a6c8ba5219868641ea909cf01240745e40df50b39e0242cc0df51f7a836478e2a3855708d547860f69042a3b31a74074519586ea46528ead4cd23ee2e5a8e7c0b31475411e3559046a3830d0c17451bb8eca09041ab502f8b1640ba8cac8c911aa460e7768fd0a2fb01bc04c503f81ba40fa8bac5930f0941960889064a2e707f4115516d80de08a219fc5750ed909f619f827d060545761be81c0a273044c9cb512983520ad48c6511f8aea0dac87481ae8213043c08444cb856a056c0a682ed099612a4380510f82c2539a87cc0ed06fa3f32874d1b127714266947800f251942562bc91989efb095c7be508f8e020bb2846d1cf0cd1421e0ad81610055420e38082f0a0f70d2c14250778c9e0982839c34b05b6097a834c16503bd4196085802aa0c302cc520505b85423272122c34b06a2) (q (ReplayFast.packedGroup 6 0x3f8cac1ccbf2abf0a5414d8bfcaa9f4b2c116553d918a528c226848909224de2a44c161245251a41768a3d0e0113c62c084f091c31a6ca4481cd0f12238216cc1a51fc615e4a3f92f30dfe112c2e540af82c206947f18579094a013c97984df05b202ba460c8c10a75420e0b092cb008e3f8c84154558a1a5154a7e500f8032403aa99c1cd29b7124480151b98cce0da4a6d4cbf961a2c7c58a8b1d16461bbc294831f117923866018c1b05222c3a46ec8d722f608f41c591d4902f069cac481ca8fd7074c58c427b84f62fca354c6a9050d09ee13d958d03a61fac1c4831907491fae3f58c3a867f0dac3ed917f14820cfc059953c8fd756340e8827b0b260e243c184f50d4e1a8438586f3194232746128bd717721c3462787eb055a0c144b889751926327c39395332372172caaf82350402553a3f5c29318190b5637a82d484f709ec61d43038f3e46ac7d1427b99461facac68c9d03a6074465f958f2b2209ec61283851772560c64f427b8b160ab41bd83191772327c1b187150eea238471288dd04f6205c181559183a22f5aac7c32b189d462e1b1953323151fae379958d1876328c1d2838506da07440e98c9d197e1d745eb858b184a1e7c46d88dd11be205c3f58b97189e0ab464f8bb90e2a0c741b1830304f61f32ac6c27d16314f3e083828284fb09f438593ceab1717d438152b9a6da4ae42e5533380de4ccc04b47098bea1c22ac4c14906ad0406ab98100a87355cca1c527183fe49c2ac3c57909b15616203935e82930c2c0a455738042006c08b500ba332402c2b052b98aaa009408b505b8b2611d427a414982921b7636e82be9bc30c748a2430586f20c1265fc1a1034632fa6dec5ed0e1109f6651905b04fa36f20b1c57901ae058a13ecde104fa073c95c83852ae5560e1b19546a57309f40e78c9d184a0dfc95c502f86fe40ba96ec59125b954e61c595389bc3416c6f054498b1a3c5282dd05b289156060c78ee4a703078c9c08218aaff06341fa807aaafb0d7c3b6557b8af24bca3e9d5070fa5493e30d924ea893318413e80a7289230ec37981cf070a2f5c6518ca1189e327c1b29546a893512413e5579846e0d843e654498de6073ca244fc38ce23f0aabbc43526b955d62f8822aaa371634a8d5573a2f22f5a95ccca325723092ab7c1ff2add55c6100822aa82f17c433a42d586c60b54a98536d8046007408b4469871e164caba86a10f0d09f6932936d282e11a4823827caa7f14cc8d9c5052aad11a65f9827d282e11a45dc91b326d954f632b8266a5b70ddc96d51b3814e30ecab991b319411b6636c8702a36730943b08389034e54f48d9823523731d6c1b181a1189e0ddc15688232ae146ce1b18c9f0de254fc8dc91b2aae702ccab9955eaaeb164c2e58fdd0d4e1e1aa94c36b2a5111a613e86f3184a1e2423455738fc655c646a953eaadf036c12f553faa7e328236fc6df095a0afaab6c31b2a5954de1c29536aad70aec1875569871645e2ab3c38b236d559625786e084fb09f493255638042038213ec27d26d955868bd88d723a909f6a0b929504f9557e5208ca084fb09f49b6555d86ca3e8aaadd53123623cc29fdd3fb0cd11fa63f48fd0aab307a4115555788fa500213ed26504fa2fca16ac15705a955560ff80db04cd09f60538c3b04fa2ee2aa9c04301c155462d786aca88b180c9d2427d84fa1e2ca228ca0aa9f02cc12f427d97721bcc1c383a50632328c1b181a1193e313c1568c2504fa23248d08ca084fb1d7438a827caa9b0dd4aa5c3210735552641388d72921551e38a9546a82f505c606554786f6068c2c58e2511c203ac11a8282a9031b5439b54178232075ca0b94d9290149761c7925c8de70e0c19583a48dd31ba437985acaa8b18542e555419a760a1ca5cc34b2971535e1c5832b2a821fac46f8f01299a1c3434094d6aa830cac1c0858b172e06fc07581752a8234eaaa1c1bd02ea0c4c94d877b20f555061a5929a8fd30dac3f4553fa342327a3d2c15102aa1e92a9ecc9f063a313a8ecc78923b138062f68e00aa771e243855539a2f6235c859834b23a954de11e91af11b61f9c8ea55358bd6099aa99c7e311aa4682a22cc9f2342234c2d193ab288954c61b1856f02ae06baa97c8292a5b0dbc1cd51af86d615d43ed917f235d54ae1c29522a3ab0e048ea5529a75646c47d14fb186f23ec2a93c6f11f2154964648860aa471aac8db51af948246bc3b652f5847a0e4497a552182920afaa18c05528611fa63ed917f23160b3c9dc430582fe162418287e9037d1f762f3870285ab1f7416a40958026006c04a476f8aea0dac3b78a40aa3f0edc1d884d6aa3b013402582e8a3d70e448f552d5aa0e4b54071551b89120fb424f55178ca21222a8ad23925515446176805105d5543e0228228aa1706cca395509870a0e92a83c019001e038aa82c58b070206fa776c3811dd92e5e1c08b96a9ff15dc235855709bd53a695e923ea9cf165c08a8ee50d564e14a14d26f09164de212ac24301964ef2053c0a704aa50a2a6cc11529894dfe34080eb050d09569bf8254a98b1a7c14345b98b8216e439d54c38a5e1294a5dc3c923b9289e3338a26a967062c94d54a98bda19daa46c20d05e1095612a80a72853303414d8c60a81307ac14252ffa53601d4143425584aa3282911c44b25e50956a0482552901) (ReplayFast.packedGroup 6 0x47843974cff8cae00e267eccfd296233fc68d93491a2d2e2e2b385651715289e1488da5144e3662865d213164d142636b95bd069e1422847d0cb0d9a08c48474f2f88f60e840eb81c50f3a540c7fd44af8afa001429c81d702163cbc2b09199005647840a384af1ffd423e23884770d9a1b2c23d848d2196124405790d90a721e3c1d0908f03ae03940e2958d2162435c58250d9a4020f5491785f305e1435e85b812121ca438487190d921ae173c2069190a11f383c07581cf2b0a044c086908e9e5f41247978efb20ce4604831508fa6aa14e4142834b06a6542cae881b90daa151c28788c10a7621ac8bf93551d7e14e4142834b06a6423cae892a92b9e3612ae8c1b52332421aae7c161257a1b5428a4d85ab6e361469794b11a4d423e9aa9399061e05d436a908f210d561675f8539015b563429d886911ae383c07580ad1bd6160ca708d23269234b2056c2f30566539408b80ad06ae412477d90632b0a3fd2ae6c5e70bd60baa865c0af2b960e8cae650b7a16e432c86190bd14224322ae6c1dd022a2cfaae5c32d0f1d572662e851d18bd571e2b495c58aca323aae1d1cb0ed557065aa8b67051e2e12adfc56b0ace1594684558980aa56226fdc5831bf616741bf837b10d638d4712cefd19d537ae6d390f11a6134362c18dfb1c4a0dfc1bd8d4499fb343468894f319f936166be8d8f1b0a4c9c68e4cd599a22cf65a38b4929e62cf2668ccd90b061674434886b11ae45fc66594ed27723632665cccb19aa4c6c6684cd999b237ac7c88d8eab7b12c436b55bb8b0637ea258c2b5069e0adc25855b9a3c20bb417581e9210d56dea8695b587020de462b55b386fa565aad8c1e9045156be90082f0837b16143d981bc9d3f3a7c11655ad8a920b9aad5c52b163956a60b3820300ad3a7e74f8230ab4f0f6400a85caa7b70ad49ed55a58b6e171433e51538be2454a216c5af0859538e2c294e30379568e133826125060d2ca8e42e7a4020b9a74fc2e11d3d343e2b4856b0ace343a5c6c5690ace2e32173c4d905ce135aad0c011001e045a9f3d3e71639344e2b4856b0aca344a552d5a10a5614a455255a1955a149c569559f86660bc2057c495015d34561ae835f1a2a148c68b559d8fb63c32acdc5ef07a9566618c839a8e530e3c394956a9c1311547044ee988da13dc1fa8ee9000928462e98a108d1f0d741ad835f19c90aa6154868e813301cc0238098a3cf479c0df55978b0a538c0df55838a522ed2643d5830a4614a46435595808e45f29f9c76105664fcaac9c5810b39563e0e2814cab1b2fac2958bf6ab13013c0298f80ab07325c28e8c8caa9f0ccc175553d8b96502495c52618bd6179c941826704c2012c93055338dde4922a72c075273102be057878903bd536e2b485671ac952be1ad835f145d410e2b4925e967f553c59f4e9fa4020b8c26e4d958ad2159c74f4d7f834a46948218356971321442cf4b8797122e442958b86967f365459f8d7ea24b09e41399124a92716ec2d78700a6ab07a40f69354a9132f6c2948bd2a8f740cc9d14e2986fa0de471453558b9216dc9aa546996460d7c8cf54558a522fba8e9c58506e628628c0c02f024213f247bc8f7038143c61be950ca11f21a4435917b22fe26fc2c281bc937f273c4df94b113c534de59782911a6d2cfe1488b3e9d7f15a42b385651d7d420e06881dc815f02bc3c488e1892a0772397c1b90056151c0a645b998ba14a463245b39822148c60542d98b0a0dcca7240af834a1a6c2c98761072a3fac8d280af05b216e439781650af240fc8cc873b118a51542d988e109220f649bc84d92033155c24448e1892214da397c0af05b216e439787892a66527c34d8feb208e073438688e117d132fe878811f217123866bc8cbe918331bc64b852118e51b5617686d51ffd1cee0e29065056a524a397c1cd0f120ccc0fe86cd29b608b22dcc2d9015e1d840d28395234a1a6c7f5859305661ca4397873b06ae46ec08885b9118223847ffd469211d23062c9871f0ec206941ca91a5015e0acc34d8feb0e521cbc1ab91bb0b72411c38681cd0f120c641948fff18ce319462f8c5d0a462304a574fff960a35e614a8be291c306940ad81b5203116e60d281651fc615e412b919905de1bfc2e544cb90a214ea16cc0af0d363fac0b0820702c6035c12f834b05de474c13340afa9b223843b081a5072a469434d8feb015e0acc1ab85b90e76132c24682d88e771a6c7f5859320a654f2265c10b1ffe170c2d890652946132a16cc1a50ec20e5415983570e5246940e68309118a3ffc94685c30b623f8c16c8ffb0e02056c17745b985661a6c7f58729039a5224194954e8a170a6c14a8d78815f12342c9839511c21a6c7f5870d0ec206948d281cd015e414c462850b28aa403c96a95888a17164c462869b11c23fac38681cd0026003c0b081990a1a142c28284890a9206e402784d92b0502be470869b1fd61c340e680af251a562216cc1a5234a0b5c170835703723ffc0e285470b8651ea057c39511c21a6c7f5870d0ec206948d281cd002e02bc2dc872d0e4e0b6465f955f11c116e60d285930b6616e47ff90330e76420c8ce91812a9f557c58240af8ec20e5434d8feb2a9e02bc0e6870d2b062382aa7c789072a164c199820311c21a6c7f5870d039a06942dc8fff20661cec8ce954f2b13))) (q (ReplayFast.packedGroup 6 0x153c80c4cd980f20fe266ad1e70b3d33466678cd495d721ac2cf447b8d8a11ec5a3807f015a02bc0eb81dd074215e40b28fe30922123436690992a0e2a942528195050e4e6446082310a7621ac8bf8dcf15d63612552c4db09b21bfc02783d888f71b1423d465587023db223dcb4708f6124436586cd048f02bc65f807f29122a940568c870b1a1234829858503ae077470783a11d7e167c4348f150aae535424483f3048e23cc32a8f9b2b19091e6438cbf1e2a12ac2ac8547154a56340dc82331f360b6cae885cb048e0d5a65fccad0a5631da23dcb4709221234366807f015a02bc0ee83a1046211ea5a4cb43023e56dc6aa48f3836e51d223dc53b10d245ec75f81d721b22d2459e8bfb08f642dc5a1811f11e511ee239846d08f52d26159950b199e2c9e5a490b3164d11ee29d886911ae075c707828719aa32fc667950b0366334415982b709c60fcc5fd873708f6449468f8da3104a364a23dd0f321da11ec87590fb2569335659e90cb1691333e85490ad0242434a32ac34b056e1952588cd171621332e03f81dc968f4ec403fc6c500fd2bae8928be2944f56241eb49ef8b9609049d1424585c24fa203fc0ad048a02bc248807f0b2a27bc2469053144e122422686cb1bd61e3c1c39401039e568c29b820729f9289e3c7838728021426281853680ff12440568595091a0914057807f0f1e0e8c0e786cb2b46142424485572b5914260568595091a124412280af0f1e0e8c1c381cf0d96568c3668f731bd6343ca00928b20a64de490e958d0a7621a443588d717f601e40d38209040e14241f9818724f251ea284d00f1996478477e8dfb1b761c846ee407f892202b42ca848d048a438c1d190d9039e1424244844d0d961b3440a8f732b1a2c1486b90b700fe2faa284c0ad0b2a12348718387074609140e7857d2802069c365846d0a124c147fb92388e772d0c173d0bd168e4322122c6c5015a16542469053048a146c2488a27034e02bc8718387074650040e78d0f01ca14dc70984a50a06122421e85490aba11348d294fd0a76059c43587db05be1b8c26695a9167a333c66c8d8b29e635f216fd5af09bd091636280af015a165451384910f1e0e1c0e783a3034e414c2468d0f0d9a091424485570a921574225844d05ce4694119873b0dfe1bf42e590e505be0ba41a5828924250b7e16f8357050e092239dc5570a920b9c11981a70aba46942268d0f0b2a414ca008aeb20ae059c1448f2f29fa23048274245815a289c24880af0b2a1e3c1c383a3091a1b3482981cf28024de439d86e30dfe1bf466a8e1307e63a7c8f4835304893a7e6878e9f242542a608e811f2151335668788c1050e3a7c90e8cd48e7711b42ca81a70e76480417882eb069e131239dd40100f20394687859520a6069c26e816702be1cec2db85af1f3600ac1fc94f51c26484eac6904fa8222cf239dc4dd02be059c03c93790e7612941f984d7209e152c8d2802b0b96091ca64473b9d3e1cea575c5570a92136a39dc73b15d60acca284b899712237a6e5cdcb0b3d46e6a4b8868a323167442c84f299af160ca554cd1836e12c4a854a27a3221b34118848d2322124436280ad015e484c1c39401039e0a1c5134ccfa9ba333c66b80b92371289e75f958d0a7621a443588d70fb645fc5828a270566384ca8a8cd10dc65442909c6c5015a0a1c59f51918746077c05781cf0f1d439635482491e5d4266010801301c537ae0f490e4815b1b140564d6386ea3db2056d099015a02bc3c789f5870a46da23dc1bd039334b469194f31a6102b684c89f50d9a3dcc23b86cb08f6124424680ad039202bc6e7878f268e03ac1d094e51ac6146c29d886922f637ac6868b971a5a1c546914d0d9a1a37aa6b1d4e500ea007ca4587390c3a383c0eb8165169a1bfc37e82dd237654f25a6cb4d240213726aacd5f1aaa53cc6b15099839227d405680af091a1e3c84c81d7070a3f8c946907b2a39373e2b485671b9d426684c8fe303ad1cee00982b502be4aa20e4c9f50d9a08c42489191015e02b4365878f0a6e12340e78d0f08ee146c0e281c9021604542ca89f527322cf48a69411102a4f6c39d8167040e484c26682f0a82314ec435917f0fb621a446b8a26a7b707a40f5825ea427059c1038056a32302bc05686cd038a072408581150b2a27d424684910d9611dca45878f039e230429d886910d6235c3ed917f04624e648588b3b144e2054133920121ad423e13a8c18902b038410394112a391cee40a873a9b0356ac5884cfd89524f6a513ca271b0236349d58cc8944f343c5138cfc9f732c4c5908b1f0b0621cc5834f2f834e3ee24fac0af13df0e8c3c748f3972e349236bc9f513de0a5447940ad891a02b2257cde90a563722056c4af0922438c1d183a11d7e423c05785391c1e075c23d86cb0d9a11dc23880ad0226043411e869923464efc819870110ee06dcadc82ed069e4662056c231015912be84790e307464d5424881a70b2a042c08881cf0afa14e436586cd08ee11c436b8267040e3cbc46084ae8daf21dc070947f05ba1b5a8abc5830b3d45361db85c70b7a1cdc28c514786ba06c25a1cb43229a10048ab50e583d60982871c0af0f1d430e5a190bd168f0ffc8614b43880e10348a34b3b968e2cec5a4931b168543862b4856515b1346e2f8867c9a2f148458b472fa10e) (q (ReplayFast.packedGroup 6 0xbcc720873f205214142e983c5209212cc41792e11f1a1fdc82c412b90ce49141a9834902560a147f8806708fa3d4a095cff100ce3d4c09583e3116d4f6e1108867248a20b49ba93db27d23fc40338f52a7d34e4c0368f5ea7b74f0c9ed826927d201b410c82fb20b94fa61a78349061e3fc40e2819707c7138c1f153db869e0d2418793a2a78740440368fe8a74704ac45f5375808e107c87d52cf8e921d1c80a52cb883e4de2433c225044222142178ff91062219c82680c3044a3fe413a827323e741e423e8f669c831d943b181e9076217dc2e54867844a3fe4110876506a615741aa85530692152c2ac81e90766219c81891f320fe493c90b85cd0bea080483184d720fa12d497083bf0076114479992cb083e0a0c7b382731c8147ce112822110ce40c41d483b31ff2405c3b2876306920d3c0f4870d0c1a0bec18791f30b9617342f885f520ea41f436892cf20f24dd49c0c273090e3d9a9bacff905f60d4c1a4848705063062967c2750c924e028f9cff905f60d4c1a48619050a423c83c486787663fe480b876506a615743b183550aa60d242a5834f03d217dc20c924f0b9641fc187861905f60a1483c82751c5510be02387650aba1d8c1aa85530a9607a421783b3107e17dc92785cb0bf618648f988d927b2219c3a9874920de494c84f4867a44e219c84251f3a0464e8c2a6901524a6408241fc76506a60d243b0883f1fd2403430193912736407c357861923e61ab241fc3b30eca15743b183550aa6152c0f4883f249e172c2fd8619259e40e48208749244d4b3e2e993910c561d2484d4a0fa10a4e4481a483f8be217d441f86031ffa401435b92ce907f23649ec9088885f0d4c1a49375085e283c9d8883f20223fa423e93071ead4ec630086031fe120fe3b2876111b24ec430b86ad0d5e4e6c81a883f20894ec646c876127624f0c0018dcf214d4f0e3a482fb2426174c9af9028a7633fc47f690070e9248ca217c0470eca1d8c0f483b10bee172c2fd8617085e23642ed8ffc885f10bc9d188d927624d0c2ed9050a763176c00153a3a046228c2e7938e885f10bc80a902324a61534810442f91b24f649c5842f24a60f6422f9088a6eb4dd48088ff120aa1824913939127b21d4c814905924a641229bac60126ea236484287611b9e42729bac601244e1ad49c886290ba24dd4a098feca6eb504c9ba538f8bb6406a9c5c5db20cd4dd67f490050ea6494c7fa532ba6563d7c7a98ce11edd4cae922882d272640049958ff0a5c7413481884011dfd49d62e985d12079492e32f8796a467174c1ff92a6a4331844116414585b60512909c6030c550fae03584ef07d548361a58282a3cf48c4a964edd86ea15a476e51e18d123db28dcc0ed2371473e1b486610f2d46e62c28569143145762c28796a24b0c7ca965103888a4832876c0350bb20f12770c4351dc143ae87590ed218d43ee03893dca1eb01bc9b350f38ebe20143e187fc820304bc0e28100a1db452c2059158a1d743ac8668401229d43ae1fe84052181439608e90f6a1c70bcc416930ca1b300bc9c750d780be020a44cc60f24e9224622a803b11322242043c24f010d434e92283eaa19745bc25e91029713160c5c494aaa16f053c26e50ad8b0a167c9158f00a15331fc60780bd177542666458c9d0a4e31c2827c5831b9540661a283a49f0307f47c04ff78aea16648e593b89fbf540433a876527153b761af8edd2b7621ac43a917f0f623e6e92f874507353df645e925e88a714a437785710eb612842c094b710d221ac429917f097e1dac3b3833908a6150a15bc2b70d4a48627b0ce0f0e0d3c56265882a9dd315ac5804e9f8702524270fc3592a9537f62c085230b3937ee1b181ae9bbb0dfcadd4245834a4f0c2a582449b9f1b2c3c5488380c2220a6ddc0331ec1135601e84d4857b0af4ab24db786a251c401c47f980da1fe26c2c3811bf935f62c594e09adf05d46db47d780da1f5a3cbc5690f2d34c684391e105dd2c9e1ae8b2680ff125403f4d1f8bce4b8a686c5832372167266cc50319b1339e1ba837106de38da668cbef0a4e2faa665c52b26e92d3689290ed04ea43d25a4c3690ed52d1e2b4856b13712cf62c185851a612cee59d8aa90a3a2a9a59dc5210a4e2b3a593cfdf036123ce2c185850b0235ba03fc6c500fd1f8607690f088f7160c2c28b3688e746c4a5842dd8fb63bf4520834b0fc1091e1b9924a839303b48ae40ad9c3e4eac673407f80fe4ec4366823100fe07741d081d71c1e091c9d880ad015e123424886cb0a7214dc7f18579094a05942c682df20a61bfc37e81c91bd627bc16e83f31efa473a0e4c51b0a7621a446b85370b1a51cca83834b069e0acc8f882891dd253e43868dcf1a1a2cf40e480ed1e02369a123c07f03ae1b14056847b19960e845a386cd0d961244246807f015e11cc9ab8d17048e05945528fe2848f02bc056807f08f6123424886cb0d9a2d1c66583a10d8a4a2c2398f7321b23afc123853b10d2235c47981b320e6333c5938b3c91e7345c9ab8f7303722d2415988f3167a1634287870d216e047c68648f39676065c4794b49834a347c7ff48f3a7322d2485b4473834a3dcc239846d2b1a373c66881b70192035c0d988f3169a2a9416e8559246523ce0d981b707660694ade88f307ea47826aac58d0a21347e7be90329a2f) (ReplayFast.packedGroup 6 0xbf427783e71d361a2474a43eb8ec249dc17d880110860fac7dd841984ea0f9e7198e2f0e2638da1f1c35306920a141a7830d1fd23e9c808901f060213bc4454215a08a1004789412b83d20d3c1a4830d00d608c42f580a10eca1d8c72085cb0462154c2ac83b30a320d3c1a4830d042a04ac1f383e31e1e4174200904087c71d841f182fb06023e9a1f3ceeb1fe210047f6421587660d3c1a4830d07f618ec10a82a72012154c2ac83b30a321d8485382fb07c72a44541871315150a9e3b0878a842b3fa47d390111102408a095c5530ab20ecc28c834f06920c343b08a7d15522ad43909023200e0be47df40fd81fa3bec8248401205903f607e8ef3080a40a207ec3fd08163bda050c7630ec24cfa035c76306921d841a7822100d603f41f1830d01425054095834f06920c342a987610ab2144439c412b87f6011c1a7921707ce17dc720941b24a6133c1768215025640447f886ed1f5904ae90b83e7099e494c9d8834f06920c341fd83530ec20a9c095873909c610649c78657064510663a790051f3a4ad47de412b8c2e4ec43b08419105a221431386af0f1604aa20cc34f05da223c20c8f8326ee4012447cfe9203e4f0c432441980da21f44328fba87cf4ec41a78349061a0f9c1ff8fab1fda403417c84191fda0d4c3b183490ec2229c142903904ea38ca20cc7630ec21d3c39b8739207a16bc2718701256a13447c443e7a7620d3c1a4830d0ec61d848088ff11f5a40a49f585d3105a22141f384e3256a3e3420c86270e9e1cdc82c85af0faf134438044198ec61ad482f928520a90f9e3b0873881430f8c07e806b07f608843b285530ab202849d8851907ce10643eb888f20223fc47d690290e924fac2e987fb105a474444286270d5e1adc82885f10cea11942288f2b00760f1c2598530911f0fec1ff8fab1fda40349f582f909de1d243ff92b50a62212c7c4872509a21b4481e47d7a0ba0ffc82044198aa6156428c941b24a612cc26784192046401c7df8f9f2602427a20cc34f05da4ec41a4830d08323fa47d390111f0a408409d87410fad10669d884191f4a3fc47c1900505fa13bc1678e6688331d2417d84191f7a3dec7d685d1059e1b44457930c88331d249f587ff1096106427786eda0b24c047c6441985f64ad474c8e670e4a1bb47ce43e78aa6156428c93b1069e0d2418683e7083241248088ff11f5a417429682f909d63a5a445c2751c5d219e2fb8414903740943a490a6901311d483547f78ec21e34095842e8a5b1d1c3a99022885f386c72b828f1d49108e39e86ce87c7011c1f1806a8833100c7fa901520de4e2c036874924ee173c35b888e87cf0f9c1ff840320590f9e824840920510f8e1fd90fa8647515c13142a78b9e174493a85db2111085e1538809101a20b44448f350c4e1744802412b8d6a427207ec06b01fa0fec02390fa81fb089407e83970e7a420207ec2251ff2088480b8fb305f20d241a9804700d60fec050904d069e0c3443e87ff103643d414187611ece09cc71b8553039635142c583811c6a03f483e8e330de21d143778e210eee38b49488e2511b503f63b1958b05820c8a050c06b00e60fec7aa406b844a01ac07e80a1209903f6035822510ce03ce9f08ff881430894110806b10ce20b480b8ff901424dd47d940a180d221f417c8865209a085c9c0907880d7219c922882d04420d241a780a1061a01ac301939301e603f403492eb10ca3d5c80f901509a6121c80840fd8ec6154c3b085591f4e3d3407e8fbf08ee3eb4288806d0e7e219430b8fba81fb3ebc17d9343025503ce9c9860301e63e9c7a680fd1f7e0bec986812b84323eb413a84871f7503f690b91431f5903ce30192eb25a6408c90b9143202101ae0508867248a3e9407993b11fe201ac1f340f381423e941108fe9069e0d241868867085e222c42f88b1008e0d4c2a9855901e6186c30c9007050a400417e80fd1fea144c9f140fd80e6108c715827926ce3d4a079c0fd00e60ecc3b2876303d239042e58fed0bea40143a780f3200e0bf4368872509c613ac1fc84231fe903ce3b187610e7e485c27180f281fb1d8c3b085fb0bfe1cdc80340f39fea12d429640a1844210bc44391d1014217ec30183e327610286433882d0ec61d8409580a12726086c9d2826905e603cc07e861b0a1a1cfa07ed245105a21949d282f3043609a49c9855d0ec6154c2a587610ab203f439f86172746481207ec4e307d24e8c7af40f385e6088407993a31ead03ce433882d24ee4e8c7ba40a18256219c92280a107ce3fc2050c2211fd204ac433842f110e47443e2804706920d3c0f492cb061e401c3a483e30c32400435a80a11f0603cc7f6841921f503ce99193ad1fea12cc21185030a61028630c9001076601c435d91ed29fa0fbc0dd80a1012e046407e8f5304f203ca1f1c34f06920884965830f0766011c3b287630a9615640f48e410b963fb42fa8205200a3ca47c186bb0286140c9fc412b8442219c217888723a220b43b2855d0ec60d542a9854b0ec207a400093db02560ecc30d92170a1a4de49278e410e7e024c2fa82f307c63fd47f692e120090f8e9c9821904d222dc7b18f5b25c23dc2095d3db00020884433842f110e4744416812b00da4fa41f187f704ea504623e90548fef086417993a287c70d4c3b183490ec209a414282190c2e)))) (q (q (ReplayFast.packedGroup 6 0x9d43248a4b1cb633c472c8e3126421c5437294be8eeb1d941a9855d06aa154c1a4854b2112414423a924f050a421421180030d6a09d43a08e568dcf03f474d8205105a221440087bb0ff6474402f80f90c061d9437383fb083640a486c8e83006a286c795905108a217c412e867c8dcf49d4373840d21224c52373d2750ec240a481e847520721ad43138741208a41042d2832b0f1d081602f80f901fa088c373840f081a101c3ba8e9b1eb2080c10281fd065a3a7481488651c353a761d8805f106609a40f4864b272621943fb84751d391fde3b2855d06aa154c2a5909720aa108c92787f70e82426a7acc865151639b68148e1b88ea40e2545cf17109301541a98a8a9043173c2e89089116a41623bac865111d1b9e07e87631cca03f407c8e6d0dce386c02f80f91cda2214432939320723d6c24393e120511b9e93a805f10ca4e4c30193a505e63a0c314862b0eea15344108035075220cc14c829704d6017c4328603274a078c86b87b70f76474450d86e7262920863b187612082229c81c4775a12e11f47b846e78ec21bd437786e7104210fc42488db0eea3ab41968e809d371d8c7324e998f6a491499d88989cdb017c43280f9272639047368885111a1eec86c8e990c323a6c74ec47d1ebd3a6e07c805f271a39b274cc5f71e7651749f090549cdb017c4328e410bee01541d880f901fa088c03587650aba1d8c1aa85530a9607a47418e6d0c2e493c84290550c96117c835867d115240dcac590969cdb3a0c02f8865272639042fb87651d32186473680030d7e067274cce410c3a22d48424e838d6e282a736c54d1c821d8c30e847d1ee23996171958a9c5b3fe402f907910ca20043dd90d91e66210c2fb945d22864132712c2e11e2d38861d1873c95230bcc99740f981f203f4111806b1dfe19067fc805f0c82413423a847720f23d9c3048865023e20047a587bb27391906a09930723e503e607e822300d63bfc7fc805f0c8240c4971840b20c611d483c827510ca1ff440087c90f7611dc7b3811f01ee028c79980f924423eca07cc0f9037612e47c98135249919061fd80fd044601ac77f8ff900be17dc720941b240217ec2288641152241342029063099e515c2728f331d3641d4128812121e63d9c0ed847d20f1076e35981da9523506c07e82230a9615644498f1705c60b8428484da8c8339042fb83b101fa088c7fc876506a615741aa85530692152c1a781e91f661904826924f0c320c5c83f828520f20c04847464187f6506c02a822300d63bfc1a987630ec2101483182af0c96133c79982631f263a6c0908f1725660ca4320907f114e41e2545c2af0c96098a449c5f711265174799489386a602cc45a826281fb01ac07e823087bb01d40a190d082570fec9bc92e281fb03f4712806b06920d3c09586330c2618d4308830f07ba0a9c1d2889294fb1c4c853489398e6311c18f8c58883339947418e6d063a3a721eec34f06920c3c0f485eb1ec6154c2ac8a7d28360f747f8905d0832138c28788931d310f7620282a700aa0d4c1a79071116613341ee945b05da098c78b4a7d854e070e10a905e825707a42f58f6301fa389409587650ec639042e58a7d205200d40e183fb0c7a1b3482f41c39fe205d43b1876115161c3439a8737031e0bcc7ac8995125e3c042c581c295173fc482e931910021eec7b24a7d9c4200d42008fbf1c5a0d3c1a4830f0ec22a2c548863b156a2abc38a8a7c95230a9c8044a8b85f62a4454587131ee938b6803860f203618ec71694132135406e31e91ff214e09d4360909a9f7f388420087630ec21cd439b84e305e63dd44af863b1f571e2c8044f75a6b22262710d04507cf1b3415340fd9c423894095806b03d23bfc2f58f631dee0f9c72080fc87cf3bac307806d06a60d243b0834f0c2618441878f0f050a3c1c93b82fb04ea20041f38843261503f67b18ef71dd61d8c3b08f751e1e10c407e8f9f8a0a1cd2218c60f00da1d8c3b0873508621cda7bacef71dd60bec9af83fb0c7a3dae3668f129ec71d943b183b32a893d5e2438f069eab101c030938c9e9b1d942ae83550aa6152c82090290766493a74dc02f00623c6274cc4cd20b13a5630a82309ccf1d049679021099a524a712ce25201a390471090170c660a9c8124e35880e017c9c64e2580d608c40358eef1c4a40442008fe91c6a18447334e359fd238d4733d413203d38d671686c1204938b63b287610d5a09a40614e258eca1d8c0f483b31c42405c2f595449c4301ac30f82309c37017c44687bb0e7d2a0e30185d1115218a480a86b10c96406a463c4cd0e0122de23b8f6a91633fb47f888b51ff922be02f88c6911f4124816906b0c323902445c4751e0d1cfe20692d68547017c1d987650ec61d840f48e410b9617342fa888b111e0a8c39f8501115d0a8e7df909f0e9e0a8a457c7630aa61d842ac87370a25223e44587630ec241fc818907d0e7e00d404285010f6e418c8e88f2c91171d8c3b0888b20fe40c439f840b0a02418a445c7630ec2103c2069041205a140439f46ed880e103481443eb8b9e1ac431343e3a0c6101c77d412b869e0d24186806b0aa6156411880a1025617ec31986110c2a14641f182a7214d0f8e8588349069e0c341f183eb08330d4c1a482850ec23fc482a82fb08310fae1a98349050a1d841f58fa52002) (q (ReplayFast.packedGroup 6 0x189a09cc09907660f7c1fd87650aba0d542a9854b0ec207a42e685cf0c42493c4588139041f40d46e79044827300bc1a4834f2862506c41082e3099a0c3c80a906f02370bec6dc40ff81323bcc1fd802f1e3a17dc1a988b5064502661d987650ec607a409c85cb07ee07a43b18765076604e42e586190bf6154c2a5855d06aa493c08d840d0ba60fec017835306921d8404c8eeb1e1e3c1c1f98477051a3b6c14086b5272636746d3882d0e264f3204cc1e9076600bc1a9834f0ab2011c04c8211259a4dac0a6802b294203fa09cc11b081210341fd80598bea17c42e983a908ee04e402c807900e63b8c7758efb1e063c2c76d860308ea3c1c3248281041e0abc787420f83c61b4418085ad1006087a09cc5af08ee17d42f885d307520ee42ae854b0ab20fe423a8139008e0144026820d1df63c0c7858edb1e0e3b7c26f81b91dae11ac66c85010bfa192425e845501463b8c7878d091cfa2adc03186d10f4a16b209cc5af07f211d423b85f50be2174c1dc83b3005e0d4c2ae8553069207a404d8efb1e063c2c7838cd90a021ac42fe8ee303963c3c3688139085e02c40eb872f04c6083a217c5af08ee33641a48553039617d42a5855903ae06cc26f853882733b6c03186490766125424781351db60ea41a9855d1dae02c401d8455014600ac55e81390f45026e017809a823700bc095811b1dfe0fec962412b83d217ac7b1411b88160ee41fd90630256046c21784fc89ff09d46c944fd9f660abc83f8ff906020d4c1a4847508ee41e41468f6705023062217c2af06920d3c18b411b855e41fc74d907d0da217741d483b9005e01e48fd850326de17ec23b8ff920f23d9c0f1805f050210bc179821f0ff61ff499087c90c9241d40b88f3302364eda217c54b0ab2485426f8530825701f41fd802f06a60d241a79017085e04ac03c850320fe4dbca67847720f23fe41468f6705f60a046c9442fa02e00bc1a4834f1f663fe41868be6885b1b1482f4423a60a3e321dfc05d0e7d081623b8f70833b11dc7ad4101896a3aca07ec765294e19d412e84511dae00ec50d40fb8eca13fc31686af244e067484240f980c24ba2035c4070c023842017c06b01fa03e41028eeb005e3fb420680fb27620efc44391d102010efe3b0939b0d5e3eaa080c20501f201ac775802f1fda103407e8e9b200a1b94259888d0f76040207dc40d01f63fd474d9005055e401c2a68887111a47443dd86e509660402157c7630ec21e3207dc3b3081a1d942ae83550aa6152c0f482af200e493c2f885f51ffa401435b8f2d0e9a03ea157c40d0ba600d43b185ff0e8e228c99188871f06474417086e525c212cc3849004820300d47948f8300a20b840b6816f02863e9402e81b301060484791402f840a03f407c82230eca0d4c2ae83550aa60d242a581e9076217dc720802f1fe2493c30c9007050a400435a88b528ba098c78b82e3065a40142118741085d00be10280fd01f201ac77582af1fea101c1ef8e410bf60d4c1a483bf005e00c47918f8308c21ee480285d1115222149228e0b264a134c27190071f4a185c184828502024caa1dfc20501fa03e40358eeb055e015411187630a9615641df81190242047c7918f5308c24a3443b946b206e562c26d43bf840a03f407c806b1dd60abc7fa840700c239041118763010613f43dd8ffd111a117c454842d200a40dcac542af8bee109ca2b84e51e4646047fe420580d603e4301820501fa0abc442882d27263b6c44782f30fee49144438e9b1e1617443738efb15163bdc1df83fb08123bcc272864a877f3c2c1798a911e1e1b441d98efb23a2078c3b287630a9615640f48a4b1c82172c77984d70be20ea425a8f0326423b2432d83be94970bcc5488f0f06a60d2430c82851e0e292c13a83ef1c892a463b1876128292a2e3b0806d08064c0c44c933b1e1d1b9e07c806b040a03f430182af110a20b49c98edb111e1fdc92286e71e1e4b4c7718a8b1dee01b49858a909c370ffc7944a8b8a06121c525c35306921d841428f0704ea397c3908e52911f086498682751eae3bda3fbc2af110a20b403580fd040a03e474d8f0b0e821d347878efb0dcf1b9c1798309258e3b8a373c7630ec216944538ef7287a3c1a157c06b01fa081407c8761055e3bcc3738e9b1e161d3477d8f132b962a2a373c20500d60abc77985f701f2180c3b286e709fe18b478186af03391b9e102806b055e3bcc07c860307f61fdc31385cf0dcd1fde35b86e789ca3c0a157c06b01fa081407c86030ba60abc78586e72466189c77b86b511151b9e1a38efb0ec61d843a08f0f1e261b9c1ff8ef70f1b186c28087348dcf1d8c3b0939b27221abc783878d0656229a1a3c74d10310abe74d80fc840b03e410282af080e017c92842af840a20b444288010f7603e407e82af068e3a6c93a805f0dce1cfc3bad03d0e9a40b2373c6032426189c207840d0d6a223a372c5d3081a4c521a3c763068e399441043478ec6399430186e5116a139482c904907f60d1a372c64b07f6104c74190508c9717dc1a9854b0ab2506ca2b84db04c63892157c205105a22143fd80f90c0603f411183190a9607a428d8e9b0dce0ec402a85f71c82208454588490c960abc19482e1065a06e43ba86b70c4e1b9423a861720b21d0482e46e58d6e180c0f1835306921d8414284230fee) (ReplayFast.packedGroup 6 0x15a46ee95bb23a249146cb837b070218843728db51a4a014478981372966025a1e0c8590b35083e017942c81130a34001907f01e6418c8188001041e405c04c802f06920d3c7fc80891dfe10d41e08fb3061a510a044c06d006a10c430b907901123d9c97c882d248a21f498688991f660bcc27183dc841f405c81886e3005e152c1a7855905da137c7c982cf097a36b2000c001000603cc83e85f50ec61c0410790752b1600bc9e99031013212cc7c9803f0bb20f1441a880d069e4204153873d0d8a1abc1cb907911223ccca39824b054a09d47fc420f8ec2373c84040018ec200042e985cf041d0006079802f07d2221c44291d1105a49143258001204240f43728f0b07823ef443e90048dcb18047a84001a48a026400086d7a48a450c7f640018bea02643b1870109660f14000939e87d30fa4325d06d027317d409c43e98c0203cc04c802f0ec60fa42fa93d30c521abc1538701096641148128fa1007e0f144188839105a1ef43258f1307823f0443e90088c97018439f43e98132192a079c28d0006026474d80f320fa427c300927507d22214325c6290d5e0a9c85143e9a00a01b430087630ec249141f484e30e6a185c670909681e70a340798e21214d03ce0018099005e1b5c3258ff901e63e4c2e685af086103ce07990308c971abc04c86010dca3fb43258f83097a4eb2325c02f05c24e5432546e59c423a6c04c87610c961b9444c84e30e720bcc373930c8daf0a9c804809900060a9c32586d71d360a9c0368099273e1b96372883c8dcf1fec372d1d10c411b5e8188f9301e73ca407988308c97026401785cd0b5e192a334c435033a0272325c4312011025602382e1012a05ba146c02f051a02642488bea8c63174c04c86c5203e33847f4427f8ec209fa217c30f24850a36153828c8783011c21a92cc851b0a3430580030132420484e90450ba60f04849842f0d6e1894442924508fa4e7c0338f78885f1c340e18e9b10350f062e98099005e1d940b885f10cea529c7a38451049600ec1e188350f86201423e8f78851b10bc35a842f005e0a3474d83c11bc90a36001802f051a3792310d0a3208a386c7d045cd80a24dc2217c003054e42021e0c70d054e206a146c2a7038742043a090a2800710bc249842f0866070c2f583df013200bc2a983490a961d841a7855900061c34287813909ae0a34816906d07823e3ca2790150e8a37a46ed8721061e36e21e0c60b00c21d8425e8f29106249141f48dd90e263752146c42f0866000c0e1855307be1564386850f013200bc2739325107a21048e8885f07820a343a18f2d26c64034a278f88851b00bc0e180030aa60f7c21784330ab21c3428785eb0272139c1e09325107a474404c903d20420a34a2784b71f390f063a58dda851b00d487683c1051a11441fc4003885e10cc0e185eb013200bc2a5855903d204e426b8631006a1734310800320de427c0b88f2d1e8620e409090070f7a435a310c7650ec6184c2e5863f0d92419c31090888c63410430984311fd9173621784330bd600bc3b283530ec6154c1a4876103d2173430987370e6a172c31f95030d861b341848285074a1b5a310c4b513f5173632b842f086615642a585eb0272135c0e1802f20de427c25a86310c22188435985cc8c6318fc36690a68c4318c46e9428d8ab2152c26b855307be143c844903520ce0a340014139805e1d8c9e981388b9b0264017903920d6421484d80350bb24c9441e91d125c23cf484b93d31f31140e7cb93d3211110be217802f0bd60ee404c835306921d8428182851b9237143448d968a0700bc2f583b901320d4c1a486cd050a13f4804442f885e00bc2f583b90a061b3484e4503813200bc1a98349050a2d046cb82991b8910be097842e89fb09d46cb41c38bd6070c1fc86c9091600bc32241c3838617ac1ef802f0aba154c21b8f1b07720674aca8488885f154c1ef802f0bd60ee4677419d86a606720e1c5eb07be00bc2a9854b0ab23bcc7b581c31e16191431f84330c26135c77d850f1e1e0a3625a874309ce3b120e1c5eb005e1d8c9e9943302735014380409987f604e414681c3240202641f3821487f31d9436486748133026414683e387ce417a1dcc6112209070e14683fb005e19141dc945b051a00bc1fd86450272026436681c2877300bc2ae854b07723c74364846a87730d4c3388262851b0a3409c809925c63bfc826840501fe0f8a1cfc6ed1dee0ffc779428d813204e41468ef708060ffc77d80ff1de50a3604c840d080e103c81480ff20910676099826282730fec017926681ff00bc4248f1c81330fec04c80ff005e4b1204cc099025604e4818812b005e224c78e413981320fec2078139033a00bc1468f1d1c820e7c3a487411cce3a6c424906c873f154c1d981e90a961d942ae83550bee493c0178f1d109241ba146c7630ec240b410f878d2081087e3a48741201a3a6c81e419d87660f7c01787650aba0d542a9854b069e07a40ce8f1d0bee50c472092012836092c92782c10bf6186422884b3051a087c835909b10ce133417690970da21bec45588870c4e1abc1cf909c843f39042fd821f240211440178f1d0496221c4428895105a3d141dc83f78c921ac433443b9916a22da146c8b12002192435893fb07d506767f6860308ea40e410f8885105a3d140ce421f8d6a))) (q (ReplayFast.packedGroup 6 0x185c20980890bf617dc04c812b01f203ec9ec80f320d903e6442882d01f23fc42d3905481f3000472085fb013203e2095cf0b1dee3c1c775874f00da233207fc001013e104c214802f011203fc0358bf681ff154c2ac850f20fa418c826907f0ea2139c64b409f805e00042fb8f1d06a6026e2728322811303fc000406ba59e14b4837405b86d6467c4d140598da24c0c93d86fa80771ed48718e988003000401d865700b2016c035904d01123bfa035c02f0bd604ac77b84371e360ee40ce806b20a9016e02c800100b6413400083e280b704ac02c80990c810166000805b1cda016c04d803b0d6e000404c802f0a96156402c809f1dee4154808820f20921d4c316888723a220bc7c693d320b2135c25a842d1ba5016602c809f8112222a02cce9b0076173c00080991dee416402c91d1110e083c824874d2762189204dc05b0002026c82a842d054e417a04dc05b00760264017809b1d3611d484b809f0d5e09fc84e409f806a0ea42e787612002078c301805f1416202c443888520d64744416841b055e43b450d93a51b8e372484d86ef0cb61c6a04dc05b0076173c04d84750836187c04c802f06920d3c80f809f23f60c347dd90011b6a0bf4151409f8c364004457909a81370ecc02d803b01321d943b181e9013e17ec30185cb0bea1adc09c91d102e218b444687bb01363fd20b8c0f3202a1d3c32541398132221c41f40f38e9a1d4c810409f8076173c04c809f23a2221c9c1409f8076173c04c86b70c5222343dd88090137026401a8f2d105e3d9444e8205005e4f4c7c1406b808e1a04017855d0aa645f4244405b80d6016c044c04700e6107c04d405b8bfa00ec35885cf0132016c7798629110a20b47f682751065016e01d80990b9e22449c888851136016c04482751e4502262fe803b0d623c9202dc0992722221444d85fd00761ac4324805b0d2209d4775405b805e026401d86b1272200d4035888d0f76016c044811f110a226c2fe86490d2211dc13a8f5281132d142488b4080b7046409490d70106016c7a9406b80761a042e78001013240a44488f2b2722221c442888d23a21eec0358ef721da12cc04c83bf1f5a022482c8f29084502263b185f50e0101ae00090290076173c04c802f026601ac7709049011220bc9e98f8c811340a482c8f2909c23e32035c06f2655016600090290076195c04c802f0a96156404f90591e523e3404482e109ae19a485a403b800201648149051005e05c4795803b01e6413409c905501324e4444391d11436114403586cb20bd04e63b086bf0f16417a079c02f02e23cac2f880990eca0fe43648451294e092c0798ef71fe2048402f90d70f6e1ed43e0882d100a2194a088f5e81e700bc21b864480b3026401787650ec607a41d9812b00b240c483a81710be23ccc2e5803b1ff217ec30c907904ea04e40798efe8273048402f943e80b311d402c40fda5c246f41a340f3883e4b1202cc13901fa0264017876500b242140b894a722a603cc79d8f07092e126c0908b4080b302640179391110e22348e887bb043e016401a803b1e061fbc79b4059843e0264017828d042216bc2fa908925c2419c20d91fb00b20efc7db428d8132011c0268f0328423cda10fc099005e531c079802d149904e60008099005e0d4c1a481e9206a40e42f88f4d1fda0a1410f8275119a365c02f841f1de503f61d980990eca15741aa85530a9607a407e8a0f272217c4927883f21363a6c2a6909681fb221441680fd20024e4c23b8f6e81fb221c8e885d3013200bc2fe86b50272371420d841f051a17c403580fd08a200d41e1428d805e419c781882f1016140a09cc885105a00bc1a98349050a04e436582631ffa1fbc13a88331e0504e604c802f201209d44198d97083e3c4a079c7651a350256092937a80d71d94a0b400386fe15a4add40018002146c09c80950c02000428d809924ea000c3ba862b0dae2212001c0010a3615642a584d7012a180400183df013200bc441806b01e6370421d804701120a34454874d110e221499191d1248a4b84269803b1ef63c6409993f0851b18043b08f9d275a1abc3c590a281e712d425b8f0b01123e72035c0950002220c300809901e612d48108f0b0ea601ac40c8fbd110a491426940f3812a000428d85590a96135c00183df013200bc6e0843b00d6180428d83df0aa615642888dd109d23e9c3a991c91eb90256000851b00060f7c04c802f0aa6152c2ac9031012a135c83e84b51b8210ec03585111f6613a46e840958002146c09c4089805e173417080950be2067485a406b808e00bc09b93f0800302640798001011201ac81690150e9e174430093d9110e22148e8882d248a386c3728f8f1df63fd403693eb043a22647d782f309c61aea035c089000203cc04c83dd086a01ac78990250c024f6444292450dca4112035c3dd086a000404480f3051a026401785d10c021d843c5873d0d5e125c1cb8629110a0a943a7806b1ddd0a963008629111220343b08de31b9a37a46f385690b0621cc6ee82a487bb022414680990ec20f7475b8ebb1d7218042b485830b3221a443588d722fe1ddc3b9833706fe1db435886492412177a1eec761000202241ee80f30e9e1e2c318900c87bb022400080f3204a1d3c82285d10c021b8c1468099005e1d841a7862b1b8e37246e18887110a) (q (ReplayFast.packedGroup 6 0x1aee294896c8c8319044cc4669892a0ecc00f83b5004a164c34d848909223b642468a93152a08642b3851b0cd2045c4e4870b0b0a02bc2cc8a9b153e2974a30886a8cd3164c34d8ed909222a4c10c851b091a2a542b38b5d015e2a6c54f8a5d0cc30eec430465b8c76025a329c5690ace2b1a325c1a50af64662320c0f913c518c62b58567135918b68e083a48c5703448d146258ec24d3a310c56f0dea465a30cd53110ae13022fdc761117517de29c8218885b0ed41d88671085917d634e82888bbf4624a8c45ddaa32462479345d18af6034c0dc45cf81a2466a296c3750a59169e1d883b72b0d166e193940c8a5b0d64aa4954c89d31e4c13e4305855a0c7438b830489a706d488344bd9212291414a8a9685db0acc19382ec897726b44dc89a1077652c2242c2b3064e0e0c1864473a39a14ea0fdc1fb233206941d3c92906ab03e44c641fb86aa1214259853309c600041a78485096600a400b83b1208a12f47d0816f05d611cc1aa85dd0766417c26983fb09762bec37584e9214e182c0fd883d09c907ee1d8904500023f9c02081e10b8616d41d391d123fa4c8479c81fb0cba1144125867d212513a63b085bd0b8e1cdc1948a02897700041a784b30052005c1d89045097a3e840b782eb0976146c3b085bd0b8e1bbc5788aff09d21c3439b8327153e140e1ba95ba89d31d8457f8001069e0bac8538715151a0ca450344d389962ac43778aae890b0d541d890450bba121426984e907f6132a274c4e3076241140008fe70766417c0178831248a139644c900889a72b543b08adb0b7a171c567873514f912161d8904500023f9c02085dd069e0edc26f84d305820bac0b2848507f600bc41c87a703f112161ee83b320be0ec4822801f002e0ffc10a84852101134e26984e50a5e132c52f44e58ec229d453785bd0b8e1cd453e8a6689a700047f383b1208a17741d9905f09a60fec0178831248a450c80444d389962ac43788aae89970ecc82f83b1003e005c9ee821488e700047f38029002e0b04168816f1f410d561d89045076e135c1aa907088b30ed41db90a121461582216c57b01ba11aa209c56908262a9c211c86b083745fc798441395522cecac94225896e4422109c22504250fe607c89bc87d32b34a588a3487c700047ed9075210a4e8479b43df826a00121eecab101f226a21e2c3c5157e199c51443c58cbe198450e42e791d603e448f42a5870a496207ac7c501e9086610c813705490b8e1c79540854b005c1fd801f012e08661d883b304320a9417382e28777132c46943b98052005c1d883b7077205ba171c5b507620ecc10c82e305490b9e36690ea854b2d0c202840f0816452210cc2a507761b3410c82e687770ec41d990ea84330ecc1d8821907fa100c85f43b989ae15e40b442e787660ec417342e38b7a3402152c5b50b7a0fec15283b10766430c31e90c8854b16d42de83fb07660b8c1fe840905490d5625a896c868f0ecc1db942285c70ec42da85bd07f642f41d990bb080618f485f4219a176102486242118b0a0de466a41dba3ce14ea095c649211903e607c897481f711cc78640f981f203ec00b81ad004a076c070821107f6127c09582e312ce08441b5821911ea21ac29d852b12310b8e10883b30fb61f8c43588d50a76268c204852b07fa2b0c22a90dd0d9a437a095c2110aea04ac435853b0b3e14ac2a08ac31232083e10793aa840b007c00b809683b712540ed8495026e03e417180fb92da15dc10280fb0a360c8e435853a85c70844171886b0432259a171c3fb0b7a16d41d9853b0812102c1fe82a58c7a4312151c1e503ce1f320edc97d091e076c4b340f9842203e4293853b10d645fc1b5940f130905c61be91b8825723a43ed93ab12cd03e607c955b0b8616f42da85c702e229ac09a848f02561254574428d8aea115c4d1412b802e00a4012801f1572170c2de85b50b8e0ec4357865f0cea27f486d922d017a289207cd55b04220eec09580f910d614ec0b8848f157508161d883b723ba03fc102427f8e62064a108c21112ce087e245895e84331f6c8bf8a4108aa268a108c95f0922124c4be952911d1083e05b8458840b15dca8f41e3891624120edc36b0aea492c7d1865f0a82115a0cec375073505c648880a714d504e64b68529130904ae3ed917f25a212f49dc40ff8dc6053c88f40fb87620edc3ed917f25a24ee40a786e309bd03e625a84b7223d03ce17d82750431026e2ea86288133017443f408986d219842b4876c80b309440ed403b88be17b436586750cf6194c78440318c9e554433a402f80820f12000c02f000217dc78e83530136000402c80f3006200bca1882e327a602642158429082600ec0008429085603cc01880990ec202243a9878b0d8a03e2079c02f17ed00ee3b08f85202e3bbc808852d1fd200ec7a7409fa04a02263a99080806300bc0008f1d013e00bc02c93d301123e3c0008e410bf60264900842b08263bec824803100c24bf204fc35308c247ba02cc02f0002022402c85f70b9a152c2ac84db00aa483a02cc00100b201542fb920e80b302240008e41005e50c41608055013212cc04f842b0852104c0798eef202e405481090110e9a174403080592046185c80f8fe91c6a2a0a079c0011c8203fc30b809f085210ac04c80f301f338b477f40f38002027c2158e4101fe) (ReplayFast.packedGroup 6 0x10cc09785370c861bcc8a68285117d174e29886cd212514c61d8903507664144014907507fe0f8a00bc017004a04a407144d38b8616d433e80f9054e424a265c5530052414a25dc7a90ed911e60308ed488b346aca5841fb83f61162014c02912e90fe6000825e87d327e4503866713d50f760b781b887731f5c174434788262652014c02908260d1c1ee8aa10d3e125452b829512450d1e1dc834700521b1432984130d02166c4ca85831eda167c19b838106f621ac4e28a810fb607440e788fd11ea269a1eec681068e00a43298f6d06fe1a7c4a043b980520d1c20986810772259c4ca85671ac50ee6014834708261a04329898d12ae26542c183b90f46073c36b43b992920d941d888db11be45fc4288f310ed616644b686e30a360ee426e43c589222ad21dbc37b1ed90d1e2468028836b43040da90c683c7174c020941c836b0ffc86741958dd6166207cc3c515ea28c43318ac681334f843f6808680530e9c0f181cf03a6026407c83a70ec2164c3258975034a46642bc85b50b8e1c0432986ab03c6146c1d98029003e0edc1ee877b07d214640c98175032a14ec435917f036a294c4f1891f01da06f20dac347281e3cc40da833705da565c4e043e98af214ca1eec1a50ec246642bc89750712146c3c1870d0a66138c282898d0af206542da85c70e020ecc29d886d036a1eac1a386ef0eaa1d5c8af9109225e444430092b4832b06544e943479232293c0b889de83c70e9c3ca81e303ba069407c87610b2646642bc8099092614e20f1c0f901321b946818579072a54fa07cc63108f202640f180f907f6127c32589750a361a041d983b5076e14ec43488d707f2160c6be877906da0dec32081a72aae440c298818f0dae2a3207cc1e30c6211e407c849f0c960f7207cc1e30b8616f423c86ad01321a0424583e9091625d428d85c30b6a14ec434886b11ae45fc33a80f9034a073c8cc8347036e468a07cc3f901f2160c3bc89b3135a26e419b8fa287d3078c4ba84790b7a170c35680990a361a0429d886910d6235c8bf89750ca6170c2da867509a61aec0d29199036e468c1f483c50b061de419b876c83c725d431884790b86026434085b506a6000425d87910e82134c0f186530cea1d4a25dc97507660ec425d83e7099618961fd82050ca9132e4ba84bb07ce0e8c265849f03c60f72265c001086a122c119862501f2267225dc51b0b8616d4265874107ba122c33a80f904fe12ea3a0c3b320be0ec41fd82050429132e312848b0996078a312c5c30b6a19d43124655873e4b8a318c5c30b7a11f423c86ad01321a04247849312ea146c2e185b5026a18c40e8853b0cea468c1a3463192ea194c28d89750a7621ac8bf863115ee2a84566874115fd18c628d89750a7621a41d983b51eda0dec6be8375139229e4709853689a70f7424981de896f0d9c12881b081f303e431883f915622b1c2c18f6d0926167c19b891f1f9221aa04cc099074d12d629d859f0a5216144ef43f987f22bfa04cc97504321a0404c847903c6194c25a81cf125e19544ca44b5834a026423c8773233215e44ba86810432170c0f186530b6a19d41d887910d76255c1af84b5078a45a42699155096e2b6c2c18796896b25d404c84790432170c2de86ad03c606943b99199036e16d433a91a2844b12d4112477392ea026423c86810432170c0f186530b6a19d41a980010c4a1e443a9d0930d7609841e246bb953e358c57f46258ca6073c13f83470b3e12f62c1858513cd0d1e434886b11ae45fc4df94cd07d22bfa13fc00106a609820f1c48b0c962aac5588ab506a600042c191cf142e037412f40998132074c0e789750ec206942da83b30052007c2e383b708f21aac8cc864b0c4a15e438087930b0a167c434917b032a078c13f834683c7127c4ba8219097a1dcc0f1891f08a6243225ec5c30b6a19d44ba86bb097a2bcc5708453157d1aee57290f914a512f64ba8171149e1d4c3ba4195948a1dfc484409992ea1d840d282190b6a171c1d8879508f21aac8cc8579036a255c3808099032a453c86584bc832b065435d82a115e51dfe0b88ad8832b1dcc2948908813306943b0879508f246640db857908fa25d410c8119026e07343b986bb0ec208642e185b5076243dc8a790cd21ce37c48b480990c9619d204cc3b1229e00d41d99159043200a400f858f0efe06548b8809922191e8e49794cd13291e4e2e185b50cea25d44ed89df139e278c4e9865f0ee91e362bc951e8eeb14a48b24773955e124c48c427f84fe1442373c5f70dcd1d4e521865f14a51d061af8fa28e7f040c0ef40d3876a0ec4069857b08d6195c3cb473d84321b9e249895e8daf03e44944669834a4252312c5630c6206948cc44138dae1d8420985930c95104e32986d7034a1d8445d84130dcd17de1fd85f688271b5c0d287610826164c2489199155e15e42fb44138dae06941d983b5076e19a42cb86250af21a6c2448491015e071429c82190a222ac42098a5e8cd319a439e45f5872617d2334c66907660ed42c9869b091203ac8e9473d8cd20ecc00f83b5004a278c2c9869b0912125424880af022e272c4e093850a561c6e19086f10e1a3df2373c5451cf20ecc00f83b5004a1b9a384d23107351bb605791748dd7567443546e78d36122424a8b5d022d1b960d386248daf19a41cb849503bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfa41dc80a1214d0ee6812849d07d2027c000834f07720bac73482fb2011027e812809f0142429c3a2874b21460ee4838409fa04a00043b18761069e420404f874f103641c485187370c8e16bc21743e985e640940008fe701e63c4c01983490ec20d3c804830f061a4de482f930d0ff620048fe87bb289636ec8519071085a14140fc93610baa42021e1ca9120bd03ce81283530aa60d241a7855901e601bc03980711ef20a0c804905f1f820c3413982f907d2429c28c84ef1c5d03ce81280f30786127422e876306921d841a7830f061a184c7cf43b980021d8c1a783b8893b00047f3876305820b343ee90a288bb0f0c07980010ec60d3c22e83b98bce0ee43ee445d8142429c8128001069e428c17590090e8a0bec73443c3a04a03cc21683c2885f4a8426882e8885b00047f382c1059a0b2c851910b1f410f0e84080f3085e485c82f860100023f9c2ea842d24a6411402083ff03f21fd48fe8837110e00bc1e1862911b212cc22886af0abe424a216d08101e610bc90b905f0c024094851874f085910be840881b214e00048128349069e4024115830f023510b60008fe70baa10b48fe88870c4e48cc35b90450bb6424a216c0011fce51b491e8f471f4204cc9ae40f3a01241c481280f31f8210b482f887d0cf21fec8fe8412885b0d241a7830d15223f048388001204a154c2ac90a70a2613ac912822b1add03ce8388001204a0d241a780f30ffe212c2169379214e0c3c3a5860d05f610bc1158db8885f005c3b28763244a185427187250da2428c2f38a890b9510b6812907101e6200442187fb23fa417c8a1841380023f9c20183fd21024114a2d85db1e8e07dc84943e980021d8c3b08d93267e08aa079c0f320be183c9868f350ebe0bcc13493a31ef103ce9bc90a70c1a03cc3af909d090e3de21f1c045247d0f161a4834f0e1a10ba1dad045212600047f383530aba152c7a3826508d6094c70443b38372136426d804f0be611741ec43b1847a34ec1c58357253600e403a865705ce09821d3c38922d90566126815886ab2fa45fb832117c90d1eae48c6085cf005c2518004833b0dccacb4139863254e2094c35d2249009638994aa802f25d41aa8929002e146c012878d0271009600b851b004a04e40b285a6804b16d42e38702802f005c4ab8129068e0094150897c8253261476e898c804b009447441178b220772069c1030722477a012c02512e900a62498536804b00a43738017004a07643b085930cd100a62ca8028804b009428d873c804b005c247865312ae1254012897d132a034c4c64025892a12f400b81d913c600944ed402980520ecc1da81050911034e1b9835f1a1a1acc8ae402586be492c0698966803f0d740ce4017874e074c1d88017039e0b9a00bc3b105ce007c1d888ef0252245400b8975034a15ec2fd89230702247c2b48d8523c223e200fc3b111de007c01283e3078a045a1f1c975076224142b38129122a005c01483b3076a4a2c24488f90b260df48f0892287630e9c0e783b1078b00a44fa8016876304a401485c30b7a16d41d983b50b8e4ae42448593076100d61c18034876325f44ca892f263a250210fc327243908662c1879e83f70dfc8f041e38a5253ca095c0d104bd04a61d389750826265400b89750256073c0f18413097a167c43488d722f604a411e8385005247544ef935b2ace2712094c9750052170c2de85b507660ed42e392b9091212442c68537043204a4557948529222aa20f1c01712ea194c2168b468257074c1d34017802e0e9a01ac327288d005e4ba8035002e43842fb81cf03c621ac8bf8491142e2ac4557944d154d00d60e981cf002e17dc4ba90e103c621ac8bf80351462285c50f8a2d0dde04ac924403592ea005c870803503c7167c25a858513a500d6435917f006a247c14f8af4806b02241b48ad1281e2bca00bc1fb034a005c2bc919903c625d4329857f0b3e21ac8bf84910b1a00d429b8218840b1c4c85641fb834a005c2bc91990916163429b8219043d078e4ba857f127225f48e7898c8253104c1e240f9a45652da01fc8610a461ea201aca17154652c455840178aa600a41d983b509121d840f18035043225d400b848b142e2ac401f8ab4802f078c2e185b50cee04a401a82190052005c07c83e283c71244246803504322ac450b84cb0252170c2da867d002e2a8c33385308257122c07c41298b8616d409486770ec21e2c2a983490a9600a42da85c7213a07ec84983a50e061acc19689fe8253124401a821900021d8450b8ab1156a04a436686c91fce093c849412992ea00fe2c191cf155500d62a9854b0b7a132c01a843307ce18c4a2981fa806b08142e185b5006a123433b4035840a1144265854b07660ed41d8846b02520fa43128451000200a41d8803520723f2c81886b1049e28a424b8a16806b000401483b3007e00d482a8fcf0d6217f40f1403f8bb2000483c8fd70d663ce4127812a806b007c30085d90d6e078ca0e8001006a00fc77395771efd0fa6000802907660ec482890851fb640d483a86b50c0e01042f083ff2839081626584d30b8616d433e80170ba618c424e864107d210d410243e9800208cc1f4464189a600a42e185b50cfa132c31883a30d9d12761d983b1025a127432a8aa3142e199c558463186a6154c1a48761005216f42da83b30d9a) (ReplayFast.packedGroup 6 0x100c0008fe70baa3382020c02f20be00f48389009080600047f385d500da010485388a325ce4c0a020c4030c2e10c201ec02f20be18040008fe70baa187c1a987630ec20104804805d1e2601941ff904524a6176c851909304c21adc1278069114e0bcc98687fb105a47f4442803d03ea189c7d086f10dea133c70b406980023f9c849824f06a609848048349213a0a1436782751be50196020900900023f9c2ea802f20be10c430b8ce1213901760209009005e417c30080011fce00cc20384310b5e185c84e805d284a382a02ec0011fce1d9441e884323fa223443d809b04961abc358867721250106017905f00823c4c20380011fce00cc85386010baa187c1d581e10ec240247aa92a70136070c03286af05e601749868f7521261fec40187130e1e47f42d68ebd0cba21ea032c02f20be101c0008fe7006618042ea876100ca01e438b80691c16491c92040799eea1c4c74840698496187c0e1840700023f9c01986010baa0eac0f087170e22382c41e884323fa4c8444681f90cba026c16090930d5e3802032c7611d7a1c54747405d80023f9c3b287630bda52a4380824b096613347a090448083429c020802f20be402403880011fce0174032904526963d1ca1a916680cb01c40008fe70baa187c92990a3038615343fc8887028647f401e8fa080bb4024038802f20be180430f80011fce0ffc822804924a6176c9a5923f0386424c7a38119025a094c35b8f7904e6085a020d0a7005e417c0008fe706a6154c1a4834f0ab23f0428c84ef20120c5c440830107fe41142ed82612126093c702402f802e01a485387650ec60d241a7806520e200bc02090810c2a4afc2f48fc10b96402418b8301129901060329071005e00047f385d500823e8401e91fd110e1fc444b8069214e11d484e807908c201747a340798bfe00047f385d50c3e1d9450681c30c4e0fac35793ef212501760008fe70baa114422f909304a60fda020c0011fce1754017806520e2105426785ef245e424c22880411e8e094c0fb87f1112e0fdc0794041805e019483884cf211500f60008fe7007a1d8c0fc84d505824a74851402f80ca41c403490a7208a021403c8f1300ba420401785091f8100be1df80011fce178402087b70f7647448fe888d005e07e42a684b3058219fc851405d80023f9c30a92bf08ee3f042108f7900ba424c08f824f1da901e60428079210201cc0008fe708ea4d2c84e93a11e8d021682280011fce0214840840d1e2601cc23a909d26963d1c80486b504ea021c23b8f78810f04740ac408580023f9c82285e10082019483883530c2a4afc7e080791e2611dc2108f792126098408f80870fea1eec41b84b91f4214e425983c708a211547a381b3026a039203cc615208a027c0008fe70a960d3c2ac8073044e4dac9648fa105de428c26f841c80cb01a4853855306920d3c2ac851b00ca411403c8fc10a2613ac804831706023a2c204840b21021094789407980ca411403490a7013e01e404290812012183407e840b1e26089c23b934d1ef250647a340fd802e01a48538065010a420430a87650ec60874822851b0a9615642f390a309ae1d0c080408580023f9c82285e10082027c3b185ff0e8e102407e93231032428c7d0888705ca050c8e887cf005e012c2598dbd0769019603480650c2a42040428125081e3c4c02490fa824b01a40328615010a01e40008fe72102175480490a71146066c44388851e2647f44168124810b429c84087472012146c2a98349069e15647e08513062e13ac1808e9680cb01a485380011fce021484085d500ca228c442882d044a3f049699008844b01a48538085210200047f385d500ca228c442882d110e47f403c81251e2640240cdc0011fce429c84085d51146221c8fe803303f20b0444687bb110a20b42ff809f00be3d3c9d28fa105e6014c38291ed039e0cba092c07900023f9c0249009012e4e4ca368f79024a3d1a032c069214e021484087470bfe103c78984750bb611dc84e90931ef20fac4429009105a0a04032821a810b005c3b287630bd2569c246931680d301a484080a1010a066a10ec95b0b95066e04f876317d60ca43ee90a318ea469c639408580d2420415790710c3602143b2876300e6155478985e908164112042c01700d2420415790710c361d943b180851e26102c82285e903361234ad34085813e01a484082af20e2186c0008fe70a960d3c2ac8227263e4b249b5904509ae428c7d082ef044a0f6a034d3791f820abc83880851e2640243018069043a102482284750bb611dc84e90931ef219243588281114908769bc8fc1201201a40008fe70baa0c5410e82f315210c560008fe7013e02147899009062a138c2ea93791f820abc838874d1522428c17992c725621fec7d091d128b20b94822867f096600ba042d3791f820abc83880011fce00cc02e840f010a1ed44168a9120120bcca2240f388ea427204fc0f31e260fa404f832521020ee41e1800110763f9a1dcd0a7064a0fa4079809f204a0004804822f02350c961f4809f204a00047f380f31e2610b485383b921460b341929008877310b485380f31e260ee483880011fce00cc2f3842f1ec6417c1e59008885f10b485380f31e2640941dc907107d2027c0008fe720120bec1928a7b0596102c7d09459208910b61f480a08773)) (q (ReplayFast.packedGroup 6 0x8cc6c58d8f1b06361c68e8583296e558443443b5807a0e7e6c58d8d1b064cf4664432580021d8c04f86c1045627a218ac35304fe1af41424309870a0e943b084950f150bee00c800f01c102de2b980b7164d0be6290853a85eb3cc4168d1cb296d0b3e355928a83f316040fc42cd895a061c28942b78e5a1c9c02042b188ea1452157c5850391094e2c185650f523cc2112c3ed1aa9087611e80c9021a532210dc58f0f01085e3ed917f25a2464c3b542158de20c847be42138ade055c30c41838d4e1a84020413f827e0bd415887d1030507e62b2859c801b4b440068a40802f005c89f41f7802e0ada0fac0171a6107ce00b902683c3005c4f741d5802e1cba0e1c0171afd066e00b908682b3005ca514153802e11a2099c0170d4904b600b8692824b005c7fd411b802e44e2084c01720c9040600b810881e7005c7ee40e5802e52b204fc0170d29026e00b94fc80d3005c8f2405f802e528202cc01724f1010600b85ca8057005c015403b808e084a017c34f0ec20d24034803b00b2026c01780e500be187c000822b27ca01041cf409ba6f20c342d2405980d2000402f861f01ca00bc115805924ce3bac20384771fe10166034800100be187c072802f04560d3c1a4830f24ce026c02c8eef080e11dc808409b80d2000402f861f0456499c0728f0f080e11dc82e40598002187c1158749023500be01d805f0c3e01a4017800106a60d241158283054e026c04f80591ea609e43629000813f1c34034803b0a3600043b0834f1b4e36946d1809f01e60bac6c886f10201027e034805f1b4a1d846d3870d01ca00ec28d809f0e9e04066cf80fd8ad2160cadd859d066e570a04fd00d081a499c777409b854e0d4c1a482830002187c115851b0ec20d3c187809b00b2367c6d38da51b46364c2b494f280b31b1402c409b86a60d2414180010c3e08ac28d87611fd2401c7a987491b46379c6f48de306fe09e42b48d0c813315a42c184ba810b012c951405d86fe15a48f04041808200bc01d851b00d200043b0834f054e017436582eb010a01e46d88db31af636bc01e858308c221cc6d54085899e14e201dc05f0c3e01a4017800106a60d3c04f822f01ca026404d808502023b9c77d8f0b08123bcc2f994590076515c1748edf1e063b5c13280fc820300041a9855d0aa6152c1a78559081e10347e9906d205a17cca2c803b28ae0ba47c7906704ca385407ec2cb04a635ea04dd015081e3bba04cceeb081e3fd2042c001069e1b8c175861f045e0d2404c8ee71df60b3420180851dee4de41868ee305f236a204cc001069e1b8c175840f080e3f4c82480330136512c04c87ed26f220b49f58fae81e75164174929e81cb01a402f861f0002027c97b40a18f6255b204fc0690002017c30f822b24cd026e80a82cd20d902661a78349061e40547fa841720dd02167878eef06920d3c775830f082d02063b285e50ce901e600080791f8e3f841678f7e80f3495c16682d11f0901b62f2806480bf017c1f3802e80cb1b1c33b405f80d200bc000822b24ce00047eb90171dfe00cc032907d28961fb44168eff202e1d943b08ff900be49dc432907f20f201b430b904d1e6a1b1413486ac80cb01e40008233209a020480b835306923fe41e2907f0862185c032907880f30d241a7807900da0c3a03cd01700da3fe483f82fb00f1020677f904d0caa101402e906280f30004119835306920a9c3629079050a13fa036c76306921d841a793790c360c3439b40699c4200ba02ec7630be6231a02cc55d0aa6152c2ac8273285d00f60008059007a3f6a02cc24f049a3cda020c00106a6097c998827e807b094478f402f808200f4840802f20be027c2a987610ab20174034805920e21014789822702a637a4257850f0a4a3b3202cc09f005e417c01e9081008201a40008fe706a61d8402c822720123c4c307945b1e8e097c090824d28322d540978f7880b300f4840809f005e417c02080690bd2154c3b085592796429c80480591f8214642778dde80d300047f383530ec2411410a83fd044e41c404082612126093c6c7405d808200f4840802f20be027c0008fe70aa6156402e806d0c260284034900905e60c24307930d0a221fec04291fd279607542f2821521264abc0fb81331e8d01b602e8041007a4204017905f013e154c2ac90a70c1601e428785192012021402c8215026e4aba02cc06d03aa4ebc3088f13213a0204a2d90931e8e048402c4085805e417c0368041007a420404f80011fce089c7898215006617a445994571f423d1c126808521a61fb2042c0011fce1d8c26a81f321460b043814079a14e0174020802f20be402403c8ddb0e2a4c343fd91fd0a6e41c420284131e2501e601e9081005e417c04f80011fce0d4c1a782271e26085420285e920e24da429a945721463e841778f4704be0b441268dfe80bb00f484084e300d2017485340698ec61d84309873480bb00bc82f84e309ce14dc8384041a012005c017905f007a420402087650ec61d8402e909d0c2201a42e58ab309c61d8c3b0873514fa2ab2034c0011fce17a42f290450132424a032c28509f90176017941320bd0106017905f008242742728845100650f48044041807a4204017905f0c221d943b090090c1e01b444c88451006086c13486c30d5900f6804802f20be010484e803d20e2) (q (ReplayFast.packedGroup 6 0x1a7c08a867501ba057a049c953007b24d42e285b703d607a412683190732024c4928deb04be195c06e867507ce262401e88c922f6235c4c8839f05d624aa126c24d012706b404983b1872e077a126c5c50b6e07ac0f489251bd6097c06e8675076a17142db89251bd607ac0f4825f01ba19d41f38657072224ac205835f1311024e0f581e9025624940f4835d01260934a8c8829067e2622126c35d03d207ac20489e1078a270c1c593ce812724c418c95b1012600bc18c81ed07620932234c39306ad1186093825e88175464205882915922bf48bf85712af90bae0f591e8807b07b40f487692afa1b8c2b882eb0079102e205951887973c145cb40058796001222ec385079510c62ab847f0a1d10be03f80a6885b0d8c47a442586ea0dc452a42758c4609d2210c1ed03d20ba220ed3a91fd51056194921c81ff07b40f482eb01fe0ba2126c98106320c7c12689f2881f12041f6802e8817209c202d17b11ae0e7a1ffc31b07fb0d7c7ea876a87ef15a41e1c35f0642177c43042e58ad2410c0cfd1cb1bf905a62919596804f009c0b485b70b921c0a013c00512a610141268169033e0b942e88329039a1b8c18c8015003a009c01194af0786275c5118aef0bba2ae21e1c40b073620a48bf90431311067e0cf8414873f2e5c9bf94cc833f00144a98405081224d4147893c82d325c41cf83ff02d207344724169873e069c1268005002a009c1e1832f02d20e341fe91a50f1e067c49a43c3873e00140ef840913020fdc126831906520f0c34781a70736209c414882b11ae45fc428841d133e26944db840f269252c42b489bb135637f43b087071361107649a839b10521f6c20e805b131110762b584b6882f45fca69440b86e60dbc4e1439f87ee093418c893506b624ac4c083732a3220a48bf841512e226242b4946924be25a4205839e882b00140ec44138ad21672207c9af28d226da205c1ed03d20594177440983d60e441f4440587fe2392201c02f0e0d0ffe1fb829b12690ff63b0839523490fde002895287cf0e4c1dac1eb1de1093612695b12ab210dc4ad42758736230c3ac424dab62005400e83fb27b901b62c28369249500160028389132201b4126832d126109360f4800500da07b4174814f05d61b8c126838706da16dc2e4870102ca24ac2c5827515f2447c4da42758e2a1ddc46d917f131224d44928369230d09360028383129901b60028387125601b40028389132101b6002824d000a0e0c13a894d06da25143ae81a300d909d62c5800506da236c3f381c101d60db43bc83a1026109361c2893c826309e413a90ee80db0ab4abc893480cb14aca79403d87ee2982002c00502620ed42db85c5002a008c017806501be00f433b84972b490196032839f026201942db85c9000a1c0c2e281e91fc2428c126824f07463cfc84481b300da01e4aac89f0876b001403281d3004e00540b48131076a067e2db85c90e06152c2ac801503d2008c7f390a3049a093c1f38f472126067c26f43b5804e00540e981690b6e172438183a300f22512098c0650b6e17240028703076a27a45158a2f0ec228cc851802f1426288c3c585690b0618ec430955911920cac46b935b142901ae2c191ce80cb01ac00285c50b6e07b40f483fd065a56c41d282eb05d24d5403286e3029e0594098803d145e447c4cf43fd80d616fc2db863f07fa1b341d243fd800a0c9c1fe8a0080d700141ff8403064e01aa201ca0503da07a417582e926aa1b8c0a78165223e266a1ffc32d2ab101ae5008761141216fc2e481ed03d21cdc4f9871507fa41fc17582e926aa134403543fd93e617243b085bf0e6e282438a83a3214d0fae215843509b9001600283ea87ef1bc4560400583d600740f68357034a0014098c015004604c406f43eb87ee0fac2db81eb0b9207b41ab83a512620cb438181e91fca428412783b487ef0e8cad8893087cf0f9c57c8a710dea2b5a1f3c3e714c61bbc53643eb807246921f4c10305050f9e37886f915a50f6e32d9558879707ac0f68deb19fe0d5a1e3caed14d21bc457743c5867e54ba1e1c36f06e228e21dfc50f0a221c340ba9288876b28ac50986f1145d0e7e4c089450de22622184c1a506110c96262846a862b1cc49c2430987064692178c72d043507de1c59258835707fc114416b8d3a1e1a042c0851b6e04d47078085870a02148c691a5047a05ac130820903ed05ae0d5846502d606ac12e82f10bda0c241c28085231a19d4327907a86130e1411e9033010a469434c809f05090b6e8d7886a835708f412f8385010a468c2f89033234a04cc4fa416b847a02141c2816b20e636dc1ab416b870a08f40b58261010a0b6c1ab81ab01aa069c92641ab870a08f40b58261010a0b6c1ab81ab036604d440a416b870a08f423293d0810b0e1404283a50ec20c543c5415f932e45e44dd4085869e000417483530ec20e141d2815f010a0a24362878a82bf1d841c283a50f160d3c00082e9029e0bac3b1815f02c201140b387012b9a17b411983b482bf0d3c00082e9029e0bac3b1816b02b6057c38095cd0bda00f4115839e82d70e141d28309069e000417583530ec605ac3808fe303ae0ee435e803d06490ee61449409020105ae1c2834f00020ba417583530aba16dcae686ff0bda05ac01e81cf07724fd4015810d01610ee600083530ec2) (ReplayFast.packedGroup 6 0xeac1e084f302fe0bf449681cf067a2552003c5870eb625cc2c083af075a0bcc2e185c70eb625cc2d5800b000e0ebc2d483ad037606040e787d50b3a501c4aa88b910d60ce419e872322fe1d143b543c1878225ca2e1c5c312e5161e2c389828b8f24b40d19406867b15a41af833c833f15a40cf88608b8b1714881433d875e0eb400a833b067a501a2e2c4a90211170e1d583af0b0246422dfc483266e04222d7c1cf03a623b22c3c587067616ba2dec1cf13a9161e3ae83af07560eb42c3871310b50ea61fa8096841f0ea41d6820e89d713ac78045b7922e241c2b7891c8b6b0d7c2b884568b63063c39892dc84271bd410945af875e0eac2c3871310ba52422d6c7db20c10a36146896488af0ea41d6865f08ae3e8a2d3c7db275512fe2ba83a9075e12fc3778982851b0ea41d6828c8b4b0d7ca8c457f894a1cc495545738cbe268a146c65f051915be1d483af0dde15b492a8b2282e71c5c1bc817f02e514d61af83731f3514c62c8948a8a4b164c91a4233840218dc119450b84ae057a284c6fd0081103628481cf17d214247f181650af20e342b782a10536142c29881c50a4a0564141828701ae10346c486ff0dfa027a298cee50a1715bc2848fe3071a142c29885348adf14240e68b048aa704040e5454f9fc6059451e825705d11036054838d05660bbc02682571e3a056420684df19fa16c42a7802b0492043c0e54551837615360d691c48a6b035c27f45319fc614940ac80d70a1207340e78b3e8a4b07142848fe3039a073c1c680c901520a0c59f45099fc60594159832924520ba40008f2f015213f40ac8cfc89ff33f409244fd85660ca491492b700551036159949d05de0ca4a3e4407847a0ae413091a3009a00aa200c40722a210048ad4407881a101c8a544e78af201a426f4409881232d21e5d17b11ae0f2a1f3c1a50e0e11142ca81151dca15842058255095204cc1f3945124dd139625c84d5a39a10b2269c57122ad13461b58796899f0c7c18e8c30899b30fc18d8c6489971b248da44c58ad251949a444bd86ea0d7c76e856907361d2c3a893c119ad12ee2c185851ad112e62b39156896f15a4460859c8603449c180910c896b0ab4a3744b182060a1a257c7210a0503b63279516800b001407643e7800a0f9a0c1c00503050ade00282b6802f001400b41f5800a07d20f0c00503c1075600281d4894f0014805419b800a066a0acc00502b1054e002815282670014099412d800a04b2092c0050249046e002811a821300140844101800a0402079c00501e5039600280e4813f001404f409b800a026a034c00500d1017e002805e80830014020402b800a00aa013c10503bd0016498802704960012251c22d0d92098224ec0af16b911fe2b3821088cf16148e7443191ae45ec2c58431037d11769e08e9e888f05d4a334431a9363c02212c113050d108603180a30c5d020e15c94d0806700cc2ea87b50fda22140419241053e18a2205c4a7220506662b486f1117a2182009c013001e0662204ccc51e6232f21f3c1591dc90f6e1908014878f0e3ca5c43c58aa210c21dac00126f900962c1802482af055c3104399834e4a5a1a8c04527e10b362c882cc82d70e4c0b5421f8706087a1a6c5e7254100ee2f5803a861319b422342eb80023f9a165c77d0e6d09de1a893fe84e3403c96a424dab36289a0f0c12d03c107b61a684b083d71794aba41e98bca347a0afc0011fdd03fe088957e81db163c15b878281871294060c52f0449024e74f88df00f32144a41403d8ad22fe2011c23d1f850056384859c800b24d401e80050029007609890fd04e644b2002cdeb0cae00e406081eb03d2097c00e80d101ba00140118a51146e295451f83650ae21db4469885122ae2922011c0c3061216dc32b80390182172401181cf26524db4381809300f2243c4eb83c701da3dc2049c27104ee3d4a03cc5b70b921c0c2e28675012627dc03c8a608127024c5398a0900f30cac03c40c38b8a16dc33a8657007203040e7936d127a030c5478a7f150a0dfc04940c38b8a16dc33a8377018617142db867515fa2b1457780938ace024a061c37712c625c44c885710125001600e893d03d607a412f80dd01a2008c0e7932926da10841ce83a3000a40241398f78818307ac0f6876107120d5a00ec98903d607a412f80b31bd6195c51d8924802b24d46f5803d126a254c061836d01fe07ac0f4825f0166195c00a801d0ce2057c0608a51147e0d7c2b8876d11aa27b43d8839b06320f6c11440c1802a00740f4829512362404478835f0ae21db406088d50f620e6c18c80970451057e0f581e90256249451d89888187030c07fc93d052e25e2061c6570ce2030c49e81e903d604ac4c48371124a0d740d0865703d21d6c4d1805b1192234c18c85a301fe4b444a282c305962074135826f222e1af488a40c3818628fc14a8900818700e40f581ed06ae1d840178425018229441af85710eda27b446a863b0f625664aac40c1852a246c478835f0ae218ec3b6955911aa0c647e840939eda1b2c098403d807a24d40f581e90126254c23082a4812700f449a8093035a254c134801503d607a44fa845d054a09fc017825f25020fec2288467090e07a40af80c31f8a03047f6415f9f9e03048144093926a07ac0f48093070a27d422e82a50ec209fc12f85c50b6e)))) (q (q (ReplayFast.packedGroup 6 0x12a410746278ad6159c68546258ace07ea310c1a7065207f415993f324da4adc988823f02b600aa050c359014110862eb842089a74eac8e684d28c370d8c0d84619855e45ec43486158b0a3c42306c65723c50f3e1e784dc884310849a045af8ec2165c88184a908160e542d746078f1239e2301c761088a4e142c994c10ac117fe1c986ec8bfb15a42cf91cb296117ee2c287b3055d17de348889f0bb917a62eb86fb115a174a132c763243d05160d280dd207e0d5c0a282648843225c2ee4007800e1082006c0070019178600386e88bbf001c3d24009800e00222eec0071021175600393208ba7001c40f43b9800e1e6a176c6e30ecd009e1768027162e317c1508c95052a308c952829b18150d4e1c8869d236d09de1c6940104ee05642ae835327690ad611e8391034e1a6481993bf013e0a241dc815b22520ad42ac958e84ef056413b85d1889a4ed2176cc93004e2c5c64c85d305da17448ec8c951f16411c60545d385da2c5c611940305323252176cc9b1932009c2e88583192e15a42cf886910d6235c3ed917f26b64b4443093b9189a053c1768c388ba3073c5db45c786ca492a013c02703b912de0038369070215a42cf8f6d10d221ac46b917f1e022d243b686d10c0a175c32e8878804f324c25b85c719322f545f885850ad2325464b91cf0b3e302c435917f10c2009c61c45cb8d0227d22e4c2e301d6550a2e3cb1719322f540b88c22896f12dca018c9a896f12dc64945b18d3e27d225bc4b7162e160c2e385b1047a0e1464c856917aa55848fa45b18b6215a42e48c23263a32522e4cd4903f635aa2e3c4b703ae171c11e83850046172c5ea956110d217222e5c023070a08f46b68ec12ac221a425c45c7962e171c5ea8c23205e45ec434848d0b93134c63d45c7962e35b472a902f22f621a425c848d1d8116de0fe919b036618b225bcc93096e160c64c8c0b239e32522d8cd6d1caa4c7476744b78b6232645ea84050b0621a424884b68b632c5c6058291184515d6245853689e74fcc19380f30412415a278c1fd067d0b46168940e897f1acc6b14457a46212f21d7c0ef075b1f6c8bf83ab800e0dac2ba92d103623e8c09d8037284d0ce602c94c885fb21a4788420f82ba52ea0ccc6eb1e2102de0dd81d6804f0cb40424007804e260c19c84bf034e06642e887610e0e009c28d85b112e6260c295820f000e25544a7895d12ca0c7c1b780b70926239a0ccc97308ae009e4c184bf0ba20e5410789730b561c341d68581004e2a7454c873114ee0bf43768a5b063a066217ec973075a160410780271532174425f8007035a0eac3ca82fd0b6d009e4b98027075b001c4b9856b03420ebc1d685d5280d009e2c084f1004e25ba278c00706ba25cc78a9124804f253c25f820f000e06b40138e12851b0e3c39885aa841f17244c9800713161d6c4b9856b034213cc3b0820f051a172a25fc5d31259083e1078973000e262c4b5853b25ca12fa107c973000e15ac1d783ad13161d6c0d094070ba6172427889e50b8e069c0e88921041e2b2c2edc7070bb3122c01744f192e6001c2b583af075a262c3ad81a1280e1d84146420f800e25cc2b5820e851b25cc2c0898b0ba6172400384f112de24b40d387070519174e2e985d58eb6262a2e9c007034225cc2b5858509e517462e489928b97115c4b94339867225ca2e4c9730b06001c2b583af075a53ec57545c792e616042c18ae68b871a8400245bd894a512216ac2ad063a0b522dbc027118916d6398816a8b5f0f3c1e881830b8a0494a148fea8b57164c2e14587895a04222b7c5910136072a2a1c09b0249001e0038972883b10744624007800e249a06cc0cb01b200aa292c3f51aa9001e003898a8673148c4b7418182ea522a003c339000e14940d28993125a073c4aa81810a46260a0c0c18108af25ac2948982830325bc1af87610ad21c1c4b2845712f62d74057871f1306251c0c0894f07fb1bc41fe45258b0a1d6c2b481a309e70eb41d7854323e913c64c9940312f50cee1f885308673001c2c185690eb60ebc1d6859f10d221ac46b854322fe0cec19c876b0eee1d0c4c14007924e001c4b9898b09e615a43ae84f111ce24b40e78955052a0a6c150893f126e4a944bd44f38ad21d740e684f112590bce2bc84a505e50bb637182ec89b7120428c400b8a5e4aaa003c007124e002c4c542f38a5e136a0c0c321128d002e0058add15c60bcc54c81810b790bce56e81810b0e2b9c56e818113aa0e5427985ab15be1bb4532400b932625cc0c0876112e615a40d2800b0ade0e540e689170b5e23fc2db8707120616d448985250dda0bca2b7c8ed0b5e15bc24a89d88adf27744e3856f13a21d840d285b50e0e2732005c5c7001624b22e3c98312e616ac2e38319063e253c398838f0b92511c4a345c9831e24b22e3c2a11e2a0d7c1cb858f224a0e6c1b685c30e622a1c3768a588b871e0c3c3869b0f2916ae2b486608b5305ac3ca458793aa073448544f38302275429d886b22fe022414a8a21208e291a278c3af075a068c2c29406878312b40c3815b279106062c28180867b0d7c89242fd9a061414286915885e71c6c47d418183460eb41d7875b0ad2203c4358412800f249c4b980070ad2262a005c1cf12a9001e4b983ab075e001c27891c710da564a003c98b000e253c4b98581075e) (q (ReplayFast.packedGroup 6 0x19fc8b7913b16da13345bb40f58a522c72062c06701fe384c2c8903f01ba03e47d4910f02b6196c20081cb068a0db49de819b07e22e1c224878f164214e487b95bb1a1a449c180828116b1019e07f81bb01ba114407c81ad04961e3c2458d8108d6439c87b91590146031403380f50f7d11ae0d285db0a7111262b48565172503fe07f81dc88332e145c18b8116ea13145b542e98e661cac2aa40ff8b22122c017903f063603fc06e857b034a1e3c1748419034a14e4261844900d10c6e0e281dc85d304440ee40ffa07e0774887815b021103e60ee859101f20f0407f80dd207e443c32d82e903960d149de819b07ea03fc81f80f901ba0ba40ee85910782443c32d81cb068a4ef40cd831b03fa11ac04e807a88d7122c07f431b83ba16440e5834504bd0ba607c80ff221e078e0ee83c1021103fe0ee80f9078211ac0f1831b0366032406b802b021204941a18e1307ea1644174833303fa0bbc07f864729f10ba67ff86d50956146207fce1305d20ccc04680fe89fb4564983912683e70acc39981f2884f1ccc30e431b83c611ac0ee80f907821b242a581090216081c02b84270a71015e10381b90a8e0f042c885110a2608941f986c100ae027427e93970635152e2c883c1056a06e470981cb06860d14a64831b0a724b649ab84910d610c6e0dc85470a22144c1fa864703aa081c17742b58372152c0d282b508020c6c8c782070d4a099a364c1e308d6077407c83c102c21b2429c8109024a0d14a64819b086a03fa260c6ef09811b260ee80f90782058408481dd0b22078c07c8e1303960d14a64819b07ea14542888d170956229a360cef504991aee0af825e8d6f000498946b18062098a17ac6cb04c5078e23581dd01f20f040e284a703c614e417a81b90a92175c1038427886a109c02b46a58abe567a0f1c1dd038a129c3c7846b03c6195435241e383ba129c0e2878f08d6078c2dc86a5a1ca439a0f1c0f903ba0f040e284a70d4a06e42a485d7040e11ac0c78375277e49b418c833306aa195c7b481e28d4b03e40ee82f5838a0bd22ebc18d0136016405842f582c20bd2253c0c90bad11ae0ee80f9078216440d284a50af2058c8348fe30166032404d802b0676146c297802f0ac210f427f810907ea0d0c1a2836d29f21c3410e95bb0a7621ac436884d0f5601ec04e81fd05de0ba413086e30632195c3ab845b1d850cee252833b1549076e0d285da81f303e40ee846b0caa076c77281bb035a471429d886b22fe0a54253446b83b63b940d284a50af2058c1d9851b0a5e00bc979853b089a21ac43a917f0f621a942358e130222042403493c48d4b39dc75594d31d590ece2bc84a5034a14c411283f5005e4bcc22680690765076e0c781c505ea058c0dd81ad03b6471217ac18d030e0bd233bc109095a12046aa46618a8e12b41ee455399a2333a253ce5f1ca22c8c730446b99ce32b470f8c4288030e442a940f983ba069407c857b01ba40fc24687910cc210642ed848b0a7106d620081b4883311142c88419095a1584112802e8833164433485db088a042490d804500a211ac24584770ce619b4017851521d6129c3098733065e1064117958d227519a62ed8445091600bc2b084ab095a486c23586730cda01041f9926f0c2e1452330c5db088a16440c381c502de486c245804508d600bc903867309f6158493790eb09561a040998e391eda15a42b28eb48cbb1bc407e465b831a071404d834980b24ef207cc0f9043b15a42b38c8281f303e40b181dd043a061c2e8421d81f2058c2bc84a503ba16440d2821d03960d0c1a4836d0ac211341a783f5005601a40a6434f894a164429885190a361c34add421d81f2058c2bc84a503ba16440d28ee5021604440848069029a0d3c10e84db09021c34298851b1bba306a07ccebf01f1190636582668baf035c04d4335852a0a84613431b847a49c2166c46d274d0876240869481f3077410e85b901f2063c16683351dca0c6c6ee870d06250b3607c8e13031e19fc32d886b22fe21a446b85b90b223b9418d82191bba1c3432085d7021212b416646418c823a9c4308ea48baf49c41aa834b048219bc35240f98b720cbc07c86690ced0b362eb82cc843b077410e865d0cc11a9634c804107e61244a7c469989561b8234acd550a32146c349c70d0a050d5606b81ff04cd08762c1821d06aa334c1ba839b06b20d7c6d8421d847a49c43498391020208742b74693830e3b92348cd171aa91a3e25592aa8cfb0d64ab64679a99200aa314c0c90c51195665685291921175e96c85188a6b16346aa92ad0a1d002629a88d71e0245ec2d090432afa169436885d71dda002218dcebf1c7a388c32a8e3a83b7324462b8c43195a14a418d835903b5078e75f8c8f18aa078c65540f98f1e0cbc739867f01f119de7548ebf29e63a1a334c2c104a61e3c33f80f91d41198614a8c168cbb3afc32e8295184119768ab886b052a45fc7988c2a8cb712e462d46559e62472c8ab465396562cb42628b328c9f01641ab464b84be099c2f291848c871bc437c8c8c8ba304240c682f5813601642e840f981f23a243218e7681f3160c07c8e851cc60bd474340f98b06190c9a480f91cdd190e7518de08c8339c414c8e228c630cb4a20462f8b06326a007c01b001e05ba316c6811a2d0ce60ae833900d118a606b802a841f) (ReplayFast.packedGroup 6 0x2bc37682f124ba0d2410d83430e4e078410486ff2a9d133629f94b6898b1a9c0c180ff2039130e2948e32897b32dc1578cea894f33cc1578cc28903331c1578cf686130c2415b4479a7aa11ae29483ba88d3163c2da441d9cfe3b2ca988d1888331cc420e43b3a3ee099a1a0c5eb0c790c066428c43085a2f02179ceb11a0e10b473d42cb972a2c945b9955b1741085608480c4837b06a4a3b41619c9e3934723952919d9006e00d81de818b0314066802a81370d0458a40578482098a016c761047a11a200dc1dd034a015c3b0858f005a12942bc8561089a112c0b0871f0d36058c179839516ba0ecc7f5856f013613fc00d815d0e4e1cb415b8481065e06e4165934b04662c120b0c057005a07740d287610b1e12942bc8561089a058c1ca856f0b7e3922016c1dd005a015c38f82f301ea0e5437682a9042a2db458e402d805a07720add1bb056d00b602b802d072a1e54aab80e8817f098c133805100b100b60ee8057005a14140ad405388de13ea016c02d07da0fec05f814305e603d402b846b0e620774125839507660584022805100a60cbc1549119226244cc23c90b8805b02fc17980f500ae0f8c0a181dd072a063c1d9815b005a0584029850d065e0aa48909131226642e4307951282b70e542d540bf80ae056c2488795017e14147ec40bf80ae10642a3815b25561cc41f683fb05e603d40d6824b0f2a3b4c8ac830103ba06dc45f83c1224e0e541d990e721ee450c01680a3017e20f20adc4190a920bcc81f8b8b01ea05d402b858f08d6143424f869b091203ac0de853b10d645fc0e2815a88d7015c36d85aa883315540dc440f8b0a28621dfcd9b1a5205c46eb43b38ba20492179c2f303b90aa61df82a885e7015c1ca82f3081e06943b0858f094a15e42b08163208e112c22685ab013615bc39882b7076616fc197852f01d2400c3ca82331af22fa2207c05702c63f8c0ee84a7072a13fa179c1dd08d6015c207839508320bcc38f85ab065e1c9c39681e109221b34ab88cd088d7103c5ae80568833103c02b849d03b9103e0ee82f30b72015c823840f05420a5472b440f8a520a8464543bf856a103a1a4c69b23ae0bc439380e503c218dc3674033a48a00ca179c1dd00ae0e541a482f3077e0ad42d58731081f314c1908c2e877f0bcc1a48057072a411c2d58731065e0efc9d9872d0e4e0784823870d0a7621b43d587590c3e55c46bc43bf872a16ac398832f0f2a03a48d9913a85e70d2402b8395077e0bcc82386ed27660c7c1f8c2a118a10bce02b83950b561c9c376879501d2060c10483c105e60d241df82a118a20dbc13386571ed2329a1dfc3950e62063c18b414581fe05121a4c057072a0d241df85ab0e620854154c2b5188908561ca85ab0e620cbc33f877109c60fc489b91230f2a1dec29c92d90d5e08548a083fb226a44f43248609055222621f8d237065e45121dfc3bf1ce63aa437c8ea0877f3a8c73a86ef1cdd0d2602b8395208e1bb460d833b8532318a179c0c901ae150a10ac3950cd619bc15b80050d7a3faa0f1c7151639045e1ba8869230621d207ccb311e622caa033c5830e1a372a02bc1e300ae03e403382151b022e3408b41e383ba078c29784a500ae03e40338b8d0b22384c179841906762dcc5d08b9f16f61bc41ff433b8b060dd419d8b7716de0ad415683ed077d0cee5858b1f098a2c32179c579078241a47f184a7067618a20f1c05701f2019c0f142d996da45ba0f1cb8d03c6085670981dc83c703d408bcb210b06167443a87b1163a53cc5ba84bd16f1015e08b81a500ae12942bc840e80ef53dc94f82f280af1e3c07c80f5042a14e416c80f900ce2e3407580f503c6085429c81c5022e01dc1e08629069200440b0805686932e3407580f50212078a16cc67f1642130c8b7421587da045e08b806701f207740e285310692152a0f1c47b0b3a21a4435917b22fe056c16c8b971709056e5988b2f16662c8c59a41178a36056c07580f900ce2e3429c84a503c60fc410a84cf0e1a045c28c4215842a140c5c18b810cba2daa10acb8517422e7c10a8b7287e3058c2bc81b902ba0fc20f1c1e31fc5056e235815b00ce03e4266854a8aab129c0ee454b8f1e2e2c07a867f16420c048b781dd031e2db428a8693170111ae0ad8349869211ac266c1dd038a14c2235c0d701d6019c07c8b8b01ea133c0ee85150782040423540f581ea2c521a4c1dd0b2207141e085110a8e06e40b0810882b703ac03380f90a3614bc5c5815b01ae133c26681b303ba2e2c2c883490b0e14621a4cb210a361c3427c83490a0604049e28418899f03e40ba84a729c62cbc5998b351dba2cda266c15b03c7035c0f1415b81f2019c2978b8b02b606e40ee85470a8a07145908695161d130e5b6831b973a2dbc1298b9082b7077418d8ee503ba164418d815b01f2019c2978b8b0a360d2438685190cc201442488b8b04ce195c29d886b22fe130cabe8b1e89872e145bf8b8316d62df42c185c6856b133c266415b81f2019c2978b8b0a36056c0dc81dd0a8e15140e283c10a320ad4235c70d0691056e0ad816107e304240ee431785660c5a1a4cb210a0637745ad406780ce077207fc6730cda0102062c3490055019e062806701fe164481f80dd0af60694245802f07e2481c33443f1891600bc033857b034a111427b4301865e))) (q (ReplayFast.packedGroup 6 0xc4c1a583d905d21b6433584df0366098a058c0191c2615fc007849f011a02440eb86fb067101c670986cb07c640ac0eb40198afe003c00d83a10d4e02c43c480190a3614bc038869502c6025c03983490b1a058c1ec8579094a072c28c870d094e137c0b284c58a7621a4435917b11ae45fc26244a7a9024a84319917280e3003c00d86a70afe02c400c852f00e248fc9a581ff0c8110ae2538cf2883f02348f691f103721ba41ab4019892212941d0842b012e00640388073083e1a4c1a485150a8a0f6426c84d702ca4a82215c16303fe010c0eb82670d8e191a058c57f001e02c400d441f80e201cca4540b1816214bc24f40b1894a02c402183a900e2025c95583ed25de546c9ab842b1e9253da058c49f083e023404880b1067315e419c81b88aff003c2bf8e0d0bb515fe00786a70d8a1c4424f878b0a5e15fa365c1910df51b1600786a70a2e18f431d82308c7b14bc2528231255618e4977951b08960adc3c545178d4e1c5a262c4c5178e3c0461644c5855e536c6ee8d771aa6534c6ba44bd9752290461541898b1e08c48ce83408023004425e92bc801f1a9c00d81890c7a384c28b86e703ae40fc0078045092e107c178870f0f15003e37384c50ce248b4007932c8563163492e8731056119a600d86e70a72333c27f94890bf61594646852b18d918f60c4801b0a2e18f424b8435083e023404886e7016203140e7903f095a47b437c463d8a2e062400d86a70dce14e426286710d9a5554916863d012e02c4007903e898b14e43738e0f005e163422286c50d2a40fc2bd932d0cd215843c594d509561312362d0fb07c607fcab7926d0f1619fc07045178312122c0c4848d03121a9c375858d0a2e49ba253ccf510c233a217ac4091482186c6a8418980361a9c2538e130742075c38d86c5083e023404886fb0d960bd41a5805903120c32365c58d0f161734387818900b11b1629c849f0d961b141aa809721f601cc68b83a88e371c5c38884bb046218e4347c78b0b1a4974398868f03051c5e24f87118d9a08c2384c58d07e611b420d8560894f1c2425384350a71129e00d86a7094e1b3438486c507421244388462d8b2218b2388c63d0b1a345c3238511257a43ea31ec41f00e618f2384c4a70d9a1a9c11844a78d4e127c2538435097710cc11844a7893e0fb400d86a70dca129c21b808d012212ea374c257045518b60c380590e0112ee2c68e0f07421e2c3b0822b03fa080425d825706ae1c048f844bb8b1a02c42e6866104820adc28744a7893e1b9400d86a70976129a2ddc655291214d4316920289770fb42c68e0f07421e2c3b085bb045207f412b8357029212ea2ddc78b0ec20e840e7818d0e2208c411485bb0c7207f420d44a7893e1b940ba83ed00360e843538ccf0b1a3afc2e684a7047e12f4a4446e587da145411292ef1a2d12f60d5856e894f17ec1088c18890314ec434886b22f61f6c25384bd0901129e372861b094d1b9e06d870885e71b9c3ed82f28dcf45fc3ed8a410dd112f637394f30c3612f2388c1ab01551c3e2c787310a3200d43304709819a037434942bb85760782380c8170a1a143a058c3a10d26075c11f80b10b22466c2ae881726a51bee70981d70c5206cc0c480828df314442c7878a8deb099c13181fd04020d2c02c841b02991bb60ff86c9266a099a2ddc5bb046208a430981fd05ce095c28a952106ad1bae74a83408bd707ac9c4434184620d041144517846208a42f585168dd333ec68246e78dca53cc67c8a411cd512062408a4103620d8c74046e59c4e1f846a7469984424a0a0c9d2bd05f6064a10dc20104590386133825f0ce60d2c10d869903060e9a055c57d01c249fc05546e184a617ec6ee8bde8dbf160c1bf8dca8db750e41124193aac6064a2adc55b0835174614c85d08daf2eec19f8ca68da3174414c8bf48d9f01bc11846c983fe08aa360d41f04bd03b61e692830bde03b21e6c04f079a19b2327c3872802061c15f864e8d63384c0eb46a78746006a352cd47042238aa2a9c09d005e006c70781d70d2a1c1c0c68187018a036c2a9469b999a36fc6e484d31b8d1a560eb83a1286d06a60d491f88d27075c1d0856e8cdb496c133465d83ae071496e465b89fe0a6484c46478b22072c0c682310c7b08ac0ff80968c3f3db430ecbdf0bf630b2304c5fb17be17ce1bf85f182623db22e8cd9b1b4a3cc46c842539842305c61682531855047608e90af0242435208fd0cd023e43da293c58d034a06dc12b88a10a1a1b3c2378560823b047c08e90aa89ff30842938c1c889f0904015844f09fd17362a1826301db03b433a45bf978e07ec5ec45b597c617ec5e145879b4217ec695455584be150c2e6416faae656840b7454ba7ea4d322a1c2630be2097a02bd2ed0d5a03fc02b44bb8a1a163495584bb005e0d5a29fcca9195e310c2e38c848a63160c5ef45039d7e140c5ef450d8ab21b7c1ab45038b063db41db833718a2355c9258d5a89ff00ac31480b089f715a42b38e4a875308941d48d54883712ac36f91bb00810f5675f83d517be455c0fd886b1a9a106c6b844cf8122127a25dc6df0a1e144c1fa91f087ab12ec2cf886922f60abc6b481fb1acd0d2631b957081d303a4681872703050c260de811a85e306440c480c4842b036c10a424d87aa17cc126421b8ef60c22057c58d0d36) (q (ReplayFast.packedGroup 6 0x6c08e8761039e383482d849f08de10d41fd957b1d7e01541dfc4fd21ed0c8e20c83ee80a7014c179c46f2af50b3e18a878a81630bcc191400f8162006c00781458b621e2a07fc53b10d61f6c20e83b718a502c600793850e5a1c9c00d82cf022603ac18a823d23d61e243b0858d070a0e8c70781d7010a0d5c0a2850d23e21b7405880c3044a3afc28d853b10d645fc23881bd036e468c32b80ff077e103c19b83790eda31521dfcbdd10c249243778d4a81ff32ac3b6833706ca54346a740b180360c549c28761070a08f48f581d70e5a1c9c0a2849e80a73afc02980b080ab03fc02a421f8e62087a1d3cba517da2fd4a948bf8861b0fb42a3935725de4aaa107ccad185207ec65241e98e624ce42e640ff8a5252242fd8c20812b30a42fd8bda80ab52242fd8c2880972e945fc93d517dd003e007803d01fe1244025801b0746003c08881c50186106429d886b22fe015404a84e1283e097c93686d080ab003c07f804b038a030c20c853b10d2235c24883e3001e03fc02581c50186106429d886b22fe124400d83a3054e073c707847108fa122c1f6858d074e2fd42be820f0e5a158427c843b0c7e07a42e8404b801e00f407f804b0916124400d83a10746003c0e787992802011c0218045061a097c936917707d6106429d886b17da2e942d38bf880a7014c23583be8097003c025803d807a16d2029c03d0b0e0efc02a85fb1b32014c6d240559a4e34bc029c65f2a65012e70780ff0916124400d83a1001e073ca00805500a6006c1d09401031a061c709858d039e383c1f683a3009615bc02c844d2a364bbc95584a50a1a083c21d81e91195012e025804f009a10ec3c583a1233a18fc2f384dd083214ec4358ba5067e2fe220cd45517ed015600d83a12802073c70780ff09161244007840300aa014e28d82a70a5e14ec43488d707c614141d3857d00a5015607f848b09220fb42c6800f00aa10ec1e6863f1196184c68b92aa880750040c3856f089a175a02ac05501d90f362f29534829b0d2c0a68058861b4eeca1d93f0841f51ac1e693ed250503fe00d800f013a03fc186878a81ff006c107847d001e00bc3c483a7093e1c9c39680ff007a16d41d9c4770b1a069c0e287070a721e74288810901b60eca1f7c53b10d2235c1f1cbf517c608645fd420f801e027410743d9967a00f41ec420f801e006c1078789061b10bc246803d061a2cf41ecc0b10b3e21ac8bf83d929a636942fd8d2e87b336442fd8d20861b073c15ecbf917f62e942698bec841f127c107802f1c1e1c1c334420f803600bc00781a7039e1c1c29c855282a7140423a83a68163368c2fd8d2c80e7163404b807329f2127c977926e80e307fc97d403b8a1a02c2007c00f00e201bc00d83a10d4e383c10793332ae62dc49a3928f0b1a0fb42a1919b04be00ec1da82bd04ca054c072812d084d0af645f850d07b1048e29d87cb0245083e107800f00e201bc35384910577025c0ff804304ce1b1c3644125812e0494119c1ff0086097c1a5830c841f01c400d86a7001e16440e2807501220e84092c125095a10d41d440bf90d61f6c18095bb1bba0dec60c407580de025c0ff804304ce07ac37686c907e646d4a7c407180e2003c00d83a10d4e01d405f84910b1a08cc10782ba817f0af403884a5001e02fc29786da817f003c45f8071057a075c2bc801b0d4e01d4217858d091a1e2470784a5074200bc05f84db0673146c38684c4857b1a9c007807100ea12440388e0f005e1c1c15e4311978232bc62191a119590af600781c500361644353807100ea08cc1d082bd05770aec395873303c10aeea7c831107e60aea15ec00f0036073c353807100ea06ac9408d0f0f1200bc0e285910466383c1d08111085e04940f9870d04621b1c31986f5029e0af42c1859f10d221ac46b87db0eee0cdc1bd81af17590af65e08caf1886462c65641f39c1e129432e94f909b60fcc26482bd03c101d670785db00e9030670784a5038a03042014075894a01d42c6849f0a5e1b6c1f6850f01071cc43c54075894a071406081c50b220066375801929f101c6007801b0d4e07cc24680219c1e0e84010815300e2020c01040718042383c1d08539067201d40384339831e10643c5430baaaa19da010c48b0a7200820f9c5170922383c28b800f00360e8435383390106054e03a878b0e620c4a03ac07525e24a3c9a382650a86097c1da830b02a61e2a041ce0f031e073c2c883a107da06ac09284ad010614640b682a70e563dcc0f481f28673383c28b800f00360e8435388bf03560ce40eb949f02b70a9c1f6858d2ae6056c94786cf045218d431c825708360d5c1ecc6dd0a31056e33085190f161cb4118863902b50ce600d86a70a2e003c45f82e882b71e2c33681fd0836146436e815a85d306ac1d083ed024a12b425d8d54841f01d40e293470d8e08c205fc2332ae610bc058841b0a1a18cc367923a8163163428985250dba4e1a038c53900421e2c2c6925d0e624ea2010c6eb117e145400cc2310c260d02007c01b001e15fc00c80710a5e023404880c50042083c34940718032003c0178f60803315fc007801b07421a9c00c8e13016201c404680910c76383c0eb86fb0af206e4034815d017e08fc22786bd0cde099402083ef084d01c670984a5074201c40eb857902c6025c9cc830d0692) (ReplayFast.packedGroup 6 0x122c018848d008a00c4222858d0036003c379802f1c1e22fc90880532666075c00c903f065a05ba029c031088a00bc2c6800f0036383c90885390de6011445f805308ee0ecca7c867308be132c32d916b224e45648a78a1122c5014e222858d1c1e484429c86f3117e121c0968d55084e151c339830a808b00c42228053008a5354018848b001e075c81f80dd265a0472022c031091a014c018848b005e006c0078045088a163437992ed114e383c0eb921101ba14e408e847529d21452029c031091600bc00d800f008a11142c686f3034e0e1c0e781cb24220e943188187031a14e468980c52aaa036c0ff86710ce6047411384630e1249bc340865b21ce447407f90f722c6449c27e82730c46021a022c58d07121e1421386730402555413380cd01ba15bc0eb403da19a048487340318062011401e4031808a075c007801b0062012619690190b6d00c602484910092006c00786f3008a00c4a6580532872030c75f805500c9014e02281d70036003c01894cb0092546c2ab8549089a0fb41fd8077011a024421a802b0d22050c02983be80ef04740d98053023e14bc75f806584a61f841ea405387da146c34892ab02ea01dc2dd40498036003c379804503ae383401894cb005e0124a1c858d08ee11c4a7c957b0e1a3afc02a86e0809301140eb801b093e00bc00786f31c1a00c4a65804929d20194236957b1d7e182402a8252809300bca65811d0366014c02483a50686534431483f500cb1a4419c93a680930e740db81b301ae1bcc02486370c66088c384841b094601ec0a64053a99605d43798053043a04c4352861d00ca0252024c52704590116007801b039e01f402284910036003c0e78631009207142c88031299611dca7c870d1a1e088436f830123620c42110cc2d0247307c05fcba909a630aa024c01b0092003c0e7807d8062532c15e406580ca3062024c01b001e073c3188387008a0e9401894cb092201f41108d0f0092160c2f9859f10d645fc215833f185501f6022800f0036073c24886310062047405994cb1a1e01242f985830b3e21ac3ed84bc809332fc29d886b0fb60c02022c00f1c1a00c402280eb038a012403e849f086e10d41fd80c3044a151c2ac8677008e024420c8123223a45ac9d0916280930114007801b0062532c24f8049017d058610382d705c2534408440bf838a030c19140498036073c02281c5093e030cadf8477001e0e1c2c88e0d0062532c3798631009208b40ff946b021210ec256851b0a3214ec38680be809318d4219863908360892022c01b070e003c018951b0a9211342b7849f08da0fec0b08045009210d404894f708320efa0b0c0312a36003c00d81cf08da127c1c3844d0ade152470994cb023a01347a4804f29ee0c8c007849f003600c4a6595bf045a10cc08f93530caa1c342f9904f02c20dec261403188fa00c20c9c5ed05dd050691d928f04bd04b645f8487025a14e42558d54825b121c2c688a7117e53e2076ccb11a42348c16a8d28816309fc7f983a4800b0e240024053843a187c30e837f076e0e046a24031801e006c029944100621ac419880b127ee49840a040b180a600c405892bb013a124421a8475001e006ca20833101da011c10493f1084e4c2428a40ed8062003c00d805328820cc4058809d0922163412f826706960d140eb81cb06a20bbc2f6866c816311d4018800f0036014ca208e0d01620bec37d833101da43a424886bf025a4a0c02781b50d3503b60588031001e006c02994411c1a0cc4076812d873a142a076c031001e006c029849f08ea163407692ed114e0c8c252852f0a1d03b62c683890f06075c0e580ed0a0a10ea058c00f023900c601886c30036003c02983e305f600c405986310b1a3834248847508de1afc9a5827f045a080412b9201025a12ac2b0856303ae09fc37983870e02146c0da80b08063003c00d80532882127c0188611044618e421386ad048241da018c3e308ea127c029801b001e18c4379858d1c1a064c12e825b045a10d4018876107121c040eb419388ea127c02983e305f602cc00d800f0c621bcca208e0d04fe1074116804d0402109c97688a70c9e064c06185152b7e146c24044278712170a10dc21b01d11076021869887c7014c20e86bf04c6099c1a281ff07c51076007801b00a6510420e861104460f3412f834504820014356441d8036003c0299441093e0fbc0eb839d080607fc11643ef8442024412f834507c7100c0eb426187060992029c26100a6006c00781cf1c1a1244237802f013a55ec75f853900aa047a1aad4f90a1e05d428d959684c3014c361835500a61a5c2c68e0d04c2000410081e108de12ac9ef426186aa006c00780531c1a08ac19686bf01ae1bcc34b858d04fe0984248846f068a55ec0db867f07ae15842fc841a86ab006c00786f300a6073c706811d092211bc35f802f29d255ec1aa922d0cc214e41d4405387de0f8c018827f0036073c02943ef8036003c0e783e30de6383420e803104fe0fbc0fe868108de55ec75f850300aa17ec12943ef84fe163413082410d5a06dc1f79218883b047494c80310cda098c110901887c7006c0e783e30ec2014e706805287c7006c00783890d4200141f18639093d0f8e00d800f0b1a0e24350800504020f8c0db8761045a0fbe24f846f011a06f431443e3801e))))) (q (q (q (ReplayFast.packedGroup 6 0x12423d859d10d221ac8bf806f00ad01c65b18b6529a62d5a037c381074610c202bcb331656534c59a40498016006c00287890076003c5848b1f0ad201246c08b2129be194a024c47b0b3a2c844358ddd22fe078c5bb8b6929a62de2005c03b0016063c061801b000a073c00583a3031e003c3c48b211dd23604189870d1bba01245b18b650de22d5a005c00b001e2c12005c6a700ae003c00d80050f12073c59080191dd256ec386803b094a002c00d8005007600bc1c38591039e0d2403781c50222042c15d81f3035600aa037c59103961b3436490fb0461015e002800f09223602021cb2100ae0064a868d0d008303ac098403b801e006c021804100762c1200cc37b00310106020800f00de03d4224847b16422c242ce886910d645fc1e5807080df010c020801b001e073c0b6809b01ea0b2c33f806f0635015e59994f31659010e021800524c6015c03f800480e303e459a40438086006c00283a303ae015c8b986c7245a06cc7da4057800a1b34007801b000a112407a804116422c745b680490e1a19fc1d1946300ad016668694cd06fe2ca202bcf2122c101266ee80fd16c9010e0029463001e006c0e7804900fe0e8c02b83490d8e18cc0f084ab245a3ed402192390751012607a804880af03d41d181cf045607f4024c67f163a026c0b68b6d2201010600d940300090086a4782dc800b003c0028b0480330dfc5ac4005800a006c00c86f3004222fc06180408043006c00c8071000a006c00c86f3039e50e401080c3034a00bc383849e8043015c002801b0032073cab981a500761634379800f0ec20e243c187850d421b7415b848306ae0804abd8b71045a18e40104005803600640249441073a006c00c804100760124a20800507da122c2c686f303ae383c0e5818d00e61294297850f2612546c9ab855d00b218b40ff8091045901ce024801b003201c601d800f02da026c33f8b1d00df2db48844005891616343b083890f061e14350800503ae18e440b821b047e554c1f74049803201040248057094a01042c6852f018605d42bc801b0032073c0d2848b0de6003c7ef827f2af611bc00e807680af006c00c81cf0082122c379800f171603d423d8b21163a1674a798b0310d20f2c5ac4049834a006c01d83ed0b1a0fec007876107121e141798b1d0cfe2db487f915f260e44ba023c7652445010600c849f001e00bc00d8e0f00761c1c010cd810a72008201dc0490c61008658e867f05b10066010848b0031008601d80190036010402395a10fe600bc1958e0f0e0e0082023c38306560714023806f0466025a023c0c10041010601d804100360e8c9d193330b2201d2020c01b07420e8c0c4878a807700642458019003600ec1958071045208c410081ff236a0bc4189403b8b1a1a9c01780190036010401d804703fa015c1f9926f0c2e43ec70785190e0e151c25686e707ba1a5202bc01b00321a9c020803b008e01cc22286e7012e015ca6a4073808200ec023900300e500ee2c6822b00761e2ca2986e701c101062c68231068200ee1f9861124dd006600d801900760cac020808100de2dc4947854300f90206114820100fb02043c54071810601c2020c01b007601f424f832b0706023437d8091013e08041f680410e660c3c99c82b90cf101062c68087008209042e6409f8c9608aa04ac58d03d101c699c831300e248fa043c72b2ad502062c6925d0e52060a03ec01b00760cac1148231040207fc03e832b046208a410084330d1d01f600d8383236a0c3c99c831305721b2c0c886788077006403e9573003602040378b71251e0504173919b0002127ca1c8435074200ea040c6a7045207f424f801900fa03ac353800f2872030c5c580f501020db4a868b02810350e406195a11c1e056c0eb407d80fa127c353801900361e2c0eb8e0f07421d8421a8437061a107c372407d80361a9c24f81ab074200641148231000208040fe86350c7a156c2198e0f03ae0c3437292ab25260524a2f81b880e753a4039407796be2ca423f8b5880b310a41a684d68033006c1c3807700b20cac0c7807d003201bc092407d80b2063c00d832b070e08cc0d5405980ee006c1c38591034e1a9c0e781c500fa4a0400c806f012e0164131825f0a86466c00083b50cea170432882bf037a030c2be405980de025c1a58059018612b4a6883a902da10e48b940198036164403b86a7038a0ba400c407d8356024403a4077803601dc1c38591039606340c381cf0746384c0d3878b0ec20d5c03e869308061134a8d85eb16a21c142869479015602041f58096810318f40c4407d80e2004203bc01b070e16440e5818d030e0e8c02c81ff099e08a2032c09f0509018681f80dd0aa9014eab782a5022a075c81f80dd241600040d4811a808b08f49fa8044806308f4130838506ae00c44fa85430265011611e854b0d8100ce13f80811e26420482f82eb00c2180401983e4807b044c086858d2a120e1411e80b1048a4efc12f81f5023606dc2af84ad0a5e3f7a018c1d701ae18a40e182b90661003e00d800f006211f44fa403180360a94007c0310916011404e8031091a00c4245803100a611142c6800f005e383c0eb921101ba14e432d803c80a7003c00d8031008a122c0d3802f0e0e14e41c380532b1a00f423283b280a716440e5811d030e063410a40458062) (q (ReplayFast.packedGroup 6 0xa4c0968bfe818f14ec43587db018e0a4c5e2412d98222e9c8d08c12824f2e9c2b98c128243303ca588ca681af197c3318c12812b002429c81d101fa191429d886b22fe1f6c3c5858f0ace04140908127024a1dec23e8475006205d4ad982f501660e8c04a80d6824f002429c857d0b1e00bc2b3824d043e04943bd83c508ea00c40de817526a256cc39d8d5f1aba32e423c8d608243002429c81d1020a14ec435878b024e159c158821f02ea56cc0904127801214e40e880fd020a19142be853b10d61f6c3c5858f005e159c092877b078a11d401881bd02ea4af49a895b307ae031c39d82931a7104960978b4c81fb00243c583a301f904868bf87db018e10242b982931a8103f61c480fc820b14ec07fc86b22fe01c207ec137031103e660e852b185103b687b8281224d03a60e880e918ee14ac10740e98182146c2c1859f10d216f42df40e186fa0d5206dc62304f21ae206bc0ed17ed033e46b917b0b1a35f4a828f010aae111a066c5fb17b1031e69e8f0d198103161bf8bc681470464893847d08ea04d487b915921ce028c3078f4a8183332c639852918d902c60d2957a815f109ca5e40ab834e16ba04bc51d03f101d61a5854e80b70e0c93940498ec6102a01dc005004d006e1c58414803315a41af8014801715ac1ae80148013002c2718019003600ec27d80088087197cabe4009985630b45e383750b06358c5c491d30b3e21a4435887522f645fc3d881bf00c6002201dcc1b0037087400580190076006c27185fb009232bc04b8b1e80372f445ef856703f62f64147801b178900ee00c800b18b631a45e6856703f617ec6318495161d006600c80430076161427d859f10ea1ec4435917f183e30ac1af85fd0ed62ff43718c290b4a0c641af83f7224a305c60c8f8717c500ee021801909c600ec10e8049190500ee2b3803a80930dcc2c2859f10d245ec0df88750f6221ac8bf91d301e2068c3ad835f0ed6169413688230da60b1409f401b892a006a01dc019008616142fd8049092a00ea024c59f10ea1ec43ca923700920a5c653833d1949011609d80068087002c5e8800b178e0064005804106e20a3c5e28bdb17ba159c1468bcb00860c7c057946917a5010e5ed82b507fa2f22020c29717b1006660d8d95001600640028d370b0a17ec0228b7c80330a346ca804106fa161400c859f01e203bc434917b037e316c02d84950085016e2c2807e8087365412585850b3e21ac8bf811912a2319c63183ad0cbe171c5d79249186203447f18c5d0dde3192020c00b179900c6249847529f100465a58b5f00ea2d9a005c0310022002a018c011000a00c414a942a802300c4020801118560d7c60f8c2d0b06492c24a8c26802312540408105039a30ac24a88c5072a384c02184031752307c60c8c2706de197c02d831900222f8a04fc297010d026e1478c128083010403b8031020a384c04d8297092a0d7c3ad83710f2232a462885831ac62e242cf826f04f221a443a8f770f62207417b839a813732bc04bc1fb092a329a020c031020a23141ca85ab0a0a12543ca8041052e3294295849318e1024614b8ca6806300c460d408f8bfa52c43338541258501fe62d8c670bfa300a018c03100fd02361488c02806336540828e13011a31a41bf80308083010487b408d892a073462d8c67175e3194046847918b902360828c67039a2ebc07d8c03072a010c201836b118a16ac282879518c603a47d1820b07a6234c13385a30bda42dc968400b80162c22043c28f181d020e2498c7681032ff414e8c2680ff002c587407d8526300a008c08f002101de0e68d0e80eb160c2fe407389e221aa038cba9185615cc613406faabe2c2202ccbfd1e1a2ea202bc2971951014e14b8c7e80930a5c6284045970617f45a74043872a033c06381270add010668180eb118a14141399126807b0a5c5dd403b800a50ac5844031a09e311438a8c64801700c4002800a806730449a48c0080630014aaf4019881e474c714400f96c2557c005cc030522306a002c01b000a0e1400583a5001e08f400c8385047a014a00cc06125ea075a007c005001e16c400d400f80360014005800f1c1e0e1415283a50de601142719581021a044c018802f07f60fb4019400f803600140058e0f070a08f400c8115021a044c0eb800f277e070c01e802e801f006c002800b022a1c2c1c2800f16422c7c8bc865280330014152801a8017006c00580050f120512005c01b000a54ac3c540058036001401d80190082002c2cd84a5001e43a45848b1f0ad2010c28d8d8116422c0c1f6853480830064005801b000a00ec00790e9164201040398d808083003c002801b001643a400c8b2100de11ec2ce886910d6235c8bf805900ae01c41c080412a1900660028491001e006c002800b070e0e94024803b21d2166c0e78ee91b0214ec4358077117e058403e801900e901f65d0833f164901de59080190be6413c5b1871516b1012600284910036001400590e9001e00ec0e78ee90092063c3588b211b02160c2ce886b22fe01c41bf807588ee0d3a024c01b000a002c874800f039e3ba45908d81163a53cc586400b8016006c002807f092202740fe832d0d9a08aa010d17f0041002e01d800f000a006c0058789164201bc0248073a9be2c0a037c48d171901260078005003636043c4800b1642) (ReplayFast.packedGroup 6 0x1c2c2812508d2056c002814282b7001c0048469024a161407281438ace167c03f88750f62050c2fe835b1956449462a41439826304419e8c0081cb00242c7816b0e5a1c9c09280e503b105066088f0d1779001e00381dd000e050c2c28567001205046348ca91e22474c435887501d61f6c3d8829d182a07dc11e8c570cfa310c0b08bc101a2056a0b0d1470166056e8cd8bfa82ab0c64a9c8c0082a73c340a8c29d175d045e14e811718a105366078f0d177500463408286800f050c0038005002205166548b21053e3052008c143000e16142b3859f026a21a2003c585000e3c4443587db002200240038567025a315c1bc840f01d60a92003c61510d2002443587db070a558411e88d722f62e5ca82811903a63c042b38269000e3c345de8715175a535c5d240079e021c340ba893300662e9c01a8bff0c3637ec0aa8151000d04fe09081d3024f04fc0934143892a00142c28141195e17f460a41418012159c1c08f6d26fe103a09fc5670b3e17f4435959d177d04de1969508818712942bc816501860b7a09ac0a3093d00c62498030815f159c05740e581ca18aa095ceaf0d6e04aa097c107298904b608381f6824b163c3034105864e0212076d5612a4903a61c2823d1d1900460088c14817b0da4333875b1e1a02f43ec87df0ede207440382c880233c340e98bc08013004460f821d01da001400880091626301c0828c7f0bf62f440748f8b1905041600880ed000a301c58980092806321407e8bb30bf6073c5e840fd8b0653aa078c3bb011103b60088c1f01da038400440ed801207440088bd100223204076852b092631aa076c011190616142ce886b22fe1f6c87880f101de56cc0088009092a31fc4b0811901120eac02a40e9839e2eca070c1d31a1d031e2958c6a80ab074c5d9401d83a60c9c1598efd197500460088055003a02e40278c2a811f1a0422d843d2a35013e2b3808e803b0154008801d0012013c5b24055802200740028bfc809b073c5ee401180120074008804d05220152056c293194d015602680051826159c2fd8055039e2f12033cc110a52302202acba72a52303a026c04d163e013e07d85fd0b0a2c0c0e78b00809b00145834047909e4f5a008c04700120254023801d000a159c00487710b06167c434886b22fe0044027804d0bfa30aa026c8d7269237dc0268def29a60e0c6f68327056642cc0e78d32809f3974a588df4809b336c2698df6802300445b24047803a00142b380092806011c02a804d00ce013c2488cbe809f159c1bf84b9209e21a4435870d11ae073c02782910065019e2c68d8101ea2c841f684a506fe019c287404d80aa0024a01801d009901560238009280600742b380ad018e01542fd84a500622f7c955837f00cd031e6c080f51606537c59040ad8012500c00e80050ace03b42fd805b85222f12023c0092806007428d8047009b073c29d886b0fb60014074804d052202b2026c53b10d6159c6ee870d009e0a44026404f831e00d4148804f19ca1394701404fa2fe1f6c9d58ce329a63372026c567009a134c70394f31c39013667194f319bd011e28d853b10d645fc0049403003a00142b380fd0bf603841bf8f6d0d02146c2b3801d000a0024a01853b10d645fc07e85fb01c2377438680c7008e0a4469f94f31a69011e0048383034a500c2c6800528c612942bc852f008e00bc058844d0492016c1328357009a136c166404d857215e4252800503220c1c015806903721f4c026804f09ce1f7411783d881fb146c004940301db0074074c0051f7103866bb94b11a85031e00e81d6815f14c42cf40a387da033a00ec49300390256a018c2c80f72f74a588bc480632f6c2958bce803b12542b38009012a0744063801d0a3603040748125094a163c27a817508ea144200ec01d001202542c784f5015e14ec435917f03a2159c0e98105027e11d4322802f06fa56cc207817501d611bc09b80a300f614e41ef92f3098e06d45f5401d818e002404a81d10ace074c097810506fa56cc207817501d6163400e93090061031e0048567012a48dc074853b10d645fc0e8859b03a604bc038837d081e03ac2f88310815f002404a81d10ace02bc28d80c101d2163c27a9237024a11d40c040af8012038404a838903a614ec435917f074a0cb403881d10b1e13d40e9853b10d6046409b813508ea02bc0768bdd018e08041e68267067e17bc0da8cb881db14ec435917f0fb6159c1be95b3081e018c07780ed049608041e682670bde06d436b895917620eac63a40ed8a7621ac8bf812c81c300240e981d1025e038419685670a7621ac8bf80712b6605d42c2809501da1c346ee853e81db16341be840f01d600c400e40e1801202540e981d1025e159c07e810506fa103c07580ed0a72129409b858d0dd60384984801c825f14ec435917f0ace16fc6638d770ae635ca076c009012a074c08280a301d903f6379800881db45ac09780ec812b025407e958c824b04942958bcf0422311a092cbdb0422314a04ac00903a600240e8878b024a1dec07e8095094a11d43c5858f0a7621ac8bf8567020a038409fcd2f196215cc695412581fa14ec435917f0ace04945fb8be510c22fe2092c1050f16025400483a30712163c3c38125025e04dc0a98505091233f403d844b089a0adc01581318dfe059ca46412d8242))) (q (ReplayFast.packedGroup 6 0x31f42b988d30b464b4432f95291632233c4098a3b016623241b581a10eb607441d18bd701e6063c612837d17e6309464f814f18fa328464e865f00721d6c0c38c3b22ee1bc40c88c4f030608d412c881d058e0b0c88d418387121d842a1835704c20aac0c1881d04de09ac8954191863a0ab40f582d303de19b20c7cca118fa3274a9494a5163103ce8d1826304ce309411a837d103a2fcc120922d040230ec1568c4f01e64ce20c4c27d163231f46508151031230340c6c0fb03a62ee20c4c27d163205440e98188808b54dc022418999422ee464e8c7d0ae6234c2d192d1029e197c51d80b302a209ec0c38bf28177305407d8bc0808b162c32f836b0ae628ec18188c911a602ec49d917b0b4654145cb804525a1061e0fe919b245a19b41a5819282a305446308c9d052e3b4c612413b827600320c0c1a5005905ae1508b0682a3328c6508c6102a232741508b1882a3318464e815118fa07341ba829d06be3e8c464829711aa1ec41cd831903022f5c0b58c4e830330940c6953917ad05460c3815118d232145e08ca9195e03eca948c1516420a5c0968c2c82a3061c64e8ca102a206240c08c5a83130a8414e8b07052e2c24ab481f7022a2c0a0a8cc6118fa0d7c1ba865f1f460a7446488d311aa0a5c2d187b107360c640c6818917460544ab48ba8831315c451d81af017606220c6cc25020607dc6064189a2f604640c49539025a2f120c4cbc7127654140228b96830f31f46508c9d1772313c630857311aa1ec40c3865f147602cc07d8297181a2fcc8df8c24830f318433e8c3a83032c3ca948bae82df32640b6ccaf264e31520b5c57106be4654021415b8ad255f2064c32b0211031e15980c7019101a63ae837f1bba208c38c871d00d1054e0e9802680ab0e340d3823d00a90536194939882874bfc0cd413fa1063f8a09ac69d096104961ca823d07d104466b890471cb1043e15980c88217001c013410987121724a8440e5820e0a2a068c23d293103268bf87db2075031e3b08f2f047e0e3c15981a72376082410380f302b20c5a061c38f056606948dd832709e64872045c0d1065207f48cd926d047e066c045949e811f08f41fc839880d31e842e9406585660ca491481592535015602a82650cde019202ac23d071a06948d1827f01920d5c141810f080d013e0b1857904ee0714088810b021201a4a4a40379f460cdca4840339df2351498d8d5880131c4c6ee4007800e007462d8037092a001c63f801d18b6011c00494a50065011e14e8c068067001c0198c84806f0014589829b180d00ce0038c83043a007462d80af190100c691b84690f29007600e800718fe00240188c85006600146038c83239e16140238bd08067001c0198c0703a22f442c2801d18fe473c6414033800e00c400494a5190900c60038c81003a160c01980051626301ca758bb3039e2f4409a88690062031c29d4033800e0154003800903a22f441c081190b062584134856b1b0a167c2078c0710d221ac1b3917b0fb606bc0d89505006e0112018c583000e537ca5b8c78803f105c435401d801204940038c85003e073c2c1801d000a001c6038b1329d62eca00fc009024a001c6428007003a0014357800904d2160c4b08bd1190612dc603401d801207440928007190a32040038bd107021614641821d0012167c827886b0e2a45fc62494d3186a21ac43483272a7200746b24007800e00240238007003e06ec0618033009e00c40d6808f05364712047c007001200c40e78033003e5604061804f017204542b3829b0972318c622808f10d500c60198007003e030c02780b90ace03946548bc10cc653ac0188f0c81cb00cc0048007003e5604061804f017204542b38583097253ac4358bbb175a023e4268663011e0eda027cb210b06066458081cf009e2c3a019c0070012560400f803281870024a6c80068067001460a84b910d2235c019404f853a2c6a00fc00700120e4408181cd03a2384c24a92591da6159c027801f0186167c2c1829d1951030e43587db02a6053200fcba7180230540d0835d06de0edc3ae858317121a042cf828910d621d411a87b10f9a0bdc00f404f98d22ebc60185830331011e08a828a8063011c3ef4007800e013c5e68031000a2c0c14d8bc48063030c072800717b2013c5e6800917b652945e2835b00620c549c2849317961c345e7836f063e09d2072c0c3000e00245ed804f179a11a45e5831f06de2f740728f690cce2f12061c007009e2f7c5ee8567179a2f6c057c58308ae167a027c007015e00145818bc517ba02e402740af800e2f740038009015e04945ec80c3178a02244698851006214ea061c009294a02be0038bdf0b0602bc00280c31789049e0028bc517b20a7c58140c38bfa2f72057c00717be00240578007178a001c2c1819900fd02be5ef8bdb015e21a446b9349025a2f2a03fc1d31745001e03f81dd028601fc00385670b0a167c435917f000a0024090812701ae0c5409f815b02d616142cf886b22fe00146098c01249208445f086e30dde05d419680c31811056e2c2815b02d717f40b0c29f163d056e60985c717fd04fe65591cf182101fe0038143027e056c03f415182a22e9a03fc5670b0a167c435917f00fe048414e80431825056e0ad8006827f16140ad85670b3e21ac8bf813e82b7529400441438012) (q (ReplayFast.packedGroup 6 0x12740e78067015a304a074c48b18e9019e0c380f500ce001c01385810a4603a48e7924b180d019e2cb8761034e15a407a80670bb6440c05580271bfa148c43580fd0fb645fc094406781ea009403385290222560a094ca41134602cc30640258252304c0128bbe825303d407e8479181204467c58c8a81fb2e9c0788bba81eb32946088f8b177903b61498b0681d32eeca768c0e818f01a4007849d06762c3a05dc52318c901a60078069001207440e68bae801301a40078008803b0a645dd4009803a319c634856918ca02ec004802681772c3c002808c81230224583401d834e470c2c18091003a00140e78ba7177a2efc1b485db05a22ed2048c1cf177a2efc0768091000501de62993d51895012e0258bf680d301a4007807703a212542c18c630432237c428848f1e22316a04dcef9188901de0e88c6880d301a405d80c70b06001c013807716260bf446b931b163901de04d852300ee134c640409b8d5e0dfc003856b1a1a3774345868d0e3203a42c1856b0b3a21ac3ed94ed2756026a063c37f000e15ac0fd8c95018e413a05dc0070ad62c846428c9b0b02167c43587db275632ba04dc5830ad61674435917f1a1a1d740d0836b01321dac151842080d3123404d806916420a6465440698ad60dfc03480bb190e34346ee8689018e00ec70c40c78e26329205dc4b306fe160c3ae856b0342009c05d8d0d1bba1674345868d0d121c4c38c886b22fe3b441b580990ed60a8c2f440bb804e15ac29081fb091631c2034c37f0b0615ac01380bb1a1a01a4a768689173502ee07e848b1621026e0d385db000a0514002856b06fe026c0338d0d0d12303a04dc37f0b0615ac04d80fd01e9026ea768d0d0d122c6a03bc523195501ce28e8c9080d30dfc3ae823706ce15ac0d08e431a1a377404c886910d621d434587210cca20743ed82a300d204f40d7402588e653ba007c025001e305a004c5230011016614b8c3c801f00940078297092a30f2012c00f00e6026c03b848f035a001c04f8c23183e390c434886b10ea235c3ed87b1004a01640948c2d1832031c615409f8a46308a04dc073185101de0e68ba880e7003c088807300ee0712048c523176d01ce03b8073091e027c04880bb03ce1604721809b018e21aa0f3c00703cb0a5c64a40bb800e0a5c9fe409b86e2002c14b831f18a101de24e807380e6123c03b80070176015a039c3710136073424d8077000e01cc5e08bb702a352442c1852329e101ce00380bb193632bc5fd80731bf902ee0578c9901d2148c6ee409b86e21234003809b039a2ecc5df8bc1174e05445db409b843a06b404d80af017632120f0c29717e907160e6803c8223003c14b84951949043e0a780b3015653fa007c1c5182e071458481c503ca043c24e800f007616041d8811106be0b446138c2124963ea460f4111893a06ec1508110801f043c1cb849d001d043e0f3803b021e0784616852306ea1c4c76e95bb09f615947d48e4e821f148c721886910d621d446b87b1004a04a47308da71c6e07f408741e7853637dc2b481e683c333d40f08cf683cf37dc0578df883cb30a40e2c295038a2c2a0f1c48d000d07862b480ae838b0ec414a8371038a00ec002858127ce2c7458f8569015e00645908b05063e188458641c5852a0e5c58e8b1f0ad202bc5a9849d2b81070e390904e8043008443541b7852a2c820dacb0b03670a6c5ff4107820e04cc14341b1891e00b20d5c32111ed066e21f86850cb208e432641938942147c109419183ca079c40e40c5870203120c7c6f106ca11720c6cba302fe2eb20c4c72118a5061e1b58369174d060e1b2836b175505ae25084c082a31164a4840878dde1284a5a407d80fa021c631407d852e01f2076cbbd0e262eda074ccab0e26326205cc36b042d00b601680b902d64a940168151017205ac6508c7d0ae203a458c80a7187608f41c28bd72a76328c0768c9e82d7054463e8ca102d6327c0e88b19014e30ec2b8886111a6168c9d5936482d731f46508571184a05440168bd702d62c640538c3b2806328c81787e722fe218464f416b892a00b205ed3d5001902e6016816b005a054405e8c0d18fa32840c181d11632327c05c86670de21dbc9b24183981a32845eb8c9f0de23c9c464917b11ae500c1cf8ca2817b303461280bd17ae05440e88291163102f66128c0d02a231f465080bd1876029c0c68b18817b30341be81a3046e02f45dc82910fd505ae61d80a7092a2c620a8cc6118fa00b464f84951632029c61d8151194215c41e186f110c20a6c5eb83ff11a6303462785a300aa10b45dc415198c200b424a926b163103ee1c8925881e70a740b540458c462fda01cc03918360cd45844039852e0a64587402d82a2327463e8ca1005a303407d8bb903a60a7c58c402d8312328463e8c9d02a200e40228b19014e30ecaae88c9005a328c0e783a117ae4c74612823d2ac100b60a88c7d193a011458c8ca10cbe029c61d955d11a20e2442788c922f600e42b881cf17ae00b4059845b0a820724a918c24805b00e463e8c9d008a2c6465080a71876557464f88cf1026069407993c719421bc41b2823d005a482c2a182ab03de19d416986a3063a559c62740f3a3464f1a022c03903a6054201cc151194231f464e8bb92a522c6401c8ca32b2254a40224039977206240a88ca1193a) (ReplayFast.packedGroup 6 0x2c82019c00b28060084005801d0b02003c004803300ee021c05e80a90122031e6fe8f11190102461be858110d245ec04881be817b15a42b58bbe8153003c00e800b004200242478032812305d42424087891e01fa03bc1d3006500d60908c7e80670c9c159858101fe21a4435917b006601dc1be803521f206fc7e6824b11c62c6c58f8b0102fa0eba03bcbdd1dfa2e8a019c0ff064e0acc0d2803327e63f8c0b280752a3a02a4a0581fd01c6021c01ac86910d645ec8bf90f91636024458f4033864e0acc2c084e3190e03e4434886b22f6214c019837d21f206fc58e8b1f08922c540ba816b006a053c36a403397b62f7404381108043002c00e800f001202f401980c706fa05b42b481d300ee12cc010932702fe05a465640c797b62f2c5ee8bdf06ee031a019c009001e007405e810f22f6235c076803317bd02f60059403017a002c00e800f0012123c10e807f06fa049c25981d301160082093c1d300ed01fe2c08bd917ba2f44925836b00fd00864a58c5318aa2eb42918569004101de2718c8701f2344cacb886b031a05fc8bf807718a902f600594030012007400780ff10d245ec07680bc82232f4c2298bd081eb32ac07a8b1c821f21a407fc5812906167c2b48caa81f3025c2c084e3190e16742b48c8e81db3ec41578b0c810f16045ec8bdb17ba148c2b491cf0a762f144358fa9207e214c0438bd2818b1d842c99372811705fc108400b801223840054081827e076203ecc45264e31a2020c56702a1002e00e858109c6003c004807d01020dc402082971776329c9fe800a808302041b8813f00820a5c04f8c8b052a147458d959703c205fc0458c50810316045e68c6312a2319c0b88b0f018a2ebc040836b0a42492c62c849918b503165e68c6702e22c3c2b4837d09c604fc1a3959702fe31140458be8812b318c60191cf18cd02266249327190901f603e800e803b0224004800f003a0254a0188f317aa0df40628c7b192e326c17e917b11ae06fc780882502ea1c3401a8c4c818b126c01340958012007404480c500762f542c280ed192a326432f84d1012903b601d848f18f50316007808918160a4c64a409583a62eda044c09500ce0222061ccaf19222f049ea8cac8113003c0f18088817f122c0604089800e383c2ed8007000a161405f8569091603043f0859d10d645fc583808916922e3c3778b98817f001c24580c12b8a1f8458f40bd97b20a6458140958012078c0338126803b025400e8495004d00861b585852a1a565c2ce91cd00e1002e0058319004102560038095091e009a04ac095000d027e2b485651d8d0256004848f03b902062b5837d0b0a565ca86859d00c603bc435917f10c60eb200ec00f003a019c0f28c5e80430084209407180c604ec0d7400f982e00240078071010230a404a8ba90ad6027c61680c502a2308c24d8006813f003ca018080812b074c03840818012003c5e3858500e2074c0408c1f01fe3c42040c081091603e2040cba90ad600245e385851852003c2ce886b01da15ac0048bc70b0a1674435917f0fb624ec1bc95972a1a05dc0bd80bd185501c60388bc70102042c6148093012902062468071813e042c5e38c29184e307c2c08f110ace024c434886b185a45ec8bf8fb1183230ac04080710cbe0bb4061409f83ae30a405f800500763ea481f809f0b0200640a7859d10d6214c615816b184102fe5e380ad8b0a02066138bfd239e30aa00cc5690aca393a007c009003a306c040800718462f1c6148c1f0b02003c1b985670b3a21ac8bf8c2b05ca00640ad94b10dc60c645f1865716722ff2040c49b091e001c60d8c23178e307c0078567033a05fc0408c1917c6022c0ec401d80120772007c4e3013e30a2004c00f001200740e88c1a803b002460b801d015a002405f406b99ee33c466d806b19e902fe05f8c2d1852160c0e78ba90ad6167c434886b11ae4d24076cc1905660c9c77e8c2a817f30a405f8007183e308c04f85670b021664435917f039e01c205fcc2718522c240e78c2b175211e47c58c2117fa001401d809f0b02520c2688ff710d6195c37187db097a043c96840ad815a500c0568009001e127471140ad815a074400e40ad8012007460b80ad183e2c2461681cf017d02b661580ed004e16042b48c29185a027c0e78ba9015a19c472194f310d6306419382dc81db069c0e78c2b000a30a461681870b06176c1688c20815b2c245d494ed17f90076004800f1835002600481d1003a003c6184009803a2c2c00e800f001230c4a0180ac818f15a40a840038a461c4c00140ad853230f2034c86b012d0076034800f003a07440e68baf0ad6319424e8c6300ce317c6fe886b22fe123c62d857318cd019e2478006803b019c03480c7039e0074580849d16363ba401d8581000a4f9c58e859d10d61f6c8bf8b1f0b2e1d840d393d5148215cc4d18b1501662c4c32b91030156478a00ec067018e01a424e801d0532329a00ec49d007616040e78569015a167c43587db22fe007452092d12772268c059814f0dc6195c7c083a6815b00ec2c085970ec2069c0769103015602b407ec56909a2167c32b886b0b5a478a076c569007616040e78005190e167443587db22fe02b452092d12772268c059814f0dc6195c7c0804a815b12740e7801c80cf01a424e806701da2c6a033c0c700d2)))) (q (q (ReplayFast.packedGroup 6 0x4403282c10006529400880650582000c0e980bd001a1e2c0238007032e1ce403b807f0056004c0b7886b222646bc0c64077800e2f5464c8bb72a6e326a033cbdf095e2f2a032c00d03ba004416080032a5600441608003010a0e1411e832d0076003407f886900ce2f0a023c23d070a021409b804703ae03546db86ba8023004416080030bfe01dc003800d11e601942d980890a4632042fe8caa811301dc003800d0582000c5ea8c9b01121014464406580ee001c00688f30582000c10e859d10d221ac46b917f00ca02240478405190a52c460a408f99563a7c657408998f63264a588c0a810f2f542908bce80e701cc64d407d97a614745ea407b83461674434917b10d60e0468695bb172e541415186490c0a1c6427685dd280e02942214077891a004203ac00d03b101b66538c13053a319a022c007011231ea021c48f160500d603e8c5e80230034008821d008a1604015886b22fe01b404a8035053a304c0218c0680db004410e800d008a00ac435917f10d245ec0328fb100da0acc16080030716160419390b300c2004410e800d008a00ac435917f10d245ec0328fb100da0c9c2c082c10212000a036cc49180252c462a406580f62f42022c00717aa31ec64a8c0b00da3262015c581018d00a61b98379188900960328c94803701145fa4011891e004200bce0f0bb5004600b82c100061c2c1608003001a077400b81370022075c0b28025005223cc00d80268053530cac64025802e00340ee859b0022383c2ed80270e72122c29b8024802f004400681d70582000c70782a7002e1e2a00dc5b327fa148c8e78caa802f3f8c065910f0b261aac88184a9084a00aa008c2c1000600a43858029001a0b0400181dd03ae383c1d1910f002201d41c982b305c64fcc00d814d0486005c36a4075801a075c2bd802903ba0e8c70782c1000601d42c98445270a031430181ed028e1b5203ac00d03ae443c2bd8e0f00521d8416080030b1e111435580750a0e49ba008c00d03ae443c0ee83a31c1e00a4160800300220acc9f992a904860f1c0a14011801a075c887857b03ba0e8c70780290ec20b040018593088a1aac283926f00ea0434089819703da0042014c00d03ba021c014878b003a009a014c2c10006003401481d70af6443c2ec80758b1a11141844067aac22fea014c2c100060a1c16080030f1604dc2cd80bf0d02122c29c809d023e00a2032c29d1815018660a8c850bfa32ba02fc29b18cd011e11e80608067026c634402996422c545868565076d00960099170803b138c39c80130a66321c8b84013a50e0624656400d801a0b04a6c80028023542c0ea400d8582000c08a82c100063b94012800d09c60b040018011003a00cc7f181cd0722004c92c827080270b04001801d001a138c0088033002600940b285790052122c01783e70dfe0f3a014c00d09c615d2012c2c10006004400e8033004a1c2c01440339f2a0192014c025001a138c2998c8720e20b04001801d002204dc0e68391241a0e6401480ff2396019a014c025001a138c64385330e7245c41608003003a3b940e3907121ee06ec0d3857b088a15840a59451261e456408f91270c164b0200ec2c1000600747724021808e316a00ec0250582000c1c8800d09c6004409b81df004248348078013003a00a402f90710732039c019405f8b02138c29180bb1a2a012a019c67b21ce45a48548251006500a600684e30051008669d818b065206141218021005500ce06b8c06803b00941608003002204dc24781de8023007416080031dca0b040018011039e00cc1c8840d066601d414140338022073401281cf001a138c16080030a66321c02f853b10d645fc01981f700cf160404a80f3006900ce96f803280bf073488793f10067047c582401180660b04001873f0582000c0088ee4809732ac652924b1901004603b821d00ce00cc160800300220acc0c581850096017c047404b806601dc0128067043a0044159804b0582000c1c8867b0d5202449a282870506090c0ac8167015249f4177820d020d02a637f86fd026502460d38391056649a4048835704860564a8881310a1102461759093049e2f82025c00d01f221ac8bf804a80230b0400183910666483492c800d09c6004c2c092a9029e167c43587db002101de247806783be00ce1608003022a009416080030e160b04001839124b20094160800303a2166c0068ee50b02138c96f900f0026037c08e93e71dd2167443488d716423be458640258582000c08a82c100060a2c3c540218406543c936400d804200340e880268043078c00681d10216009c00681cf034e176c01d80bf0a7621ac8bf8025163e03d458a8187281d00761608115000500465d281af06ce2f82006c2c10006003400e8033000e31ec09a8c5f1936159c08180111ac5007600e82c10006003408180210066189c62f8c95053a302c0fb80d3024a313434083b7193500ce247800c8043019c006401d839a00361608003004e001c0ef83910782443c08082550add002e28e8c788007002c00e8581001e0024010838305660c9c019807703a6000c1be8091096603fc434886b22f642cc3ed81bf1f9a263c5e08caf02fa05e4006409181f221a443590b322fe030a03bc32705660e0c0018077021d000e5ed8bdd00062f7a043c78b0b3501de8bd90b321f2) (q (ReplayFast.packedGroup 6 0x10e0e981a5001a010c0228171161501162c281d3034a0d94022817124962c740328b1305a2054c3838b14808b329458d94d30fca0aba021ccab163e0abc2fd917b0176571c43485db091631bc29d4029808600a40564043801a2f6c5e48bdd178a2f645d1819f1f16010c0654029817a00342c2837d008a060c03d8bab17fe30fc61e886305a200a203dc00d008a060c2c2807b181e05c49258b07091e301a03dc585052632945dd819f0de2038c7c8848f163501162c280bd008a17ec641848f163d01de00a81d680db2efc6558067191d019658f819f1639018e5df819f1779015e0328b0a805716043174021846e4b6a009cbdd002632aa00ac48f000e00842c280150186326402b8c95001a171c61c4015802a003461a8c83033e320200ac057001a005401085850056310461e924b03a6060a015c01503a600842c2805700c600ac00d94a5008900ae010858500ae041c00a806303a600aa031c5c700b3067c652402b80420df42c28057017600ac434917b038203bc0df817d10da1eac43787ad108e21ac3ed8987177e32ac653861b1bf6148c0cd85df00f6124c63a40578036500c00a4045977e0664609403d995e067c6564025817630d46428c83031e320200dc02500421614003801b0186326c788840510d1006e010803d2b6a01142b3808b003500f600a8021007a04b4012c49500ae001c012405780b2005401080e100ad016624a80210b0a159c029802b06fa21a4435886f10da45ec46b87db108e1eb43d581bf038201646548cad0336018a01ec1d30079018e29184951952000c621898f004203bc0be8567002a074c07c8dfb0c36177c03d808280b34c6c3128ca480a7159c6168205185100f6687805700a632b45de8c11007a050202bcc85040a3202029c5231bfa21a446b8e9f1782024460a401b98ae05446294015802a008462d8585092a318c00680df18610056029801b1da60052029c12f00371254029800d0035014e24a80210b0a042414b80d3194d006e02c800e802b00546348021000e326c0068c4306b232142b38373010a32b200ac0210702005462d80c70ace05446324015801a001c00a801b186900560068021092a005461e80d11881005624a80bb00a600842c2835901c6018c02b806d01a2048400a88c880c74c9c0b680d118a1015e010858511ba0bf200dcc7b0a5a320200ad32700ea005400d815480a7014c6168c69092a015a029c02100fe1254082806300a6307a031c0210ace01f42b381010042161408c800f1276309c1ac8f11053a103c7b6904f10d221ac43786b30d061a1c35a917b00ea16840318014807b01dc0484021804200f2072c15117b500860e8802081c7001c64a80fb01850086010803d801a2f240038bd517ba067c5ed4021839a0082012c101193500860ec800d092a00f41c88103004230c461e829d24b22ffa010c10b000e038c01280e501c6043407b802118fd03de2c080071e2221ac3ed8f0d01ed04365d3829d177503ee2e38c9881c7040c07d403d892a038c01e810b98b6031c631858101bf171c633403d9a1e001c01e80df03ca308a06fc58101bd00f601e8ba881bf037c084c107183d037e2cf8371052e037c6534107984e171c615410598b6306c3128c628203001c6118c950c4a030a07ccbb317522f043128bba81ef302c60a852d182103d66118c2b033e30a2076cc1b185a14b461440e78a462ef2071c00300122f2206fc36310d61fa443a40db86e2021206bc58506e606aa06ace1f2312534a069c5690eb60dcc2c281a306b2474c2cf826d10d621d43e6917f0f62497c162951880c71d7403181a309da05e438c880f088203dc3e3823b0baa0ee43e683bd03e20b142f140d186be15a42c284bf0f2d032e0038bd4818f001c62f40398d5e00e2062c56d096902962ca80a48187001c63d407f86e601fa060cebf005902ee10e802c80070b0400140a98b1612da052c1a70b8902762cf886b01371f6c8bf81290171025e59494eb196502462c285670329023e2f68702811316148e785fb096d00562c18014810b160429183da8103108c04b401586ea005203fc38106fa38fa01ac75d0a4200d203ed1d304f2358a03dc0db0c46115420884ef07c217843aa40778fb201d68bd88d709d65412039c0470a5a3a4a038c4d50b3d019ea9887db10d614a42668212808f3be43d7867c806b0264332807a80532324469917b0b4606fc8bd875b034607040c880708027148c009401d8266046c144401b86e60d6c2c2859d002a006c09c886880370d6c2c281170b39004e1bc817f02e614f4acb40118b2e16a4681400d80220b040018065001a004c08281d9071608f40d2812a8027019400882c1000608f400680130036521c0688007043a23cc00e813f0c56195c0238029006a05bc7b4835f0eda2324469917b11ae21442d0859d27c63c040394047800e2f545e6807d00cd0076009807480370044160800300ca529400987950022003400d800711e6011c040801c8037004c3ca80110582000c032823d001a03548cd81d91f52126432280c10a72458c00d8bea808f001c00980110582000c032823d001a2f5463d8c9718be313418f8f1110ea1ec41238bb70b9e2fc2009c0110582000c032823d001a0e1404281d3008e521c068800700ee1ce400983a3214a057c2308282808f) (ReplayFast.packedGroup 6 0x78c5db401b802e002c007837f000600240d3801b005215ac27281fb18fe32942ed8151192900a60018009001e002c00d81a700222eec5de80f90432176c46f8079176d006e00d8d1303f5006e0148ca4802f006c005800f00060744774801703f6010200bc37f002d006e0059265001e006c018848f052e01062468b1a8063123c587401b86fe004400d8017800e005c58b400b8006073c02080030062046400781a70016009c2ed829518ba12342b281fb18c5002e0208031001e0a542468c630916086462c800b11bd01060188041052a0232020c031000604640038027001e002402085670182316c027807280830464003802706fe054414a8c648063000c0e78003039a0104018805b83c6009a020c00f06fe0054018848d002d00c658782971635003e00880350062003c5e0801100060024aad8c91034e00f42ed8c9a806b00446574031801e000c0098008803300c4a9840138026004400d800717823214590802b00e1004e008856b0ace3442007c003002207340db81ad037600448e24003802a000a005c85105f1000e0018bc70006002c007805b06fe00ec5ee856901c9003e001801880172c0c001c1d70016004c0d2800300ce010400785850d5e01940358451092e30ac2b48365183a00d45fe406b8702003c27d8c1f1856017425c4067800a000c041405d86ca1d742c281a310d221ac46b8075032245fc3bc877701321dac38e871900a7192437b85f680070694005800300810096008803c8007000c00980530c321234008802480a7000c03d4041804e00be2ed8006802f2c740208b128017004c00b848d000e009c005806f001d002e003800b004d005e009848d000e009c0018b151616020458f400b8182186400587e08027004c5ec80530b06017401d8013002e00bc04b8d32805f07ec2b58ba2802f01740178067002d017600b801300a62f1c271821911be214429d848b010d014e0098018805f004c00c8bc703f615945e9401980222f7a00bc01100262f7c5e3862517a1004e02e801700a6004c03b803b004e00642c2801100fe076c03540198b0a004403f806b0b0a0e0400c857b034a167c4348f6d0d02103c07584450b1a028c06794d5005e13fc27b81bd01b206e49968cce80ff53ac5fe407780ba024c00b8c2880df30840408c2a80bb019400bc01300a60abc02e931d00de027c8bd88690a76005c9fe406f8bf6014a02fc0b1004d017602982af22f621a400985fb0ad6017c02e806700d300445e04067834a176c013405d8aca017202fc011290632b202ec0111921014e5848053163e017403f405380222c82009c01300be307c00380270022014a032c0111859017e30c805f263a31fa02fc61900223212009cb0900222c8458d862516250046006801500ca00440da805f0026412a032c013002230c202fc0150022002402f404b90d60f2404d404381be316a018c7db00d100a65dd8067191500860798b1b0536303a008c015004200a401883650582004c002803b00f616040cf808118ca323402f801100960d4c14a80f48023165c0b1801318ca40fc0ae8295185200440c08149080100c60108031185652940108031185608f4655801318ce0d6458f82a1194e17d407580d706a62f72018c0210026319c00a8cab06e2387c415885106b200ec17c80db18ea122c05d4021802a008458e8c1100260a6c6324021808615a4009819f0de2009c01080d507fe0dc4037803118020a6c58640218086534c014819f004e001c464805f06ca1d6c0d282c10026300ca7385db09160a3401085b90a720cbc154901280bf004c0ee40439826010c009805e8053005400981de8043306c0108c4480270054014952b00ca004ca01807700fb00346208bff187a3e2c0e78baa80ef00340098b0a80cb004ca018045801a31045ff8c3d08ce2f22009c0450026411c0144045802600a4022802729ce001a022c581039e01f2009c0650076160402280bb2806167c434917b00260d940cf804a802716040148bdd002631540648bf880cb01140038065004d0116014952b03ae0694a01876100ca009c03b808b003e1614022401f8ad2473c2cf801f1821022e3b0940303ae0694032802700ee05846094077994e2f6465283650b0a0b443838c8a80cb500c032805900ee021614f8c1280ef16048e7807680fb019403194eb182601de0cf8c10805301dc0e88028807f1604653803f194900a6014800500ee01f40428009053203d2042c077001200a40028065004d01f60148005004e01dc004940300b301646534077805201dc0e9800500fa020e07a800e80fb00a403b81d3000a009c2c081a50006500c3b0807d00fe020c0b88bc90102171c1b28bd317a21e5c2bc903f01ba195c2c984450649020e0e9800500f6009a03fc569019a2c6a03ec02900ee074c002802717ba2c7c87c85fb22f602ec43482f901d101ee0328b0a8087005458f40298052073c0149403008601ec6138ba917fa3e2c0e88b0880f700a40e880290012010c03d8597034e1d8403e8ba7160e556ca948c09180e02ac2ed9103004e160407e407d80520024021829300f7500c6078bbb00f6074458d407ba8063e443788ca4808700a4a018ca718260a7c0e88b1e8053500c3b08029008a010c0564045834a00345ed8bc917ba2f145ec819f01e2032c0a987072911))) (q (ReplayFast.packedGroup 6 0x3400b800f2342233c42a8157003a234c2d186f10012447c520814f0166122c8f18537011e137201dc1c90fce46a40064039801600de14f8012806b00940054031806200840118033a52a007a018c119016d00b62468008804f002401681cf005e009c00d848d29ce0cd2013c48d004d00b6004800f005a069c01885db003900c6aad8010805b00b400c402f8006002a016c003000900ae0098f8b00210016002800a8053001400c4003800606c2013c00309d10096001827c8047000c5eb40218006303200fc003184900760018c888037000c6304019800630ea00bc003192500560018c4e8027000c64e401180062ee2007c003194100360018c9e8017000c58c4009800600b2003c31d018900160538003801a0054002800b0b06000c003800e8007001c01d8581000a002c00880030a3614742908057186e30cc2698009186900460038c40801f015ca758bfe800b001c0028baa801700446218007802a001a004c5770ad60f2404e40078016146c009856b0012160c003800f002e009c05f8577094a32ac05c8aea802f15ac28d84e3190e23046558577009603fa007c0130012001c2c185230a5600ec007848b0de236047c88c04801f003c58f4007800e005c0134013800a2ef400280e7002614ac8ed4017a7ce148c2728c808027001c5db4009802232fc24580088017005400980170015000e001803b05b6390a00bc3630ad6000c00b80190b0602642ce865710d61f6c8bf861b10c202cc58e91a329da304200cc025007600445908cad2a4e305200bc56b000600d42c1859d10d221ac46b87db0c362c7c65580b5182600ec2e588708017005c2b4800b0b061674435917f000a21845de4017800a2efa009c00503bd002e00280688013004c002c003000a003400b800b003230c4004802303650026004800d001631042b480191862001408c8003000e009c14d8d6317122ffc34087212ace30ba00cc009001600340018017003230d40118bff1882250c3578269015200a200cc01700060e14006800b188200242c184b90bfa21a45ff823d0032558461780551791002e00b8009000a000c005801b003a15a400f80230b06167c14d88750142300200fc009003600742b483590016005c35780050232000c1348007004e011c4a58c490972358c5c4886b0e3a1c648bf876b00a61db200ec01b0012002c62a80050232011c0138007091a005a00dc01b0ad2005c0048583000a04642cf805b10d2235c00d85690016005c3578009000609a40088ef90066073c5e5838100b9006e633800b039e2f74001838518aa002400c8c1306c2551c655401980120dec00b80050232000c01d80230e4202ec827400b801200140058019003615a4057829b1821006e002829b182500660058009000a006400e81cf0ad2160c2cf886b22fe534c608897f0035007600c85690012160c2cf886b22fe534c632401b81122f6a00cc0090006319c0e78bdd29ae2fe2005c0030016005e00480050232006400b801d07e2011c01d8020802f00242c18005006e0254017801b194e00dc60789770012160c04a800304d202a400b401b806e00242c1801f00120064002801b0006160c01b8095070a04640d28c1318aa0d840188027039e2f742ed95c7005500c600480190b0600dc04a80110061006e2c1801b01c500de00c8009001a001408c803b007200dc6208c2f0ad20dec0e14039800a046401d80190012318c6289327002d00de0028119007600242c180030036037401b8365235a1e5a01bc005023200ec0088c67006305b4026401b8b0602ec2cf886911ae3be462a85c71891006600281190032007400d8020803b00341508c3c8037006400281190076006c02c40198012160c0028019012a00bc00280090b06006404a801d194e25dc60785690112005a00ec0050012160c00c801f0109006600c800300030e2c0d2823d04ca40fc06e825f0a86000402881a90039006600480050232000c05d80191ac61a04ab38020803302ec0048583000a04642cf886b22fe21a446b8007004e003400c8c41187a30d401b8c3e803300443c580050232001c01380bb0012160c01f80430de6073c00c402f80fa0112015c2ff23e900a60e78bc880332fdc0498bc2802f073c5ec40098022005c004801b0031005e008801717be15440088c850ace0014003802b0b3e21d43d8801717be003462180030cfa315c00d8ca900aa0a6c60a401b8542001200cc0110a9a005e0d280050b0a005c008800d188632bc1b28119007a32b401382d10bb6324200bc5850022003462180050232000c0038c85004e159c2cf886922f63ec462b8caf00c2171c654800b8d3e559a004c48d1951001600a81a5002200345908b1d00ae2c7c03d858306ca2c5c168802f1629000e0028029002e1234001800b0245000e00181cf00060734002805b00060024005801101d9001600b85830006002c00480190062074400d8039000a03d201ccbfd29d62ea200dc00303a2006a018c00b0052309c1508c1a8053005400dc00b161100660058003184e073c00181cd0071005e0058064801f53ac609400b802e0464005800f06fe000c00481a700360064017802909ca009c2b58151091a3202014c063176d006608c8029003200ec03686432ab63e4460440198ad6054400c8c8c80532ed45de856502a2) (q (ReplayFast.packedGroup 3 0x75c01080050002002422284e3001a009415380290232017c81f800f003a000c0a780070029001600d8025072e1e52001c0010026007c08c82cf006900060018009091a002c009800d000a006400b802b00460c1400a8589006600240188001002100c6002800b049606b400c800f007600c2015c0050032003400b8009034e0e1c0e785950022064c00e8049091a00ac01a81cb054e440c05283d1007900ce004848f005a00ca010c037004100ce01c80208057004c007803f0006073c005802b00420a64019403f801200fc24781970026002400581d70003000400fc299003d00fe009802100060a7c005403d8032) (ReplayFast.packedGroup 0 0x2f005a001408c8001004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40746 : (runProg 6 (evenMask 217) (s40746,get4 s40746 0) p40746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h64 h76 h80 h83 h88 h94 h103 h104 h112 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R Z6436 u83 83),(R u1 Z3 1)⟩,⟨Z922,(R (R Z4302 u20 20) u124 124),Z922,Z922⟩,⟨Z1822,(R (R Z4954 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u49 Z2578 49),Z5439,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3774,(R Z6672 u64 64),(R (R Z162 u12 12) u20 20)⟩,⟨Z1167,Z4480,Z1167,Z1167⟩,⟨(R u103 Z2016 103),(R (R (R Z5026 u12 12) u76 76) u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2787,(R Z5652 u126 126),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z333 103),Z4014,Z7275,(R u103 Z333 103)⟩,⟨Z1380,(R (R Z4733 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2223,Z5150,Z2223,Z2223⟩,⟨(R (R Z2993 u124 124) u126 126),Z6010,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z533 u12 12),(R (R (R Z4110 u12 12) u76 76) u124 124),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1569 29),(R Z4856 u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2383 45),(R Z5318 u20 20),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3258,(R Z6182 u83 83),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,Z6524,(R u65 Z28 65)⟩,⟨Z1029,Z4347,Z1029,Z1029⟩,⟨Z1852,(R (R Z4972 u12 12) u76 76),Z1852,Z1852⟩,⟨Z2642,Z5509,Z2642,Z2642⟩⟩,⟨⟨Z194,Z3823,(R Z6706 u64 64),Z194⟩,⟨(R u24 Z1221 24),Z4552,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u45 Z2084 45),(R (R (R (R Z5049 u12 12) u76 76) u112 112) u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2827 103),(R Z5735 u124 124),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u24 Z365 24),Z4047,(R Z7581 u83 83),(R u24 Z365 24)⟩,⟨Z1426,(R (R Z4750 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2247,(R Z5195 u20 20),Z2247,Z2247⟩,⟨Z3018,(R Z6050 u83 83),Z3018,Z3018⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4132,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u80 Z1642 80),(R Z4903 u126 126),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z5336 u20 20),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3323,(R Z6232 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,Z6564,(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),Z4387,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1880 45),(R (R (R Z4989 u12 12) u76 76) u126 126),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2677,Z5544,Z2677,Z2677⟩⟩,⟨⟨Z269,Z3863,(R Z6847 u64 64),Z269⟩,⟨Z1307,(R Z4610 u124 124),Z1307,Z1307⟩,⟨Z2159,Z5069,Z2159,Z2159⟩,⟨Z2871,(R Z5805 u126 126),Z2871,Z2871⟩⟩,⟨⟨Z429,(R (R Z4068 u12 12) u76 76),Z7727,Z429⟩,⟨(R u29 Z1483 29),(R Z4789 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2303 45),(R Z5220 u126 126),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3054,Z6094,Z3054,Z3054⟩⟩,⟨⟨(R Z748 u16 16),Z4204,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1734,(R (R Z4920 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u113 Z2515 113),(R Z5375 u20 20),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3373,(R Z6292 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,Z6630,(R u1 Z92 1)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4434,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u104 Z1963 104),(R (R (R Z5007 u12 12) u76 76) u112 112),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2749,(R Z5586 u126 126),Z2749,Z2749⟩⟩,⟨⟨Z295,Z3886,Z7016,Z295⟩,⟨Z1347,Z4680,Z1347,Z1347⟩,⟨Z2188,Z5093,Z2188,Z2188⟩,⟨Z2942,Z5966,Z2942,Z2942⟩⟩,⟨⟨Z502,(R (R Z4085 u12 12) u76 76),Z7820,Z502⟩,⟨(R u29 Z1505 29),Z4822,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2328 109),(R Z5275 u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6142,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4246 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1773,(R (R (R Z4937 u12 12) u20 20) u76 76),Z1773,Z1773⟩,⟨(R u49 Z2532 49),(R (R Z5408 u20 20) u112 112),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3456,Z6392,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3545,(R (R Z6448 u64 64) u83 83),(R u1 Z15 1)⟩,⟨Z927,(R Z4310 u20 20),Z927,Z927⟩,⟨Z1832,(R (R Z4959 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u49 Z2588 49),Z5464,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3795,Z6680,(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1198 u88 88),(R Z4502 u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2029 103),(R (R (R Z5037 u12 12) u76 76) u112 112),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2796,Z5662,Z2796,Z2796⟩⟩,⟨⟨Z340,Z4024,(R Z7291 u64 64),Z340⟩,⟨Z1396,(R (R Z4737 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2230,Z5158,Z2230,Z2230⟩,⟨(R Z2997 u126 126),Z6018,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z554,(R (R (R Z4114 u12 12) u76 76) u126 126),Z554,Z554⟩,⟨(R u93 Z1583 93),(R Z4865 u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2395 45),(R Z5323 u20 20),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3299,Z6196,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,Z6536,(R u65 Z32 65)⟩,⟨(R (R Z1036 u83 83) u88 88),Z4356,(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨(R u104 Z1856 104),(R (R (R Z4976 u12 12) u76 76) u124 124),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2651 u20 20),Z5521,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,Z6724,(R u65 Z226 65)⟩,⟨(R u24 (R Z1227 u20 20) 24),Z4568,(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨(R u109 Z2116 109),(R (R Z5053 u12 12) u76 76),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2832 103),(R (R Z5750 u124 124) u126 126),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4052 u12 12) u76 76),(R Z7625 u83 83),(R u104 Z383 104)⟩,⟨Z1441,Z4770,Z1441,Z1441⟩,⟨Z2254,(R Z5201 u20 20),Z2254,Z2254⟩,⟨Z3038,Z6066,Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4152,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4907 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2497 49),(R Z5340 u20 20),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3331,Z6254,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,Z6576,(R u65 Z65 65)⟩,⟨Z1091,(R Z4402 u112 112),Z1091,Z1091⟩,⟨(R u109 Z1906 109),(R (R Z4993 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),Z5555,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z281,Z3873,Z6863,Z281⟩,⟨Z1316,Z4618,Z1316,Z1316⟩,⟨Z2174,(R Z5073 u20 20),Z2174,Z2174⟩,⟨(R u104 Z2878 104),(R (R Z5850 u124 124) u126 126),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4072 u12 12) u76 76),Z7735,(R u65 Z446 65)⟩,⟨(R u93 Z1492 93),(R Z4798 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z5229,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3061,Z6102,Z3061,Z3061⟩⟩,⟨⟨(R u80 Z758 80),Z4212,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1749,(R (R Z4924 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u113 Z2519 113),(R Z5381 u20 20),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3385,Z6362,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,Z6638,(R u1 Z102 1)⟩,⟨Z1148,(R Z4450 u112 112),Z1148,Z1148⟩,⟨Z1970,(R (R Z5011 u12 12) u76 76),Z1970,Z1970⟩,⟨Z2757,(R Z5595 u124 124),Z2757,Z2757⟩⟩,⟨⟨Z299,(R (R Z3976 u12 12) u76 76),Z7029,Z299⟩,⟨(R Z1354 u94 94),(R Z4694 u112 112),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2198,Z5102,Z2198,Z2198⟩,⟨Z2950,(R Z5978 u83 83),Z2950,Z2950⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4094 u12 12) u76 76),(R Z7826 u64 64),(R Z506 u76 76)⟩,⟨(R u29 Z1509 29),Z4826,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2332 45),Z5297,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3180 u64 64),Z6150,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4254 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1789,(R (R (R Z4941 u12 12) u20 20) u76 76),Z1789,Z1789⟩,⟨(R u113 Z2551 113),(R (R Z5416 u20 20) u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3463,(R Z6408 u83 83),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,Z6500,(R u65 Z20 65)⟩,⟨Z932,Z4316,Z932,Z932⟩,⟨(R Z1839 u40 40),(R (R (R Z4963 u12 12) u76 76) u124 124),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2602 113),(R Z5476 u112 112),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z183,Z3801,Z6684,Z183⟩,⟨(R u24 Z1204 24),Z4512,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z5041 u12 12) u76 76),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R Z2810 u39 39),Z5671,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4032 u112 112),(R Z7396 u64 64),(R u103 Z344 103)⟩,⟨Z1409,(R (R Z4741 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2237,Z5164,Z2237,Z2237⟩,⟨Z3003,(R Z6026 u64 64),Z3003,Z3003⟩⟩,⟨⟨Z558,(R (R Z4118 u12 12) u76 76),Z558,Z558⟩,⟨(R u93 Z1593 93),(R Z4886 u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),(R Z5327 u20 20),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3314 u112 112) u126 126),Z6210,(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,Z6548,(R u1 Z37 1)⟩,⟨(R (R Z1040 u83 83) u88 88),(R Z4364 u126 126),(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨Z1860,(R (R Z4980 u12 12) u76 76),Z1860,Z1860⟩,⟨Z2660,Z5528,Z2660,Z2660⟩⟩,⟨⟨Z244,Z3850,(R Z6766 u83 83),Z244⟩,⟨Z1278,(R Z4584 u126 126),Z1278,Z1278⟩,⟨Z2133,(R Z5057 u20 20),Z2133,Z2133⟩,⟨Z2841,(R Z5759 u126 126),Z2841,Z2841⟩⟩,⟨⟨(R u80 Z390 80),(R (R (R Z4058 u12 12) u20 20) u76 76),Z7690,(R u80 Z390 80)⟩,⟨(R (R Z1463 u76 76) u124 124),Z4777,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z5207 u20 20),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3044,Z6078,Z3044,Z3044⟩⟩,⟨⟨(R Z695 u16 16),Z4166,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4911 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z5350 u20 20) u126 126),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,Z6270,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,Z6584,(R u65 Z69 65)⟩,⟨(R u24 Z1111 24),(R Z4414 u126 126),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1924,(R (R Z4998 u12 12) u76 76),Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z5571,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z287,Z3877,Z6876,Z287⟩,⟨Z1327,Z4660,Z1327,Z1327⟩,⟨Z2178,(R Z5082 u20 20),Z2178,Z2178⟩,⟨(R u49 Z2895 49),(R (R Z5869 u124 124) u126 126),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z465,(R (R Z4077 u12 12) u76 76),(R Z7758 u64 64),Z465⟩,⟨(R u93 Z1496 93),Z4806,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),(R Z5245 u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3068,(R Z6118 u83 83),Z3068,Z3068⟩⟩,⟨⟨(R u80 Z811 80),Z4227,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1756,(R (R Z4928 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u49 Z2524 49),(R Z5397 u20 20),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3424,Z6374,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R Z6652 u64 64),(R u65 Z116 65)⟩,⟨(R u24 Z1153 24),(R Z4462 u126 126),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z5017 u12 12) u76 76),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2776,Z5604,Z2776,Z2776⟩⟩,⟨⟨Z317,(R Z3986 u20 20),Z7121,Z317⟩,⟨(R Z1359 u94 94),(R (R Z4704 u112 112) u126 126),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2210,Z5111,Z2210,Z2210⟩,⟨Z2959,Z5990,Z2959,Z2959⟩⟩,⟨⟨Z510,(R (R (R Z4102 u12 12) u76 76) u112 112),(R Z7832 u64 64),Z510⟩,⟨(R u29 Z1555 29),(R Z4836 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),(R Z5308 u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,Z6160,Z3211,Z3211⟩⟩,⟨⟨Z903,(R Z4262 u20 20),Z903,Z903⟩,⟨Z1800,(R (R (R Z4946 u12 12) u20 20) u76 76),Z1800,Z1800⟩,⟨(R u113 Z2555 113),Z5422,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3491,(R Z6416 u83 83),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,Z6514,(R u65 Z24 65)⟩,⟨(R Z958 u20 20),Z4333,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1848,(R (R Z4967 u12 12) u76 76),Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z5495,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z190,Z3816,Z6694,Z190⟩,⟨(R u24 Z1211 24),Z4531,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u104 Z2069 104),(R (R (R Z5045 u12 12) u76 76) u126 126),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2820,(R Z5696 u126 126),Z2820,Z2820⟩⟩,⟨⟨Z353,(R Z4040 u124 124),Z7515,Z353⟩,⟨Z1413,(R (R (R Z4746 u12 12) u76 76) u112 112),Z1413,Z1413⟩,⟨Z2241,(R Z5191 u124 124),Z2241,Z2241⟩,⟨Z3011,Z6036,Z3011,Z3011⟩⟩,⟨⟨(R Z562 u76 76),Z4124,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u24 Z1617 24),(R Z4898 u124 124),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5331 u20 20),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3318,Z6220,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,Z6556,(R u1 Z41 1)⟩,⟨(R u29 Z1057 29),Z4374,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1864,(R (R Z4985 u12 12) u76 76),Z1864,Z1864⟩,⟨Z2670,Z5532,Z2670,Z2670⟩⟩,⟨⟨Z263,Z3856,Z6832,Z263⟩,⟨(R u93 Z1292 93),(R Z4602 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2152,Z5063,Z2152,Z2152⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z5786 u124 124) u126 126),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z406,(R (R Z4064 u12 12) u76 76),Z7716,Z406⟩,⟨(R u29 Z1471 29),(R Z4784 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),Z5212,(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,⟨(R Z3048 u124 124),Z6086,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4184 u126 126),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1712,(R (R (R Z4916 u12 12) u76 76) u112 112),Z1712,Z1712⟩,⟨(R u113 Z2511 113),(R (R Z5360 u20 20) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3353,Z6278,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z6592,Z88⟩,⟨Z1128,Z4423,Z1128,Z1128⟩,⟨(R Z1946 u40 40),(R (R Z5002 u12 12) u76 76),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2737,(R Z5582 u126 126),Z2737,Z2737⟩⟩,⟨⟨Z291,Z3881,Z6994,Z291⟩,⟨Z1337,(R Z4668 u126 126),Z1337,Z1337⟩,⟨Z2184,(R Z5087 u20 20),Z2184,Z2184⟩,⟨(R u113 Z2928 113),Z5958,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4081 u12 12) u76 76),(R Z7781 u64 64),(R Z483 u12 12)⟩,⟨(R u29 Z1501 29),Z4814,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),(R Z5255 u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3077 u64 64),Z6130,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z4239,(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨Z1761,(R (R Z4933 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u49 Z2528 49),(R Z5402 u20 20),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3451,Z6382,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,Z6660,(R u65 Z129 65)⟩,⟨(R u24 Z1158 24),Z4472,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R Z5022 u12 12) u76 76),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2783,(R Z5614 u124 124),Z2783,Z2783⟩⟩,⟨⟨(R Z324 u39 39),Z3996,Z7165,(R Z324 u39 39)⟩,⟨Z1368,(R (R Z4722 u124 124) u126 126),Z1368,Z1368⟩,⟨Z2218,Z5115,Z2218,Z2218⟩,⟨Z2965,Z6002,Z2965,Z2965⟩⟩,⟨⟨Z525,(R (R Z4106 u12 12) u76 76),Z525,Z525⟩,⟨(R u29 Z1565 29),(R Z4847 u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2362 109),(R Z5313 u20 20),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3235 u64 64),(R Z6168 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4280 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1815,(R (R (R (R Z4950 u12 12) u20 20) u76 76) u126 126),Z1815,Z1815⟩,⟨Z2574,Z5430,Z2574,Z2574⟩,⟨Z3498,(R Z6428 u83 83),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R Z6438 u83 83),(R u1 Z4 1)⟩,⟨Z923,(R (R Z4304 u20 20) u124 124),Z923,Z923⟩,⟨Z1826,(R (R Z4955 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u49 Z2579 49),(R Z5441 u126 126),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3780,Z6674,(R Z164 u20 20)⟩,⟨(R (R Z1195 u83 83) u88 88),Z4492,(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R u103 Z2019 103),(R (R (R Z5027 u12 12) u76 76) u126 126),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2789,Z5653,Z2789,Z2789⟩⟩,⟨⟨Z334,Z4015,(R Z7277 u64 64),Z334⟩,⟨Z1382,(R (R Z4734 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2224,Z5153,Z2224,Z2224⟩,⟨(R (R Z2994 u124 124) u126 126),Z6012,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4111 u12 12) u76 76) u124 124),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1580 93),(R Z4857 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2385 45),(R Z5320 u20 20),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3260,(R Z6184 u83 83),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,Z6528,(R u65 Z29 65)⟩,⟨Z1030,(R Z4350 u112 112),Z1030,Z1030⟩,⟨Z1853,(R (R Z4973 u12 12) u76 76),Z1853,Z1853⟩,⟨Z2645,Z5510,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z195 1),Z3824,(R Z6708 u64 64),(R u1 Z195 1)⟩,⟨(R u24 (R Z1222 u20 20) 24),Z4556,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R u45 Z2090 45),(R (R (R Z5050 u12 12) u76 76) u112 112),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2828,(R Z5736 u126 126),Z2828,Z2828⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4048,(R Z7585 u83 83),(R (R Z375 u16 16) u40 40)⟩,⟨(R (R Z1434 u12 12) u20 20),Z4754,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2248,(R Z5196 u20 20),Z2248,Z2248⟩,⟨Z3021,(R Z6052 u83 83),Z3021,Z3021⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4136,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u80 Z1651 80),(R (R Z4904 u12 12) u76 76),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z5337 u20 20) u124 124),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3325,(R Z6242 u83 83),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R Z6566 u64 64),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z4388,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1894 u39 39),(R (R Z4990 u12 12) u76 76),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2678 u124 124),Z5547,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z270,Z3864,Z6849,Z270⟩,⟨Z1310,(R Z4612 u124 124),Z1310,Z1310⟩,⟨Z2166,(R Z5070 u124 124),Z2166,Z2166⟩,⟨(R u104 Z2872 104),(R Z5815 u124 124),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4069 u12 12) u76 76),Z7730,(R u65 Z434 65)⟩,⟨(R u93 Z1489 93),(R Z4793 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2312 45),Z5221,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3055,Z6096,Z3055,Z3055⟩⟩,⟨⟨Z750,Z4206,Z750,Z750⟩,⟨Z1735,(R (R (R Z4921 u12 12) u20 20) u76 76),Z1735,Z1735⟩,⟨(R u113 Z2516 113),(R (R Z5377 u20 20) u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3375,(R Z6350 u83 83),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3735,Z6632,(R u1 Z99 1)⟩,⟨(R (R Z1145 u88 88) u94 94),Z4442,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u104 Z1964 104),(R (R Z5008 u12 12) u76 76),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2750,Z5587,Z2750,Z2750⟩⟩,⟨⟨Z296,(R (R Z3973 u12 12) u76 76),Z7017,Z296⟩,⟨Z1348,(R Z4683 u124 124),Z1348,Z1348⟩,⟨Z2189,(R Z5099 u124 124),Z2189,Z2189⟩,⟨Z2946,Z5968,Z2946,Z2946⟩⟩,⟨⟨Z503,(R (R Z4086 u12 12) u76 76),(R Z7822 u64 64),Z503⟩,⟨(R u29 Z1506 29),(R Z4823 u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2329,Z5276,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6144,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4248 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1786 u39 39),(R (R (R Z4938 u12 12) u20 20) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2548,(R (R (R Z5409 u20 20) u112 112) u124 124),Z2548,Z2548⟩,⟨Z3458,Z6394,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3546,Z6494,(R u1 Z16 1)⟩,⟨Z928,Z4313,Z928,Z928⟩,⟨Z1833,(R (R Z4960 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u49 Z2589 49),Z5466,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z173,Z3797,Z6681,Z173⟩,⟨(R (R Z1199 u83 83) u88 88),(R Z4504 u124 124),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z5038 u12 12) u76 76),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2802,Z5666,Z2802,Z2802⟩⟩,⟨⟨(R u103 Z341 103),Z4027,(R Z7323 u83 83),(R u103 Z341 103)⟩,⟨Z1402,(R (R Z4738 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2231,Z5159,Z2231,Z2231⟩,⟨(R (R Z2998 u124 124) u126 126),Z6020,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z555,(R (R (R Z4115 u12 12) u76 76) u126 126),Z555,Z555⟩,⟨(R u93 Z1590 93),Z4869,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2398 45),(R (R Z5324 u20 20) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R (R Z3311 u112 112) u124 124) u126 126),Z6198,(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R (R Z3311 u112 112) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,Z6542,(R u65 Z34 65)⟩,⟨(R (R Z1037 u83 83) u88 88),(R Z4358 u124 124),(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨(R u104 Z1857 104),(R (R (R Z4977 u12 12) u76 76) u126 126),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2652 u20 20),Z5522,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u65 Z227 65),Z3843,(R Z6730 u64 64),(R u65 Z227 65)⟩,⟨Z1254,Z4576,Z1254,Z1254⟩,⟨(R u109 Z2121 109),(R (R (R (R Z5054 u12 12) u76 76) u124 124) u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2833 103),(R Z5751 u124 124),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4054 u12 12) u76 76),(R Z7627 u83 83),(R u80 Z384 80)⟩,⟨Z1444,Z4771,Z1444,Z1444⟩,⟨Z2259,(R Z5204 u20 20),Z2259,Z2259⟩,⟨Z3041,Z6068,Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4154,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4908 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2502 49),(R Z5343 u20 20),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3333,Z6256,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,Z6578,(R u65 Z66 65)⟩,⟨Z1095,Z4407,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z4995 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2687 49),(R Z5557 u126 126),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z282,Z3874,Z6865,Z282⟩,⟨Z1321,Z4619,Z1321,Z1321⟩,⟨Z2175,(R Z5074 u20 20),Z2175,Z2175⟩,⟨(R u104 Z2880 104),(R Z5851 u124 124),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4073 u12 12) u76 76),(R Z7740 u64 64),(R u65 Z447 65)⟩,⟨(R u93 Z1493 93),Z4799,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z5240,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3062,Z6106,Z3062,Z3062⟩⟩,⟨⟨Z776,Z4216,Z776,Z776⟩,⟨Z1753,(R (R Z4925 u12 12) u76 76),Z1753,Z1753⟩,⟨(R u113 Z2521 113),(R Z5386 u20 20),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3399,Z6364,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,Z6640,(R u1 Z103 1)⟩,⟨(R u24 Z1149 24),(R Z4452 u112 112),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1975,(R (R Z5012 u12 12) u76 76),Z1975,Z1975⟩,⟨Z2764,(R Z5596 u126 126),Z2764,Z2764⟩⟩,⟨⟨Z300,Z3980,Z7046,Z300⟩,⟨(R Z1355 u94 94),(R Z4696 u112 112),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2199,Z5103,Z2199,Z2199⟩,⟨Z2952,(R Z5980 u83 83),Z2952,Z2952⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4095 u12 12) u76 76),(R Z7829 u64 64),(R Z507 u76 76)⟩,⟨(R u29 Z1510 29),Z4827,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2333 45),Z5299,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3181 u64 64),Z6152,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4256 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1791 u39 39),(R (R (R Z4942 u12 12) u20 20) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2552 113),(R (R Z5417 u20 20) u126 126),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3465,(R Z6410 u83 83),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z6505,(R u65 Z21 65)⟩,⟨Z933,Z4318,Z933,Z933⟩,⟨(R u104 Z1845 104),(R (R (R Z4964 u12 12) u76 76) u126 126),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2603 113),(R Z5478 u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z186,Z3803,(R Z6688 u64 64),Z186⟩,⟨(R u24 Z1205 24),Z4516,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R (R Z5042 u12 12) u76 76) u112 112),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u103 Z2816 103),(R Z5677 u124 124),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4035,(R Z7397 u64 64),(R u103 Z345 103)⟩,⟨(R Z1410 u83 83),(R (R Z4742 u12 12) u76 76),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨Z2238,(R Z5176 u126 126),Z2238,Z2238⟩,⟨Z3005,(R Z6028 u64 64),Z3005,Z3005⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4119 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1594 93),(R Z4887 u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5328 u20 20),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R (R Z3315 u112 112) u124 124),Z6212,(R (R Z3315 u112 112) u124 124),(R (R Z3315 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,Z6550,(R u1 Z38 1)⟩,⟨(R Z1041 u88 88),Z4366,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z1861 104),(R (R Z4981 u12 12) u76 76),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2661,(R Z5529 u124 124),Z2661,Z2661⟩⟩,⟨⟨Z247,Z3852,Z6770,Z247⟩,⟨(R u93 Z1281 93),Z4586,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,Z5059,Z2136,Z2136⟩,⟨(R u24 Z2844 24),(R Z5771 u124 124),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4061 u12 12) u76 76),Z7698,(R u104 Z392 104)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z4781 u124 124),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),Z5208,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨Z3045,Z6080,Z3045,Z3045⟩⟩,⟨⟨(R u80 Z708 80),Z4176,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4912 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),(R Z5351 u20 20),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3341,Z6272,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,Z6586,(R u65 Z70 65)⟩,⟨Z1114,(R Z4416 u126 126),Z1114,Z1114⟩,⟨Z1930,(R (R (R Z4999 u12 12) u76 76) u124 124),Z1930,Z1930⟩,⟨(R u113 Z2714 113),(R Z5574 u124 124),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z288,Z3878,Z6894,Z288⟩,⟨Z1329,(R Z4662 u124 124),Z1329,Z1329⟩,⟨Z2180,(R Z5084 u20 20),Z2180,Z2180⟩,⟨(R u49 Z2902 49),Z5875,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z466,(R (R Z4078 u12 12) u76 76),Z7761,Z466⟩,⟨(R u93 Z1497 93),Z4809,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),Z5246,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3072,(R Z6120 u83 83),Z3072,Z3072⟩⟩,⟨⟨(R u80 Z817 80),Z4228,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1758,(R (R Z4930 u12 12) u76 76),Z1758,Z1758⟩,⟨(R u49 Z2525 49),(R Z5399 u20 20),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3427,Z6376,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z6654,(R u65 Z118 65)⟩,⟨(R u24 Z1154 24),Z4466,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2779,(R Z5605 u124 124),Z2779,Z2779⟩⟩,⟨⟨Z321,(R Z3988 u20 20),Z7152,Z321⟩,⟨Z1360,(R Z4712 u124 124),Z1360,Z1360⟩,⟨Z2211,(R Z5112 u124 124),Z2211,Z2211⟩,⟨Z2961,Z5992,Z2961,Z2961⟩⟩,⟨⟨(R Z511 u76 76),(R (R (R Z4103 u12 12) u76 76) u112 112),Z7835,(R Z511 u76 76)⟩,⟨(R u29 Z1556 29),Z4837,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2338 45),Z5309,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3232 u64 64),Z6162,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4266 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u103 Z1808 103),(R (R (R (R Z4947 u12 12) u20 20) u76 76) u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2556 113),Z5427,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3493,(R Z6422 u83 83),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,Z6516,(R u65 Z25 65)⟩,⟨(R Z959 u20 20),Z4334,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u104 Z1849 104),(R (R Z4968 u12 12) u76 76),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2615 113),(R Z5503 u124 124),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3818,Z6696,(R Z191 u76 76)⟩,⟨(R u24 Z1215 24),(R Z4544 u124 124),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u104 Z2072 104),(R (R Z5046 u12 12) u76 76),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u103 Z2821 103),Z5697,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z354,(R Z4042 u126 126),Z7519,Z354⟩,⟨Z1414,(R (R Z4747 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2242,(R Z5192 u126 126),Z2242,Z2242⟩,⟨Z3012,Z6038,Z3012,Z3012⟩⟩,⟨⟨(R Z563 u76 76),(R Z4126 u20 20),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z4899 u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z5333 u20 20),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3319,Z6222,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z6558,(R u1 Z42 1)⟩,⟨Z1065,Z4384,Z1065,Z1065⟩,⟨Z1868,(R (R (R Z4986 u12 12) u76 76) u112 112),Z1868,Z1868⟩,⟨Z2673,Z5535,Z2673,Z2673⟩⟩,⟨⟨Z265,Z3857,Z6839,Z265⟩,⟨(R u93 Z1293 93),(R Z4604 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2153,Z5064,Z2153,Z2153⟩,⟨Z2867,(R Z5787 u124 124),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4065 u12 12) u76 76),(R Z7717 u64 64),(R u1 Z408 1)⟩,⟨(R u29 Z1475 29),(R Z4785 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2297 45),Z5213,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3049 u124 124),Z6088,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z724,Z4186,Z724,Z724⟩,⟨Z1723,(R (R Z4917 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u113 Z2512 113),(R (R Z5361 u20 20) u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,Z6280,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,Z6594,(R u1 Z89 1)⟩,⟨Z1131,Z4427,Z1131,Z1131⟩,⟨(R Z1948 u40 40),(R (R Z5003 u12 12) u76 76),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2742,Z5583,Z2742,Z2742⟩⟩,⟨⟨Z292,Z3882,Z6996,Z292⟩,⟨Z1341,Z4672,Z1341,Z1341⟩,⟨Z2185,Z5088,Z2185,Z2185⟩,⟨(R u113 Z2933 113),Z5960,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z491,(R (R Z4082 u12 12) u76 76),(R Z7786 u64 64),Z491⟩,⟨(R u29 Z1502 29),Z4815,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),(R Z5256 u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6132,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u80 Z827 80) u112 112),Z4240,(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨Z1762,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1762,Z1762⟩,⟨(R u49 Z2529 49),(R (R Z5405 u20 20) u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3452,Z6384,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3769,Z6662,(R Z139 u83 83)⟩,⟨Z1160,Z4474,Z1160,Z1160⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R Z5023 u12 12) u76 76),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R Z2784 u126 126),(R Z5615 u126 126),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z325 u39 39),Z3999,Z7168,(R Z325 u39 39)⟩,⟨Z1369,(R (R Z4724 u124 124) u126 126),Z1369,Z1369⟩,⟨Z2219,Z5117,Z2219,Z2219⟩,⟨Z2970,Z6004,Z2970,Z2970⟩⟩,⟨⟨Z529,(R (R Z4107 u12 12) u76 76),Z529,Z529⟩,⟨(R u29 Z1566 29),Z4848,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2364 109),(R Z5314 u20 20),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3242,Z6172,Z3242,Z3242⟩⟩,⟨⟨Z908,(R Z4288 u20 20),Z908,Z908⟩,⟨Z1818,(R (R (R Z4951 u12 12) u20 20) u76 76),Z1818,Z1818⟩,⟨Z2575,Z5434,Z2575,Z2575⟩,⟨Z3500,(R Z6430 u83 83),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3519,(R Z6440 u83 83),(R u1 Z8 1)⟩,⟨Z924,(R (R Z4306 u20 20) u126 126),Z924,Z924⟩,⟨Z1827,(R (R Z4956 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u49 Z2586 49),Z5448,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3793,Z6676,(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z1196 u83 83) u88 88),(R Z4494 u112 112),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R u103 Z2021 103),(R (R Z5028 u12 12) u76 76),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2791,Z5656,Z2791,Z2791⟩⟩,⟨⟨(R u103 Z335 103),Z4016,Z7285,(R u103 Z335 103)⟩,⟨Z1383,(R (R (R Z4735 u12 12) u20 20) u76 76),Z1383,Z1383⟩,⟨Z2225,(R Z5154 u124 124),Z2225,Z2225⟩,⟨(R (R Z2995 u124 124) u126 126),Z6014,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z550,(R (R (R Z4112 u12 12) u76 76) u124 124),Z550,Z550⟩,⟨(R u93 Z1581 93),Z4858,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),(R Z5321 u20 20),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3261,Z6192,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R Z6532 u64 64),(R u65 Z30 65)⟩,⟨Z1031,(R Z4352 u112 112),Z1031,Z1031⟩,⟨Z1854,(R (R (R Z4974 u12 12) u76 76) u112 112),Z1854,Z1854⟩,⟨Z2649,Z5512,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z207 1),Z3825,(R Z6710 u64 64),(R u1 Z207 1)⟩,⟨(R u24 (R Z1223 u20 20) 24),Z4562,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨(R u109 Z2110 109),(R (R (R Z5051 u12 12) u76 76) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2829 103),(R Z5747 u124 124),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z380,(R (R Z4050 u12 12) u76 76),(R Z7614 u83 83),Z380⟩,⟨(R (R Z1437 u12 12) u20 20),Z4767,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2250,(R Z5198 u20 20),Z2250,Z2250⟩,⟨Z3023,Z6058,Z3023,Z3023⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4142,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R (R Z4905 u12 12) u20 20) u76 76),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2490 49),(R (R Z5338 u20 20) u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3327,(R Z6244 u83 83),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R Z6568 u64 64),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),Z4396,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z4991 u12 12) u76 76),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2679 u124 124),(R Z5548 u124 124),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z271,Z3866,Z6850,Z271⟩,⟨Z1311,(R Z4614 u126 126),Z1311,Z1311⟩,⟨Z2171,(R Z5071 u126 126),Z2171,Z2171⟩,⟨(R u104 Z2874 104),(R Z5840 u124 124),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4070 u12 12) u76 76),(R Z7731 u64 64),(R u65 Z440 65)⟩,⟨(R u93 Z1490 93),(R Z4795 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z5223,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3056,(R Z6098 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R u80 Z755 80),Z4208,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1736,(R (R Z4922 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u113 Z2517 113),(R Z5378 u20 20),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3382,(R Z6352 u83 83),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3737,Z6634,(R u1 Z100 1)⟩,⟨(R Z1146 u94 94),Z4447,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u104 Z1966 104),(R (R (R Z5009 u12 12) u76 76) u124 124),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2752,Z5588,Z2752,Z2752⟩⟩,⟨⟨Z297,(R (R Z3974 u12 12) u76 76),Z7018,Z297⟩,⟨Z1349,(R Z4688 u126 126),Z1349,Z1349⟩,⟨Z2191,(R Z5100 u126 126),Z2191,Z2191⟩,⟨Z2947,Z5974,Z2947,Z2947⟩⟩,⟨⟨Z504,(R (R Z4087 u12 12) u76 76),Z7824,Z504⟩,⟨(R u29 Z1507 29),(R Z4824 u126 126),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2330 45),(R Z5283 u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6146,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4251,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1787 u39 39),(R (R (R Z4939 u12 12) u20 20) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2549 113),(R (R Z5412 u20 20) u124 124),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3460,(R Z6398 u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,Z6496,(R u1 Z18 1)⟩,⟨Z929,Z4314,Z929,Z929⟩,⟨Z1834,(R (R (R Z4961 u12 12) u76 76) u112 112),Z1834,Z1834⟩,⟨(R u49 Z2590 49),Z5469,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z177,Z3799,Z6682,Z177⟩,⟨(R Z1200 u83 83),(R Z4508 u126 126),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R (R Z5039 u12 12) u76 76) u124 124),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2805,(R Z5669 u124 124),Z2805,Z2805⟩⟩,⟨⟨(R u103 Z342 103),Z4028,(R Z7382 u64 64),(R u103 Z342 103)⟩,⟨(R Z1407 u83 83),(R (R Z4739 u12 12) u76 76),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2235,(R Z5162 u124 124),Z2235,Z2235⟩,⟨Z2999,Z6022,Z2999,Z2999⟩⟩,⟨⟨Z556,(R (R (R Z4116 u12 12) u76 76) u126 126),Z556,Z556⟩,⟨(R u93 Z1591 93),(R Z4874 u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5325 u20 20) u126 126),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R (R Z3312 u124 124) u126 126),Z6200,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z6544,Z35⟩,⟨(R (R Z1038 u83 83) u88 88),(R Z4360 u124 124),(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨Z1858,(R (R Z4978 u12 12) u76 76),Z1858,Z1858⟩,⟨(R Z2653 u20 20),Z5525,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,Z6741,(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),(R Z4578 u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),(R (R (R Z5055 u12 12) u76 76) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2835,(R Z5752 u126 126),Z2835,Z2835⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4055 u12 12) u76 76),(R (R Z7629 u64 64) u83 83),(R u104 Z386 104)⟩,⟨Z1450,Z4772,Z1450,Z1450⟩,⟨(R Z2266 u12 12),(R (R Z5205 u20 20) u124 124),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3042,Z6074,Z3042,Z3042⟩⟩,⟨⟨Z671,Z4156,Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4909 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),(R Z5345 u20 20),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,Z6260,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,Z6580,(R u65 Z67 65)⟩,⟨(R u24 Z1107 24),Z4408,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z4996 u12 12) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2705,Z5568,Z2705,Z2705⟩⟩,⟨⟨Z283,Z3875,(R Z6868 u64 64),Z283⟩,⟨Z1322,Z4620,Z1322,Z1322⟩,⟨Z2176,(R Z5078 u20 20),Z2176,Z2176⟩,⟨(R u104 Z2883 104),(R Z5856 u112 112),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z455,(R (R Z4074 u12 12) u76 76),Z7748,Z455⟩,⟨(R u93 Z1494 93),Z4801,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z5243,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3066,Z6108,Z3066,Z3066⟩⟩,⟨⟨(R u80 Z805 80),Z4219,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1754,(R (R Z4926 u12 12) u76 76),Z1754,Z1754⟩,⟨Z2522,(R (R Z5387 u20 20) u124 124),Z2522,Z2522⟩,⟨Z3405,Z6366,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,Z6644,(R u1 Z104 1)⟩,⟨(R u24 Z1151 24),(R Z4458 u124 124),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z5014 u12 12) u76 76),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2770,Z5598,Z2770,Z2770⟩⟩,⟨⟨Z308,Z3983,(R Z7100 u83 83),Z308⟩,⟨(R Z1356 u94 94),(R (R Z4698 u112 112) u124 124),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2205,Z5108,Z2205,Z2205⟩,⟨Z2953,Z5986,Z2953,Z2953⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4096 u12 12) u76 76),Z7830,(R Z508 u76 76)⟩,⟨Z1553,Z4831,Z1553,Z1553⟩,⟨(R u45 Z2335 45),(R Z5301 u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3182 u64 64),Z6154,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4258 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1796 103),(R (R (R Z4943 u12 12) u20 20) u76 76),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2553 113),Z5418,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3488,(R Z6412 u83 83),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,Z6508,(R u65 Z22 65)⟩,⟨Z934,Z4322,Z934,Z934⟩,⟨Z1846,(R (R Z4965 u12 12) u76 76),Z1846,Z1846⟩,⟨(R u113 Z2604 113),(R Z5479 u126 126),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3811,Z6690,(R Z188 u76 76)⟩,⟨(R u24 Z1209 24),Z4520,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u104 (R u103 Z2066 103) 104),(R (R Z5043 u12 12) u76 76),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2817,Z5694,Z2817,Z2817⟩⟩,⟨⟨(R u103 Z346 103),Z4036,(R Z7497 u83 83),(R u103 Z346 103)⟩,⟨(R Z1411 u83 83),(R (R Z4744 u12 12) u76 76),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2239,(R Z5181 u126 126),Z2239,Z2239⟩,⟨Z3006,Z6030,Z3006,Z3006⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4120 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1595 93),Z4888,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5329 u20 20),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R (R (R Z3316 u112 112) u124 124) u126 126),Z6214,(R (R (R Z3316 u112 112) u124 124) u126 126),(R (R (R Z3316 u112 112) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,Z6552,(R u1 Z39 1)⟩,⟨Z1042,Z4368,Z1042,Z1042⟩,⟨(R u104 Z1862 104),(R (R Z4982 u12 12) u76 76),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2664,(R Z5530 u126 126),Z2664,Z2664⟩⟩,⟨⟨Z261,Z3854,(R Z6809 u83 83),Z261⟩,⟨(R u93 Z1286 93),Z4588,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,Z5060,Z2150,Z2150⟩,⟨(R u24 Z2847 24),(R Z5772 u126 126),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),(R (R Z4062 u12 12) u76 76),Z7702,(R u104 (R u80 Z394 80) 104)⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z4782 u126 126),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5210,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3046 u124 124),Z6082,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4178 u124 124),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4914 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),(R Z5353 u20 20),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3351,Z6274,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,Z6588,(R u65 Z71 65)⟩,⟨Z1120,Z4418,Z1120,Z1120⟩,⟨Z1943,(R (R (R Z5000 u12 12) u76 76) u126 126),Z1943,Z1943⟩,⟨Z2731,(R Z5575 u126 126),Z2731,Z2731⟩⟩,⟨⟨Z289,Z3879,(R Z6900 u64 64),Z289⟩,⟨Z1330,(R Z4664 u124 124),Z1330,Z1330⟩,⟨Z2182,(R (R Z5085 u20 20) u124 124),Z2182,Z2182⟩,⟨(R u113 Z2921 113),Z5954,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z476,(R (R Z4079 u12 12) u76 76),(R Z7762 u64 64),Z476⟩,⟨(R u93 Z1498 93),Z4812,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),Z5248,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3073 u64 64),Z6126,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4231,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨Z1759,(R (R Z4931 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u49 Z2526 49),(R (R Z5400 u20 20) u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3428,Z6378,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,Z6656,(R u65 Z125 65)⟩,⟨(R u24 Z1155 24),Z4468,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R (R Z5019 u12 12) u76 76) u126 126),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R Z2781 u126 126),(R Z5606 u126 126),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z322 u39 39),Z3990,Z7154,(R Z322 u39 39)⟩,⟨Z1363,(R Z4716 u126 126),Z1363,Z1363⟩,⟨Z2212,(R Z5113 u126 126),Z2212,Z2212⟩,⟨Z2962,Z5994,Z2962,Z2962⟩⟩,⟨⟨Z512,(R (R (R Z4104 u12 12) u76 76) u112 112),Z7844,Z512⟩,⟨(R u29 Z1557 29),Z4838,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2339 45),(R Z5311 u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3233 u64 64),Z6164,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4272 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u103 Z1809 103),(R (R (R Z4948 u12 12) u20 20) u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2557 113),(R Z5428 u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3495,(R Z6424 u83 83),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,Z6518,(R u65 Z26 65)⟩,⟨(R Z960 u20 20),Z4336,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u104 Z1850 104),(R (R Z4969 u12 12) u76 76),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2626 u83 83),(R (R Z5506 u124 124) u126 126),(R Z2626 u83 83),(R Z2626 u83 83)⟩⟩,⟨⟨(R Z192 u76 76),Z3820,(R Z6700 u64 64),(R Z192 u76 76)⟩,⟨(R u24 Z1216 24),(R Z4547 u126 126),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u104 Z2075 104),(R (R (R Z5047 u12 12) u76 76) u112 112),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2822,(R Z5714 u124 124),Z2822,Z2822⟩⟩,⟨⟨(R u24 Z356 24),(R Z4043 u126 126),(R Z7551 u64 64),(R u24 Z356 24)⟩,⟨Z1417,(R (R (R Z4748 u12 12) u76 76) u124 124),Z1417,Z1417⟩,⟨Z2243,(R Z5193 u20 20),Z2243,Z2243⟩,⟨Z3016,Z6046,Z3016,Z3016⟩⟩,⟨⟨Z564,(R Z4128 u20 20),Z564,Z564⟩,⟨(R u80 Z1638 80),(R (R Z4901 u124 124) u126 126),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5334 u20 20),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3320,Z6224,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,Z6560,(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),Z4385,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,(R (R Z4987 u12 12) u76 76),Z1871,Z1871⟩,⟨(R Z2675 u124 124),(R Z5540 u126 126),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z267,Z3860,Z6841,Z267⟩,⟨(R u93 Z1299 93),Z4605,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,Z5066,Z2156,Z2156⟩,⟨Z2868,(R Z5788 u126 126),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4066 u12 12) u76 76),Z7724,(R u1 Z414 1)⟩,⟨(R u29 Z1476 29),(R Z4787 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2298 45),Z5218,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3050 u124 124),Z6090,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4188,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1731,(R (R (R Z4918 u12 12) u76 76) u124 124),Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R (R Z5368 u20 20) u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3359,Z6284,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,Z6596,(R u1 Z90 1)⟩,⟨Z1140,Z4428,Z1140,Z1140⟩,⟨Z1957,(R (R Z5005 u12 12) u76 76),Z1957,Z1957⟩,⟨Z2743,(R (R Z5584 u124 124) u126 126),Z2743,Z2743⟩⟩,⟨⟨Z293,Z3883,Z7003,Z293⟩,⟨Z1342,(R Z4675 u112 112),Z1342,Z1342⟩,⟨Z2186,Z5089,Z2186,Z2186⟩,⟨(R u113 Z2934 113),Z5962,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z492,(R (R Z4083 u12 12) u76 76),Z7789,Z492⟩,⟨(R u29 Z1503 29),Z4816,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2325 109),Z5270,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6134,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u80 (R Z828 u76 76) 80) u112 112),(R Z4243 u124 124),(R (R u80 (R Z828 u76 76) 80) u112 112),(R (R u80 (R Z828 u76 76) 80) u112 112)⟩,⟨Z1763,(R (R (R Z4935 u12 12) u76 76) u126 126),Z1763,Z1763⟩,⟨(R u49 Z2530 49),(R (R Z5406 u20 20) u126 126),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3454,Z6386,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z3771,Z6664,Z141⟩,⟨Z1161,Z4476,Z1161,Z1161⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R (R Z5024 u12 12) u76 76) u112 112),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R Z2785 u126 126),Z5618,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z328,Z4004,(R Z7169 u64 64),Z328⟩,⟨Z1370,(R Z4730 u126 126),Z1370,Z1370⟩,⟨Z2220,Z5129,Z2220,Z2220⟩,⟨Z2982,Z6006,Z2982,Z2982⟩⟩,⟨⟨Z530,(R (R Z4108 u12 12) u76 76),Z530,Z530⟩,⟨(R u29 Z1567 29),Z4850,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2381 u112 112) u126 126),(R Z5315 u20 20),(R (R Z2381 u112 112) u126 126),(R (R Z2381 u112 112) u126 126)⟩,⟨Z3243,Z6178,Z3243,Z3243⟩⟩,⟨⟨Z920,(R (R Z4296 u20 20) u112 112),Z920,Z920⟩,⟨Z1820,(R (R Z4952 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u49 Z2576 49),Z5436,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3501,(R Z6432 u83 83),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3531,(R Z6444 u83 83),(R u1 Z11 1)⟩,⟨Z926,(R (R Z4308 u20 20) u126 126),Z926,Z926⟩,⟨Z1828,(R (R Z4957 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u49 Z2587 49),(R Z5452 u126 126),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3794,Z6678,(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1197 u83 83) u88 88),Z4499,(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R u103 Z2022 103),(R (R Z5036 u12 12) u76 76),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2792,(R Z5661 u126 126),Z2792,Z2792⟩⟩,⟨⟨(R u103 Z336 103),Z4023,(R Z7286 u64 64),(R u103 Z336 103)⟩,⟨Z1389,(R (R Z4736 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2229,(R Z5155 u126 126),Z2229,Z2229⟩,⟨(R Z2996 u124 124),Z6016,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z551,(R (R (R Z4113 u12 12) u76 76) u126 126),Z551,Z551⟩,⟨(R u93 Z1582 93),Z4861,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2394 45),(R (R Z5322 u20 20) u112 112),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3263,Z6194,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,Z6534,(R u65 Z31 65)⟩,⟨Z1035,Z4354,Z1035,Z1035⟩,⟨(R u104 Z1855 104),(R (R Z4975 u12 12) u76 76),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2650 u20 20),(R Z5518 u124 124),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3829,(R Z6712 u64 64),(R u65 Z221 65)⟩,⟨(R u24 (R Z1224 u20 20) 24),Z4564,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨(R u109 Z2115 109),(R (R (R Z5052 u12 12) u76 76) u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2830 103),(R Z5748 u126 126),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4051 u12 12) u76 76),(R (R Z7617 u64 64) u83 83),(R u80 Z381 80)⟩,⟨Z1440,(R Z4768 u20 20),Z1440,Z1440⟩,⟨Z2253,(R Z5199 u20 20),Z2253,Z2253⟩,⟨Z3037,Z6062,Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4144,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1659,(R (R Z4906 u12 12) u76 76),Z1659,Z1659⟩,⟨(R u49 Z2491 49),(R Z5339 u20 20),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3328,Z6252,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,Z6574,(R u65 Z64 65)⟩,⟨(R u93 Z1088 93),Z4399,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1905 109),(R (R Z4992 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2680 u124 124),Z5552,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z276,Z3868,(R Z6855 u64 64),Z276⟩,⟨Z1315,(R Z4616 u126 126),Z1315,Z1315⟩,⟨Z2173,Z5072,Z2173,Z2173⟩,⟨Z2877,(R Z5848 u126 126),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4071 u12 12) u76 76),Z7734,(R u65 Z441 65)⟩,⟨(R u93 Z1491 93),(R (R Z4796 u20 20) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z5225,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3060,(R Z6100 u64 64),Z3060,Z3060⟩⟩,⟨⟨(R u80 Z757 80),Z4211,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1737,(R (R Z4923 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u113 Z2518 113),(R (R Z5380 u20 20) u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3384,Z6360,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,Z6636,(R u1 Z101 1)⟩,⟨(R (R Z1147 u88 88) u94 94),Z4448,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1969,(R (R (R Z5010 u12 12) u76 76) u126 126),Z1969,Z1969⟩,⟨Z2754,Z5592,Z2754,Z2754⟩⟩,⟨⟨Z298,(R (R Z3975 u12 12) u76 76),(R Z7021 u64 64),Z298⟩,⟨Z1353,Z4691,Z1353,Z1353⟩,⟨Z2197,Z5101,Z2197,Z2197⟩,⟨Z2949,Z5976,Z2949,Z2949⟩⟩,⟨⟨Z505,(R (R Z4088 u12 12) u76 76),Z7825,Z505⟩,⟨(R u29 Z1508 29),Z4825,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2331 45),Z5294,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3179 u64 64),Z6148,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4252,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1788 u39 39),(R (R (R Z4940 u12 12) u20 20) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2550 113),(R (R (R Z5415 u20 20) u124 124) u126 126),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3462,(R Z6400 u64 64),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3555,Z6498,(R u65 Z19 65)⟩,⟨Z930,Z4315,Z930,Z930⟩,⟨Z1838,(R (R Z4962 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z5474,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z179,Z3800,Z6683,Z179⟩,⟨(R u24 Z1203 24),Z4510,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R (R Z5040 u12 12) u76 76) u126 126),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R Z2808 u39 39),(R Z5670 u126 126),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z343,(R Z4030 u112 112),Z7390,Z343⟩,⟨(R Z1408 u83 83),(R (R Z4740 u12 12) u76 76),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2236,(R Z5163 u126 126),Z2236,Z2236⟩,⟨Z3002,Z6024,Z3002,Z3002⟩⟩,⟨⟨Z557,(R (R Z4117 u12 12) u76 76),Z557,Z557⟩,⟨(R u93 Z1592 93),Z4885,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2420 109),(R Z5326 u20 20),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R (R Z3313 u112 112) u124 124) u126 126),Z6208,(R (R (R Z3313 u112 112) u124 124) u126 126),(R (R (R Z3313 u112 112) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,Z6546,(R u1 Z36 1)⟩,⟨(R Z1039 u83 83),(R Z4362 u126 126),(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1859,(R (R Z4979 u12 12) u76 76),Z1859,Z1859⟩,⟨(R Z2654 u20 20),Z5526,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3849,(R Z6747 u64 64),(R u65 Z233 65)⟩,⟨(R u29 Z1266 29),(R Z4580 u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2128 109),(R (R (R Z5056 u12 12) u76 76) u126 126),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2840,Z5757,Z2840,Z2840⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),(R (R Z4056 u12 12) u76 76),(R (R Z7631 u64 64) u83 83),(R u104 (R u80 Z388 80) 104)⟩,⟨(R (R Z1462 u76 76) u124 124),Z4773,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2270,(R (R Z5206 u20 20) u126 126),Z2270,Z2270⟩,⟨Z3043,Z6076,Z3043,Z3043⟩⟩,⟨⟨(R Z694 u16 16),Z4162,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4910 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z5347 u20 20) u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,Z6268,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,Z6582,(R u65 Z68 65)⟩,⟨(R u24 Z1108 24),(R Z4412 u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z1917 109),(R (R (R Z4997 u12 12) u76 76) u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2708 113),(R Z5570 u126 126),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z285,Z3876,(R Z6873 u64 64),Z285⟩,⟨Z1323,Z4652,Z1323,Z1323⟩,⟨Z2177,(R Z5079 u20 20),Z2177,Z2177⟩,⟨(R Z2888 u88 88),(R Z5858 u126 126),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z459,(R (R Z4075 u12 12) u76 76),(R Z7753 u64 64),Z459⟩,⟨(R u93 Z1495 93),Z4802,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),(R Z5244 u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3067,Z6114,Z3067,Z3067⟩⟩,⟨⟨(R u80 Z806 80),Z4220,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1755,(R (R Z4927 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u49 Z2523 49),(R (R Z5388 u20 20) u126 126),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3417,Z6368,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,Z6648,(R u65 Z115 65)⟩,⟨(R u24 Z1152 24),(R Z4460 u124 124),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z5015 u12 12) u76 76),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2773,Z5601,Z2773,Z2773⟩⟩,⟨⟨Z314,Z3984,(R (R Z7106 u64 64) u83 83),Z314⟩,⟨(R Z1358 u94 94),(R (R Z4702 u112 112) u126 126),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2209,(R Z5110 u112 112),Z2209,Z2209⟩,⟨Z2958,Z5988,Z2958,Z2958⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4099 u12 12) u76 76),(R Z7831 u64 64),(R Z509 u76 76)⟩,⟨(R u29 Z1554 29),(R Z4835 u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2336 45),Z5302,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3183,Z6156,Z3183,Z3183⟩⟩,⟨⟨Z883,(R Z4260 u20 20),Z883,Z883⟩,⟨Z1799,(R (R (R Z4945 u12 12) u20 20) u76 76),Z1799,Z1799⟩,⟨(R u113 Z2554 113),Z5419,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3489,(R Z6414 u83 83),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z6512,(R u65 Z23 65)⟩,⟨(R Z957 u20 20),Z4332,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1847,(R (R Z4966 u12 12) u76 76),Z1847,Z1847⟩,⟨(R u113 Z2612 113),(R Z5492 u126 126),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3813,Z6692,(R Z189 u76 76)⟩,⟨(R u24 Z1210 24),Z4528,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u104 Z2068 104),(R (R (R Z5044 u12 12) u76 76) u124 124),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u103 Z2819 103),(R Z5695 u124 124),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z347,(R Z4039 u124 124),(R (R Z7500 u64 64) u83 83),Z347⟩,⟨(R Z1412 u83 83),(R (R Z4745 u12 12) u76 76),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2240,(R (R Z5190 u124 124) u126 126),Z2240,Z2240⟩,⟨Z3009,Z6034,Z3009,Z3009⟩⟩,⟨⟨(R Z561 u76 76),Z4122,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1606,Z4890,Z1606,Z1606⟩,⟨(R u109 Z2424 109),(R Z5330 u20 20),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3317,Z6216,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,Z6554,(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),Z4370,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1863 104),(R (R Z4984 u12 12) u76 76),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2667,Z5531,Z2667,Z2667⟩⟩,⟨⟨Z262,Z3855,(R Z6811 u83 83),Z262⟩,⟨(R u93 Z1287 93),Z4593,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,Z5061,Z2151,Z2151⟩,⟨(R u24 Z2853 24),(R (R Z5780 u112 112) u124 124),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),(R (R Z4063 u12 12) u76 76),Z7715,(R u104 (R u80 Z397 80) 104)⟩,⟨(R u29 Z1468 29),Z4783,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z5211,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨(R Z3047 u124 124),Z6084,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4182 u126 126),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4915 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),(R Z5357 u20 20),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,Z6276,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z87,Z3715,Z6590,Z87⟩,⟨Z1127,Z4420,Z1127,Z1127⟩,⟨(R Z1945 u40 40),(R (R Z5001 u12 12) u76 76),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2734,(R Z5581 u124 124),Z2734,Z2734⟩⟩,⟨⟨Z290,Z3880,(R Z6964 u83 83),Z290⟩,⟨Z1335,(R Z4666 u126 126),Z1335,Z1335⟩,⟨Z2183,(R (R Z5086 u20 20) u126 126),Z2183,Z2183⟩,⟨(R u113 Z2927 113),Z5956,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z478,(R (R Z4080 u12 12) u76 76),Z7776,Z478⟩,⟨(R (R u93 Z1499 93) u94 94),Z4813,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 Z2322 109),Z5249,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3075 u64 64),Z6128,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u80 (R Z825 u76 76) 80) u112 112),(R Z4234 u112 112),(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R u80 (R Z825 u76 76) 80) u112 112)⟩,⟨Z1760,(R (R (R Z4932 u12 12) u76 76) u112 112),Z1760,Z1760⟩,⟨(R u49 Z2527 49),(R (R Z5401 u20 20) u126 126),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3430,Z6380,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,Z6658,(R u65 Z127 65)⟩,⟨(R u24 Z1156 24),Z4471,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z5020 u12 12) u76 76),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R Z2782 u126 126),Z5607,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z323 u39 39),Z3992,(R Z7157 u64 64),(R Z323 u39 39)⟩,⟨Z1364,Z4720,Z1364,Z1364⟩,⟨Z2217,Z5114,Z2217,Z2217⟩,⟨Z2964,Z5996,Z2964,Z2964⟩⟩,⟨⟨Z524,(R (R Z4105 u12 12) u76 76),Z7846,Z524⟩,⟨(R u29 Z1564 29),(R Z4846 u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),(R Z5312 u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3234 u64 64),(R Z6165 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4278 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z1810 103),(R (R (R (R Z4949 u12 12) u20 20) u76 76) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2558 113),(R Z5429 u126 126),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3496,(R Z6426 u83 83),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,Z6520,(R u65 Z27 65)⟩,⟨Z962,Z4344,Z962,Z962⟩,⟨(R u104 Z1851 104),(R (R Z4970 u12 12) u76 76),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2628,(R Z5508 u126 126),Z2628,Z2628⟩⟩,⟨⟨(R Z193 u76 76),Z3821,Z6704,(R Z193 u76 76)⟩,⟨(R u24 Z1217 24),(R Z4548 u126 126),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R (R u104 Z2082 104) u112 112),(R (R (R (R Z5048 u12 12) u76 76) u112 112) u124 124),(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨(R u103 Z2823 103),(R Z5723 u126 126),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4044 u126 126),Z7559,(R u24 Z359 24)⟩,⟨Z1420,(R (R (R Z4749 u12 12) u76 76) u126 126),Z1420,Z1420⟩,⟨Z2245,(R Z5194 u20 20),Z2245,Z2245⟩,⟨Z3017,Z6048,Z3017,Z3017⟩⟩,⟨⟨Z618,Z4130,Z618,Z618⟩,⟨Z1639,(R Z4902 u124 124),Z1639,Z1639⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z5335 u20 20) u112 112),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3321,Z6228,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,Z6562,(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),Z4386,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1879 45),(R (R (R Z4988 u12 12) u76 76) u124 124),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2676 u124 124),Z5541,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z268,Z3861,Z6842,Z268⟩,⟨Z1304,Z4608,Z1304,Z1304⟩,⟨Z2157,(R Z5068 u112 112),Z2157,Z2157⟩,⟨(R u104 Z2869 104),(R Z5800 u126 126),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4067 u12 12) u76 76),Z7725,(R u1 Z420 1)⟩,⟨(R u29 Z1477 29),(R Z4788 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2302 45),(R Z5219 u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3051,Z6092,Z3051,Z3051⟩⟩,⟨⟨(R Z747 u16 16),Z4196,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1733,(R (R (R Z4919 u12 12) u76 76) u126 126),Z1733,Z1733⟩,⟨(R u113 Z2514 113),(R Z5373 u20 20),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3372,Z6288,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,(R Z6600 u64 64),(R u1 Z91 1)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4432,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u104 Z1962 104),(R (R Z5006 u12 12) u76 76),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2748,(R Z5585 u124 124),Z2748,Z2748⟩⟩,⟨⟨Z294,Z3885,(R Z7008 u64 64),Z294⟩,⟨Z1343,Z4679,Z1343,Z1343⟩,⟨Z2187,Z5090,Z2187,Z2187⟩,⟨(R u113 Z2939 113),Z5964,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z495,(R (R Z4084 u12 12) u76 76),(R Z7795 u64 64),Z495⟩,⟨(R u29 Z1504 29),Z4817,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2326 109),(R Z5274 u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6136,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R u80 (R Z829 u76 76) 80) u112 112),(R Z4244 u124 124),(R (R u80 (R Z829 u76 76) 80) u112 112),(R (R u80 (R Z829 u76 76) 80) u112 112)⟩,⟨Z1765,(R (R Z4936 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u49 Z2531 49),(R Z5407 u20 20),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3455,Z6390,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z148,Z3773,Z6668,Z148⟩,⟨Z1165,Z4478,Z1165,Z1165⟩,⟨(R u103 Z2015 103),(R (R Z5025 u12 12) u76 76),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2786 u126 126),(R Z5651 u124 124),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u103 Z330 103),Z4007,(R Z7171 u64 64),(R u103 Z330 103)⟩,⟨Z1376,(R Z4732 u126 126),Z1376,Z1376⟩,⟨Z2222,(R Z5136 u126 126),Z2222,Z2222⟩,⟨Z2992,Z6008,Z2992,Z2992⟩⟩,⟨⟨Z531,(R (R (R Z4109 u12 12) u76 76) u124 124),Z531,Z531⟩,⟨(R u29 Z1568 29),Z4855,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2382,(R Z5316 u20 20),Z2382,Z2382⟩,⟨Z3254,Z6180,Z3254,Z3254⟩⟩,⟨⟨Z921,(R Z4300 u20 20),Z921,Z921⟩,⟨Z1821,(R (R Z4953 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u49 Z2577 49),Z5437,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3503,(R Z6434 u83 83),Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40746 ok40746)
