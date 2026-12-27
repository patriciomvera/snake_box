import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s11880 : Store4 := (node (node (node (node (node (lf 90119) (lf 57729796874249) (lf 3293443) (lf 137999849668644)) (node (lf 3825377289) (lf 8389369941) (lf 810742495423397932) (lf 1153059506604736582)) (node (lf 127555698237606) (lf 16577781927) (lf 123155772080156) (lf 129749620490248)) (node (lf 105565532897448) (lf 141303419347177) (lf 10402529288) (lf 134148203872304))) (node (node (lf 24740957921293) (lf 16040648847) (lf 3309861) (lf 135250333057060)) (node (lf 120958896808090) (lf 1827031) (lf 918828887084204048) (lf 1130537661385048152)) (node (lf 26941189316623) (lf 15906726091) (lf 7896017203845363302440) (lf 5369102348)) (node (lf 4094074925) (lf 69826975031351) (lf 16844619788) (lf 9003056051943247773766))) (node (node (lf 44531361882121) (lf 14564368595) (lf 3424597) (lf 138001057775664)) (node (lf 794689) (lf 106994141370981130044981282) (lf 14362001424) (lf 101158828015624)) (node (lf 12282405043) (lf 1957999) (lf 109963242962996) (lf 3221520404)) (node (lf 12953575607) (lf 114852675792889672121417788) (lf 698140415144149006) (lf 12953575607))) (node (node (lf 2080563219) (lf 123709622509781) (lf 3449251) (lf 140747891277872)) (node (lf 57727112241189) (lf 1892455) (lf 94568469331996) (lf 91264834125832)) (node (lf 101717107859607) (lf 70926084202577) (lf 139651667968076) (lf 1107967979624726550)) (node (lf 125358554317000) (lf 70927023841345) (lf 130852286480404) (lf 125358554317000)))) (node (node (node (lf 2617319431) (lf 128107668906183) (lf 3211529) (lf 138001057775652)) (node (lf 729145) (lf 15101305037) (lf 774704900767711248) (lf 138004279394384)) (node (lf 3154485291) (lf 13282160193960349040680) (lf 139648446742556) (lf 1044953867785797640)) (node (lf 516139) (lf 1990771) (lf 127553751547912) (lf 1153049056546455600))) (node (node (lf 9887797121270329483274) (lf 130856783528078) (lf 3359023) (lf 137999849750566)) (node (lf 253981) (lf 17114587295) (lf 864786790262095888) (lf 1153059508886437992)) (node (lf 91277957880799342247591950) (lf 68727060930605) (lf 6641611587432091074604) (lf 140746078683148)) (node (lf 8389107741) (lf 1144050111280365750) (lf 101165472088076) (lf 1062977062656868432))) (node (node (lf 3288473609) (lf 119311441748167) (lf 3195235) (lf 16844980272)) (node (lf 10773348923201055662114) (lf 1990887) (lf 16912449552) (lf 129749619998728)) (node (lf 64325255864357) (lf 13503521126143666995246) (lf 105565330604086) (lf 108857020432404)) (node (lf 12819226783) (lf 9445872513900345000124) (lf 137998239399950) (lf 12819226783))) (node (node (lf 14362591383) (lf 1827037) (lf 3391869) (lf 972878684984377400)) (node (lf 57727112241161) (lf 7047274535) (lf 98966515908636) (lf 127550328537096)) (node (lf 9076653869361651925158) (lf 62129722695729) (lf 85221680726024) (lf 1062940778772611108)) (node (lf 14430052551) (lf 141304359002305) (lf 85222217777174) (lf 14430052551)))) (node (node (node (lf 4899020807) (lf 1925323) (lf 3244301) (lf 138003205521444)) (node (lf 1286299) (lf 14832803997) (lf 10469212176) (lf 134150821412944)) (node (lf 59926672416781) (lf 13282160193960214593576) (lf 109961766567966) (lf 1099005860212703240)) (node (lf 2056381) (lf 68727329415221) (lf 130852286480392) (lf 972886377069412422))) (node (node (lf 9346855575561) (lf 62127843418129) (lf 3244337) (lf 137999850012710)) (node (lf 532511) (lf 123709958095064) (lf 12214255632) (lf 1153059509825962102)) (node (lf 1071961176664260774) (lf 132507057873101) (lf 9371756731943835041836) (lf 78070694674446)) (node (lf 16980123837) (lf 1024123) (lf 16844980236) (lf 1099008059235991632))) (node (node (lf 1543675923) (lf 135804250415303) (lf 3342697) (lf 138004279394352)) (node (lf 88859811120682653817520134) (lf 7047258149) (lf 8855148809891132719132) (lf 1062931982679457800)) (node (lf 103366442524850) (lf 140203907735727) (lf 117660629778496) (lf 129749620490260)) (node (lf 106115624304824) (lf 115457138711704186634616894) (lf 16844619796) (lf 106115624304824))) (node (node (lf 3825393685) (lf 1827019) (lf 3539325) (lf 1130538758749208632)) (node (lf 31338833158153) (lf 6912794663) (lf 8855301932278463594524) (lf 108857020432392)) (node (lf 3825655861) (lf 70926084153425) (lf 91269867290632) (lf 1062977062656868388)) (node (lf 48933703852103) (lf 141304224686305) (lf 1130504671606538262) (lf 48933703852103)))) (node (node (node (lf 9740205152083120300038) (lf 16040681671) (lf 3522845) (lf 138004547862564)) (node (lf 85837127663780156267462668) (lf 15101321431) (lf 774711497837576208) (lf 1044953871208480856)) (node (lf 15839109290) (lf 1080992019110232232) (lf 6420241649148895789096) (lf 1153051255569743880)) (node (lf 1466523) (lf 1135041812513980596) (lf 140754333728776) (lf 1153030364848586822))) (node (node (lf 44531361898505) (lf 5839167571) (lf 3547567) (lf 1130534359494672422)) (node (lf 794653) (lf 140752589652184) (lf 1080976068271767568) (lf 129749619933192)) (node (lf 62125695688721) (lf 9298240007368016167116) (lf 112161729380396) (lf 82468740972564)) (node (lf 8523358271) (lf 2056435) (lf 129752774836236) (lf 9003074085033454960744))) (node (node (lf 5704491029) (lf 9076798002144061571270) (lf 3375473) (lf 134150821412912)) (node (lf 1384489) (lf 16443580645) (lf 6641602571436743295004) (lf 5369004040)) (node (lf 65424767508519) (lf 62129856946225) (lf 139650862661696) (lf 1062977062656868372)) (node (lf 140750441906360) (lf 9445881521099197104318) (lf 118757658394644) (lf 140750441906360))) (node (node (lf 3825393673) (lf 2056395) (lf 3473791) (lf 1044943975603830854)) (node (lf 57727649128457) (lf 15638257831) (lf 112160655638556) (lf 1098987168514752520)) (node (lf 106115288719529) (lf 111225898279995991998988336) (lf 101165472088072) (lf 8707908129171172032550)) (node (lf 48933166964745) (lf 3162371) (lf 1071941933532561430) (lf 48933166964745))))) (node (node (node (node (lf 9518817198302440800262) (lf 57730333745161) (lf 3326211) (lf 10402267172)) (node (lf 5972860937) (lf 8389369933) (lf 900814488306475052) (lf 118757658394704)) (node (lf 15570641062) (lf 15503777959) (lf 131951865233436) (lf 130849266335752)) (node (lf 105565532881064) (lf 132507124990184) (lf 16844980232) (lf 140746078945328))) (node (node (lf 42333143965709) (lf 130856783528134) (lf 3162407) (lf 140747891277860)) (node (lf 2080563215) (lf 14967038111) (lf 1080958476085461008) (lf 1153059507812696152)) (node (lf 61026184060967) (lf 9224444023324234301610) (lf 9371756729744811786280) (lf 118753161773068)) (node (lf 8389107765) (lf 140204310421687) (lf 91269867290636) (lf 1044953867785797712))) (node (node (lf 3288473613) (lf 16443449557) (lf 3424599) (lf 108862053597232)) (node (lf 303139) (lf 1892581) (lf 15033171984) (lf 108856348934152)) (node (lf 16308953267) (lf 69826572574767) (lf 131953475846196) (lf 5369004052)) (node (lf 12953575583) (lf 114852565098911132447113276) (lf 137998239137806) (lf 12953575583))) (node (node (lf 5838921751) (lf 123709622509769) (lf 3187075) (lf 140754333728816)) (node (lf 26940786663433) (lf 7449944167) (lf 7084333436405832597532) (lf 1044926379994693640)) (node (lf 135802102669479) (lf 70926084202545) (lf 123159664394326) (lf 8707908120375079010326)) (node (lf 1630279) (lf 70927023611969) (lf 138005084798996) (lf 1630279)))) (node (node (node (lf 4764803079) (lf 15638143177) (lf 3227913) (lf 108862053597220)) (node (lf 5973155849) (lf 16980386013) (lf 783712100156669968) (lf 138004547862608)) (node (lf 11745468587) (lf 108807456308923179341512744) (lf 92369580261406) (lf 1062968266563715080)) (node (lf 1564861) (lf 16577896691) (lf 138004279394312) (lf 1153052355081388080))) (node (node (lf 1171471) (lf 130856783495310) (lf 3457327) (lf 1130504672680280102)) (node (lf 2080612369) (lf 141302345490649) (lf 11677319184) (lf 1108016360619688046)) (node (lf 91277957943850287122169870) (lf 62129722466349) (lf 7527082324569524437036) (lf 129749620490252)) (node (lf 12953559221) (lf 1144050111280234678) (lf 108862053597196) (lf 1099005860212703312))) (node (node (lf 5435957257) (lf 119311441748119) (lf 3178857) (lf 118757658394672)) (node (lf 10773348927599102173218) (lf 133056612319460) (lf 17046683664) (lf 140746078453768)) (node (lf 64325255864341) (lf 13503584177088541573166) (lf 109964048269376) (lf 1044943972181000212)) (node (lf 17114325167) (lf 9335178535360133824700) (lf 972862741193359374) (lf 17114325167))) (node (node (lf 14362787991) (lf 1810635) (lf 3416479) (lf 1130522266074546232)) (node (lf 31339370061861) (lf 7986864231) (lf 7822239228152575868956) (lf 129749620228104)) (node (lf 9076653869361651925142) (lf 70926084186193) (lf 10402037768) (lf 118753161773092)) (node (lf 15503909063) (lf 141304358904033) (lf 747682760361295894) (lf 15503909063)))) (node (node (node (lf 2751602697) (lf 1679437) (lf 3424537) (lf 127553751547940)) (node (lf 1302683) (lf 14832738461) (lf 1144000075715018768) (lf 138005084799056)) (node (lf 59926403915789) (lf 132506789159081) (lf 112160789856286) (lf 1153049056546455560)) (node (lf 1564851) (lf 68727329169461) (lf 138004682096648) (lf 1044943972181082182))) (node (node (lf 26939175854093) (lf 62127843385361) (lf 3424565) (lf 1044926383417786406)) (node (lf 4362330129) (lf 1153045214564942040) (lf 12885426192) (lf 78066265194504)) (node (lf 26941189365777) (lf 132507057823949) (lf 105564659515436) (lf 1062927584633421838)) (node (lf 12685058221) (lf 1040507) (lf 118757658394636) (lf 8707908156658962727000))) (node (node (lf 1946329107) (lf 119311441649815) (lf 3244397) (lf 129752774836272)) (node (lf 126455515512999) (lf 7315693605) (lf 86871887822876) (lf 1153003976569045000)) (node (lf 1098981675520925874) (lf 16175194287) (lf 9371909865326282195008) (lf 130849266335764)) (node (lf 1153027620231151800) (lf 115457138711704186097745982) (lf 10402267156) (lf 1153027620231151800))) (node (node (lf 5972877333) (lf 2056415) (lf 3359103) (lf 108862053679174)) (node (lf 57727112224777) (lf 16040927463) (lf 105563585773596) (lf 972886377069330440)) (node (lf 4362543159) (lf 70926084153393) (lf 137999849668616) (lf 1044926379994775590)) (node (lf 57729796874311) (lf 141304224555201) (lf 891797948437413910) (lf 57729796874311)))) (node (node (node (lf 1006739467) (lf 13624729743) (lf 3178789) (lf 130852286480420)) (node (lf 12617752730) (lf 1843423) (lf 954855485616750608) (lf 1130531064315183192)) (node (lf 129754989961386) (lf 1080992018976014504) (lf 7379472340983537303592) (lf 78068546912268)) (node (lf 2056371) (lf 1135041812513849524) (lf 10402037772) (lf 8560262136579375169606))) (node (node (lf 44533509398543) (lf 14430150867) (lf 3162439) (lf 1107976778201088038)) (node (lf 4362313745) (lf 843877) (lf 13690830864) (lf 78068546912264)) (node (lf 91882494582086001678942224) (lf 9298240007368016167084) (lf 105564793733166) (lf 1044917583901540372)) (node (lf 8523341879) (lf 2056427) (lf 138004547862540) (lf 8523341879))) (node (node (lf 5704687637) (lf 1777753) (lf 3408241) (lf 138005084799024)) (node (lf 26940786663461) (lf 1908965) (lf 7379472334386467536924) (lf 127550328438792)) (node (lf 65424633159703) (lf 70926084202601) (lf 9298239987019668127816) (lf 828744800177422358)) (node (lf 581699) (lf 9408965512754617893054) (lf 127553751547924) (lf 581699))) (node (node (lf 5972877321) (lf 1663131) (lf 94562496643088) (lf 1130531063107223622)) (node (lf 57728185999369) (lf 16040911047) (lf 9298077833243826683932) (lf 1153030364848504840)) (node (lf 106115288703145) (lf 132507192107241) (lf 138001057775624) (lf 127550328799280)) (node (lf 57729259986953) (lf 3187075) (lf 1130538756467507222) (lf 57729259986953))))) (node (node (node (node (lf 1006706695) (lf 14564270279) (lf 3449251) (lf 16844718116)) (node (lf 466953) (lf 6241755165) (lf 1080958476085649452) (lf 138003205521488)) (node (lf 127555698237606) (lf 1908841) (lf 9298239962830412316700) (lf 134148203872264)) (node (lf 516157) (lf 140753663541480) (lf 118757658394632) (lf 1062968266563715120))) (node (node (lf 42334217707533) (lf 122059348295822) (lf 3309863) (lf 140754333728804)) (node (lf 999903581552459926) (lf 2089183) (lf 11543085072) (lf 1130533264412213352)) (node (lf 61026184060943) (lf 1941613) (lf 109962437656616) (lf 127550328537100)) (node (lf 4094009373) (lf 140204310192311) (lf 137999849668620) (lf 1062968266563715152))) (node (node (lf 5435957261) (lf 1761367) (lf 3318163) (lf 138001997414448)) (node (lf 319523) (lf 1990885) (lf 16107044880) (lf 5368872968)) (node (lf 1482805) (lf 69826438291503) (lf 138550545711156) (lf 134148203610132)) (node (lf 17114341567) (lf 141304224653501) (lf 891797947900542990) (lf 17114341567))) (node (node (lf 118209782210711) (lf 123709622493385) (lf 3219847) (lf 101165472284728)) (node (lf 57727649128487) (lf 7986815079) (lf 95667980976156) (lf 1062940778772611080)) (node (lf 135802102669463) (lf 62129856716849) (lf 10401972232) (lf 91262686642212)) (node (lf 12027736542807803314182) (lf 70926889525313) (lf 138005219033108) (lf 12027736542807803314182)))) (node (node (node (lf 2617368583) (lf 127557845983430) (lf 3293449) (lf 138001997414436)) (node (lf 10330573028832359645192) (lf 15101304989) (lf 810733698323546128) (lf 130852286480464)) (node (lf 26941055082509) (lf 13282128667113555558440) (lf 100066161770526) (lf 1153040260453302280)) (node (lf 1548459) (lf 9224480056519836713138) (lf 129752774836232) (lf 9076689898154307928120))) (node (node (lf 11745353871) (lf 62127843418185) (lf 3178801) (lf 891803996086911014)) (node (lf 4362330141) (lf 141302345474265) (lf 954862082686615568) (lf 1153059509289091182)) (node (lf 91277957943850287122137102) (lf 68726792233005) (lf 8855247897879028072492) (lf 134148203872268)) (node (lf 12953559213) (lf 1144050110474928310) (lf 138001997414412) (lf 1153049056546455632))) (node (node (lf 44533509398537) (lf 122610110881991) (lf 3211625) (lf 138003205521456)) (node (lf 30239724216359) (lf 7315726437) (lf 7084261378811794538524) (lf 828744798566531080)) (node (lf 64324987297813) (lf 13503584177088541540398) (lf 112163071557696) (lf 1062958370958917652)) (node (lf 17114325151) (lf 2089087) (lf 1107970730014720014) (lf 17114325151))) (node (node (lf 188437) (lf 2056413) (lf 3441021) (lf 1130531062167699512)) (node (lf 26940786647049) (lf 7449927751) (lf 100066027552796) (lf 130849266073608)) (node (lf 9076653868811560468630) (lf 70926084186161) (lf 10402168840) (lf 127550328537124)) (node (lf 126458200129735) (lf 141304358904001) (lf 85222217875478) (lf 126458200129735)))) (node (node (node (lf 4899086345) (lf 59928820162573) (lf 3375389) (lf 138004279394340)) (node (lf 1286173) (lf 8523604055) (lf 774706000279355408) (lf 138005219033168)) (node (lf 90673421238059478307651596) (lf 1080992019110461640) (lf 123155906297886) (lf 1071986461069115400)) (node (lf 1564827) (lf 139104664576213) (lf 138005219033096) (lf 1062958370958999622))) (node (node (lf 44531361898509) (lf 12396716465226405969936) (lf 3359031) (lf 1130531060959739942)) (node (lf 237585) (lf 140752589668572) (lf 1144019866924613648) (lf 3221323784)) (node (lf 62125695688749) (lf 132507057823917) (lf 8855337969871575646252) (lf 8707908115977032499214)) (node (lf 12685058205) (lf 2072827) (lf 127553751547916) (lf 9445777919608686968920))) (node (node (lf 29139004465171) (lf 135804250415255) (lf 3162479) (lf 138004547862576)) (node (lf 126456052383911) (lf 7852564517) (lf 9297870667660967264284) (lf 91262015537160)) (node (lf 134153036538034) (lf 1974385) (lf 123158187999296) (lf 134148203872276)) (node (lf 140750441922748) (lf 9445881521099734106334) (lf 138001057775636) (lf 140750441922748))) (node (node (lf 188425) (lf 1826971) (lf 3383707) (lf 138001997496390)) (node (lf 31339370061833) (lf 16577798375) (lf 109961632350236) (lf 1044943972181000200)) (node (lf 4362543157) (lf 62129454063665) (lf 10402267144) (lf 1044926379995037734)) (node (lf 44535120453641) (lf 141303419248833) (lf 85222218137622) (lf 44535120453641)))) (node (node (node (lf 24740957888523) (lf 16040681615) (lf 3195173) (lf 138004682096676)) (node (lf 14765236378) (lf 17114603743) (lf 11274616848) (lf 1130533263338471512)) (node (lf 15839232173) (lf 7449976939) (lf 8855211866882985787432) (lf 78070694395916)) (node (lf 1400987) (lf 1103514964915290292) (lf 85222217662476) (lf 9445705852119044259910))) (node (node (lf 1140957193) (lf 16309199059) (lf 3293511) (lf 1153012774474874918)) (node (lf 532497) (lf 876645) (lf 1135019264605519888) (lf 78070694395912)) (node (lf 91882494649641645356941328) (lf 8855504637150434525356) (lf 100067638165556) (lf 1062931982679457812)) (node (lf 8523341871) (lf 70926889558125) (lf 130852286480396) (lf 8523341871))) (node (node (lf 46732801187861) (lf 5973401685) (lf 3482023) (lf 135250333057072)) (node (lf 31338833174565) (lf 1941733) (lf 7527046286976412385308) (lf 129749620129800)) (node (lf 93696104730989123407855638) (lf 62129856913489) (lf 131955086458956) (lf 9076626829067826954262)) (node (lf 1679561) (lf 2105473) (lf 138004279394324) (lf 1679561))) (node (node (lf 172041) (lf 9224371956932425629850) (lf 139646432731152) (lf 1071965573368102982)) (node (lf 128105521160359) (lf 16040911015) (lf 116558702215196) (lf 118753162035208)) (node (lf 105565532897460) (lf 141303419363565) (lf 108862053597192) (lf 129749620490288)) (node (lf 57730333810761) (lf 3195139) (lf 1153059503383511062) (lf 57730333810761))))) (node (node (node (node (lf 1543577607) (lf 15638012103) (lf 3178761) (lf 101165472088100)) (node (lf 729097) (lf 15101305045) (lf 1080973869248479299) (lf 127553751547984)) (node (lf 15570763945) (lf 62129453998121) (lf 138548935098396) (lf 140746078945288)) (node (lf 499755) (lf 140753663525096) (lf 138003205521416) (lf 1071984262045827120))) (node (node (lf 42334217805837) (lf 130855441318030) (lf 3457325) (lf 91269867372582)) (node (lf 999903581552459918) (lf 1826975) (lf 1135001672419213328) (lf 1130534363923857512)) (node (lf 61026049777679) (lf 68727060930637) (lf 112161460944936) (lf 134148203610124)) (node (lf 8389107757) (lf 1144050111280365782) (lf 10402267148) (lf 1153040260453302352))) (node (node (lf 44533509398541) (lf 103367511432038939215151126) (lf 3162467) (lf 10402529328)) (node (lf 10773132750418941878306) (lf 1925351) (lf 1135039055815114768) (lf 127550328307720)) (node (lf 31339638464533) (lf 13503584177088541573222) (lf 139650057355316) (lf 101160438923284)) (node (lf 12819292319) (lf 9445872513900345131228) (lf 85221681266702) (lf 12819292319))) (node (node (lf 12215107735) (lf 119311374647496) (lf 3375485) (lf 138001057972280)) (node (lf 57728185999399) (lf 7047274567) (lf 6715425576528734748700) (lf 5369102344)) (node (lf 7010591510958326464662) (lf 70926084186217) (lf 16844423176) (lf 1044926379994693668)) (node (lf 12027736550504384708614) (lf 141304359002337) (lf 140754333728788) (lf 12027736550504384708614)))) (node (node (node (lf 4765048839) (lf 1679563) (lf 3326217) (lf 118757658394660)) (node (lf 237595) (lf 14832804045) (lf 954848888546885648) (lf 138004682096720)) (node (lf 59926672416805) (lf 13282160193960348811304) (lf 105563719991326) (lf 1062977062656868360)) (node (lf 1548443) (lf 2007157) (lf 138004547862536) (lf 1044936275599687736))) (node (node (lf 11678236815) (lf 44535388905489) (lf 3211569) (lf 91269867634726)) (node (lf 253969) (lf 1153045214564942040) (lf 12080021520) (lf 1153059509691744372)) (node (lf 131403384938639) (lf 110016382146554406048989228) (lf 98967589650476) (lf 1062968266563715084)) (node (lf 12953559197) (lf 9372058511608756486326) (lf 10402529292) (lf 1071986461069115472))) (node (node (lf 5436219409) (lf 122610110881943) (lf 3309929) (lf 127553751547952)) (node (lf 88859811084653856798556166) (lf 7852597349) (lf 7526983236581629083676) (lf 82468740972552)) (node (lf 93091568025198314593337364) (lf 17114734831) (lf 116561118134336) (lf 127550328799252)) (node (lf 70922862534705) (lf 70927023792239) (lf 10402168852) (lf 70922862534705))) (node (node (lf 1543675913) (lf 1810587) (lf 3473789) (lf 1130537659237564472)) (node (lf 57727649128485) (lf 7449927719) (lf 9297978754052024352796) (lf 101160438923272)) (node (lf 1515577) (lf 62129722499121) (lf 16844619784) (lf 1062968266563715108)) (node (lf 1646665) (lf 141304358772929) (lf 137998776008726) (lf 1646665)))) (node (node (node (lf 4899282953) (lf 129757137707210) (lf 3440925) (lf 129752774836260)) (node (lf 1946329101) (lf 8523603999) (lf 10603446288) (lf 140754333728848)) (node (lf 12617883818) (lf 1049465172316979368) (lf 131951999451166) (lf 1099008059235991560)) (node (lf 2056383) (lf 1135041812513980628) (lf 140747891277832) (lf 1098987168514834502))) (node (node (lf 26939175854089) (lf 12396716473473078722576) (lf 3350935) (lf 1071947981182058534)) (node (lf 532509) (lf 140752589668568) (lf 13422362640) (lf 5368807432)) (node (lf 62125695688745) (lf 139104396091597) (lf 9371846803936382615596) (lf 828744798566531092)) (node (lf 12684992669) (lf 2089211) (lf 138004279394316) (lf 8781713156148537688168))) (node (node (lf 3557007381) (lf 135804116066455) (lf 3342703) (lf 138004682096688)) (node (lf 126456052433063) (lf 15906709733) (lf 92369446043676) (lf 3221520392)) (node (lf 1499191) (lf 62129856946281) (lf 138551351017536) (lf 135247849717780)) (node (lf 140750441922744) (lf 9445881521099733975230) (lf 10402529300) (lf 140750441922744))) (node (node (lf 466967) (lf 1728667) (lf 3441023) (lf 1130522267014070342)) (node (lf 57728186064937) (lf 15638257863) (lf 8855355975473992138780) (lf 1062958370958917640)) (node (lf 106115288719541) (lf 70926083956785) (lf 16844718088) (lf 1062940778772955174)) (node (lf 57730333745223) (lf 1157564759124345024) (lf 1044920335768289302) (lf 57730333745223)))) (node (node (node (lf 42333143932939) (lf 14966907023) (lf 3227941) (lf 138005084799012)) (node (lf 120958896808090) (lf 15101321375) (lf 900814488306286608) (lf 1071975468972752984)) (node (lf 1433647) (lf 16040960235) (lf 6715425583125804515368) (lf 118753161674764)) (node (lf 2056363) (lf 1135041811574325428) (lf 10402168844) (lf 8707908146763358076998))) (node (node (lf 26939175837705) (lf 102762974726248130400632852) (lf 3244369) (lf 101165472088112)) (node (lf 794641) (lf 876647) (lf 14227767312) (lf 1062927584632881160)) (node (lf 3691421747) (lf 9298226494919463764140) (lf 105565196386356) (lf 1153003976569045012)) (node (lf 8523341855) (lf 114852675792889672658288700) (lf 135250333057036) (lf 8523341855))) (node (node (lf 1237015) (lf 5973401673) (lf 3252619) (lf 138005219033136)) (node (lf 22542605918217) (lf 2007269) (lf 8855211860285916020764) (lf 91262686642184)) (node (lf 101717107957911) (lf 62129856913457) (lf 138552156323916) (lf 1062931982679932950)) (node (lf 1745101) (lf 70927023841393) (lf 129752774836244) (lf 1745101))) (node (node (lf 466965) (lf 6241820749) (lf 139646432993296) (lf 1107994370387132486)) (node (lf 12349415590) (lf 16577781959) (lf 117658213859356) (lf 127550328799240)) (node (lf 101717040857256) (lf 141303419363561) (lf 138001997414408) (lf 130849266335792)) (node (lf 48933703852041) (lf 3219847) (lf 91269867290660) (lf 48933703852041))))))
set_option maxRecDepth 524288 in
private def p11880 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb9c1fd43b38f8e11341844333821e167a198c4d3092e02a424842a386620ccc1654065838e0a8c03280a4847f0a041c980cb08c208e412e823e86a31b743b880e90ed1072e1f5835103960f2a14bc28b053a0f9c15a413385161102012c109026600920d8c1b107e607520dfc3b308d906960df829707a501760d2805d07261064238881885070a0c1e0481b851a1fbe1f787ee83430a1c0d04819865a0a0c065481785320ad2220c3f1073d0ece220823e837306e41d943bf83460e4c1df45058a0a144240ac17903a1204e14482b090230be418a480f86860f4a138c271042d20361f582b69017068c0a783be8ee7037c3b94433868610ca18dc28d063510ce21983d28a0b02bc25b431b87ea0e7a0a7c31b029d0ace0e283ef03a909fe196850483430a64159405d834209fc013805d011d0ace13082b281430a3405048098ffa00fc20e4807807e107421347f1828e031a3f3c375061d109e16887fc875b0b9c0fd82d104990eae16882e306be0eac3fe434d800a1fc2126c3ad00310926126824904f9049e09387e6843f086c10f434b85de109a15fc34b057e0d32176c2ed00820fea402c20b062d0a8617b82070541200e3f180ce90030be418b47ff8606034a3fec10d0fb50eae3e3844d061508ee11d83aa86230bcc18847fb821a1292030c06100050a9e15380a48fcf0ba407480ce8fbf04bc17e80d6888b04bc222423d8382074a0a1c14304791f5e16383388f9f070c0ea4437838610da1e3c28b078d057e0af806a86230dfc18a430f86220aec18744758c16183413e4121801a048417480ce88c70bec0f6445f87ea075a22dc29f08d10276146809c888b0bf4069443f850e0e7a112c29b044910e615381cd08d110de153846887a30c0c0f643b185ee07b20d3c3b108b500960d3802486470eec19143c381861f3a065c3b10785031e06180c68133030c065408f811e0262067c0c5019d0ece1d983d0877f0ec41df41e783b6079a1e0c3b107810f4e1d983d2883310e420c4403886e100a200c445080110f6222843c886b11d421a43f988be10fa001c46307f2000a200c4010005100e20180028fa302443e843d5851a1f7a068c26107a9003e00780d0847b0ee411e40c985a603221cdc3b707350ffe00787e687b30edc1ff40238122008a1c6c3b907190f5e1db83d687970edc1ec409b8122026a04ec09101390f261da83c8878f0ed41e34349876a0f2a115c2ff045506361db87d68303025c248417f82fe06ac0c0411d857a0d2208cc119031a04723fcc31f067110ae0c9818b08551fde10782168f770c7c3dd41e585ce07923fac20f04451fce0628127019d00f601e80188fe300c400c4427818a109a3a1c1610885035618080d4881f0c0c129820503d90eb620783ad0615095e1d6840e843f087c13e422b84ae07b2113c22704e208aa36cc7430db11fbe14e82b488cb0bdc23247ed85360aba3f0c2d7063e0dec19e47d185220272211c7e108451f3617b820904b1119616d87d085eb0bd410487cc88930aec1fd42c188ca112416047d585ee081c16d83168e8701f43a147d1840e0c5206ac16301a9034606282f101a111be17c87d088bb073415480a48857071c215424f849e092e125827c884f048c067440d888a1032150c2d9062d096612981ec83d30a840f4825887ab0a1c14c82b0873f0a6c15a439b854a0d3c1ea4225841e0892162c28704ca0ac208ac39f058a0e6a012c3b1050600943ea832d022a11bc22e84268fd70b9c186438b87160e62228c2df0731029e0c7818b053e029a215c15502f904ae09583b308550eb621b845083cb079422540c98186044c06443ab854209f21cec38b07390b261d582c90759072605f81c88a2b0a243ec41d9816a0762269c0af016a134a135c26904d6088a15cc0bf017a155215bc2b904d20ada0e4c0af0a2900b60e4802c8fd302d405e84f28fbf0a7c15844cd817a02bc05a84cc887702d4280423d847a0e321fdc00b0fbd07961fd843b03c91f9e17881e583b607923f2c2fd05951f8e23c8406883b006420e8465081110c622f84308fc3118c216472d80861cb23efc1db03ca006421d8463080d19be10081f30afd178e33781470bc51186236844188c211023eec46308751f6e06180c88e6f00f402580490e41021603e8075010a1cda3ecc29b05611f5e15481cd07b11f560d3832d0781029604980a489a30a74268445b85060c9c22d44d1876e0fbc1ffc1c507b1076605784d083af07640c581d687fb000c1ff83fc8827118420947d385b607823e8c16101fa03523e7c2d101911f3612881ec851f0a3c10b47cb804213e401284e087b70edc1ed47c9851e09f2085c10b022d115623184548f8f119420e4023851a008a016c2a7012600b40534459812211623e2c30301ad104622f841088e706c40ea40a181220282229c45f08a5110e18180d4880b10142214459852602860d780a0886711641bc431b88661184236431986320b0c18d445988e611d422c47c38f7e119a123c239048d1f0620d847988c6108a223c3fb088e0b02215c3d308f21174215446b82561164214c475085111a604980a688b70de41e0845b08d611a23dfc47508e51ef60bd81ab03a106de0488023836e0282010c0210a72008c25240218042009c25d409f8122027a191c323033a09f23ddc2110445) (ReplayFast.packedGroup 6 0xb44044840d089e0c2c17182e50b7a01a4128820508c501ce007802905d6000406a80c9011601cc04b408b801e00a417580d501920004045860e819303e4182827b04ea09bc13b8475100e0eac0048005000e19f431685c50be611143ef8161020d025e07c88070756001434f82210b95022e04982050a0901ce07c88070756001400380730bf208842e040898032001c039859c80f7167c2d5806780160eb201ec0ef084d00a62b28029001d000600780010aca00a62b680ef084e1f1c226856d01de00f2000c00f000606740c781170002020c2cd400185ba000401f80f900521034227830f06ea1b62014c0930032022c03d80090c0e17a404b85fe800300fc07c810d084e201c1d5841f08421f1c000800b082210342268029061e084c1aa8375067a019c18f867c80d303e42df8621100e0eac00580050d5619fc11085cc80cf16bc346834d0442171a01ec30f06ea1602007c03d001e022431f400f807a003c3278093019201a4033816504ee096c049811b03d2141208dc1fd0c8d032601e85ed00f615d201ec00f0c9e00f42ba80f30c0500f6007864f007a15d4100864680e7024c1298068807b003c32781db0192192c2d38575023601cc01e41db85a2180a039c4090f8e076c32e80730c06174c04c8145029a0e7432c40738f8e180c039809883b7103422782e50619046e0058009000e190c313840f0bd9032616e800280e7090c2e9814d0cb1003e00182d70b4e063c13a81950332180c2ba85d300e6076c105800f0c8e0104064862702360c541c083cb062e03f431f815103a6051c0f38243022a0cdc3e941e78cc2063c13783c90a7e15141f0854682370b5c1bd83148193032432182f103ea0fea064c7cd00de17b2007c5d30aea024c17082f905ee189c321800900de17b4064824500ce055c0078425087a079a078c1590a3d0326049806880e7036407880df0c7e189c23782f90bda2014039864a8007000c301857503b6032406c80f301be193c31382db04162002064c0030ca6169c0ed8603022615d4064841f08421044206811b0c9e191c10a8041040200a400080188237082c2d386530c06044c2e9818f033a046c13d826f0332085c32387d3042a090c32c8155029a14aa0edc5750ba6020c32540d381261412001c00301a5035607c83d281a7163403e85de80a7006c01980288007063c0ce811b00061594088827b04de085c2c08215008e1282001c0030b5e01341b7818f033a046c04883330b3e0b4c0768053083e10c409e80b70911014e19987db0b3d00460058369059a03e40fd82e70499000e001803f022200440c7819d023609ec137821700a6034c10a86870ce603e436c80c3084e106c11085c7000a0c8a069c27b04de085c01f8111031e067408d84a080a709ec1378217000600fc088818f033a046c250800b007e0854343836901f20eb436c4003822200440c7819d023609ec048826f0332034c06182d301da1ff420d82a1042e03540ed800b101207d434881550bae053426c852b003e014c00140d584f609bc10b80ed05a61ff420f84110836030c01f8111031e067408d80d506470244250848908f6085400f800300a6175a06ac001000a00a410a80d485430a84088818f033a046c13d826f042e14e2150c0ed05a6085415081ef040e202400586728543085410987d30486175c075c0830d0503562e382210ce5034e01f8111031e067408d827b04de085c36c8215094100460ce8195002204c419780d501da034a06ac32f01b206740ca8011026209bc13a827b04ee0c8c0cc856d01de03ac2c4857905f20b6c06a82cb071a0a84111432f8022047c19783450aca011c2c043458b220d142b243598f8e10ba1a2c359022204ec21787c7019215b2197c19d032a0044098811f0666034c16987db083e10c4175813b06b20dbc34642eb809a00fc2d740d38b9e024c040806f0c0e17a404bc16100cd00460c7819d02360ccc04b835905d600442b6803f01a60cbc06785fe865f004406982eb0ada00fc0c7819d0236025c1ac8333065e0d1406b838901fa181c04085ce871315b408381610bd201bc2e7434585c20c0c17c860b0c26002c16681fb04990cbe220851c81a715b406c83e701f2034c17c86128023004406c83e701da03bc06982f90b11004616982eb031e067408d809706b20c7419980c9083e114c19782150b020bac0c7819d0236025c18e833306b20b4c064841f08a60cbc10a8431084200fc09d81230c5e030c199818f033a046c13d809104ea175c111830301a60d1426f801f002207bc10383ab0d0d0046242809109be14d4029801108010d162eb838301fa020433242eb831e067408d809706b20ccc137827504f609dc191859f0aca0b4c07687db083611e421182eb0b4600241a542eb863a0d642cf82d301da1f6c3e3844d083611b42da82f901fa035c2d4859f0186063c0cc82db0b360544165814707121204294844705d60d142df83a30a6111b6171830b03f6080c2d585b3081e11862cd806f0b39108e0c7819d0236108c28e84410b45049609280330275025e19985bd04f609bc2f082170d1a0854048809709b9110606982f90705108e09180e30a31033e09182ef001204ec21180ce883309440b5433388320ccc2dc4419821a044430b43e787ce036c076857087cf17fc071856c87a7)) (q (ReplayFast.packedGroup 6 0x264029814508a21aba043c0870b310a0e1dd83b904ed09ee1398197045606fc12386a30b3207fc34b427785b60b2a125c093051a0f5412580a4803703bc086801a810b0214360806d0d9908e613682730569074e09c81bd0865044e089810d0ef9069636c810f0c9100de140823900b600da06dc0ed01b603bc3714177835605da0c6c18d034907460bd81d2835f06bc0e8423d838a0fa4239417782ee08f2014c10d0e5d002e005802884eb0b441854271860e145a07bc2870561039e07b862901ce1902137c341024103de07280f70c55079607482e9009a0dd40f2401981c600fc0048803003109a61dc83b70602058c1d4408d8826023212dc66f0b0607ec33a423f8cee08fc34d40b387720edc17f80b284af110c20c83d084a319d40edc3bb0772076a123c3b9076e091a126c58303fa161a123c2ff04a20e9a041c64901060d2c3478675044217220f2c30b04ae00620adc1fb001607920acc243072d02ce12883ae815b05640ad85f0815702b427980ab096502b605680b3092108fe0f98684846f0ffc32242358cae0d7432442298bba01fc3364213821e1c7a103c207098e0cb425c420786560ca425e409b835e026a0f7c2f305fa040a0f4c289073d06fe052850481170a7c0e180a48077083c3e440198012038c00c403781160e4c0df4033806200dc019803b0d6d079e02680470d65076e18182ca83ab03cc06f877481f70b0c0f640f581ea03ea090c27304f2088a063c201018d03d609080f501f219b20e7c30305450736087810d0e5507261d08550817302fc05c84908087010c39b8045009e1ad20dac1b5013506763c887a303f61bf20c9c2dd03c1063e0c9818b02a90306060818e8333056c28641958e46044c3b5418f817e12ca0aec15d098506363e183c080871cdc35b80430dcd05760ae82b8831306b43e7415d82ba07220b5c1ab03a905760ae843a82cb070c153414f81c21bfa065c14f019505760d787ce8197068c06540d5869e03520a3c17102b904f61c9828100b6202a09dc1c1102904b61c882c0825306b40ea412586260e1a01cc12d031204a201ac6e706e21ba2018c035024a00c401c872081fb07141f680fc824f049c3b687730dd1049e09380e901e61d92093c6d701c21b7a092c6bb0e360104398412181f615ec07b858a81f715dc32080fb0ca100d635d86b5006a1b9a064c2950191047e12e8246823b0d3c1c240fd869e03f208dc26904e103f615283ca81d701ac05240d5855207341ed4089836a0222069c327050503260de880e80a70b5402940038346000a063c0ef0755019e0798066818b0024093409785121fda045c281077d0226148809e81070394090407b8386116a039c293013d01a614f83f5056901861a7818c80ab11a42824053829a0262028c05b00b2123200ec01d0b1215c4070856c805310743ed402181be006200fc0210921007600e862701f218ca00ec0e301d2193a00dc03d06b204ea007c1f505d9001e10a85388007016c11f4001800e09ec13a8223031e067408b800f00060004003801b05ae0dec3f082f303ba0c5200dc5b50b121a1c33c82eb001607d430980ed08922022003c0010036001c2c485db00de17dc20780830d31001e0018029040e034c00780030036063c0ce8117003e0bac00380530b5d001e00385d701d61f3403785f4800f07fc00387c50ffe03f400e85d9010219a200ec19503320bd43e6816a800f001c3fd861a800f047c10382d70606024413a819506ca1294086860f0b9e0bd43e683db0c4217a40038051003a0f3c31183810629007623f82bf092611f422b801d0805007e2b285810b2215b40238365021a1f542b5818f0332036407e857902a21fc40a3841f0a5a10c41c0813d039e165a00dc00f003615942c08571008e007c030859102460bbc1b2856d021a04ec217842d0f8e115408e87da803f0f9c007401b801e0f9c00d801f0b46002400782eb00c216f400c87e30695006e00f85af0036014e0ff85b30f9a118200fc01f00360184029868d03fe0152030c01b0052000a02ac69f0f9a178403785f880a7067413d8275032a024c1a08131005e08a200fc00f05d6006c17b8003033a063c13a8195040e045c014801f0012001c31786370bfe17ac1b2810d045614d41ed863b070214dc1e7863c803f0b5c00c84070816115421883f9003e18bc31b85ff06ca04344048237027a14d415e82bb07020d1c1f1863c803f006420583f9080e11e420487c7012203141a5861b021a031c24184db0bc20c5402a835507fa007c11a868c80530dec232401b8002003c0ce818f0b6a1624319803f01c6045c3098103021a1262002c2d7067a0b1c18a4001800600a418f800103de003c0ce818f033209dc16e8117000a15942b68581021a03bc21381f303fa107c2be858508220bec11084630ad2094402982130596078419f8395071900160c7819d0002045c01481ef001e024c10180f9040207ec17586830b5e1b6433980c3021a109c11084630836171c129847b092a006c00280610be900a6000800f012600a42b285910ada16041af810d01de109c023841f0862049409d8569023e00ba014c20301f208040fd82eb0d0616bc34686d90ce60d7c0868427083e10c409d81230c5e103c2fa806f0bad0006007802901f2000417580730b6616bc1ba807b0b3e) (ReplayFast.packedGroup 6 0x1ca0a9c2d70ff102e605c850082970a644094149809e1cb20a3c0b90985050605c815c827b02e42aa4135826a13fa096c12d099504ee2ac8245020901c603886d8822309c4288402980520654088821280531dbc0148784803f1f2c00f4139805a12aa09ac509074213b2098c1f50f3504261a7822681070d0c0848082825b0e84258412b8dfe06740fb86f08247002c1f78255056d048614583f30569047e1fa8188822f05e422f411383261f4c1c3410f82820552010c4350041043623b8405023d04160e4854882030c9c26a4083826a020a07dc065092d03d6195827e819f0f7c067403784ba00da010c1bb004103c60bd811481d30a64125402180c60082073c1ad02750026004857681af040c0f780d681cb0b0c3eb4031802600c2004c0090b1500c609380db00621b52028c051091e015c25640df8dfe1c0c1ab87008147037c051854881bf028c0ba853c819b14fc2ab83930a9d030625f84c9072612ba05cc0b90136030201ec171007900e606680388143028405e84c08143028406f40e184120e1201dc2410075037e27f80b5098103761f781e8819f0d0c05fc327046204e40d38379030e061423540a1817e02842a840bf8ac602fc26040c7851201a2061c2df03c102ce07d81e0815b0a7c14682b4814705c40b9853e81330a2c1a44071839a01c2043c29b0fe9020e0de812a81030a1c133407986a201e43bc80df0e1d01e607980e10dc901de1438265055d01c6089872080670a1c019406785b20e2a02ac1930231013613187d8808f0a540e9403f853a072a01ec13f027900ce13287ec8063039436d4021874204fc0a3401b806200cc0f386bd007e1c7200cc2070942128c19384a680230044367875b01021ce2008c0110d8a01e43a3401180e201bc377400f838606c2005c29d07de07141eb4007800e003c00580190036039c1828191032e0edc0cd825b004208ac1298169020a054401e80110a3e011c291852104020e8434a4021807a008431882010ae5008612d80e7060a066c0c88153032e059c0598021015a0044080851e804319c403b85fa8033006c003800f0016006412d401b801e0c14003810701ea149200cc3030336065c12c8257060a041a005c007077206441da819b0016001c00c819b0322054c00885408033001c007801b00aa0e3c0cd819102a60064308804d0042076c16e869d0c9a045c0334021860a08fa00cc1f703fa19d40fe8055071e066c0c8815303b60b7400c86d90042045c2974067821e14ba02ac05503ee07f434982df04a10156350830505be076c11f401b801e006c0078305000e04140738524804301340fe8020809b19ac0a486a0808f16542b7857b032e066c2b9816901ba03c2007c223001d008633381490d25004600886090c3e052c2e840118bc605240a685d4801f001c114400b85be05441cc400981de03e42b74007800e011c00482d10c0900260268007001e088c0058011008e01543148067089e103400486490c0a012c010406785d208d4185405581d203cc300404d800e15da023c223000e1942008c223000e19440038010807b0ee41da82df02b1002e1398197033619443148649007a002c0fe822105f619342e1824704b211a432f816d0bde028c0cc403d8ca218a430282d101c20ba4186844b0fba09bc11082368037093410082030d09003e0038223003609cc0cb86510c9200f40078054807b09cc0cb82210fbe002c0b081be8037001c111801b046a194200dc223000e048430280c30cae194417182d100360ed40ed803d01b209d422687c701320b7c16e865b0caa0e0c18e855b090e04b201ec273032e1d0c0df401b8ca20046324800f840215da005c6510c9207cc32240078446021c003800f0036002c36c86150c3215bc306804d0021002e005825b01de00f422687c7078500f6077803d0d1619d41b482e704e900f607787e680171a24352858b0cf6013416980ed03ea002a00dc11707760ed416e833b06fa0482007c11707760ed401e82dd06760d541be801b0db218542b7860d0b42187407c800e803704342db85b10ace16b40268066800f021c11180068033069434540078032045c13c826d042e00f400386890d4a162c2db8215009a1282003c019007a045c00d8047000e159a023c201009a127a003c03d04da09e410b8047093e0804003858e807b00f413b8618807b043c08685ba8037078c36c868b0b0616c416980ef06d200f420d87c708f2113400d826905ca0c2200dc0090105006608b83bb07720ed416e833b067e0d541be81cf0206033c00c86d90b0616c43478631007e048c00d4019833e065c09880c701ca0062063c5730c0218e406385a480330ba413d81e50ade18742d08201024600620f2c2d1021a07942b3427b8a36146410081230b25033e30a86890b1616dc353863501b6013408680ce822f067c0c8811683cb08040f242698d2a09a4318427782221682111c145044509be0cb827300a9088e043827904e6088c0adc2db0621021e0ad86a907760ee404386ad05e609da043c08704dd056e04386810b3207ec312827b05a2056c3f5427b84f61892043c625010e0514354827b81de198a0a2c2f70505021e04386a3028a1aa43e685fd0bce01bc2cc414584f61ac431282d105ca179c0a287c7089a1a5c18483750cc5051631283b9076a))) (q (q (ReplayFast.packedGroup 6 0x129401481bf00e101d600b870f05b602340f08141076205b403b4017802e01d438581970e0101d603a8253034901d6182808d07a21b942c7800101661b7403c86c90282090c1208147043e1c5c13e86bf00a6086420d81310e29005e0cc8017015201d41e8808d0166050412182410ea201bc0cc819f03c6000434587770db21ec40ea821f00a60bec399841b0f5e11e406240758332094c03a40a98332067c3d240a5816a13b2048c1e50d8901ae0dd81b10d89017e02f806b0df6069c383406b837e06e43cc405f8f4e1c340d9879c802303cc069814104cd001604f8011017605bc00280fb01ca096416e87bb067100161ee8007017602a40b78011013e001401c805f014a0b7405c804301d1017e048819305ba090c120816d04fa01ac1908161067a040c0874005813e00e405d80a902b6001402f8169036e03940e583c50086042c262819d0686124c05b84b48173027c07f407f80fe1b12052c74f00fe1e3a04fc0fd010b02740c24011802203f405d816f0326027412180a3014a02e40e3818f0109004605d816f013e1eec0c982dd013a090c19c803901f6004405180b98856029204fc0bb02de07b407282ff03d60f1401c81fd014a071c07d81cb0152027c05c876100da1d5a0fec1ed01ca0f1407d80bb0152027c05141ed817607b40b68192833b067405a80bd09c502ee0c9814100ed02e605d812c807700ec05c4099813202e20fdc3c70171052e0a580b881bb037405c418b831602e20c3c1870171003e00780b883f3205c05c4081810202e2091c1230171045e08b80b88243048405c41f7903602e208fc11f0171031e06380b8810f021c05c41f5844a02e2026c04d017107ce21f80b883e30c6c05c4133826602e201fc03f017100ce01980b88017002c05c41e983d202e207bc0f7017101a603480b883df117c05c41cb852e02e20e4c7ef017106860d080b8837b203405c41ab856602e20d4c2c50171063626880b882ef0a6405c416f855602e20b6c2610171055613280b8828f0a6c05c4141850e02e209cc3f1017104de1f580b881fb0fd405c40fb87e602e207ac3ef017103ce15b80b881a70ad405c40d1856202e2064c2af017102a615680b8814f0a3405c4097851602e204ac2890171023e28a80b8811b025c05c401981ea02d400c408b816a140a03dc0b9000e0f7411c40778fb202e201cc0a7007212ea039c35d0f15017e16d831480bb06ac0aa40478392011a02bc39f028100ee1448073009a00ea01cc16d014e1312013c02101fa132a010c027007213140d480a9028e0fd425d8285012a125c25881c3023e05ac00f84af00ae017404781a1082a00842604027804e02a424b4027828e00e426283f502ee06a425d8285012a0a7c045811f00ca075c02f8117094a13040b78027095e127402e805700ee023c0de8017011a105a01cc1a909760a1419383df01a6119c3df8139031a032407d84bb050a06a41ef8327031a034c233842901e612c41ef8147092e01ec0e1802b01a212fc01e84af0f7a127409b803881930f7c26080c901e504e6054834301e704e424b409d813a03ca011c02301e5029e0e481cb0ab9026603d8439014e02641fb40758ebe01d438041e783321f4c3d941e58d8e06c436141dd80fa01d43a7873b0366094c3a541db806e14fa09ec533065a153207ac0f509c20cac09e41a5834a01f403686d0834b069439e41d58f4a1e5412c875e826b1ed40cc87a6815702ac2a6410580060282027c04f0ea902ee08280bb0269074e36b807d0e81073e38887ab03661e820e6c4bb094a0cb4264405d899212ec24884bf00ba1292074c0e909890446088850a81d3127418380e8839708bc07441c9846603a20dfc1ff01d106f612f80e8837707ec07441b983f203a20d9c1f501d106c60f980e8834f07c4074419f840603a20ccc20101d1065e0fe80e8832b06640cb415183560542006c00d033d054e1bd8152815715841f0855e802b005407440918122024c051c4cd01550216051808482db08b407441698e0601f43a9412d825a1302095c4c909960f842594017802e03a2056c20d025603a2039c0ad07ba001c03940e982d206542a5407380e603a20b4c4b7013602d427a40e9841e03a401d40ab8156125a060c0c1013605a405a84fc82d3026c1c980cd816a141a060c169019a02f40604169813613a405a84ae8263003423c819e825704ac0b4813102da1bca07fc107102203fa0d2c0750d91067e17787f2833b12a405b848a833301f403a873e832f1b2c03686d2832b02f425b419181a202e20a8c17b02a1062e143823a831302d427c418784d60e7a0c2c7e9030712cc0bac0b7092105ce2598173096103ce04d80f28173051c07980b5017105c61f2855e82db05a40f98708829f1b640ea814f0dc105a6095813103fa07c437a4131840207fc098412b8256067410181f90f25043e0c181b3021d04ee1058318820b041409d8552821b0a5408681b88173026c05c413f841e0a3a09ec4dd065213ea07ac4df01ea13da065c171027e0e4c06540458d72011438040f3827a02f40a340ef85b60b741c340e38ece038c36d40ed81da03bc079857681db162c076865082cf0cd408c415d815e143a0acc0b1092d020614e82b701020ad20a5c263029500ee05683dd07aa0a7c04881dd000e00ec13340738316) (ReplayFast.packedGroup 6 0xb43f480b50392140c284804709c9000e0a3801d0242000c00e8007079a026c01040038996001400e80f503ee08f40e28007097613142648327066211740918081098200cc25f800302d612ba003c00902b2001a004c03b02ea001e00384b301ba00241ee81e88013000424e84cb001a13040328008801b039c252817903820a5400681af0661003600284c5086e00b401580830955001e00384b301ba132a005c14b00f60254107824f011d001e00284c5001612cc007800707be1322003c14702ca026c0e183cd012a0004107808f001a066c003804d03520b2409684910bca014402c8151093500360a38093049e03aa005c4b3001311641984005828e005400481330016007c050800503de03f408b817b01a6004409280b5014e050419284ef09ce000c2754005828e007c09980a10036009405380d307ba155c00c80270352001400680230279009e0da81db0a9d006600d802500320052012c7e90029007e005801f022e019400a801b02b9007e00d8009003e01d42a4401f802a0024052401b817a0052008c1470021005600484b10016045c00e4009828e002407e80d3001607bc099814101e2029c0bd8015018202d427e84e900b6013c3a24015828e002407e80d3012a029c09984c9004e1242004c14702ae04cc00d81730966007c0508009025a018c09584cb021a02dc25f8491002a03da00fc01b0966064400f8491014e013405884970076015200fc0b70965006e3f480bd028e029c06983dd0266155c057850f00321534016853b004a06dc2994019815e00ec287401580120b240058155011200540be878d0eba1f340834013819a02d427e8019016a006c00983310a06019419381048037006401b80a100ca134a00cc019014a0a0402d81a300da032a00cc28100b6068c0e180b509da032c01e801907ba04a200bc331001e1fa2005c0170016007200bc09d0fd2002e00b83dd0036027408f80c700d2003c0e1814101e605ac00581150042007c06081490e4d005e00d809d010a047c0638069001e03f40e1814102d6005c08a80fd0042007c06081490e51007604e8182802f01fc09b80d5002e065412a805c801703f40eb807f0356002c02e83a502fd006e04881f10661005e02f8017003600743d681bf0e2500760cf81970e0d006e02f8017026a1c3200bc3b102ee068406480950fa500560f1801500de005400b87d2802b078c056805d04ce09041218141002a01c40d881b30b12051c13e8211013e040c083838501de1f941a980d702c6050a00ac01503c60b9c0568267048601e4167806b00ba03641aa86d90766014a00ac0290dfd002603f81370101000606c814700121f5404a8001040a0342000c1e907ba001c0048001041e051c04a80d101b20054133801d0491002606c808f03d20234043837d0012000402184c5029e049c06d837501c500261bf813a8003000404a814701a2036400d87d50ffe083c04a820500120924051400981da00240e980f90c29006e0fa8445010d004e25d801b0aba00c4009802f0dce0d841b586ed02a61baa017c3dd06ee01141b1870102a61c0a009c049005e004c01880350a4e06340a981c50016026c025877d008202d427d40418036157401783dd06520ef429c8781035a07440334035803602cc2ae403180361574018803500c20dc4020872480c3006c2ae83dd00e61dec1b3877d05ba1fe201ac049006300d41bb83730dfd006e0178061003612ec03b807d01b211140184077805e10dc28980af0975006e017806100fa149c081810702f21f7c00d84ba80c301841ee820b01e501861ee80610342044a030c3dd007e099c079403f87ba07ca017c0a901560f740308077015602a4084803f005d01de05c80a901560f7407982f500ed02e605580a907ba0472059c56107be157a054c55d02e21532039c0a9016601cc3c440b386c20dc43c340a98ef61dfc1ad878281470f440fa812f010d026627284f90a0e033c2844091813a028a03fc1bd026e0d3c070818680fb03f41c24079839e01e40dd81b10e0901e637c81990f2d015606181e10326003402a81fb02ce073202ac193001a04e402a81cc80ef04dc1cd406f80de07a203ac0a701fa07e2038c0710366066433d40718b1606c42bf406d815e02d40ec8101099d008601084ca80d70244035874b03661d3a035c09100d606643a4405d802a099a010c4910042132201cc0b5013a135a00ac015002f027c0f9401582aa07cc1ee800702de0904121816d02820c640ef8039000a1b6400a80170dfe1c14362858101d202bc05a80bd029a01b413e81110d9e027404c821d02be037c278805d0a85005618c801501d200a2022c36f06da1c1a014c07d0e9d005e03f86ee801b003400b81b300fa1d42006c017001a01f43a64017801a005c01480450e3201be0ad8086808b0f7401480950236034a014c0170fa61ae436487d1008a060200bc00d002e1bdc38081b10e1d005e00b819903661e7a00bc7a903761e52006c08d002e00340a286a4801b051c03a801700020034014818b0fa61ea40df81dd03cd00a600080b3076205043d4827d037e09043d9400d80ea005c10d821900520f4405983b10f5201e40df87b304861dc439a87b70ef21ee43ac800d0f82014a014c21b00ea005c0f5802904b205b43e9875900de1d8a014c1190036)) (q (ReplayFast.packedGroup 3 0x41ee81e900ae025c05381850662001c0e1800302d613a2002c03f0001000e00280130005001e05a80028003000c00080a7000e00b426940078006000404a80a70312000c0a3800b0002025400380a7012e134c05a84370012141a005c003000a0004053808a800f000405381848003000c000809d0312000c05a80050006051c0008085013a140c003850709a600b421b800989ca00ac05f8099068203d41ec4007802e000a000c1470006001c0a580a10352000404e84d3030a00e400b80b5038613f428380370f7a13a2003c08f013a001c13383310126002c0b28184800f04fc00280030322028404e83250662) (ReplayFast.packedGroup 0 0xa))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11880 : (runProg 6 (evenMask 217) (s11880,get4 s11880 0) p11880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h16 h60 h66 h76 h80 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u72 := (R (R (R (R (R Z405 u68 68) u70 70) u80 80) u88 88) u104 104)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s11880 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1837,Z3325,(R Z6352 u82 82)⟩,⟨(R u12 Z579 12),(R u45 Z2335 45),Z4319,Z6600⟩,⟨(R (R Z1037 u82 82) u88 88),(R u113 Z2616 113),(R (R Z5184 u60 60) u124 124),(R (R Z6858 u68 68) u104 104)⟩,⟨(R (R Z1464 u76 76) u124 124),Z2877,(R (R Z5998 u68 68) u104 104),(R (R Z7664 u88 88) u104 104)⟩⟩,⟨⟨Z261,(R u103 Z2022 103),Z3495,(R Z6394 u82 82)⟩,⟨(R (R Z721 u70 70) u80 80),(R u109 (R u103 Z2419 103) 109),(R Z4804 u72 72),Z6644⟩,⟨Z1154,(R u113 Z2713 113),Z5346,(R (R (R Z6974 u70 70) u88 88) u104 104)⟩,⟨(R u29 Z1505 29),Z3018,(R (R Z6048 u70 70) u82 82),Z7784⟩⟩,⟨⟨Z366,(R u98 Z2164 98),Z3710,(R Z6452 u88 88)⟩,⟨(R u16 (R u12 Z796 12) 16),(R u49 Z2505 49),(R (R (R Z4891 u60 60) u72 72) u124 124),(R (R Z6753 u68 68) u74 74)⟩,⟨(R u93 Z1281 93),Z2787,(R (R Z5614 u60 60) u124 124),(R (R (R Z7203 u74 74) u82 82) u88 88)⟩,⟨(R u93 Z1580 93),Z3182,Z6106,(R u93 Z1580 93)⟩⟩,⟨⟨(R u12 Z513 12),Z2269,Z3861,(R Z6490 u88 88)⟩,⟨Z993,Z2575,(R (R Z5099 u60 60) u124 124),(R (R Z6810 u68 68) u104 104)⟩,⟨Z1394,Z2848,(R (R Z5815 u60 60) u124 124),(R Z7375 u104 104)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z3268,(R Z6218 u74 74),(R u98 (R Z1759 u97 97) 98)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1852,Z3352,(R Z6360 u82 82)⟩,⟨(R u16 (R u12 Z584 12) 16),(R u109 Z2357 109),(R Z4753 u72 72),(R Z6608 u104 104)⟩,⟨(R u29 Z1044 29),(R Z2650 u60 60),(R (R Z5191 u60 60) u124 124),(R Z6863 u68 68)⟩,⟨(R u29 Z1474 29),Z2893,(R Z6006 u68 68),(R Z7677 u88 88)⟩⟩,⟨⟨(R Z270 u2 2),(R (R u103 Z2027 103) u104 104),Z3536,(R Z6404 u88 88)⟩,⟨(R u16 (R u12 Z778 12) 16),(R u109 Z2424 109),(R Z4815 u72 72),Z6672⟩,⟨Z1171,Z2749,Z5418,(R (R Z6981 u70 70) u88 88)⟩,⟨(R u29 Z1510 29),(R Z3047 u124 124),(R Z6058 u70 70),(R Z7803 u104 104)⟩⟩,⟨⟨(R u16 Z370 16),Z2217,Z3767,(R (R Z6464 u88 88) u104 104)⟩,⟨(R Z906 u2 2),(R u113 Z2512 113),(R (R (R Z4901 u60 60) u72 72) u124 124),(R (R Z6759 u68 68) u74 74)⟩,⟨Z1322,(R Z2810 u39 39),(R (R Z5660 u60 60) u124 124),(R (R Z7257 u74 74) u104 104)⟩,⟨(R u93 Z1593 93),Z3207,(R Z6140 u104 104),(R u93 Z1593 93)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u76 76),(R u109 Z2313 109),Z3874,Z6506⟩,⟨Z999,(R u49 Z2579 49),(R (R Z5124 u60 60) u124 124),(R (R Z6823 u68 68) u88 88)⟩,⟨Z1408,Z2853,(R Z5958 u68 68),(R Z7496 u82 82)⟩,⟨(R u103 Z1796 103),Z3294,(R Z6238 u82 82),(R u103 Z1796 103)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(R u109 (R u103 Z1911 103) 109),Z3375,(R Z6376 u82 82)⟩,⟨(R u109 (R u93 Z654 93) 109),(R u109 Z2362 109),(R (R (R Z4765 u60 60) u72 72) u124 124),(R Z6618 u104 104)⟩,⟨Z1111,(R Z2654 u60 60),(R (R Z5274 u60 60) u124 124),(R Z6871 u68 68)⟩,⟨(R u93 Z1488 93),Z2953,(R Z6014 u68 68),(R Z7769 u104 104)⟩⟩,⟨⟨Z354,Z2046,Z3547,(R Z6420 u104 104)⟩,⟨(R u16 (R u12 Z783 12) 16),(R (R Z2483 u80 80) u104 104),(R (R (R Z4846 u60 60) u72 72) u124 124),Z6712⟩,⟨(R Z1196 u88 88),Z2763,Z5442,(R (R Z7110 u88 88) u104 104)⟩,⟨(R u93 Z1530 93),(R u45 (R u29 Z3115 29) 45),(R (R Z6072 u70 70) u104 104),(R Z7809 u104 104)⟩⟩,⟨⟨(R u1 Z408 1),Z2223,Z3800,(R Z6472 u88 88)⟩,⟨Z960,(R u49 Z2526 49),Z5069,(R Z6774 u68 68)⟩,⟨(R (R Z1354 u74 74) u82 82),Z2822,(R (R Z5740 u60 60) u124 124),(R (R Z7267 u74 74) u104 104)⟩,⟨(R (R Z1653 u80 80) u88 88),Z3234,(R (R Z6180 u74 74) u82 82),(R (R Z1653 u80 80) u88 88)⟩⟩,⟨⟨(R u12 Z568 12),(R u109 Z2319 109),Z3879,Z6528⟩,⟨Z1003,(R u49 Z2591 49),Z5144,(R (R Z6848 u68 68) u104 104)⟩,⟨(R u12 Z1416 12),Z2857,(R Z5978 u68 68),(R Z7552 u82 82)⟩,⟨Z1823,Z3304,Z6252,Z1823⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),(R u103 Z2015 103),Z3458,(R Z6384 u82 82)⟩,⟨Z696,(R u109 Z2409 109),(R Z4784 u72 72),Z6630⟩,⟨(R (R (R Z1144 u70 70) u82 82) u88 88),(R Z2679 u124 124),Z5313,(R Z6877 u68 68)⟩,⟨(R u93 Z1494 93),(R Z2994 u124 124),(R Z6028 u68 68),(R Z7775 u104 104)⟩⟩,⟨⟨Z360,(R u45 Z2084 45),Z3620,Z6436⟩,⟨(R u16 (R u12 Z790 12) 16),(R (R Z2487 u80 80) u104 104),(R Z4872 u72 72),(R (R Z6726 u68 68) u70 70)⟩,⟨Z1211,Z2781,(R (R Z5478 u60 60) u124 124),(R (R Z7180 u74 74) u104 104)⟩,⟨(R u29 Z1557 29),(R u109 (R u93 Z3150 93) 109),(R Z6082 u70 70),Z7834⟩⟩,⟨⟨(R u12 Z472 12),Z2236,Z3826,(R Z6482 u88 88)⟩,⟨Z989,(R u113 Z2550 113),Z5089,(R (R (R Z6798 u68 68) u82 82) u104 104)⟩,⟨Z1369,Z2844,(R (R Z5751 u60 60) u124 124),(R Z7278 u74 74)⟩,⟨(R (R Z1658 u80 80) u88 88),Z3261,(R Z6206 u74 74),(R (R Z1658 u80 80) u88 88)⟩⟩,⟨⟨(R u12 Z573 12),(R u109 Z2325 109),Z3884,Z6578⟩,⟨Z1008,(R u113 Z2605 113),(R (R Z5162 u60 60) u124 124),(R Z6853 u68 68)⟩,⟨Z1444,Z2864,(R Z5986 u68 68),Z7618⟩,⟨Z1827,Z3317,Z6278,Z1827⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1838,Z3327,(R (R Z6354 u82 82) u88 88)⟩,⟨(R u12 Z580 12),(R u45 Z2337 45),Z4331,(R Z6602 u104 104)⟩,⟨(R (R (R Z1038 u68 68) u82 82) u88 88),(R u113 Z2617 113),(R (R Z5187 u60 60) u124 124),(R (R Z6859 u68 68) u104 104)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z2889 u88 88) u104 104),(R (R Z6000 u68 68) u104 104),(R (R Z7666 u88 88) u104 104)⟩⟩,⟨⟨Z262,(R (R u103 Z2024 103) u104 104),Z3498,(R Z6398 u82 82)⟩,⟨(R u16 Z729 16),(R u109 Z2421 109),(R Z4809 u72 72),Z6652⟩,⟨Z1155,Z2731,Z5351,(R (R Z6975 u70 70) u88 88)⟩,⟨(R u29 Z1507 29),Z3038,(R Z6050 u70 70),(R Z7797 u104 104)⟩⟩,⟨⟨(R u16 Z367 16),(R u98 Z2176 98),Z3719,(R Z6458 u88 88)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u113 Z2506 113),(R (R (R Z4895 u60 60) u72 72) u124 124),(R (R Z6755 u68 68) u74 74)⟩,⟨(R u93 Z1293 93),Z2796,(R (R Z5647 u60 60) u124 124),(R (R (R Z7207 u74 74) u82 82) u104 104)⟩,⟨(R u93 Z1582 93),Z3183,(R Z6124 u88 88),(R u93 Z1582 93)⟩⟩,⟨⟨(R u12 Z522 12),Z2273,Z3866,(R Z6492 u88 88)⟩,⟨Z995,(R u49 Z2576 49),Z5104,(R Z6812 u68 68)⟩,⟨Z1395,Z2849,(R (R Z5854 u60 60) u124 124),Z7383⟩,⟨Z1765,Z3274,(R Z6224 u74 74),Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u98 Z1858 98),Z3353,(R Z6366 u82 82)⟩,⟨(R u12 Z585 12),(R u109 Z2358 109),(R Z4754 u72 72),(R Z6612 u104 104)⟩,⟨(R u93 Z1070 93),Z2651,(R (R Z5205 u60 60) u124 124),(R Z6864 u68 68)⟩,⟨(R u93 Z1484 93),(R u113 Z2921 113),(R Z6008 u68 68),(R Z7684 u88 88)⟩⟩,⟨⟨Z300,(R (R u103 Z2028 103) u104 104),Z3540,Z6408⟩,⟨(R u16 Z779 16),Z2467,(R (R (R Z4823 u60 60) u72 72) u124 124),Z6694⟩,⟨Z1172,Z2750,Z5434,(R (R Z7011 u70 70) u104 104)⟩,⟨(R u93 Z1527 93),(R Z3048 u124 124),(R Z6066 u70 70),(R Z7805 u104 104)⟩⟩,⟨⟨(R u16 Z371 16),Z2219,Z3793,(R Z6466 u88 88)⟩,⟨(R Z907 u2 2),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R Z4902 u60 60) u72 72) u124 124),(R (R Z6763 u68 68) u74 74)⟩,⟨Z1323,(R Z2811 u39 39),(R (R Z5714 u60 60) u124 124),(R Z7259 u74 74)⟩,⟨(R u93 Z1594 93),Z3209,Z6142,(R u93 Z1594 93)⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R u109 Z2315 109),Z3875,Z6508⟩,⟨Z1000,(R u49 Z2586 49),Z5131,(R (R Z6824 u68 68) u88 88)⟩,⟨Z1409,Z2854,(R (R Z5962 u68 68) u74 74),(R (R Z7505 u82 82) u88 88)⟩,⟨(R u103 Z1808 103),Z3298,Z6242,(R u103 Z1808 103)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z1924,Z3434,(R Z6378 u82 82)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u109 Z2364 109),(R Z4767 u72 72),(R Z6620 u104 104)⟩,⟨Z1114,Z2673,(R (R Z5282 u60 60) u124 124),(R Z6873 u68 68)⟩,⟨(R u93 Z1489 93),Z2965,(R Z6016 u68 68),(R Z7770 u104 104)⟩⟩,⟨⟨Z356,Z2049,Z3566,Z6426⟩,⟨(R u16 Z785 16),(R Z2484 u80 80),(R (R (R Z4856 u60 60) u72 72) u124 124),(R (R Z6713 u68 68) u70 70)⟩,⟨Z1204,Z2772,(R (R Z5461 u60 60) u124 124),(R Z7147 u104 104)⟩,⟨(R u93 Z1531 93),(R u45 (R u29 Z3121 29) 45),(R Z6074 u70 70),Z7818⟩⟩,⟨⟨(R u12 Z460 12),Z2224,Z3813,(R Z6474 u88 88)⟩,⟨(R (R Z985 u67 67) u81 81),(R u49 Z2529 49),(R (R Z5070 u60 60) u124 124),(R Z6778 u68 68)⟩,⟨(R Z1355 u82 82),(R u103 Z2823 103),Z5742,(R (R Z7268 u74 74) u104 104)⟩,⟨(R Z1654 u88 88),Z3235,(R (R Z6186 u74 74) u88 88),(R Z1654 u88 88)⟩⟩,⟨⟨(R u12 Z569 12),(R u109 Z2320 109),Z3880,(R Z6570 u104 104)⟩,⟨Z1005,(R u113 Z2602 113),(R (R Z5145 u60 60) u124 124),(R Z6849 u68 68)⟩,⟨(R u12 Z1419 12),Z2858,(R Z5980 u68 68),(R Z7572 u88 88)⟩,⟨Z1824,Z3306,Z6258,Z1824⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u103 Z2016 103),Z3488,(R Z6386 u82 82)⟩,⟨(R (R (R Z718 u70 70) u74 74) u80 80),(R u109 (R u103 Z2410 103) 109),(R Z4792 u72 72),Z6632⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z2680 u124 124),Z5317,(R (R Z6889 u70 70) u88 88)⟩,⟨(R u93 Z1495 93),(R Z2995 u124 124),(R (R Z6034 u70 70) u74 74),Z7776⟩⟩,⟨⟨Z363,(R u109 Z2110 109),Z3642,Z6442⟩,⟨(R u16 Z791 16),(R u49 Z2490 49),(R (R (R Z4873 u60 60) u72 72) u124 124),(R (R Z6736 u68 68) u88 88)⟩,⟨Z1224,Z2782,(R (R Z5539 u60 60) u124 124),(R Z7182 u74 74)⟩,⟨(R u29 Z1566 29),(R u109 (R u93 Z3151 93) 109),(R Z6084 u70 70),(R u29 Z1566 29)⟩⟩,⟨⟨(R u12 Z475 12),Z2242,Z3827,(R Z6484 u88 88)⟩,⟨Z990,(R u113 (R u98 Z2551 98) 113),Z5092,(R (R Z6800 u68 68) u82 82)⟩,⟨Z1380,Z2845,Z5784,(R Z7345 u104 104)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3263,(R Z6210 u74 74),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R u12 Z574 12),(R u109 Z2326 109),(R Z3991 u72 72),Z6580⟩,⟨Z1009,(R u113 Z2613 113),Z5163,(R Z6855 u68 68)⟩,⟨Z1450,Z2867,(R Z5988 u68 68),(R (R Z7661 u88 88) u104 104)⟩,⟨Z1828,Z3318,Z6288,Z1828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u98 Z1846 98),Z3333,(R (R Z6356 u82 82) u88 88)⟩,⟨(R u16 (R u12 Z582 12) 16),(R u45 Z2338 45),Z4355,(R Z6604 u104 104)⟩,⟨(R (R Z1039 u68 68) u82 82),Z2628,Z5188,(R (R Z6860 u68 68) u104 104)⟩,⟨(R u29 Z1468 29),(R (R Z2891 u88 88) u104 104),(R Z6002 u68 68),(R Z7668 u88 88)⟩⟩,⟨⟨Z263,(R (R u103 Z2025 103) u104 104),Z3505,(R Z6400 u82 82)⟩,⟨(R Z773 u80 80),(R u109 (R u103 Z2422 103) 109),(R (R (R Z4810 u60 60) u72 72) u124 124),Z6656⟩,⟨Z1158,Z2734,(R (R Z5379 u60 60) u124 124),(R (R Z6976 u70 70) u88 88)⟩,⟨(R u29 Z1508 29),Z3044,(R Z6052 u70 70),(R Z7798 u104 104)⟩⟩,⟨⟨(R u16 Z368 16),Z2189,Z3756,(R Z6460 u88 88)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u113 Z2508 113),(R (R (R Z4898 u60 60) u72 72) u124 124),(R (R (R Z6756 u68 68) u74 74) u104 104)⟩,⟨Z1307,Z2805,(R (R Z5650 u60 60) u124 124),(R (R Z7235 u74 74) u88 88)⟩,⟨(R u93 Z1583 93),Z3199,Z6134,(R u93 Z1583 93)⟩⟩,⟨⟨Z557,Z2279,Z3868,(R Z6502 u104 104)⟩,⟨Z996,(R u49 Z2577 49),(R (R Z5112 u60 60) u124 124),(R Z6813 u68 68)⟩,⟨Z1396,Z2850,(R (R Z5954 u68 68) u70 70),(R (R Z7489 u82 82) u88 88)⟩,⟨(R Z1788 u39 39),Z3279,(R Z6228 u74 74),(R Z1788 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1869 u68 68) u104 104),Z3357,(R Z6368 u82 82)⟩,⟨(R u12 Z589 12),(R u109 Z2359 109),(R Z4755 u72 72),(R Z6614 u104 104)⟩,⟨Z1107,(R Z2652 u60 60),(R (R Z5255 u60 60) u124 124),(R Z6868 u68 68)⟩,⟨(R u93 Z1486 93),Z2942,(R Z6010 u68 68),Z7703⟩⟩,⟨⟨(R u103 Z346 103),Z2042,Z3545,Z6414⟩,⟨(R u16 Z780 16),Z2473,(R Z4831 u72 72),Z6700⟩,⟨Z1173,Z2754,Z5439,(R (R Z7013 u70 70) u104 104)⟩,⟨(R u93 Z1528 93),(R Z3050 u124 124),(R Z6068 u70 70),(R Z7807 u104 104)⟩⟩,⟨⟨Z372,Z2220,Z3794,(R Z6468 u88 88)⟩,⟨Z941,(R u49 Z2523 49),Z5062,(R Z6768 u68 68)⟩,⟨Z1327,(R Z2812 u39 39),(R (R Z5722 u60 60) u124 124),(R Z7260 u74 74)⟩,⟨(R u93 Z1595 93),Z3211,Z6162,(R u93 Z1595 93)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R u109 Z2316 109),Z3876,Z6512⟩,⟨Z1001,(R u49 Z2587 49),(R (R Z5135 u60 60) u124 124),(R (R Z6825 u68 68) u88 88)⟩,⟨Z1412,Z2855,(R (R Z5974 u68 68) u82 82),(R (R Z7506 u82 82) u88 88)⟩,⟨(R (R Z1815 u67 67) u97 97),Z3299,(R Z6246 u88 88),(R (R Z1815 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z1940,Z3451,(R Z6380 u82 82)⟩,⟨Z671,(R u45 Z2394 45),(R Z4769 u72 72),(R Z6624 u104 104)⟩,⟨Z1119,(R Z2675 u124 124),(R (R Z5304 u60 60) u124 124),(R Z6874 u68 68)⟩,⟨(R u93 Z1491 93),Z2978,(R Z6024 u68 68),(R Z7771 u104 104)⟩⟩,⟨⟨Z357,(R Z2053 u39 39),Z3572,Z6428⟩,⟨(R u16 (R u12 Z788 12) 16),(R (R Z2485 u80 80) u104 104),(R Z4858 u72 72),(R (R (R Z6719 u68 68) u70 70) u88 88)⟩,⟨Z1205,Z2773,Z5469,Z7158⟩,⟨(R u93 Z1532 93),(R u109 (R u93 Z3141 93) 109),(R Z6078 u70 70),Z7822⟩⟩,⟨⟨Z465,Z2225,Z3818,(R Z6476 u88 88)⟩,⟨(R (R Z986 u67 67) u81 81),(R u49 Z2531 49),Z5071,(R (R Z6793 u68 68) u82 82)⟩,⟨(R (R Z1358 u74 74) u82 82),Z2840,(R (R Z5744 u60 60) u124 124),(R (R Z7269 u74 74) u104 104)⟩,⟨(R (R Z1656 u80 80) u88 88),Z3258,(R Z6192 u74 74),(R (R Z1656 u80 80) u88 88)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R u109 Z2321 109),Z3881,(R Z6572 u104 104)⟩,⟨Z1006,(R u113 Z2603 113),(R (R Z5154 u60 60) u124 124),(R Z6850 u68 68)⟩,⟨(R u12 Z1425 12),Z2859,(R (R Z5982 u68 68) u88 88),(R Z7606 u104 104)⟩,⟨Z1825,Z3310,(R Z6262 u104 104),Z1825⟩⟩⟩,⟨⟨⟨Z255,(R u103 Z2019 103),Z3489,(R Z6388 u82 82)⟩,⟨(R (R (R Z719 u70 70) u74 74) u80 80),(R u109 Z2411 109),(R (R (R Z4796 u60 60) u72 72) u124 124),Z6636⟩,⟨(R (R (R Z1147 u70 70) u82 82) u88 88),(R u49 Z2682 49),Z5323,(R (R Z6893 u70 70) u104 104)⟩,⟨(R u93 Z1496 93),(R Z2996 u124 124),(R Z6038 u70 70),Z7781⟩⟩,⟨⟨(R u16 Z364 16),(R u109 Z2115 109),Z3649,Z6446⟩,⟨(R u16 (R u12 Z794 12) 16),(R u49 Z2491 49),(R Z4874 u72 72),(R (R Z6740 u68 68) u104 104)⟩,⟨Z1227,Z2783,(R (R Z5595 u60 60) u124 124),(R Z7183 u74 74)⟩,⟨(R u29 Z1568 29),Z3169,(R Z6086 u70 70),(R u29 Z1568 29)⟩⟩,⟨⟨Z478,(R u12 Z2246 12),Z3830,(R Z6486 u88 88)⟩,⟨Z991,(R u113 (R u98 Z2554 98) 113),Z5093,(R (R Z6801 u68 68) u82 82)⟩,⟨Z1383,Z2846,(R (R Z5811 u60 60) u124 124),Z7351⟩,⟨(R u98 (R u66 Z1751 66) 98),Z3264,(R Z6212 u74 74),(R u98 (R u66 Z1751 66) 98)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R u109 Z2328 109),(R Z4045 u72 72),Z6586⟩,⟨Z1024,(R u113 Z2614 113),(R (R Z5175 u60 60) u124 124),(R (R Z6856 u68 68) u104 104)⟩,⟨(R (R Z1462 u76 76) u124 124),Z2868,(R Z5994 u68 68),(R (R Z7662 u88 88) u104 104)⟩,⟨Z1835,Z3319,Z6292,Z1835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R u98 Z1847 98),Z3351,(R Z6358 u82 82)⟩,⟨(R u16 (R u12 Z583 12) 16),(R u109 Z2356 109),Z4575,(R Z6606 u104 104)⟩,⟨(R (R (R Z1041 u68 68) u82 82) u88 88),Z2647,(R (R Z5190 u60 60) u124 124),(R (R Z6862 u68 68) u104 104)⟩,⟨(R u29 Z1470 29),(R (R Z2892 u88 88) u104 104),(R Z6004 u68 68),(R Z7674 u88 88)⟩⟩,⟨⟨Z267,(R (R u103 Z2026 103) u104 104),Z3531,(R Z6402 u88 88)⟩,⟨(R Z774 u80 80),(R u109 (R u103 Z2423 103) 109),(R Z4811 u72 72),Z6660⟩,⟨Z1167,Z2748,(R (R Z5387 u60 60) u124 124),(R (R Z6979 u70 70) u88 88)⟩,⟨(R u29 Z1509 29),(R Z3046 u124 124),(R (R Z6054 u70 70) u88 88),(R Z7802 u104 104)⟩⟩,⟨⟨Z369,Z2212,Z3765,(R (R Z6462 u88 88) u104 104)⟩,⟨(R Z904 u2 2),(R u113 Z2511 113),(R Z4899 u72 72),(R (R Z6758 u68 68) u74 74)⟩,⟨Z1321,(R Z2808 u39 39),(R (R Z5651 u60 60) u124 124),(R (R Z7240 u74 74) u104 104)⟩,⟨(R u93 Z1591 93),Z3205,(R Z6138 u104 104),(R u93 Z1591 93)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R (R Z2292 u76 76) u124 124),Z3873,(R Z6504 u104 104)⟩,⟨Z998,(R u49 Z2578 49),Z5115,(R (R (R Z6821 u68 68) u88 88) u104 104)⟩,⟨Z1407,Z2851,(R (R Z5956 u68 68) u70 70),(R Z7495 u82 82)⟩,⟨(R Z1791 u39 39),Z3293,(R Z6232 u74 74),(R Z1791 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u109 (R u103 Z1899 103) 109),Z3359,(R Z6374 u82 82)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u109 Z2360 109),(R Z4761 u72 72),(R Z6616 u104 104)⟩,⟨Z1108,(R Z2653 u60 60),(R (R Z5265 u60 60) u124 124),(R Z6869 u68 68)⟩,⟨(R u93 Z1487 93),Z2946,(R Z6012 u68 68),(R Z7706 u104 104)⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),Z2043,Z3546,(R Z6418 u104 104)⟩,⟨(R u16 (R u12 Z782 12) 16),(R Z2482 u104 104),(R (R (R Z4835 u60 60) u72 72) u124 124),Z6708⟩,⟨Z1193,Z2757,(R (R Z5440 u60 60) u124 124),(R Z7017 u70 70)⟩,⟨(R u93 Z1529 93),Z3051,(R (R Z6070 u70 70) u104 104),(R Z7808 u104 104)⟩⟩,⟨⟨(R u16 Z373 16),Z2222,Z3799,(R Z6470 u88 88)⟩,⟨Z959,(R u49 Z2524 49),Z5064,(R (R Z6771 u68 68) u104 104)⟩,⟨Z1330,(R u103 Z2821 103),(R (R Z5735 u60 60) u124 124),(R (R Z7266 u74 74) u104 104)⟩,⟨Z1624,Z3216,(R (R Z6178 u74 74) u82 82),Z1624⟩⟩,⟨⟨(R u12 Z567 12),(R u109 Z2317 109),Z3877,Z6524⟩,⟨Z1002,(R u49 Z2588 49),Z5136,(R (R Z6831 u68 68) u104 104)⟩,⟨Z1413,Z2856,(R (R Z5976 u68 68) u82 82),(R Z7547 u82 82)⟩,⟨Z1818,Z3300,(R Z6248 u88 88),Z1818⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z1974 u70 70) u104 104),Z3454,(R Z6382 u82 82)⟩,⟨(R u16 Z682 16),(R u45 Z2398 45),(R (R (R Z4781 u60 60) u72 72) u124 124),(R Z6628 u104 104)⟩,⟨(R (R (R Z1142 u70 70) u82 82) u88 88),(R Z2678 u124 124),(R (R Z5307 u60 60) u124 124),(R Z6875 u68 68)⟩,⟨(R u93 Z1492 93),(R Z2993 u124 124),(R Z6026 u68 68),(R Z7773 u104 104)⟩⟩,⟨⟨Z359,(R Z2055 u39 39),Z3613,Z6434⟩,⟨(R u16 (R u12 Z789 12) 16),(R (R Z2486 u80 80) u104 104),(R (R (R Z4865 u60 60) u72 72) u124 124),(R (R (R Z6723 u68 68) u70 70) u104 104)⟩,⟨Z1208,Z2774,Z5472,(R Z7177 u74 74)⟩,⟨(R u93 Z1534 93),(R u109 (R u93 Z3147 93) 109),(R Z6080 u70 70),Z7833⟩⟩,⟨⟨(R u12 Z471 12),Z2235,Z3825,(R Z6480 u88 88)⟩,⟨(R (R Z988 u67 67) u81 81),(R u113 Z2549 113),(R (R Z5085 u60 60) u124 124),(R (R (R Z6794 u68 68) u82 82) u88 88)⟩,⟨Z1360,Z2841,(R (R Z5750 u60 60) u124 124),(R (R Z7270 u74 74) u104 104)⟩,⟨(R (R Z1657 u80 80) u88 88),Z3260,(R (R Z6202 u74 74) u104 104),(R (R Z1657 u80 80) u88 88)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R u109 Z2324 109),Z3883,Z6576⟩,⟨Z1007,(R u113 Z2604 113),Z5161,(R Z6851 u68 68)⟩,⟨Z1440,Z2860,(R (R Z5984 u68 68) u88 88),(R Z7607 u104 104)⟩,⟨Z1826,(R Z3312 u124 124),Z6270,Z1826⟩⟩⟩,⟨⟨⟨Z256,(R u103 Z2021 103),Z3491,(R Z6392 u82 82)⟩,⟨(R (R Z720 u74 74) u80 80),(R u109 Z2412 109),(R Z4803 u72 72),Z6638⟩,⟨Z1148,(R u113 Z2708 113),Z5340,(R (R Z6952 u70 70) u82 82)⟩,⟨(R u93 Z1497 93),(R Z2998 u124 124),(R (R Z6046 u70 70) u82 82),Z7782⟩⟩,⟨⟨Z365,Z2159,Z3691,(R Z6450 u88 88)⟩,⟨(R u16 (R u12 Z795 12) 16),(R u49 Z2495 49),(R (R (R Z4886 u60 60) u72 72) u124 124),(R Z6743 u68 68)⟩,⟨(R u29 Z1255 29),Z2785,(R (R Z5605 u60 60) u124 124),(R Z7187 u74 74)⟩,⟨(R u29 Z1569 29),Z3181,(R Z6094 u70 70),(R u29 Z1569 29)⟩⟩,⟨⟨Z512,(R u12 Z2251 12),Z3854,(R Z6488 u88 88)⟩,⟨Z992,(R u113 (R u98 Z2556 98) 113),Z5098,(R (R Z6806 u68 68) u88 88)⟩,⟨Z1389,Z2847,(R (R Z5814 u60 60) u124 124),(R Z7372 u104 104)⟩,⟨(R u98 (R u66 Z1756 66) 98),Z3266,(R Z6214 u74 74),(R u98 (R u66 Z1756 66) 98)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R u45 Z2334 45),(R Z4047 u72 72),Z6594⟩,⟨(R (R (R Z1036 u68 68) u82 82) u88 88),(R u113 Z2615 113),(R (R Z5180 u60 60) u124 124),(R (R Z6857 u68 68) u104 104)⟩,⟨(R (R Z1463 u76 76) u124 124),Z2871,(R Z5996 u68 68),(R (R Z7663 u88 88) u104 104)⟩,⟨Z1836,Z3320,(R Z6350 u82 82),Z1836⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p11880 ok11880)
