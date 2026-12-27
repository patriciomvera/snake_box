import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s32467 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 9076861061328427384936) (lf 57349)) (node (lf 1351843) (lf 100060054945846) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 900812289283194920) (lf 4362592303) (lf 4362592303)) (node (lf 6241820701) (lf 6125057697579801018376) (lf 6241820701) (lf 6241820701))) (node (node (lf 1122313) (lf 3424565) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1135039058432458864) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 7822320302841473335342) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 8559964867118130970636) (lf 1892455) (lf 1892455))) (node (node (lf 10671497359) (lf 3211625) (lf 10671497359) (lf 10671497359)) (node (lf 131952939434128) (lf 7896125277042280857616) (lf 131952939434128) (lf 131952939434128)) (node (lf 16040648847) (lf 963882476215304256) (lf 16040648847) (lf 16040648847)) (node (lf 132507057823949) (lf 738672807629848598) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118209782145171) (lf 1008892084880957468) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772813353) (lf 9298239962830412316700) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511405016791359471638) (lf 972862741596012564) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 139104664330421) (lf 9076861025044543668262) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1597579) (lf 3195149) (lf 1597579) (lf 1597579)) (node (lf 6641602578041397330052) (lf 123156241842240) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 9298167911833444024360) (lf 1614019) (lf 1614019)) (node (lf 6376054815) (lf 8560117987306438590472) (lf 6376054815) (lf 6376054815))) (node (node (lf 900799099506311300) (lf 3473729) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234469) (lf 7822131135164449013776) (lf 11611234469) (lf 11611234469)) (node (lf 110514274869385) (lf 918833285130879028) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 8560181039900245147660) (lf 16040911015) (lf 16040911015))) (node (node (lf 79724190736521) (lf 3424633) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337364) (lf 7379409283991684235292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716473473078722576) (lf 8855392028460266979400) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856929839) (lf 8707745990788493377558) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5973155863) (lf 963857187447791646) (lf 5973155863) (lf 5973155863)) (node (lf 4362543145) (lf 8855220868584682405918) (lf 4362543145) (lf 4362543145)) (node (lf 1108003719927611542) (lf 90170356006948) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1112522164304265398) (lf 8560262128882793775160) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 10000343173) (lf 3522841) (lf 10000343173) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 1080973872671359048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747289221) (lf 963864884029161516) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 9076689871766028861448) (lf 1876163) (lf 1876163))) (node (node (lf 42333143965709) (lf 3490121) (lf 42333143965709) (lf 42333143965709)) (node (lf 25841409253391) (lf 7822194185559232315408) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 8855446060660679245876) (lf 15772262603) (lf 15772262603)) (node (lf 128108474212521) (lf 1044913185855504398) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1946329107) (lf 783715955024183312) (lf 1946329107) (lf 1946329107)) (node (lf 9002857885867424759956) (lf 8855211860285916020764) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 9298239993616737894484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1958063) (lf 6789149506826970382372) (lf 1958063) (lf 1958063))) (node (node (lf 10478020865789331144716) (lf 1080956280485314600) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178124558540946620442) (lf 1008893184392560670) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 729161) (lf 1062968269717995608) (lf 729161) (lf 729161)) (node (lf 860217) (lf 8707836088069808390212) (lf 860217) (lf 860217)))) (node (node (node (lf 2617368583) (lf 3326245) (lf 2617368583) (lf 2617368583)) (node (lf 11342766245) (lf 1008922871206674499) (lf 11342766245) (lf 11342766245)) (node (lf 118210990497927) (lf 9298239971626505338924) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 6789041407241773760524) (lf 7852630117) (lf 7852630117))) (node (node (lf 6346382602072256233604) (lf 3473751) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452239) (lf 7379517363785671557136) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939109294114947084) (lf 8855355989767643299894) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1071986469458493610) (lf 7305793440084505690132) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 954848892909928580) (lf 1080971122617221136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 1008892084880932892) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206597) (lf 972862740790706184) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913395) (lf 1107975676206120996) (lf 7986913395) (lf 7986913395))) (node (node (lf 86441664369572064459407374) (lf 1008901980485607470) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389140541) (lf 8855446048566051340318) (lf 8389140541) (lf 8389140541)) (node (lf 680011) (lf 8707502788712033533960) (lf 680011) (lf 680011)) (node (lf 2015470) (lf 9076861042636729712710) (lf 2015470) (lf 2015470))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1008906378532118582) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 1008898681950699560) (lf 4228243487) (lf 4228243487)) (node (lf 15101305045) (lf 8560027915313891016712) (lf 15101305045) (lf 15101305045))) (node (node (lf 1140924421) (lf 3424567) (lf 1140924421) (lf 1140924421)) (node (lf 15772000427) (lf 6641530507245635469328) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 9298077843139431333934) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986864231) (lf 8707601870102859120652) (lf 7986864231) (lf 7986864231))) (node (node (lf 10671480967) (lf 3359083) (lf 10671480967) (lf 10671480967)) (node (lf 16308936883) (lf 9298113855443775946768) (lf 16308936883) (lf 16308936883)) (node (lf 15973531790) (lf 963886874261880896) (lf 15973531790) (lf 15973531790)) (node (lf 132507057627309) (lf 7305739397988488773654) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782145159) (lf 1080971123422527516) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543159) (lf 7895963155152276619294) (lf 4362543159) (lf 4362543159)) (node (lf 119311441748119) (lf 828744803063103510) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513849524) (lf 8707746009480191049784) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1089541) (lf 3326223) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 131948912074816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 810742495222071340) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 7305793433487435923464) (lf 15101305049) (lf 15101305049))) (node (node (lf 900812294115631236) (lf 3195205) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 130303739125901) (lf 6346436645261274316816) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906181) (lf 1080962874132135988) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 8560262104693537964044) (lf 1908841) (lf 1908841))) (node (node (lf 9731956873) (lf 3375485) (lf 9731956873) (lf 9731956873)) (node (lf 99517816152213) (lf 6346436651858344083484) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839151123) (lf 9298167929425630068808) (lf 5839151123) (lf 5839151123)) (node (lf 16175194347) (lf 9002902903167637831702) (lf 16175194347) (lf 16175194347))) (node (node (lf 5973155849) (lf 1080950779504255006) (lf 5973155849) (lf 5973155849)) (node (lf 101717040857256) (lf 9297969747952281223198) (lf 101717040857256) (lf 101717040857256)) (node (lf 5973401685) (lf 972868789379727398) (lf 5973401685) (lf 5973401685)) (node (lf 7986913337) (lf 891820483728162884) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 11074117765) (lf 3473693) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 1135017065582231619) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 7822320301741961707564) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 1098953083654373384) (lf 1892547) (lf 1892547))) (node (node (lf 81000833945388945089052676) (lf 3457357) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 61026049777679) (lf 783705504295010320) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 918834384642506806) (lf 15772246155) (lf 15772246155)) (node (lf 8855486620552901755048) (lf 9076861011850404134926) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5704491029) (lf 89619861864464) (lf 5704491029) (lf 5704491029)) (node (lf 1499191) (lf 8855220867485170778140) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 9298240000213807661152) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856913489) (lf 8707610890496253411364) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 85837127663780156267462668) (lf 900827139401121836) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548443) (lf 8855337962174994251806) (lf 1548443) (lf 1548443)) (node (lf 123709622493385) (lf 1108015258624950299) (lf 123709622493385) (lf 123709622493385)) (node (lf 1024123) (lf 9003074065242245660740) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335497) (lf 1135023665269669972) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466154191170060422) (lf 819750793988456494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 8781289767206029213708) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046286980775231620) (lf 3440987) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745468561) (lf 900799095143661584) (lf 11745468561) (lf 11745468561)) (node (lf 130305886871693) (lf 8855401025763917086774) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722466349) (lf 8707745989688981749780) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 954862087519248516) (lf 774704902311346204) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802505339063) (lf 7896107269240841109532) (lf 135802505339063) (lf 135802505339063)) (node (lf 8117540287063797563540) (lf 1098963530357309448) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880275) (lf 9076861023945032040484) (lf 16577880275) (lf 16577880275))) (node (node (lf 855771350710796430) (lf 1135002774548742190) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094009373) (lf 7527046293573482151976) (lf 4094009373) (lf 4094009373)) (node (lf 1810587) (lf 7969660047360073564168) (lf 1810587) (lf 1810587)) (node (lf 16510730430) (lf 1062977062656868432) (lf 16510730430) (lf 16510730430))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 109962102112320) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 8855337967672552390696) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 7969741112153366380552) (lf 14832804045) (lf 14832804045))) (node (node (lf 4899086345) (lf 3391803) (lf 4899086345) (lf 4899086345)) (node (lf 24741897609229) (lf 7895909104260166680592) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 9298122879135705120814) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 8560117989505461846028) (lf 7986798631) (lf 7986798631))) (node (node (lf 1187857) (lf 3211631) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 8855446040869469945872) (lf 1482805) (lf 1482805)) (node (lf 44535388905489) (lf 1008923970718318656) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127393965) (lf 8707691947592964833302) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963870385950048390) (lf 783715955963707422) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 466999) (lf 7822194193255813709854) (lf 466999) (lf 466999)) (node (lf 135804116164807) (lf 972859991139221526) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 7969885253729721565240) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630585349) (lf 3457297) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952419553314) (lf 918844286085726280) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115941660810297348) (lf 8855247897879028072492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 8707745983091911983112) (lf 942181) (lf 942181))) (node (node (lf 11476770955) (lf 3162439) (lf 11476770955) (lf 11476770955)) (node (lf 12684992653) (lf 7379454313390888255504) (lf 12684992653) (lf 12684992653)) (node (lf 1044953874296258756) (lf 8855337974269622157364) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129453998121) (lf 6789077437138304417806) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1187981) (lf 3383707) (lf 1187981) (lf 1187981)) (node (lf 134702859493557) (lf 7822176177757792567324) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309215443) (lf 8855401037858544992332) (lf 16309215443) (lf 16309215443)) (node (lf 1974511) (lf 1098960780235767830) (lf 1974511) (lf 1974511))) (node (node (lf 1269787) (lf 774711505823563816) (lf 1269787) (lf 1269787)) (node (lf 12416614568) (lf 7822239229252087496734) (lf 12416614568) (lf 12416614568)) (node (lf 5973401673) (lf 972878684984377400) (lf 5973401673) (lf 5973401673)) (node (lf 7986815065) (lf 9002902928456405270596) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 13221798021) (lf 3440927) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 1008918477656555596) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736550504451858498) (lf 8855355984270085161004) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925283) (lf 8707908112678497615880) (lf 1925283) (lf 1925283))) (node (node (lf 112710479093899) (lf 3375445) (lf 112710479093899) (lf 112710479093899)) (node (lf 11142328850567594852366) (lf 8855220860888101011472) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 42336231399437) (lf 1080963973643763766) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 738671708118220820) (lf 1925227) (lf 1925227))) (node (node (lf 99516339626131) (lf 918841536031588368) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 8855247889082935050268) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 698139315229851656) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584161873) (lf 8707691955289546227748) (lf 7584161873) (lf 7584161873))) (node (node (lf 103914386137229) (lf 1080958479508570156) (lf 103914386137229) (lf 103914386137229)) (node (lf 1466539) (lf 8855355976573503766558) (lf 1466539) (lf 1466539)) (node (lf 123159866671304) (lf 6789032397843495747592) (lf 123159866671304) (lf 123159866671304)) (node (lf 114852565098911132447113276) (lf 1062958370958999622) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355786375) (lf 3522857) (lf 13355786375) (lf 13355786375)) (node (lf 11342749833) (lf 1135024764781297750) (lf 11342749833) (lf 11342749833)) (node (lf 57729259987013) (lf 900815587818078254) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 666609716033650700) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750407) (lf 3408225) (lf 25840603750407) (lf 25840603750407)) (node (lf 11611218065) (lf 1008885487811166224) (lf 11611218065) (lf 11611218065)) (node (lf 1062970472097464516) (lf 9298239977124063477814) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110016382146554406048989228) (lf 972858889278717972) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5838659603) (lf 89620667170844) (lf 5838659603) (lf 5838659603)) (node (lf 135801968320663) (lf 8855355975473992138780) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 882790748511567884) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566549) (lf 9002839861568947552294) (lf 8389566549) (lf 8389566549))) (node (node (lf 15100780689) (lf 900818886352986164) (lf 15100780689) (lf 15100780689)) (node (lf 12685058205) (lf 7527082322370501181480) (lf 12685058205) (lf 12685058205)) (node (lf 120960373571738) (lf 6789077433839769534472) (lf 120960373571738) (lf 120960373571738)) (node (lf 8389533793) (lf 1099008059235991632) (lf 8389533793) (lf 8389533793))))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 112155286855744) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 7896161319033439420456) (lf 565315) (lf 565315)) (node (lf 14832738461) (lf 7231952413996934955016) (lf 14832738461) (lf 14832738461))) (node (node (lf 92918464454789) (lf 3350935) (lf 92918464454789) (lf 92918464454789)) (node (lf 11068532865973856059428) (lf 6715326490739862650896) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 99135754527527676485877768) (lf 819754092523339828) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 882782498147827724) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361882121) (lf 3457393) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864357) (lf 6346391615862070296604) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843385361) (lf 1135030259721961536) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007368015970476) (lf 7305793441184017317910) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3825393685) (lf 900806791725080606) (lf 3825393685) (lf 3825393685)) (node (lf 3825639465) (lf 7379481342685233922078) (lf 3825639465) (lf 3825639465)) (node (lf 1108004270019068102) (lf 747687708499165220) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 135805995245751) (lf 1044936275599687736) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2483200005) (lf 3375385) (lf 2483200005) (lf 2483200005)) (node (lf 100617059377319) (lf 954873085252239432) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377215173) (lf 8855256905078282829868) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 7969885227341442498568) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 6715389541134645952528) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044953874296258696) (lf 8265096207105371308084) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789404841) (lf 828740402130911246) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12013707411) (lf 756683904920084496) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 7379472334386467536924) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610181) (lf 9298239989218691383372) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040943791) (lf 8781623039076013375510) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302683) (lf 92369916002344) (lf 1302683) (lf 1302683)) (node (lf 516147) (lf 900806791725056030) (lf 516147) (lf 516147)) (node (lf 5973385289) (lf 1062957274601717828) (lf 5973385289) (lf 5973385289)) (node (lf 958521) (lf 1062957271447371844) (lf 958521) (lf 958521)))) (node (node (node (lf 1543577607) (lf 3178789) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999369) (lf 1080976068271767619) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430052551) (lf 8855401020266358947884) (lf 14430052551) (lf 14430052551)) (node (lf 1876069) (lf 9003074032256896827400) (lf 1876069) (lf 1876069))) (node (node (lf 112711552868493) (lf 3539285) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 7822230214356251344912) (lf 12819226791) (lf 12819226791)) (node (lf 51132458639373) (lf 8265042165009354391606) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726091) (lf 7969822183543728963604) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670533) (lf 1008885487811190800) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 900805692213428252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510599237781) (lf 828747552714588168) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175194345) (lf 1044925280483409956) (lf 16175194345) (lf 16175194345))) (node (node (lf 10551816850382935736334) (lf 95662008434734) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548349) (lf 9298113863140357341214) (lf 1548349) (lf 1548349)) (node (lf 1007709) (lf 8559919828922833928200) (lf 1007709) (lf 1007709)) (node (lf 139104597278908) (lf 8707836089169320017990) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 11208417415) (lf 3506477) (lf 11208417415) (lf 11208417415)) (node (lf 15637881001) (lf 1080987068958376032) (lf 15637881001) (lf 15637881001)) (node (lf 44535120453641) (lf 1008901980485582894) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 9002677717688710758412) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731956875) (lf 3228003) (lf 9731956875) (lf 9731956875)) (node (lf 95669055717520) (lf 7822320286348798918672) (lf 95669055717520) (lf 95669055717520)) (node (lf 1062970472097415308) (lf 1008916274136809536) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127639757) (lf 8560262109091584475156) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5838921751) (lf 918820090991370268) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 8855401011470265925660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 1062934733740933134) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 1062940778772955174) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15033680016) (lf 1008913530995081268) (lf 15033680016) (lf 15033680016)) (node (lf 16980091037) (lf 819747495453573160) (lf 16980091037) (lf 16980091037)) (node (lf 8389402717) (lf 7969669054559328321544) (lf 8389402717) (lf 8389402717)) (node (lf 925761) (lf 9076843038133824847960) (lf 925761) (lf 925761)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 9076897090125446414440) (lf 90117)) (node (lf 1368227) (lf 918834384642531382) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 918826688061112360) (lf 4362592287) (lf 4362592287)) (node (lf 8389369933) (lf 6789140484234552836104) (lf 8389369933) (lf 8389369933))) (node (node (lf 1140924423) (lf 3522869) (lf 1140924423) (lf 1140924423)) (node (lf 3154485291) (lf 1135039055815114819) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 8855337970971087274030) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 9002686724887965515788) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745239183) (lf 3228009) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 8855355968876922372112) (lf 1466419) (lf 1466419)) (node (lf 15973564614) (lf 1008918473160097856) (lf 15973564614) (lf 15973564614)) (node (lf 132507057823917) (lf 7969732112650693017622) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 100615985488007) (lf 1008913529384468508) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655861) (lf 6715371534432717832222) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215052822) (lf 972858891627593748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 134705544077493) (lf 7305793459875714990136) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855906) (lf 123151745310784) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 9298239969427482083368) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 8707691939896383438856) (lf 1843297) (lf 1843297))) (node (node (lf 7379454313395251101828) (lf 3522881) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234445) (lf 7895918111459421437968) (lf 11611234445) (lf 11611234445)) (node (lf 128107668906183) (lf 954862082686713908) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 972854491232206860) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956877) (lf 3449251) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593222676) (lf 7822131141761518780444) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 9298113886230101524552) (lf 1728595) (lf 1728595)) (node (lf 1648379043718709350) (lf 891795194960723990) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 3825377289) (lf 1008893184392585246) (lf 3825377289) (lf 3825377289)) (node (lf 532537) (lf 810734798640676894) (lf 532537) (lf 532537)) (node (lf 1777753) (lf 1044925283906158628) (lf 1777753) (lf 1777753)) (node (lf 974965) (lf 8707908139066776682552) (lf 974965) (lf 974965)))) (node (node (node (lf 11074084997) (lf 3375389) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 1080973869248479299) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 1008900880973955116) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 972852292208951304) (lf 1876131) (lf 1876131))) (node (node (lf 42334217707533) (lf 3539273) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049810471) (lf 7895981161854204739600) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 9298167918430513791028) (lf 13758980235) (lf 13758980235)) (node (lf 132506789159081) (lf 1062927584633421838) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 46732801122323) (lf 783705504496336912) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002839869819446395028) (lf 9297933718055750565916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 8855446079352376918102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 747687703466000420) (lf 1974385) (lf 1974385))) (node (node (lf 10478164980977407000588) (lf 1134999476013858856) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564861) (lf 1080950779504230430) (lf 1564861) (lf 1564861)) (node (lf 123709622509781) (lf 1062977065811017832) (lf 123709622509781) (lf 123709622509781)) (node (lf 729145) (lf 8707908145663846449220) (lf 729145) (lf 729145)))) (node (node (node (lf 4764852231) (lf 3162407) (lf 4764852231) (lf 4764852231)) (node (lf 12416524455) (lf 1008922877850550356) (lf 12416524455) (lf 12416524455)) (node (lf 15503909063) (lf 810743594733699118) (lf 15503909063) (lf 15503909063)) (node (lf 7315693637) (lf 7231763265011608305676) (lf 7315693637) (lf 7315693637))) (node (node (lf 7526974222789667537028) (lf 3539287) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384938639) (lf 7527091316375616405520) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939107644646129676) (lf 9298077847537477845046) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 882786896194338836) (lf 1941613) (lf 1941613))) (node (node (lf 954862087519248530) (lf 1134986279256612880) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802102669491) (lf 1080949679992602652) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330671253) (lf 1044920334828765192) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896691) (lf 8560262117887677497380) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671546511) (lf 1008913530592428078) (lf 10671546511) (lf 10671546511)) (node (lf 4094074925) (lf 9298167906335885885470) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608356753915930) (lf 7231790284410349322248) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16510730430) (lf 1044953867785797712) (lf 16510730430) (lf 16510730430))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 29140078370853) (lf 1080963977066709046) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 1080956277062369320) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 8707601867903835865096) (lf 15101305037) (lf 15101305037))) (node (node (lf 2751537157) (lf 3506487) (lf 2751537157) (lf 2751537157)) (node (lf 15772016811) (lf 702640711002193936) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 8855392014166615818286) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 8707610877302113878028) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745222791) (lf 3195245) (lf 11745222791) (lf 11745222791)) (node (lf 12282388627) (lf 8265105194513416765456) (lf 12282388627) (lf 12282388627)) (node (lf 130855441318030) (lf 1008922871206674496) (lf 130855441318030) (lf 130855441318030)) (node (lf 139104127590605) (lf 828744800177422358) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 819742003734659206) (lf 1134996726765027356) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543159) (lf 8855193846986918133790) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415303) (lf 85222218137622) (lf 135804250415303) (lf 135804250415303)) (node (lf 1103514964915290292) (lf 9002893914660080746552) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 872488965) (lf 3375377) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 138549404860480) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 7379508371979579588652) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101296856) (lf 882780299124572168) (lf 15101296856) (lf 15101296856))) (node (node (lf 1138699) (lf 3227973) (lf 1138699) (lf 1138699)) (node (lf 12684992677) (lf 6420223621556246741008) (lf 12684992677) (lf 12684992677)) (node (lf 119310502109321) (lf 1135006070465888308) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584161895) (lf 8707836057283482812428) (lf 7584161895) (lf 7584161895))) (node (node (lf 1187983) (lf 3391869) (lf 1187983) (lf 1187983)) (node (lf 134702322573461) (lf 6641584557038233780252) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430150867) (lf 9298239987019668127816) (lf 14430150867) (lf 14430150867)) (node (lf 16175194347) (lf 972859988790345750) (lf 16175194347) (lf 16175194347))) (node (node (lf 1261056277933637652) (lf 1080971123556745246) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12416630964) (lf 819741997895434270) (lf 12416630964) (lf 12416630964)) (node (lf 6510288983) (lf 1044926383417786406) (lf 6510288983) (lf 6510288983)) (node (lf 974953) (lf 7969885260326791331908) (lf 974953) (lf 974953)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 1135017070347386952) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 7896107278036934131756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 1107960283043332104) (lf 1892515) (lf 1892515))) (node (node (lf 81000834017446539126980612) (lf 3539277) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11142112669538808283150) (lf 7379481334988652527632) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1679437) (lf 954863182198341686) (lf 1679437) (lf 1679437)) (node (lf 1049465172316979368) (lf 675621313334919188) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5704687637) (lf 79169334018064) (lf 5704687637) (lf 5704687637)) (node (lf 31339772796967) (lf 810733699129049116) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307530437) (lf 129752774959212) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584211025) (lf 9002758795676143108132) (lf 7584211025) (lf 7584211025))) (node (node (lf 10537312397) (lf 954857684640227372) (lf 10537312397) (lf 10537312397)) (node (lf 1564851) (lf 9298059819944828796958) (lf 1564851) (lf 1564851)) (node (lf 1008925627905638600) (lf 1108015261108060268) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1007723) (lf 9076861041537218084932) (lf 1007723) (lf 1007723)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160359) (lf 1135023662652096579) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 7379517380278345973806) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 6789068428839538032652) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582788) (lf 3539291) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11745435793) (lf 918813493921579024) (lf 11745435793) (lf 11745435793)) (node (lf 130306960629957) (lf 9298122883533751631926) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 891794095449096212) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237015) (lf 810737553593761820) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 8265042150715703230492) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406036) (lf 1107970729612066824) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880243) (lf 828753596270444582) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671595665) (lf 819754099167117364) (lf 10671595665) (lf 10671595665)) (node (lf 8389107757) (lf 783718698434543656) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 8559955857719852957704) (lf 1728715) (lf 1728715)) (node (lf 1024113) (lf 1099005860212703312) (lf 1024113) (lf 1024113))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 109955995164736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564847) (lf 9298059825442386935848) (lf 1564847) (lf 1564847)) (node (lf 16980353237) (lf 8560036922513145774088) (lf 16980353237) (lf 16980353237))) (node (node (lf 4899282953) (lf 3440955) (lf 4899282953) (lf 4899282953)) (node (lf 33538124849165) (lf 8855139796094808195088) (lf 33538124849165) (lf 33538124849165)) (node (lf 57730333745161) (lf 8855446057362144362542) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 8707691942095406694412) (lf 6912794663) (lf 6912794663))) (node (node (lf 9346855575561) (lf 3244399) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 9298167898639304491024) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 1080981565829988416) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167116) (lf 8781478923887937257494) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 963870386419851398) (lf 819741998096760862) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35737953542185) (lf 7895981169550786134046) (lf 35737953542185) (lf 35737953542185)) (node (lf 118211661586583) (lf 1044920335768289302) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798700558169410289718) (lf 8560181064089500958776) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1409392645) (lf 3490065) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 918844280247222339) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 9297969755648862617644) (lf 117111747322053) (lf 117111747322053)) (node (lf 827459) (lf 9002893888271801679880) (lf 827459) (lf 827459))) (node (node (lf 13624254603) (lf 3211591) (lf 13624254603) (lf 13624254603)) (node (lf 15906349229) (lf 7527028265980833103888) (lf 15906349229) (lf 15906349229)) (node (lf 972888033719779464) (lf 7822338320538517733428) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7047028777) (lf 7969669057857863204878) (lf 7047028777) (lf 7047028777))) (node (node (lf 1187977) (lf 734172510832263184) (lf 1187977) (lf 1187977)) (node (lf 101716973625493) (lf 7895963154052764991516) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 9298122895628379537484) (lf 14430134419) (lf 14430134419)) (node (lf 16175194287) (lf 1107967979624726550) (lf 16175194287) (lf 16175194287))) (node (node (lf 237595) (lf 783718705078321192) (lf 237595) (lf 237595)) (node (lf 516157) (lf 8264961087021922041886) (lf 516157) (lf 516157)) (node (lf 729175) (lf 1044936279022436408) (lf 729175) (lf 729175)) (node (lf 7986815033) (lf 9076689904751377694788) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 7231862348606289805445) (lf 3473695) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 1008918473160097859) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736542807803314182) (lf 7896161321232462676012) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990851) (lf 9003056017858387312648) (lf 1990851) (lf 1990851))) (node (node (lf 112709673787525) (lf 3391829) (lf 112709673787525) (lf 112709673787525)) (node (lf 11142328850567594819598) (lf 810727102059282448) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162629) (lf 1135007169977516086) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 7969741118750436147220) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670547) (lf 954842291477438480) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 819740898383806492) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112149942421) (lf 698140414741495816) (lf 117112149942421) (lf 117112149942421)) (node (lf 13577312605488510992464) (lf 882795692287361060) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 121506572181645) (lf 1135001675037114412) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466523) (lf 9298077834343338311710) (lf 1466523) (lf 1466523)) (node (lf 778333) (lf 7305541231908302716936) (lf 778333) (lf 778333)) (node (lf 139104664527037) (lf 1098987168514834502) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10134610055) (lf 3375405) (lf 10134610055) (lf 10134610055)) (node (lf 15637749925) (lf 1135024762163740739) (lf 15637749925) (lf 15637749925)) (node (lf 40136939708425) (lf 918829986595995694) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 7969660049559096819724) (lf 15638241445) (lf 15638241445))) (node (node (lf 81604190059559036492267526) (lf 3440993) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16174653609) (lf 1080943082922835984) (lf 16174653609) (lf 16174653609)) (node (lf 990904631520952460) (lf 918844280247222336) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104396091627) (lf 1044916484390387732) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2080563207) (lf 85766403784732) (lf 2080563207) (lf 2080563207)) (node (lf 7010591510958326464662) (lf 7896161312436369653788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 85221547048972) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 882796791798988838) (lf 8389566517) (lf 8389566517))) (node (node (lf 10604478608) (lf 900827139937992756) (lf 10604478608) (lf 10604478608)) (node (lf 16980091061) (lf 7822230227550390878248) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 7231799291609604079624) (lf 1810525) (lf 1810525)) (node (lf 8389533761) (lf 1108015258624950352) (lf 8389533761) (lf 8389533761))))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 1597575) (lf 1597575)) (node (lf 99517145063557) (lf 116553870237760) (lf 99517145063557) (lf 99517145063557)) (node (lf 581699) (lf 8855392010868080934952) (lf 581699) (lf 581699)) (node (lf 16980353181) (lf 7305739390291907379208) (lf 16980353181) (lf 16980353181))) (node (node (lf 110510650499205) (lf 3375425) (lf 110510650499205) (lf 110510650499205)) (node (lf 11068532857727317475340) (lf 711647910256951312) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 99135754527527676485861384) (lf 7379517383576880857140) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 7969876222341210996748) (lf 15638257831) (lf 15638257831))) (node (node (lf 1225023080250851340) (lf 3482023) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64324987297813) (lf 6420178592157042720796) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192721) (lf 1135039055815114816) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298226494919463764140) (lf 882787995705966614) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5972877333) (lf 900827138461597726) (lf 5972877333) (lf 5972877333)) (node (lf 3825639465) (lf 7527055295275178770462) (lf 3825639465) (lf 3825639465)) (node (lf 972895731106496662) (lf 828752501791981604) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16577781975) (lf 1062950674377605176) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630683653) (lf 3408153) (lf 4630683653) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 963880277192015939) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111478853765) (lf 900814488306450476) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 8560181037701221892104) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3408201) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 774698305040252944) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296242312) (lf 8855392017465150701620) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 128108608430249) (lf 882783597659455502) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14161191059) (lf 756694357259911184) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 7822194192156302082076) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 8265105231896812109908) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040943791) (lf 8707908120375079010326) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269907) (lf 900827139132686376) (lf 1269907) (lf 1269907)) (node (lf 516139) (lf 918821190502973470) (lf 516139) (lf 516139)) (node (lf 5973385289) (lf 1062958374113345606) (lf 5973385289) (lf 5973385289)) (node (lf 7852597337) (lf 1098986069003206724) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 2617319431) (lf 2617319431)) (node (lf 89464347826474012186542088) (lf 1080976073842098252) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 15503794375) (lf 9298122878036193493036) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 9076861008551869251592) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049477) (lf 3359063) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745419407) (lf 8855247882485865283600) (lf 11745419407) (lf 11745419407)) (node (lf 59928551661581) (lf 8855337975369133785142) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 8560117993903508357140) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136348821) (lf 1008913528579162128) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104703966975552176150) (lf 918820090991345692) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771141) (lf 882790748243132424) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175177961) (lf 1062939679261327396) (lf 16175177961) (lf 16175177961))) (node (node (lf 10551960965571011592206) (lf 900815587818102830) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575925) (lf 8265105202209998159902) (lf 4362575925) (lf 4362575925)) (node (lf 778323) (lf 8707493781512778776584) (lf 778323) (lf 778323)) (node (lf 139104060407996) (lf 8707908146763358076998) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 13355901063) (lf 3359023) (lf 13355901063) (lf 13355901063)) (node (lf 15637749897) (lf 1135030262339436640) (lf 15637749897) (lf 15637749897)) (node (lf 57730333745223) (lf 1080959575597252654) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 6789077436038792790028) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365063) (lf 3309923) (lf 87420906365063) (lf 87420906365063)) (node (lf 131953073684648) (lf 8265042144118633463824) (lf 131953073684648) (lf 131953073684648)) (node (lf 16040681671) (lf 1080973869248479296) (lf 16040681671) (lf 16040681671)) (node (lf 139104127639725) (lf 9002983966861419020308) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47832447049751) (lf 954852741669879836) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 9298122869240100470812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151174) (lf 747682760227078164) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134706483601589) (lf 8560262118987189125158) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15033663632) (lf 1080962877555081268) (lf 15033663632) (lf 15033663632)) (node (lf 1135011022027194524) (lf 7379517376979811090472) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 6510321693) (lf 8559964864919107715080) (lf 6510321693) (lf 6510321693)) (node (lf 794689) (lf 9076861052532334362712) (lf 794689) (lf 794689)))))) (node (node (node (node (node (lf 286727) (lf 3227907) (lf 9076870070726705397868) (lf 286727)) (node (lf 1400995) (lf 954863182198366262) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 954855485616947240) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 738665111048454152) (lf 6241755165) (lf 6241755165))) (node (node (lf 2751537159) (lf 3359031) (lf 2751537159) (lf 2751537159)) (node (lf 11745468587) (lf 1135039060579942512) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 9298059828740921819182) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 6789140486433576091660) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671480971) (lf 3309929) (lf 10671480971) (lf 10671480971)) (node (lf 3691421747) (lf 9298077826646756917264) (lf 3691421747) (lf 3691421747)) (node (lf 13557612686) (lf 1080976068271767616) (lf 13557612686) (lf 13557612686)) (node (lf 139104396091597) (lf 6789149499130388987926) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118208171532423) (lf 1080953531236483100) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655861) (lf 756691603112132638) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 1044920335634071572) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513980628) (lf 882806687403638840) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 123158389325888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 783720897457799212) (lf 1663171) (lf 1663171)) (node (lf 6510288977) (lf 9002839845076273135624) (lf 6510288977) (lf 6510288977))) (node (node (lf 900812293645844612) (lf 3547567) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15906218155) (lf 8855148803294062952464) (lf 15906218155) (lf 15906218155)) (node (lf 119310502125705) (lf 963869282075672628) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 1044912086343876620) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956877) (lf 3187075) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 7895918118056491204636) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 8855401035659521736776) (lf 5839167571) (lf 5839167571)) (node (lf 13503521126143666995246) (lf 8560181045397803286550) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5972860937) (lf 1008913529518686238) (lf 5972860937) (lf 5972860937)) (node (lf 466985) (lf 7822230222052832739358) (lf 466985) (lf 466985)) (node (lf 48934106603593) (lf 1062939682415673380) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986913385) (lf 9076843020541638803512) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 13221568645) (lf 3391773) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 1080973874818842696) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 1080958476085624876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 1044909887320621064) (lf 1925351) (lf 1925351))) (node (node (lf 42334217805837) (lf 3391821) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637770711055) (lf 8855211853688846254096) (lf 34637770711055) (lf 34637770711055)) (node (lf 1925323) (lf 9298239976024551850036) (lf 1925323) (lf 1925323)) (node (lf 1080992019110461640) (lf 1107963581578215438) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1946329093) (lf 810737552788455440) (lf 1946329093) (lf 1946329093)) (node (lf 9002857884217955877012) (lf 783712101364776988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974708232082422267924) (lf 9298167937122211463254) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584211053) (lf 7969741127546529169444) (lf 7584211053) (lf 7584211053))) (node (node (lf 10478164998020038606868) (lf 94568939257900) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548467) (lf 1134993975837982750) (lf 1548467) (lf 1548467)) (node (lf 119311441764553) (lf 1071986464089030764) (lf 119311441764553) (lf 119311441764553)) (node (lf 7047159865) (lf 9076843027138708570180) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 2617434119) (lf 3211559) (lf 2617434119) (lf 2617434119)) (node (lf 11342766217) (lf 1080980466318344259) (lf 11342766217) (lf 11342766217)) (node (lf 14430036103) (lf 7379508373079091216430) (lf 14430036103) (lf 14430036103)) (node (lf 7315693605) (lf 639588118269378572) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131404458745999) (lf 7896026197850478526480) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886871749) (lf 8855392018564662329398) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 7969876226739257507860) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 954862087049461892) (lf 711654507528044572) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091751) (lf 1134992876326354972) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470204565) (lf 1062934733338279944) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662547) (lf 8707908128071660404772) (lf 16443662547) (lf 16443662547))) (node (node (lf 12819095703) (lf 1080959579020197934) (lf 12819095703) (lf 12819095703)) (node (lf 4094074909) (lf 9298239963929923944478) (lf 4094074909) (lf 4094074909)) (node (lf 1810643) (lf 7305577260705321746440) (lf 1810643) (lf 1810643)) (node (lf 2015422) (lf 1062968266563715152) (lf 2015422) (lf 2015422))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 29140078338053) (lf 1135007172595253302) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819292319) (lf 1134999473396121640) (lf 12819292319) (lf 12819292319)) (node (lf 16980386013) (lf 9002749773083725561864) (lf 16980386013) (lf 16980386013))) (node (node (lf 4899020805) (lf 3522871) (lf 4899020805) (lf 4899020805)) (node (lf 8633859947400709554314) (lf 7379400270195359711248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 8265105211006091182126) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 7231952416195958210572) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745353871) (lf 3244397) (lf 11745353871) (lf 11745353871)) (node (lf 16308953267) (lf 8855401004873196158992) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 1080980466318344256) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590573) (lf 7969822184643240591382) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 963857191810515078) (lf 1134992876326379548) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825655849) (lf 774706001621647390) (lf 3825655849) (lf 3825655849)) (node (lf 119311441649815) (lf 82471627128854) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041811574325428) (lf 9076680890955053170744) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1409359877) (lf 3408145) (lf 1409359877) (lf 1409359877)) (node (lf 30239724216359) (lf 138546787147840) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926090784102505085681668) (lf 7527082324569524437036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 7969876220142187741192) (lf 843877) (lf 843877))) (node (node (lf 1006739467) (lf 3293509) (lf 1006739467) (lf 1006739467)) (node (lf 11611185293) (lf 6641584550441164013584) (lf 11611185293) (lf 11611185293)) (node (lf 128106595131529) (lf 7527172400960118521908) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161865) (lf 9076861010750892507148) (lf 7584161865) (lf 7584161865))) (node (node (lf 9731940489) (lf 3416479) (lf 9731940489) (lf 9731940489)) (node (lf 103916265447589) (lf 756690503600504860) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309199059) (lf 7896161338824648720460) (lf 16309199059) (lf 16309199059)) (node (lf 16175194343) (lf 1044917583902015510) (lf 16175194343) (lf 16175194343))) (node (node (lf 1261056277933637640) (lf 1134996726899245086) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 101717040857256) (lf 7379517371482252951582) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510288983) (lf 1062940781927301158) (lf 6510288983) (lf 6510288983)) (node (lf 974937) (lf 8560181070686570725444) (lf 974937) (lf 974937)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174537) (lf 954875276826345539) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 8855337969871575646252) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 8560262102494514708488) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743115) (lf 3244369) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142328850567594852390) (lf 7527055287578597376016) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388921925) (lf 963870381587300406) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080992019110232232) (lf 7969669061156398088212) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 46732801187861) (lf 900827137522073616) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508531) (lf 7379508363183486566428) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704738771155) (lf 698134917183275016) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584194665) (lf 828752496758816804) (lf 7584194665) (lf 7584194665))) (node (node (lf 12684861589) (lf 963864884029186092) (lf 12684861589) (lf 12684861589)) (node (lf 1564843) (lf 7822338308443889827870) (lf 1564843) (lf 1564843)) (node (lf 123159866687700) (lf 1108015258960576620) (lf 123159866687700) (lf 123159866687700)) (node (lf 2072701) (lf 972886377069412422) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134560903) (lf 3457321) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402121) (lf 1008923970718318659) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453701) (lf 8264961095818015064110) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 7231790286609372577804) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3318163) (lf 1171471) (lf 1171471)) (node (lf 16174669993) (lf 954842291477413904) (lf 16174669993) (lf 16174669993)) (node (lf 121509793800333) (lf 8855446061760190873654) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824881924623630630988) (lf 8560181044298291658772) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 2080563219) (lf 810733699330375708) (lf 2080563219) (lf 2080563219)) (node (lf 135802102669479) (lf 8855337961075482624028) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 666609718919331852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1108019665060905138) (lf 8560118003799113007142) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 15100797085) (lf 98966985769012) (lf 15100797085) (lf 15100797085)) (node (lf 8389107741) (lf 8855220874082240544808) (lf 8389107741) (lf 8389107741)) (node (lf 1728667) (lf 8707529810309797806088) (lf 1728667) (lf 1728667)) (node (lf 1024097) (lf 1108013059601662032) (lf 1024097) (lf 1024097))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 109964249595968) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564831) (lf 7822338313941447966760) (lf 1564831) (lf 1564831)) (node (lf 14832803997) (lf 8707610875103090622472) (lf 14832803997) (lf 14832803997))) (node (node (lf 79791760605864921497911300) (lf 3506491) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 9297861653864642740240) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877828) (lf 9298167915131978907694) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 9076626823570268815372) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898509) (lf 3309935) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412517) (lf 9298239956233342550032) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395921) (lf 1135024762163740736) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368016167084) (lf 9002839852772854530070) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7896026205551422750854) (lf 89620801388574) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543157) (lf 8855211861385427648542) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164759) (lf 1062934734277804054) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880279) (lf 8707755016679445807160) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2483134469) (lf 3522833) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 918844288233209928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 819749694476828716) (lf 125907840344261) (lf 125907840344261)) (node (lf 827427) (lf 9076680864566774104072) (lf 827427) (lf 827427))) (node (node (lf 11476787339) (lf 3227975) (lf 11476787339) (lf 11476787339)) (node (lf 15906218125) (lf 9297915697060171284496) (lf 15906218125) (lf 15906218125)) (node (lf 1044945627757707400) (lf 7896125296833490157620) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807456308923179341512744) (lf 738668409583337486) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1543675923) (lf 702640711203520528) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 8855193845887406506012) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 8855446073854818779212) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194287) (lf 8560262110191096102934) (lf 16175194287) (lf 16175194287))) (node (node (lf 253979) (lf 810740302842593320) (lf 253979) (lf 253979)) (node (lf 499763) (lf 8855256897381701435422) (lf 499763) (lf 499763)) (node (lf 6510288981) (lf 1062950677531951160) (lf 6510288981) (lf 6510288981)) (node (lf 958569) (lf 972885277557784644) (lf 958569) (lf 958569)))) (node (node (node (lf 1105927) (lf 3490079) (lf 1105927) (lf 1105927)) (node (lf 57728185999397) (lf 1008918479804039244) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821732469624815622) (lf 8855392013067104190508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 9076842994153359736840) (lf 1990819) (lf 1990819))) (node (node (lf 95118293082253) (lf 3424597) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 7379508356586416799760) (lf 11745452199) (lf 11745452199)) (node (lf 44535388872717) (lf 7527172402059630149686) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261412394) (lf 7305739396888977145876) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 117110136283283) (lf 963849490866397200) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 7379517370382741323804) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319253) (lf 738675560167014408) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507192107241) (lf 891802891542118436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8117414155484147122316) (lf 819750800632234030) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1400987) (lf 8265096195010743402526) (lf 1400987) (lf 1400987)) (node (lf 761939) (lf 630578719991365640) (lf 761939) (lf 761939)) (node (lf 139104597410012) (lf 1107994367903793222) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 11208351879) (lf 3391789) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160357) (lf 1080987066810892384) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852103) (lf 954858784151830574) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 8559955859918876213260) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961376916589078724614) (lf 3514795) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16174653585) (lf 1134986279256588304) (lf 16174653585) (lf 16174653585)) (node (lf 1062962225558880396) (lf 954873077803057216) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057873101) (lf 1062930883168305172) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3691241495) (lf 900805692213452828) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651925158) (lf 8265096193911231774748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254295) (lf 1062934733606715404) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852433461) (lf 8707745999584586399782) (lf 7852433461) (lf 7852433461))) (node (node (lf 15033680028) (lf 954862087988478004) (lf 15033680028) (lf 15033680028)) (node (lf 12684992669) (lf 8264952085320225423400) (lf 12684992669) (lf 12684992669)) (node (lf 6510321749) (lf 7305586267904576503816) (lf 6510321749) (lf 6510321749)) (node (lf 8389402689) (lf 8707908156658962727000) (lf 8389402689) (lf 8389402689))))) (node (node (node (node (lf 1204363) (lf 3293449) (lf 1204363) (lf 1204363)) (node (lf 125906229469349) (lf 117653516058659) (lf 125906229469349) (lf 125906229469349)) (node (lf 614467) (lf 9298113868637915480104) (lf 614467) (lf 614467)) (node (lf 6510338135) (lf 828737103596027912) (lf 6510338135) (lf 6510338135))) (node (node (lf 110512261111941) (lf 3408193) (lf 110512261111941) (lf 110512261111941)) (node (lf 11068532865973856059404) (lf 7379409277394614468624) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119310502125765) (lf 8855256909476329340980) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577847527) (lf 8707745985290935238668) (lf 16577847527) (lf 16577847527))) (node (node (lf 1225023080250851336) (lf 3252619) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93089501971846011145191444) (lf 6715326497336932417564) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396716465226405969936) (lf 7822338331533634011208) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9298240007367613317292) (lf 7969876227838769135638) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3825393673) (lf 918821190502998046) (lf 3825393673) (lf 3825393673)) (node (lf 466997) (lf 7822203200455068467230) (lf 466997) (lf 466997)) (node (lf 1108004270019068054) (lf 828752499644497956) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577781943) (lf 1098979471933440056) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630814725) (lf 3424537) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707362447522) (lf 963880284506996808) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125907571875973) (lf 918828887084367916) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925349) (lf 8707754990291166740488) (lf 1925349) (lf 1925349))) (node (node (lf 42333143932939) (lf 3424585) (lf 42333143932939) (lf 42333143932939)) (node (lf 8707709974640019669132) (lf 7379472327789397770256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 8265105214304626065460) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 8707745986390446866446) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161207443) (lf 774708755769425936) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 7895981168451274506268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 8855401042256591503444) (lf 64327135043605) (lf 64327135043605)) (node (lf 1958119) (lf 9003056025554968707094) (lf 1958119) (lf 1958119))) (node (node (lf 1269899) (lf 918826693899681832) (lf 1269899) (lf 1269899)) (node (lf 1007679) (lf 954849988058808350) (lf 1007679) (lf 1007679)) (node (lf 729173) (lf 129752774836304) (lf 729173) (lf 729173)) (node (lf 7852597305) (lf 1107993268392165444) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 4764803079) (lf 4764803079)) (node (lf 10920940896786378440712) (lf 1135019264605519939) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13490512007) (lf 8855446056262632734764) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 6051171644292049518604) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093893) (lf 3408215) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 9297969740255699828752) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939109294114947140) (lf 9298059833138968330294) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 8707691946493453205524) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283269) (lf 1080953530431176720) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407757334) (lf 954848888547180572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307415701) (lf 891797947497889800) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507124990184) (lf 1071946878650286116) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10551960982613777399830) (lf 900827139535339566) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 8855401012569777553438) (lf 4362575917) (lf 4362575917)) (node (lf 778315) (lf 5534662808028219293704) (lf 778315) (lf 778315)) (node (lf 1139544861982818492) (lf 9003056051943247773766) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160329) (lf 1135030259721961539) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964745) (lf 1135002771931004974) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 675616915288408076) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731956871) (lf 3342691) (lf 9731956871) (lf 9731956871)) (node (lf 131953073684624) (lf 8855337954478412857360) (lf 131953073684624) (lf 131953073684624)) (node (lf 13624729743) (lf 1135017065582231616) (lf 13624729743) (lf 13624729743)) (node (lf 130307900154029) (lf 8707908119275567382548) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615985488019) (lf 954848888547205148) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515577) (lf 8855446047466539712540) (lf 1515577) (lf 1515577)) (node (lf 103366625961301253300994070) (lf 828747553519894548) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664461525) (lf 8707908129171172032550) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 303139) (lf 1135006073083625524) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 7527091329569755938856) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 8707538817509052563464) (lf 6241820749) (lf 6241820749)) (node (lf 7584096321) (lf 8781713156148537688168) (lf 7584096321) (lf 7584096321)))))) (node (node (node (node (node (lf 286731) (lf 3293443) (lf 9076897092324469669996) (lf 286731)) (node (lf 1466531) (lf 963870381587324982) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 963862685005905960) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 7969732104954111623176) (lf 8389369885) (lf 8389369885))) (node (node (lf 4899020807) (lf 3408183) (lf 4899020807) (lf 4899020807)) (node (lf 11611234443) (lf 6198808649475800924176) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 8855355985369596788782) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 738667310071709708) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911367) (lf 3342697) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282405043) (lf 8855391997673941401616) (lf 12282405043) (lf 12282405043)) (node (lf 15973564558) (lf 1135019264605519936) (lf 15973564558) (lf 15973564558)) (node (lf 139104396091565) (lf 7231952421693516349462) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118209782210711) (lf 1080949679992627228) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558569) (lf 7822176178857304195102) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415315) (lf 1062934734143586324) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513980596) (lf 8560172056890246201400) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 131952334995520) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 7379481350381815316524) (lf 1728707) (lf 1728707)) (node (lf 12986944728738600517712) (lf 9076626821371245559816) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900812294115631238) (lf 3178821) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 130303739125925) (lf 9297870661063897497616) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 1008905279020466228) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 1062926485121794060) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956873) (lf 3219847) (lf 9731956873) (lf 9731956873)) (node (lf 101716973740181) (lf 8855148809891132719132) (lf 101716973740181) (lf 101716973740181)) (node (lf 7718215763) (lf 9298122893429356281928) (lf 7718215763) (lf 7718215763)) (node (lf 1648378493627318318) (lf 8707754997987748134934) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 5973155861) (lf 1080953531370700830) (lf 5973155861) (lf 5973155861)) (node (lf 101717107974313) (lf 8855247890182446678046) (lf 101717107974313) (lf 101717107974313)) (node (lf 5973401685) (lf 828753601303609382) (lf 5973401685) (lf 5973401685)) (node (lf 7986913369) (lf 9076861034940148318264) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 10000375941) (lf 3440925) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174565) (lf 1135017068199903304) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 1135001672419377196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 1062924286098538504) (lf 1990887) (lf 1990887))) (node (node (lf 80999653353768227677749252) (lf 3440973) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61027123585063) (lf 9297933711458680799248) (lf 61027123585063) (lf 61027123585063)) (node (lf 1663115) (lf 900819985864589366) (lf 1663115) (lf 1663115)) (node (lf 1080992019110461608) (lf 8707908115977032499214) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3557007381) (lf 819744752043212816) (lf 3557007381) (lf 3557007381)) (node (lf 9002857885867424645268) (lf 7379481341585722294300) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 9298239994716249522262) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211049) (lf 8560036937906308562980) (lf 7584211049) (lf 7584211049))) (node (node (lf 10478164998020038606860) (lf 94562496806956) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548459) (lf 7527172388865490616350) (lf 1548459) (lf 1548459)) (node (lf 123709622509769) (lf 1099008061853302892) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872483031964266987576) (lf 8781713136357328388164) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 4764917767) (lf 3227943) (lf 4764917767) (lf 4764917767)) (node (lf 15637749927) (lf 1080980471888609364) (lf 15637749927) (lf 15637749927)) (node (lf 15503777927) (lf 8855247898978539700270) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 8559928838321111941132) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980976582794) (lf 3391835) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745468585) (lf 8855256889685120040976) (lf 11745468585) (lf 11745468585)) (node (lf 112713566560397) (lf 8265105215404137693238) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930605) (lf 8560172037099036901396) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7822230220957683957892) (lf 756694358065217564) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091735) (lf 7822320292945868685340) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406084) (lf 1071941932593037320) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662515) (lf 9003056033251550101540) (lf 16443662515) (lf 16443662515))) (node (node (lf 105014031999119) (lf 1080971124630487086) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107765) (lf 774711499179786280) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 666607517010395144) (lf 1810635) (lf 1810635)) (node (lf 1949886) (lf 1098997064119550032) (lf 1949886) (lf 1949886))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 109955995140131) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564855) (lf 7527172394363048755240) (lf 1564855) (lf 1564855)) (node (lf 15101304989) (lf 6789149491433807593480) (lf 15101304989) (lf 15101304989))) (node (node (lf 2751602697) (lf 3359035) (lf 2751602697) (lf 2751602697)) (node (lf 1417261) (lf 7526974222785304559632) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 8855401021365870575662) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 828739302619283468) (lf 7986798663) (lf 7986798663))) (node (node (lf 6420178585566483398790) (lf 3162479) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8929043885775664726162) (lf 9298122862643030704144) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418185) (lf 1135023662652096576) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307497500845) (lf 8560117995003019984918) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 963870386419851410) (lf 774706001822973982) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3825655849) (lf 7379472335485979164702) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415255) (lf 972862741730230294) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 891813886658396216) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483101701) (lf 3440913) (lf 2483101701) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 138551552344128) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 7896017206044386557996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 8560172030501967134728) (lf 876645) (lf 876645))) (node (node (lf 9597722763) (lf 3342661) (lf 9597722763) (lf 9597722763)) (node (lf 15906218149) (lf 756683906530738192) (lf 15906218149) (lf 15906218149)) (node (lf 128107668906121) (lf 7822320306140008218676) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584161833) (lf 7969660050658608447502) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731940489) (lf 3539325) (lf 9731940489) (lf 9731940489)) (node (lf 103916265447573) (lf 7527028272577902870556) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 8855392030659290234956) (lf 14295916691) (lf 14295916691)) (node (lf 16175194343) (lf 1062931982679932950) (lf 16175194343) (lf 16175194343))) (node (node (lf 1261056277933621256) (lf 1134993975838007326) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12416630952) (lf 7527091324072197799966) (lf 12416630952) (lf 12416630952)) (node (lf 5973401673) (lf 101165472284728) (lf 5973401673) (lf 5973401673)) (node (lf 974905) (lf 8707755023276515573828) (lf 974905) (lf 974905)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999399) (lf 963882476215304259) (lf 57728185999399) (lf 57728185999399)) (node (lf 47833655336967) (lf 7896125292435443646508) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925315) (lf 8707836055084459556872) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787531) (lf 3342673) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142328842320922066958) (lf 7895990169053459496976) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535388921869) (lf 1008906378532094006) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080992018976014504) (lf 8707538824106122330132) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 83418980840616371454885892) (lf 918823943845543952) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772698647) (lf 7527082315773431414812) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530389) (lf 698136016694919176) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584194641) (lf 8560118002699601379364) (lf 7584194641) (lf 7584194641))) (node (node (lf 12684861581) (lf 1008900880973979692) (lf 12684861581) (lf 12684861581)) (node (lf 1564827) (lf 7896125284738862252062) (lf 1564827) (lf 1564827)) (node (lf 119311374647496) (lf 5460866824533992112136) (lf 119311374647496) (lf 119311374647496)) (node (lf 8389566573) (lf 1044943972181082182) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 11208302727) (lf 3506473) (lf 11208302727) (lf 11208302727)) (node (lf 12416524453) (lf 1080981565829988419) (lf 12416524453) (lf 12416524453)) (node (lf 48933166964805) (lf 8855256906177794457646) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 7305577262904345001996) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603766799) (lf 3375457) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174669969) (lf 963849490866372624) (lf 16174669969) (lf 16174669969)) (node (lf 130305886822541) (lf 9298167919530025418806) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824881924623630630956) (lf 8707754996888236507156) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3691175955) (lf 819740898585133084) (lf 3691175955) (lf 3691175955)) (node (lf 135802102669463) (lf 9298059818845317169180) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 828747552983023628) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8707691956389057855526) (lf 2007157) (lf 2007157))) (node (node (lf 15100797073) (lf 900818892459933748) (lf 15100797073) (lf 15100797073)) (node (lf 12685058221) (lf 810740296198815784) (lf 12685058221) (lf 12685058221)) (node (lf 1663131) (lf 6124994647185017716744) (lf 1663131) (lf 1663131)) (node (lf 1024065) (lf 1071986461069115472) (lf 1024065) (lf 1024065))))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 112161125400640) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 8855355982071061905448) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353229) (lf 9002758780282980319240) (lf 16980353229) (lf 16980353229))) (node (node (lf 110510650499207) (lf 3522875) (lf 110510650499207) (lf 110510650499207)) (node (lf 11068316684945203691532) (lf 6346391609265000529936) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 99135164195684672269221896) (lf 9298239972726016966702) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 7305793435686459179020) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361898505) (lf 3342703) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638464533) (lf 6198817663272125448220) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418129) (lf 1080987063388209216) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855504637150434525356) (lf 9076626829067826954262) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1543675913) (lf 86865915412510) (lf 1543675913) (lf 1543675913)) (node (lf 4362543157) (lf 783713200876404766) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 1107970730551590934) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 972878680488017976) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630618117) (lf 3178773) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 954873077803057219) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713432342661) (lf 7379517379178834346028) (lf 112713432342661) (lf 112713432342661)) (node (lf 843843) (lf 891787498379329544) (lf 843843) (lf 843843))) (node (node (lf 13624270987) (lf 3293511) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 6641602564839673528336) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262138234951729288) (lf 8855355988668131672116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 6789149494732342476814) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10134659219) (lf 734173610343907344) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 774704902110019612) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 9298167931624653324364) (lf 1744981) (lf 1744981)) (node (lf 1958123) (lf 8707836062781040951318) (lf 1958123) (lf 1958123))) (node (node (lf 1286299) (lf 819747502097350696) (lf 1286299) (lf 1286299)) (node (lf 499755) (lf 9297978755151535980574) (lf 499755) (lf 499755)) (node (lf 6510288981) (lf 107762542051396) (lf 6510288981) (lf 6510288981)) (node (lf 958553) (lf 1044942872669454404) (lf 958553) (lf 958553)))) (node (node (node (lf 1006706695) (lf 3522847) (lf 1006706695) (lf 1006706695)) (node (lf 57727112224777) (lf 1080976071694614604) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736550504384708614) (lf 9298113870836938735660) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8929278100447367282850) (lf 8781713103371979554824) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479126669) (lf 3473749) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452175) (lf 7527082309176361648144) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162573) (lf 7896107283534492270646) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 828743700665794580) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 1008895936393117712) (lf 99516339626117) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 8855256896282189807644) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007239381) (lf 747682759421771784) (lf 134705007239381) (lf 134705007239381)) (node (lf 16175194349) (lf 972867685371740196) (lf 16175194349) (lf 16175194349))) (node (node (lf 1302559) (lf 95668450885678) (lf 1302559) (lf 1302559)) (node (lf 855787295240175770) (lf 8855392005370522796062) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 761931) (lf 7969624018563054534664) (lf 761931) (lf 761931)) (node (lf 139104597409980) (lf 8560262136579375169606) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 13355835527) (lf 3457325) (lf 13355835527) (lf 13355835527)) (node (lf 12416524425) (lf 1080987063388209219) (lf 12416524425) (lf 12416524425)) (node (lf 57729796874311) (lf 963865983540789294) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 8707529812508821061644) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961448974183116652550) (lf 3195235) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174620817) (lf 7527172381168909221904) (lf 16174620817) (lf 16174620817)) (node (lf 1062970472097464460) (lf 963880277192015936) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057873069) (lf 1098959680724140052) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5838725143) (lf 900827138327379996) (lf 5838725143) (lf 5838725143)) (node (lf 9076626847213796245654) (lf 8855392004271011168284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641372183) (lf 828747553117241358) (lf 52232641372183) (lf 52232641372183)) (node (lf 139104664576213) (lf 891803991053746214) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 123155906789520) (lf 1008905279020490804) (lf 123155906789520) (lf 123155906789520)) (node (lf 16980091053) (lf 9297969753449839362088) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 675614716265152520) (lf 6510321741) (lf 6510321741)) (node (lf 925793) (lf 9003056061838852423768) (lf 925793) (lf 925793))))) (node (node (node (node (lf 1335435) (lf 3326217) (lf 1335435) (lf 1335435)) (node (lf 125906229502117) (lf 117653516083264) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 8855401018067335692328) (lf 680003) (lf 680003)) (node (lf 6510338079) (lf 7969822176946659196936) (lf 6510338079) (lf 6510338079))) (node (node (lf 756683911430455428) (lf 3440961) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11068532865973856010252) (lf 7526983229984559317008) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595147973) (lf 900818886352961588) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 891789697402585100) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225023080250834952) (lf 3309943) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93091568025198314593337380) (lf 711654507326717980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396716473473078755344) (lf 8265096218100487585864) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1957999) (lf 8560172038198548529174) (lf 1957999) (lf 1957999))) (node (node (lf 5972877321) (lf 954849988058832926) (lf 5972877321) (lf 5972877321)) (node (lf 4362543145) (lf 7895990176750040891422) (lf 4362543145) (lf 4362543145)) (node (lf 1108004270018969750) (lf 882795697320525860) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16577650871) (lf 1107986671322398776) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 9463472261) (lf 3473689) (lf 9463472261) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 1008916274136809539) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377247941) (lf 954857684640202796) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 9002902895471056437256) (lf 1990885) (lf 1990885))) (node (node (lf 24740957921293) (lf 3457353) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 7527046280379342618640) (lf 1433647) (lf 1433647)) (node (lf 1679563) (lf 8855401024664405458996) (lf 1679563) (lf 1679563)) (node (lf 132506789388457) (lf 891790796914212878) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1220629) (lf 774698305241579536) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 8264916049926136627228) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 8855446078252865290324) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911023) (lf 9076861016248450646038) (lf 16040911023) (lf 16040911023))) (node (node (lf 1286173) (lf 1008898686447255592) (lf 1286173) (lf 1286173)) (node (lf 417835) (lf 963857187447767070) (lf 417835) (lf 417835)) (node (lf 794713) (lf 1044953871208480856) (lf 794713) (lf 794713)) (node (lf 860249) (lf 8560262135479863541828) (lf 860249) (lf 860249)))) (node (node (node (lf 1543626759) (lf 3309861) (lf 1543626759) (lf 1543626759)) (node (lf 10920940896786378424328) (lf 963886874261880899) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 127008023060679) (lf 9298167914032467279916) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 6124958620587021942796) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552966797) (lf 3424599) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226767) (lf 819734301314039824) (lf 12819226767) (lf 12819226767)) (node (lf 100344237589254090412032012) (lf 7896125297933001785398) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 9002839851673342902292) (lf 16040943787) (lf 16040943787))) (node (node (lf 810733704834072708) (lf 1080943082922860560) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957927) (lf 963856087936139292) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771093) (lf 85221278613512) (lf 134704738771093) (lf 134704738771093)) (node (lf 1990771) (lf 1098968476817162276) (lf 1990771) (lf 1990771))) (node (node (lf 10551960982613777399822) (lf 963865983540813870) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575901) (lf 9298122870339612098590) (lf 4362575901) (lf 4362575901)) (node (lf 1007711) (lf 6789041405042750504968) (lf 1007711) (lf 1007711)) (node (lf 16577847487) (lf 9076843028238220197958) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 7305658333200028598407) (lf 3391797) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560118005452542083208) (lf 1135030264486920288) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259986953) (lf 7527172397661583638574) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 7969669056758351577100) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938927759) (lf 3178857) (lf 96217938927759) (lf 96217938927759)) (node (lf 131953073651856) (lf 9298059812248247402512) (lf 131953073651856) (lf 131953073651856)) (node (lf 16040681615) (lf 954875276826345536) (lf 16040681615) (lf 16040681615)) (node (lf 139104396091621) (lf 9076861015148939018260) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118208171532435) (lf 963856087936163868) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558581) (lf 9298167905236374257692) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215151126) (lf 85222083919892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461493) (lf 9003056034351061729318) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 319523) (lf 100066497396790) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 8264961092519480180776) (lf 4362592311) (lf 4362592311)) (node (lf 8389369941) (lf 8781325793804024987656) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 9003074085033454960744) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p32467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80c3d78f4d04d608fc36682bf0e861cd47ae86d30d121c928a6cf591eaa45348a98f58a2df06747805159809e45628b0c78b0a6e156c8b0516d83fe1a4c11a516ba18a3d0a8b4c69b20f1459e3d78f60a2a7456c8a98f610d1e43228b2c5370aba45862188f52a2a7454c7a1915fa2c23c048af836d033a3d328b1d15b2191457e34d820322bd458634d820306e2457e1338240a2a701748ad91530129456e0148031005a456a8aec095032e00a4018915b9da23d4c2ae84210ce245662548448a2af078c75a514d9eae1f0c7a6914d1e861a6c8a7514d9eae154c8a687c31e9a0dbc13c83aea2ab106c0ff8693046a11541a4856f0f41154e7aa869303fe3d5c02e8f61228e22dc45888ed124a21a440b8235012a0d241aa81a5005200c488a8f011da23d4c0e58137212e06442a98598a2a7207c8a8c899117243128a7d079229b067c780514b83523d328a4c1cb008e425a8a3c41b0d1e15c422a514585ba41b28a1c27701514506005801b0cf6156c224513fa26a44f63da8f5e85630ac415183d6a2770dbc2c7818f03ca1f9c89cc69d0f6a44de4308f5ea26b002c00b91338abe0cdc0b2513191da21a2870c42f21c2229a897c7ab1ec144b648b8724a257430c894d0a911fd449e0188f5309523d5c0d4912584f23d320e8c2b103a243a229cc4190cce14e42185123903e448644c88b92185447e295859ca23b040c75a511b8ec619ec32b51198a7610c285bc67b0ab642da80dc4212035445e1aa90fea22b00bc0158e86a2271a3c2bc8454a22323b440e43798d4601c4234437786ee0f2c1bc510f807e048486c510d8cde1b2a885c05f015a002284dc1fd213543fe0ff90fea21303cc883c867104f247441351058b1a11a2881c00f0016062a880c00b031943fe343806504690d1e13e84af0151086e10d815d06870d1c1e28342a1fb11642cc503d80fa40f287dc7310fc14116209904498670f841ed83dd186543e620787e4832700fc04f801501c9063e0c98017031d43de100804904411e3625f85048f1304dc0af471d8f1a18fc3c447198e3a18f438c50f587861f9a43bc91b10ed43ce3b987751a1d02de2848503016e043a878c92521df22c486250ed8cfe08a2875c5530be143a605780e0a1cf102c1b950e5826e0632483c899120d438e33b8918a1c3249445890c2842707f401a82950425437e09b8164a1bb1b5c38d50db815e043a86cc0af01c9435e3b1878a84871a9412150d588421824305844a912f0f0445288969113248c44450d3815e038a868c1bd036e038a867c52d0ed94336193815ea19708141438026a193017485e50c78032195a862c6932187106c22950c1860e0f5a85fc04f02c12c2610186a10cad2b7680b88168b1304f42c4853495b32c2456e877115b12c263b987751611216e04a885b2177249c40c50b3a16642ec04a50bd8836114c04a88b12177249440b48d59246235285cc10f0a0942de21084ab008a112285ac6570ed217c2859c41b03fe218c45882350f221152858c4a90d8942be34a86c6a15b0e441d18cc692431acc605480d901a2482855c419085d114620d8450a153249445850a78bd217bc27950a583fa084a851c06d0141428620c865d090610ba42ec82310b9427e15283d6a13b1d942f8509b862e197c01c8214a1331e043ec5097826e058284ac4150fcd039e073800d01d5424e28a811aa123184421984f2a11f1e7c3f2508d836a101c0ba81dca1171df43bb8656a11318840da817703b6421e2bf908591be2142841c6170fb5420626287370fce0f34370507f8fb21f6c3b186750cad058e0b1800f02d102a6054800b014d200e0278444900300244018800907b248c41e507d88261fa283dc671088541e6101836b04d6090283bc65f042541d620787e2a0e7157c2e650718b1611a2837c5510ac217c2836c2030d36099c11f506b83f2183c0f95069861a0f5a833c61109ed41961838374a0c3078c830810ea0c7013c0b25061803a063282fc13703214176210820100a2009a82dc6110be1243e492890ea0b319fc0288446a0af078c0c5801d021d4156493885a90c31d8c3d0480b809a0cec0b242d99016218205cc1bd01710b5616c82d507ad414e305884d897e13ca0acc1591099414612186a10d4a1fa2827c6a5048141363a09046a097080c1215049826e062a823c4bf0a0d056649888ee82a705640a98026a08b1d043f3503b84061a9c1214823923a208a376c42f20761bb2486c91d1219220e3b187849027204c44150438c1a41061f987daa07f249c454503d8d4e090281dc90d123a22aa46dc93111b540e641988f090eb24b443a48df901a237a81bc8ad11da217a81ac8811246211a819c8a9124e240248cc6d70e291b3e34b86c48d9b1b3431d86ce901f203c48c5031840a081c1eb501d87fe4072422c89d106724b44224811902220ca817c321113a21fe496887ea05b109421385f0a057169c2928542a0530c1c812502787c20f7c5b75025850a0fbc1eb50238366181c0e250218a6a17c240ac81511b615fa80fc40107fe31aa80ec30506b1406e33d8448a033216480bc92510c5228e40988a290fb246c43e487b926221ea80ac52b0ad524ae496892aa027226c808c9311099215647a8854a01f06cc05f81c702364036422892d1059402e0da861f08060772804c4c50a05) (ReplayFast.packedGroup 6 0x12a48c8474582d2091432c869b0d8e1b2c3a28f4d20f23c044588f530cc646947ad48b18952435a3a2c1a91eae1d6c25187451eb518ce02d8351046a218c492881722b202522a9c6671ebd05a6458862f0c5a1964319855302d24682458c62f0c5a1964319855302d23d5c31a88b11e86016c8c08819103a249c47688a910d208d41a4918b22ea3d342cb916e9163154c34c82031162460a859c267232d22c6317862d0cb218cc2a9917902d31a6421184a308d21b142c687430eaa3c047ae805922ba20740b487228aa718b47aa88b10d361a5c7a191630aa522c67aa90b311624682859cf550c6619644588f5721663d4c8cb842100ba19648918095005244542779127088d448e3169122a16701740188667012a45347af48b18c5a458a319c6590c6a18b47ad86610cc63d7c7a98633233622c47ab90b31ec2449402d914b1e8544968c0881d11da21a48a58f43046a0d44892514b84d6452a859c6990842127c234919b0b2e3c040ce91249163127c210855b089241ec02584bf09ee182c2e846338c5a3d5402e86330d361a5c7a18f610aa6456c859463380ba3d6c3318f530cc23d7c319862d11623d5c8aa881f113222e48a38f61229b1d8c8a65155812a06a40cf81a5005244547a68f011da2072c19b8788a29b18cc316881f103a226447688b910d211548aa856f0ae645347a148b180ba456c254855b012a207c44c88b908aa15bc2e7408b9eb2022c45850df893e1b22045c08b0cda091486f8699232d437e04591a31ec209147aa805d0d1e469432386450d361a547a18f5d049a3d343ad90df1eae451c45b88ed10d20ebc0ff8349046e0afc1648eb502560bfa86fc245049a3d341d7875b0d9a12a47a9915b0cda3d8486f91a78f463d7a86fc05d0836437c6d0842f0862132c29b87130e2e1e2c3e982a5060e0cdc1eb8ed106ce427e0cb8f00923f1c4c38b87d3213d1e4e347841b222615e445b879311da247a8d2c66d048a465a8d1c66d048a1a5c8cbc75b0d8d463e10182408117022c8c7919723433d843d6c7ad1ead465e1228f57232e3d0c1268f4d233f067c780919d86de0eba8cbc699048a080c8cb8240a3371a6424f91998ce21b2a8cbcf5706da452a8cac5391ebd463e0458699084609142518469221a162c8c7516b81ee44720b4c8ed1229022e7aa805d08363d6c12287451e9a05a47a181ff0d2645ac34a86971eba3d84369808b075e46547ab9147034a22cc768892711ee0ec431c83370ec23d7a8cacf5b0d2a3d7436986971ec218ec32486470d2607fc20d8349218a22cc45b892711da242c47b88a910d218e411b8761057e0b247af8eb522e23d4c217843109b614dc7438785024a1f3417f82f90e860a3c37751718ec23d7c254855b22e21e1483d83312105464e2b283370f1545ae122916b23233d5c1d7819f034a3c04768836f1ec20ec419b87a71ebd45ae1d78f5b02d23d0c376916b0cde463e7af918d8f463d828b5cf5b0d8e1d640b48f430dda41d2878c8b321891bb68ad805d083636841b7836306d23c040cb8ed107620cdc1978f5f07ae0a8c74386ed0ce23d4c26d842f21bf43c445346ed8d8e1b2c3a1875909523d747a987cf0da6136c37642a3808e04c40e580b1054603820b4c05d0836080c34d9079048208fc780836d06ca3d8488988b3124e22a40b490d7833e3d5a0b4c41b22b6065c768916502d23d4c338915282d3368421784cb09b63a1c02381cb02d20584814801d01d11d167aa805d083609141268f4304061a6c11f9145057e3d74369868b08a622dc47689150e8a1c92458cf5921be22c48b58f5721ae46228c5c75b0d3219b413c86c6a3131eb47b0517b8dae1c5a86bd16b1eae1a64336917b1e86016c8c08819124e22a40d48f4d21ae3d4c24f9160a30f127c362517b8d32080c8bd91839e9a09ac8bec36d048145ee8bc916b8d32128c8b3c66d22c31d6c3625159a2b645e2458cf591162437a8a9c42122b1453e3b1916091633d54336914f1e9a22c47a19153005200c4016911522b63d4c7688f57084213bc22585652305454e34990c89163017420d82030d3641e41358f0104820db47b091130f5a22c47ab8925102e45728a7c05d0f863d5c8ad8095103e226445c916b0f863d5c8b3914f033a417e0d18f011da2163c82f514f86e245ba8a6c7a106e23c0286fcf591eb645348a98f57229e3d0c02d917b1e9a460440c8927115245f48c3849f1ea610640188431085e14e429d90d70a6e136c7af8ed11ec23a1c19b8355008e437c78051878d32461c7b087a71ebe09e48865187a1ae3d4c338918584f21b2a8c1c7b71ebd435e20c90d6a3031a642118da1012a06940148031222a3b447a9849f0ce2112422384690a56158c8bfc4e70be145f602d81ff1032207449388ed115221a411a86370d221a347b08f5d22fa127c7a990d7806210c429c853b21ae3d7c19b8ed0a2fb09e43ac86cca29f3d6c8a98f570d3245f48a78f4ca2fb3d6c8bdd15322f306a47ab51779066213a8bac699084611a43d0849f0ec63d4c8ba8f5ea17742ec4545175806214e286bc031086214e429b8f5f0cde435a8a9c6990846128c234858d0b163c047b0805922ba207c40e889911da245c43491531e8645ce0ff869106aa08d28a9c6990846128c234858b22a63d828b8c75f0ec23d7c337878aa2a7)) (q (ReplayFast.packedGroup 6 0x207632286c680ff3d64041855300fe09e41d7919d06ce1f92377c3ef0689041e098913080ff20747a18e050aa63d5402a8da11e0201fc0cf81971eae3b4489a8f5f22b22a9c088808f22263d841d883af064e0cbc1a4836922da0f5c083886505f20bfc493828f054a1d0c3ac890b0ddd2a9e8ac8e051e02067c7ab8553032e3b4489a8f5f103a01fc7aa8f430d2607fc20d805502560ec41d78327065e0d245538455116622dc49388ed121621a411b82bf05f20bfc14787430eb21d6c377cf5d0dde3d6a553c553075e0ec40958f5f1eaa36842bc81771ec20da41eb810705f20a940848f5b0fae1f3c553515984f2154a877d06b0c5607e21b1c1ff06920d8c11b82bf05f11bbe36986610f9e1bba083c10705ae07cc1f883d6903b381403c8f01103a435a454d1590c61207603c8f010aa609ac0cb8ed1226a0ebc7af836d2319154e2a98f4d00da3c048bf84af0c6709ec8b145539e9a3d5470291791e9a015400587ad00f201cc7a18eb522b6106c0d18ed10c66044c8778e87124a452445385528c671a4c12681ff22b6106c04a8633103220747b0892711da163c45488690aa645b484b85cd069207b40c745538aa645928c8c3f30679462e02080a0a3130294020918783363b428c0c041013d45fe0d08f568107020c7028f59230209f48bf8f01230e12bc7ab83af06de46228afc69322be24528bfc27d230e12bc7ab819b22fd461e13e9162a307108422451819e9a09ec8b184af1eae069c8bfced1008245d6099809ea2c704cc054515f80d204bc0948e871d6a02b416490c322b303dc41388b4a2af1a5c36340a78266029a878c8a9124e01a48785121825a027a3a2c69300d24482317c03f04db04b4050408b8d3609b4256919881073d64045862f222a3d3434c80830cb209e43a251478d321964101826b207a1b2c1b684a3234118d631a862d225b0d3c11a50cd8842012c8ab462f9eaa43347ab81a90c5d4336866862f9e9a09e4047805d010618b43178111075e0d248968e87228e45567a1912122d944b613c83b1075e0c1c1a4805d1b4244c476881971e020dac1b38f43056245b417c830110d60afc3a18759113244b47ae50cd811e020c0ce81a31e023b4409b855322923a1c08991471d6a3d0c0f190cd031a163c7b045538aba157c2a98f52a2a30cbc1d8514d8b1e0dbc0c75145866e157c3c551318546072c0f983b1075e1034197832707ad433602d8351219a45b288ac19d03523c048828f56a19b21ac44c88b9228924563ac8f5c8ddb072c071436386c60da4158408986920eba041c08f010602247aa86ed1ec2044448a8f43219a3a1c88a81131d6a453478091051eae44c44328927115206a40d28f4d1da209e48cd83b11ea60cdc8ca51318d2207fc11991310469453634c819f033a3d5c7a684a304f244348d350cd922a02247aa86ed022236848a691051eae06a40d28f4d1da209e402381cb026e0a8c1d783b1219a0d9c19783d6a29b3d847a18f0106aa067c0cb819d1eae3b447a684a3039609e45fd83b103e61034193837aa297072c0f951058d32108c882491581123d5434c8423122a41e47a681a91eae44162519104a28f044c0758eb4922b3c0410180891eaa1a646d0906d04ce09040cb819d1da23d341af83b1065e0b52075c2db20d902260888089122a00a4018802d222a3d4c76884ef03960ad407550b38c92192c01349158dda3d8402e90b31229451602e90c4a16702243c9c66d0d3642ca044c0891eb61bb47b0805d0f2624567a191131e0207fc3478111122a3a1c0898eb5218a22dc476886922da08cc898c349057e415a889c41b06aa444c8b69127a26222da48ac6ed1ec201748778925114e24547ab9147035222dc7a688ed04f221a41d7834922d9245602e841b22963d3413c83af0692449c8b647938dda3d84347805d20da451415f87931eba22dc36988ed122a1c9a376c6970dda19b43ad86c704f23d348a691511ea9453634b86ed0cda1d6c36382791e9a42cc7a19159022206a40ce81a31eae3c0476891550d26106c02d81ff056a453411982bf05f9455e27784468ddb1bb48ab8f54a2bb13b48bf515791623d5c8a88f4d04f2467a8a8c8b122f141c63389186a0bf16442f846eda2be3d0c8a886ed1eae016c0d48f4d20e20eba376d15f1e863d6c8a8869720be3d3437683aea0bf457c82f8f42a2ab3a1c2c7811322ae43928a8c2791e9a45e48af8f4304f23d3482fc19d03463c04768858f20be439474381e302263ad282fd15b0836016c8a6916d06920d3c82f514d90ca249c454914b833a068c7808ed1026e011c0e5916502c1449e8a8886aa0e31a4c20d834906de45b4780886b0ae6226445c84549163108c34b84a320e11eb68b78f4c8f2745147ae86318d16430a0b4c1cb008e038a045cf59011605a412286590c621a643a2d19b0d8e3d4c3ad86631eb518c645881690e8a3d0c1228f550f5a469432586450d2a3d74122824d1e9a1eb43ad8f6100b60ebc31a86310c5a0d243c98f0106c20d9c893823722434484435512385ae448a893cda1057e0b2475a912307ae0acc17d5123854a02d414647ad9ec219647ad86610cc63d7c7a991230c8e1eb4892c4210952156c3c5907b0f0a0fcc84151238d9612a43d648b182d21d147a1824d1e9a091432c869723461b2c7ad86631ea6) (ReplayFast.packedGroup 6 0x105a0e6c1cd11ef245c7ab4573883615ca460c5510be122b6095906090c713143894761a13a17c409e85348a9f158c87541cd800a07343b0854e839b153c702907d039a016c47b82631e851d7e0ff82c904650736002912f039a3c0486b907c8e4314f4218c4190861073605381cd1e86381483e854f032e1c84768472389f617c2390c6a3000a1a1c391849d1ea6106432e80310e421ad447f892510c643fc3da8349226d1c86002868703fe230445688ed11f621a411990ff06921e8484f875f1eba1c8431c48c1800a1ed47af833711811c8e2118005227e11a20e6ce0520fa153c6d0820300fa1a9c131903d047e065c1b6835f05aa3b447b081cd0e460cbc0b151238e8e1ad211ac1ff046944160ff868722592306002914f0cea1d347ad454f800a153c460858f225d2306002912f1e0238147aa805d20fa0014342841b0a9e15bc22a88b711da21a48828f4303fe08d41a481971da223041d5511d8db6448a882c20304c60db43528241047a01d416e850888a7106c1a4845322d9153e053907d0a9e435e1b7909f20fa42548a6454fa0fa3c0470280050d52153a84fd139000941f64388f4c88a721ac44c8452a0f31ecc7b05021822602527acc3711eb1114e45c8452848701e4101837104853d6600287bd226d24e634290c2922f1efc00249118f623d8247ac20311e9242e304862a8ae715cc22a49078c1611a400b84bf204123de02d88f704063d0a47bc05b00b23d0c78088f586d640f2460c3372279153e2a784b5032e3b4489e87630cf6464a2a7c1970a9e3b42447c6a522f921c63e0800490df44ec7b047618b1644ba391c0050abe1a263d28f5e814f029c7b0454f800a173c2af913c868f207c48386b4814f1eac002408b8e8241f203fc60b11f100164478f59014e1a6403f846b0116381413e910d1ebe00147ab83471e02001c3d38f60868f3d64053888f0116381413e807f08d601c48ac8005230e3d5a002c00500fe223c04580a706fa11342d18499118223d4437825e800b3d6403f846b014e1a64447808b1c0a09f4038910d1ebe00147808007220a3d843d38f56800b3d6403f846b014e1a64447808b1c0a09f48868f5f068e00140328f5900fe11ac0538699111e022c702827d0d9619b47ad919b1ea6106431f8659221a3d7c36680710a9e22c489243478f6e3d5a045c00503fe223c7ac80a70d3201fc235808b048a44348cd86cd0d963d7c7a987430cb218fc3368759083212247ad8f5d1eae1a34369890b1ec21d84391408b9eb2029c34c842300fe11ac6d083471e0201ec23491050b263d5c2448f530ce2022a1a3c347000a0d547b090d7068e0d244478f59014e1a6403f846b0b161e8431f9184868f001402d8f59014e1a6403f846b068e44348cd86cd0d963d7c7a986590c7e19b420c84891eb63d5c2a7c00503fe223c7ac80a70d321d647ae890b0d1a1b4c7b082350ec221ac31c889911f90d1e44782791eb109ae03d910484b7153c2f8408ba26206947684007884601ec2cb8468800b223c1be8f59014e1a64226807f08d63d0c03e826b20f23c0400280071c0a096c43888a51186462424c4007800a024c03f4005927238144478f59014e1a6403f846b04d644347af807d040609041b68f610ec208fc15f808b0d9a1b2c8a38f530e861cd433684191eba3d6c34486d30e4a244448b8927113223dc4148639000a001c3d38f57068e04448b54939814e01f47ac8699111e41e4780805900fe11ac135910d1ebe080c120836d1ec21d8411f82bf23361b3436591471ea61d0c39a866d08323d747ad86890da61c944888917124e226447b88290c72001c04880f7223a24e2447d09f111e3b4402080a71eb201fc235909f00e209ec052488f911e3d5c0d38f4ca22b09ec330488f9eb2029c84f807111623d847a6888f1eb2029c84f869900fe11ac13d910ca13f3d340538e05213e38147a68f59222a029a898c04f0892111c2b188f8a13f01ec8b746618eb21b22053cf590cc23814053827d0112427a892c3551ec1029e05386611c0a01bc7a1806d1e023d341a7909f9eaa029c3308e0500de3d0c34981ff00d63ad402a807f08d63d6413d86cd0e861d643ad8f5d1eb60b243699131046d19867aa807f08e63d4c23e8f570cc2029c7aa807f08e63d4c235847d1eae45047af87b91e9923e625f85f0814f3d5403f846b1eb2029c47c8f5708fa11bc7028f5304fa011405248f980fe11ac3308f5308e6381409991428cc33d6403f846b04f21b343ac8f5d0eb63d6c369868b0e86106c21086710d96191c34d8697224a3d0c7b08f5f03fe45c433087238c7223e43918913923a244a553d09f1da1029e7a680a70f863d5a053c07f08d63d645538e0504f6029a8acc04101492a9e7aa8f4d00fe3d642398f530f5a2a9a8a9c55b0b9d44c6392886b1132245a3d6c6710f5941c60f1818c954f068c7684915847e040c054488f8f523d7a3d6c55d22a5020e498888f078101fe7ac808300fe1eb40388e0500f63c0486b8699094609e436686cb221a1d6431f8f5f231a242e2c587a106d21f9a3d6c0711c0a01ec3d645538d3241c203fc08300aa3d647aa841b0aa601fc036806f00d63c047a18eb50d26242c7ab857308aa22dc476886903fe09f409983af069208dc15f82c9122a0bfa485c27d095e0d1c366811122bd))) (q (q (ReplayFast.packedGroup 6 0x1b1a885c2b50eb93d7e7af851ca1db1d6485750e18cde455a86bc60b0c55431625f84f0a163103c1eb44ed89da112a84dc60d0fa9423e48e862aa0f718242b450798c1217c21b6d0c30e920db283bd0f11d6941668548860a0af1d447a150518c1613c275ac0371d69413e3338430a07b08d48938454a07715748c150338ea21ad280ec3c306f5002600480f68a3f147c07b48cf8ce2110a414c6970d95147e28f8829119d223e0228071111d3b461a78ed0816702cc0714009904e0022807c5eb09e53d86132806f124d3d7e46688aa9ebb19dc7024f5b8aca406a7abc7a11eab10340f44f5389aa42aa7a6d0331e87197435a4f018d3e11a2768c861224e21ba75ac4d5214124b649688609d0f19dc2214da18bd61412498c0f7220e08ca496c8b91eb208ca493c2dd124b1a8411f49238d4e11a248fc69908d124762f38504923719d448f4761a05a1d8248ac42122610906131824092230fa48074809808e2022456c07311592426039905691fb080c828442f807e10ba476c695222918d6032863483a304940e848eb8842446a474c0692225239e0fe9076914b19c485841c5836607120ecc1b503b1077e0da81de8fa31f243e8421783fa085a108c1fd042108560fe8214838f06cc0e341c9836607220e0c1b30381070e0d981c2885b1064216489986fe40720f0c1b503c107760da81dc83b706d40ed423783fe08da117c1ff045d115620d8454846707fc119423183fe08c222bc41b08ad21ae243886a911b22944464857914a215a425c8a5109521064528840906b229441a4829913220a240fc899103d201e4768806916f23b445b48c99236232245fc91b117d21b648d886c9063246c41848bd924622f2440c9231101224e4968892900b24b440248c5925a231236ac9310da922564988894910b24c444248cd923a2332410c92710411ffe49287fe8dab242436a463991fa18e22f1c8eb0bc5239647485e2912b23942f1489391ce178a1e0c8950781224644983c0900b22441e04009900a00223ffc7ff0011201e40380088c63018c318486f80d245b21bcc42306f1199610090ec842719941094589884e1622430c0692189200e12a909a8f6710844014535884241ea146c205051908fe101823e847b080c11e41d5836e0752114c2010451089e10082268447080411142258402089211dc203047511162108444889710842254469884611a2187c207061d111e21385348443080411041e9837207a2221c421088d0dc6210844286d301e41b840078d46001a1b1c07922d103ae03a80ea8563103c84741cd80fa40ea053c42120b1001600283691eaa029c0348f43039a0d8c03682b106e244ba158c3691eaa029c0348f4306c6073413482b11e990da60e68369000910be13b912086d310bc1b48f56885f0d8c00287c50f621eec7a68f611ebe165c351836f10c10d8e0e680051e0210bc037886f1e9a06640d08ed11eae1ecc8c581271d6a017c1b180a68f6721bc7a68f0103423d5c0e684a50f66019c7aa48f780de080c13282db047d21c62f3850690df21bc7ab87b3039a21bc7ab842f04d201bc1018f0100ce017c7aa8eb50d4e129448a486f839a10bc134806f1e0221bc02f8eb503363b44093918090df21bc217cf011e8623dc0e68065085d21be00281cd10de1ecc7ab9119122121be3d98f571e0206847a6486b807640f2404c1cb02be007407047b3839a10be053800506d30cc48974363a0f20cc625284230b160de2053c1cd000a3d54053833108f611c47ab8f53216e3d7c3de87a510de3d32198c3311e9a0014053912f039a09dc8ce4331814e00147aa8685074a0e448aa82b1800a1f143d98f56814f00147aa81cd1e0221c4768819b1eae413c002912f1e0221c476881991e9a066c7ab8331039a04cc8a184ab1ea600ec13b83b1075e0c1c8928369014e0ac475a4331839a09dc1d88005066244f2158c0051eaa1a1420d8da107ae40c488e8f5b05624382053cda11e0221c476881991e9a073413b83b102660ebc18383692256029c7a181ff03363d5c8a184ab1ea600ec8928135000a3d54342841b085e2264404886b22160d8c743442f9eaa106c45c88af0c6210bc7ae82b121ad029e78088711da20664053491783ae07e2438c9171eae21c40e68f4d04ee01040028133227e027a84fc06f213d029e7a681cd2232029a866c677219944ae17f9025060140a62059028a2530c440b25125839a001432d865d1ebe42dc7a9504f88e2413c7a9511980de09a42244f59913221aa3d9c7b31ec21a942c78f58a20b093c88250eb881a0eba86bc7571eb5427e1329174a0fb09dc8ba504fa16e44f2702c4bf09ed0ac60e68da10996136c1588e86954f1b5c804490780da223e09980a0856304bc158819286e3080c1b8904e8d1344ac35a436da2521ad20e6ce05000a073412c8f4d04a23d0c12280a706da0eba2e5c20306da1a9411e40f582da03d21afc4bf0a0509061018241047e0d7c16a44498406223a0e6ce05000a07342458f530842124c7ab847f1eaa11ac6d086890aba013c40184490c7e18ec33d8f5f0b96162c3d28f608b97241c2e546899c0a00140e6848b1ea610842498f5708fe3d542358aa70b1a01ec23486a31ec2454c3444aa7954e3812469c92d11a54186095810ea07b106432e911891f7098c47a4845908a) (ReplayFast.packedGroup 6 0x65c7d383331dfd031e0318e5b011e00ac1228dcb04a2096412b8f811f4e3da416a801700fa01e403a8fe11e7e3b240cb80ad0c623bfc4598333104208840af828f037e031a16ad135048218ec1138225064a0a8416a83d706ca08ea89ac2ab065a0882887c49f08854416353823e9ebf09140318e5b1ebe3da412b824904a6400484fcf811f4e41f61b18f3f020f018c72d8dcb032e041c77f451f80c6396c0e7c4791fe502ae0318e5b01d63b2402b9029026240dc0e78301057e038407387430156132c7f981170a3e416631181faa0531a6c6e59029048140de09882f8a05303ac03e85089ebf09140318e5b206e3e9c7af8f8104a240a281bc24500c6396c12c9029a0020ab416c4f5f848a372c051c0a3055a089487b863b0c7a0c9412082d5002a08f4146836507ad3d360cb8efe81470cb4051488f911e3cfa457c4d5181d223e0cc8efe90d741647c0457380760c5c10a453b80ca0d3c11a44ad91aa239216cc67304490ade82a89010d6909c629585f084cb00f43358143062e064e45782d90429050e29d843081470adc110409d807e0282044c66b214a40dc21840678d3619cc8c7823f044e40a41124063811202747c080671ec2018c284406f8cfe0892031c09d1f02099403780631d5a00fc09780a3094a129c7fd91552001018e04e8f811ec2401413280631dfe019c7648ff3022a04cc05484a1094a129c7e58ffb200221ac26a87491ebd0276099809d02863fec04480631dfe064c800827100da12b47e5803b0a7615cc2538ff31fc22184459903f086210b432c866b09aa3da47568043055a0892138cf3f00c63bfc0a1819b1ff5064e0a19168813b050c04e8ffa828702240338ec900c207fc0318eff111e12ac25284af1f963f847f99001083200ec32e8861116640fc82a90a11d6a10c42658ead007e04bc7a680e5015620040a18193048a09c483bc2151ed13d3614782ad1ed2092c473488f826615ca044cff308d6458c235827b200211dc2418fe1111e3f2a031c0631fc201c40448ffb094a04cc8c540638266018a0d0c7ad1f95018e02081a11f02018c2b9c0a9228609ec7d387c1200106860378265013d018e0448ffb095e40040338ec900c61a1423590c311723d640d0806d1e7e44147d3842fa26a09de3da9006834302247fd84ab1f9612bc8008ff300ce3b24031868508d6430c459903f1d6a3ab445c8f5920aa1974020809f085e09141388fa710de3da41c2803d0429022602080891e7e01b4099809f013b09ec13b9153200102262d1804100ce04cc84f8f8101123f8403880a10942129c04e90008113010484f8f810266019c764805f0d26068413b80a908d615cc45c8f59011209dc0338ec9046e0afc16482ff200a1d6447bc7bf200106860d08fa680cf01ac0948f4d048a019c8b28fca80cf01ac8878fa720fa019c7c0914f08d63d34014804300823da477f866b0496400425784a71ff63f8429d8121a1e210c2033d10f1f4e453c2358f4d048a01ac07588f705b6400434086a7047604847f0836b1d5a3cfc03390c320ee22ca887cf4d221e3da40358f4d048a04a4021809ea29f3d3412281290151443e12a8247200203ac7c04f4da2be09ec800910f1f963d342418ff29e9b443c7e5915f04f640048a78f4d22b23fca887d15f04f640048b684ab221d45b6022812922d701ac050515f825201ac8af916b1f96011425580a2a2d7457c094916b015211ac25284af1fc240047f9868522b1457e094806b1ff6457c77f9169200203ac7c084ad1f9600ec29d916b00863da433580a908d6129c21890f11fc145ae094806b014611ac7a644ad808a12b405151698f7e3fea8b2c045013d457e094806b2301453e340868711ee3e027a6c12900d6027c050827b04ca40047c081211d5a3d34887d14f1ff541de81f8eb51fe53d362528ff320ee3f82090c129007e3fcc3a8915f024209941388f811ed21a1c7a68fcb0906443a7a6c06b1e9a11ac0504f4d8cbe1a1c03586b511fe41647f084a1014104868af8ff30ea202bc01f812900d6028c23591651ed2197c0908fcb084212ac2508ffb1fc21a1435a88ff215241642b98f811e7e080c16d8f4d047504868b28f6900d600fc09480a308d6457c7f987510242443c7c0868111ed4596035803f0252028c235915f1fe602bc15680e5044a18ec21a88f71f9604847c0515f815e00fc094806b048a457c0518f69055a039411280e1086a1864862515f80d600fc12a907d1f4d443e01e865f0d6a240481f905521564294265828f221d456e3a39004a29f09dc8a941218d0e45648a78121013d456601f914f9d5a1d442ac409d9fe63f2c8a78ec922b2027404d803f1d5a13d408a84d5156545667fd9155a0fa454e3e28fa6a25300f421882150a6e44a28a7c24b049e3da47d3804320f9451e235849d1f963fcc3a48f4289f31a1c128823289eb13d42f384f885c70b8c350904a924b0b8c4924f4d804e05f408745599e9a3ad212dc55904b544fe29b913d8622058a2b9c0670ae544ee0eb81f48553212c0e340b185521b6c0585139889a142289bc6a5047d44c618690cea25f0a2c32b512d8bd6141a376c4bf098e1bb2895c5ef0a0944962b2844aa2431914389511d87ae189636f80b181620a32290c6250a41446e0eb91198c4607d288ac6950cda1d5436351138cda)) (q (ReplayFast.packedGroup 6 0x209e0d48fa689db19fc057807720ba04ec27e82c30a9e13b2197c0631cb6045c1978ec88f7b3fcc05590010052018c72d802f1ed200c47e5802d1dfe1a24803865b02220c5c7f090050d0602143a486b51206233428e84cb014e12747fd819f03523cfc7d3868b839604dc199815e8d1319fc2b2833b08960364114431780c6396c02e9005015640043418085062e012c7e5865d0d12164e055915b2001158615f84f91f010c5e18b91388a4302ac8008dcb055a098411280a30cfa3e9c216c7bd200d0db62ae87b2865f072c15690e8862f3fcc0318e5b00ba40140559001010a0b7c32c865f1ed20ab4112826f01ea3e9a16fc68306d90b1e0278f5a8343018c72d848f090a06847fd42c389fa17c2063c063018e396a149c0631cb600a4017802d1ed23bfc108c2750ce60ccc11341d1863222ba055c2df04f23e9c05580631cb607447f08ff3090a123c7e58ffb0f5a09ac44741d180c6396c23e847303a102ae0558ff2820f19ac85540aba00a0b7c1338f810d1a09e47d382731ed2018c72d80ab1d5a00ac08380851b92372c6e68119104e427c3188095033a3b247f08819102e3cfc03b903f20aa405c48f8721046608d42c984fd1f960b0c163834b0be219c42f989151dfe0c5c1088215052619a444b9007125e15843e885350c2e04ac57f42df81563ab4042900500c6396c7f9832f1ff6123c34580631cb602ac756802b020e3fcc08c8085065e3fec24780951036233416f88a90ce21a6436487430a410cbe197842c9173068c7d348af8cd20852216c08501560b7c45490051fe61d2c3388ead00c6396c08c802b18222ac417a842d229e3f82454cff31d5a018c72d8fcb09ea121445742df85be3da47f9882788d6018c72d80ab1d5a00ac0838085200a046404a8819207e1c844548fca8e4319ac7a942df9fe61c847e582df00c6396c0558ead010a401408c84d509ea2acc17a874b182d1c8619782df0ce602ac7568085200a018c72d87211fe6046441388a9893e1a2e7f0868b0c61209e36482f515611c8619780ab1d5a02140318e5b0d021a647f08ff30c6300ac08c90c886c7130437043618d321b2216fc67301563ab4802822500160b7c7c0832f11510b7e3398225009a3bfc0288fcb0446018c72d80ab1d5a00ac16f8fa7065e0cd483690071fc20486333853d02410c9e088809485bf3bfc03181a31cb5041e0318e5b00b6015c7c080eb1d9102ae0318e5b1fe602ac13c8fa705be401405582671f02018c72d82731ed200bc13c8fa71fe6021484f8ec901eb04940318e5b033a068c79f8eff03c6452a055cff300c6396c0558fa7020e3e040758ec9022e03d47af80631cb603ac7648057010a40141938fcb0062025440b90a90c623f8403e8362864f018c72d87ad03463bfa083cfa7010a40140318e5b00b61a340838ec9022e0b241198867104e03dc001909f05bf121424781d183463f2c7fd87ad1dfd041e802868d00c6396c7d38085024a02bc07a810703a23f842518f5e8483078c79f41d1a00a1a340318e5b00b602148618ed111723cfc7ac81e300e608cc15f810e820f02bc0318e5b00b63e9c08381e303a201cc0878fe1057e24b20e8c0631cb609ac7af410784563e9c79f8377069e2fea07ac0631cb611e407a8fe0815702ac83e8f808157018c72d8ff3065e02ac1568f69005e02148028dcb213e3b2409280af020e3cfc0f18073075e0ec4087836706c24092055c0ab03a20b5c2168fe1229e40a47fd82411f010b5e0318e5b005200bc1128f68848340140318e5b010a372c84f8ec9024a0be416f82d707ae069477f83271011074619780ab010a40140318e5b1b9618ec339866f1ed200bc2168fe103a23e0484f8ec9024a0c0435e87d718021fbc60941d180fa0902055c0631cb61c8489a8f69005e07440558f8083a310b47f08085200a018c72d909f1d9207448368efea13f1a3402d81170592025456e82328e4300a40238eff085a41b47f0442d810a40140318e5b00ba1a2c86490c30222045c45c82f91d923d6415f80eb04663e02042d00500c6396c12280850e4240048a8842d1d5a01247b4824904a6427a8a8c245065d10b639090010052002c12280631cb622a47c08249049a3da47d38051009a3f2c77f906d1fc23fcc26a8861116640fc21683b10a7a0cd4803514f8d32128c365506d80c6396c0cb81a51e7e09ac7fd48a980c6396c075906d1d920afc02b80ad022622a47f083638d36018c72d8dcb06c63cfc0ce81971f4e3bfc8a8824086c7018c72d836304d63e9c7afc1a91ff51c86005824500c6396c128825904ae3e047d38f6900a201340248fcb1dfe3ab424587211fc201747af8f3f06d608ec15f82db1d9202b408988a89ebf018c0cb8e5a8e43018c72d82591f4e09447c0824511ea0d960cb8f3e85ab1c848034085a00a3d7c75682d501090cbe0318e5b01ea073e0e78fe085ab018c0498e5a81eb018c72d919b1f96031e2428ff2810b018c72d802b048a372c042808f018e40040338f6903fa09241298f811f4e1a6c07583631d923cfc0568197033e3bfc7fd87ad1f960ec420c832f048201f47f08631116622d4400882701e9019e12280631cb6372c3398227044a0fbc1108f3f00ce3e041268fa705420b52033c07900cd0b561108f3f1b960c941eb8367075d08860318e5b033a) (q (ReplayFast.packedGroup 6 0x3dc04a881920aa40fc0a181a1009a3da433582a3886244fc10a41a1818e018c72d8ec900ae019c7e5803101ee025440c9055207e050c0d0819d1e7e04dc84b86a10a6e3da4218833b0cce401a0d0c0c700c6396c764805700ce3f2c01880f7012a205c80b8819207e050c0428f8102c61e2429b8f3f0c6a10c207bc2a31d91031e03380c71f95019e0a180851f02018c72d8ec900ae37246e6804f00ce0c5c0d08ffb0f5a400419c8f69005e0b1407b82a380c60a8c72d42c58cbe00bc34380571032205c82a901711ce085427c8235060a0f8c16082c5010621cc14e4339810a3e040a1804f062e06847fd87ad200215740318e5b1d9219fc29c85612306132c7f0846b1fe6218408b88b5065f23343a8851c862f050c0428f8100c6396c124824d04a23da47d38211200106860a18ec900c6396c19790011fe6045c0d08316865f018c72d8ec909260a8c18bc31700ce3ab40a1804f00c6396c7648057012a067c0d4802f1e7e3e9c3458f68862f23dc40b90a900ce3ab40a1804f010a3e046e586711fe606844308fe1093e443c8c184e70a9d019e0a1804f00ce400418b8f5b200e0cbc3dd8ffa865f019c8008143009e0c5c7ad90070cb602147c080631cb609447648113015a00ac02b855d2306111433f84cb1ed20cbc40c80f6865f018c72d802b104241540648215037e44f218bc0851f02018c72d806720020944764846b0a42205c85483171ff61274197431791ee019e76480631cb6044c0158143009e02147c087ad1ff60c5c7f0869308fa43241248066862f19c40a1804f221e12fc0a18671009e127c8c18563221e02ec27b414380c6396c77f814311710b5e024822482873bfc0318e5b1d920a8c0a19001010a3e0434380631cb609440168ec900ae0c5c04a9111120a3fcc82b8fcb2066196432f865b1ed2401c028834684eb19fc19c40f781ee02520a1c0631cb641b47f080851f0209d47b48249005a3b2402b82790a3e0b5c00087590f7a00043ac88172152206481f80851f02050c197c8611fc1050e0a18ffb09461b320a1c0631cb600b419786590ce2050a13ac0010ce609d4876414382863f2a447c04d04211ef623586cc8e8f14dc21846a18cd644a2344c767061d0b5632c867f0cfa0b547e54631809a19f419d82268b27012c2224561893a40ea29cc67f00a2112a194c5250bc5019e0338f688147197c194408581460212276c6df0519028e00082dd0d420914051432fa15e0002042c00105ba1a84042900104ce028e87c823c810b3b240318e5b010a03dc0318e5b00ae148475680a31ed200bc16b40a380020b7435080631cb6372c1308049047e028c03c8fa7033a3cfa042c0631cb63b2402b80850f823e9a193c13b088d02ae326863d0f1502160318e5b102e42a400082dd0d42098c11f807d1fc211fc49c4001815640048028085064e13b47b4865f0d06448c1978f3f064e0004756900501564004341808500c6396c48291110a7114860158057204113b680280ab20021d1c2768ffb0ac24444482832700023ab480280ab20021a0c04280631cb63d0c35a8fcb0cb2196c7f98051200e18c42ad8fe1228e460a276c5612222241419390050156400434180850a423f2c33f80510b261ad432d87c509d915861978f3f064e0004756900501564004341808500c6396c29cc53900aa016c02b805d1f023b247f08ff30e9215647e586891ff6078c2b046898b1a1274491456180c6396c0d281a91dfe3e9c1b590488a730c9c0318e5b00023ab40158085012a04647f9432f80c6396c1978f69033a08847d3826f0761148640c903f064e018c72d80011d5a00ac05590010cba050c29c8eff0f8a401c026833b1f4e19f4137822689db3e9c803834784de0cd4113433980a2460a197c0ab2002401404283270cbe018c72d80011d5a01647f9802b0d0604643a48329868e0252193c0ab20020c5e03180f71cb507962c285f0800302ac80080631cb6000407bc4911fe50006055900101ee3da432f90050d0602140f280012222241489141e580c6396c02a805900b6015c79f8f811d92048c0f182db21b50006000808500c6396c04a81110156400407b8f690cbe000418b8fe1200a1a0c04280631cb63fcc3a481170d6a3b2448088ff00ee415480b88e7042a0a3c18888091dfe065c0d182411e7e3e9c86d88fb0ac103de000808500c6396c0f28ec900ae03dc16bc0950547045c7f940f783ca03dc764424180c6396c0cb824083cb048c02483171fc2108c1008077015e009c0f28eff00c6396c6e582ad21b243a430c82c3027a0d920f2c0490402000418b8fe10846401405590010d0602140318e5b03ca3b240578077004e04dc79f805905460254888890505ae3fcc3a48f430d6a3f2c32d8689200d0b5e0318e5b00920c5c7f08423040207947648077015e009c09b8f3f00b2000404282a3012a206c466813b062e3f840559001200a372c1618ff303a61d2428e84cb21a50a8e0248111065e3fca0f2c001010a018c72d805701ee0c9c6e582ad03960a8c4048339065208841eb8f3f03ca07ca07bc0631cb6015c02480ab2002401440b90170a423e04001c2c909f1000618b8fe10156400480280631cb6372c0008029000600bc018802d1ed23f2c77f867f1fe61ef419784ed1d920ab416b82611f020b2407b910709f1) (ReplayFast.packedGroup 6 0x3da60dd81bd21653d7e322871a9eb71f6438c4f598cde1b126cfcd9f00a201146aa4d9f9ab6010c6cf4d73822207ca6b8cd7309ae134c6b84d739ae6136c6db41db82ee076a7a6c61307e6426219ac33504453d2606281c69e7f1bd438086569dff19dc33a85669da3222444f46dd8dba17c2764c5fb05a905fe0bf8185004d3ab62cf85a10a56174272dc52b0b8a15a2114c33b0451373637f86f30cad37263bc877f0cad305e323863b0f1523061fc861b0e0a12fc3ee88c109e10a7e33d82c7230603740ea429b853e0edc14d4c1387d202fc0e34c119f6e39142398fce97f711b42428e1a956707942824ab195ba08d249cc3f90fb118d630d8634924b0f7434549159c163d941288f4891f701dc2d042298cfa08a247bc5e1099a150245cc76f0a8522d603b8468915f0fcc37187da91531c1427848978e662082439c3970716326a435c78f0fc9209e20787a09043104c3f3423b80ea08ea405c00712460dd218fc881063d20261f1820b07360c8a3dec67904490ce633a83390e2d1d163b484468e6b020c43982988def19e411146df8b1611a2345c2830539199e37586030fa118d61fc87da8c630ee419045dd8e6a040c28345638a4a169c2bf45618cea45ea05cc4c701f202e228fc7030dee195a1b3c60d07ee103c3ed87e50fce1bec1b3442d87ee10b227cc219067913b633b918289cf1e3c35487c689c30c8422ac81311b1114e30687d883c3101c310817b0f2207841ac842f91122142216c60d05c90eb611e81cd0e7a14221b3c69d20fd0d9642588d8865b086419f43258a56166a18bc4630cad0b9638387da85c742743c542d5828e0712149c5dd09c109de46a853e848315342f8423382f20d620e9c1d309bd08861f185fd018a07260a681c883a723244244143906620ea090c04f1d0d03de339822281d7030c07781df212602be4188852810b19c486f40678cde19c47e44063808e059c0db81d30be1000607580af00ce00040318e5b1b9613fc0428029005e00c40168f691f963bfc339854f2305021600080670a023f840318e5b1fe611e404240eb88d6021405780eb09523fec0318e5b0526209a07ac693046503ae23580631cb63f2c0188085815e03dc13c8fa700ce03ac7c080850002018c72d85011fe63f8434990c9023203d475640af80ce000409080631cb6400423f80af02863da20f3c4ed07ad073e03a82e28343157c405414381ee019c0318e5b04de09847d38f81033a068c79f8eff00e609da057d00101ee019c0318209015e01d413f806700e63cfc0318e5b032e067c77f842f1ff502be0318e5b2002050c7f0847f0d0a017432f802f010a019c00090c921863fcc08888b30232415475688e7042a02bc170828f0622043c40482411dfd050e0338501000103de03380010a02018c72d80f71ed200bc0008067010a3f840e7814303422164852828f1fe6046475682e1206d06860d08fe08287050c7f041cf8002019c07b8f690cbe40040a1811105c21d6417f414381ee3da40008067018e3e04349814300c6396c017805b010a42f20d0c2210287019c00085010a3e3f8207bc0670002018c72d80f70a02073a07bc00100ce03dc090c5011fc103de07b800100ce031c7c080631cb6372c0d090010ce6050c77f802d062e0b541728f3f06ca0c9419a832d200e048411283ad04223f2c21090cb07ae079c1b3818a875b018c72d869300b6021403388a7202e42a44378455069215bc12081948243018c72d802d00a204847e5436587620c5a172c0631cb6050c7a642d5862e018c72d81431dfe00b40d090010ce6000434a8067018e3e0434980f7040202146e5800f044e0c9419a832d06ca009400e813d0eda195c36f83d705ca079c16a810e862f018c72d814311723bfa108c53d209d050e0d09001000203dc03380c71f020134108814304ef04dc34980631cb6016c042806703c641c4824856f069240f2110c00100ce031c43541a180c6396c0d08fa703463bfc318842c8343000403380c71f021a4c0318e5b00b602140d0822106663cfc77f802d04ee21bc1198349057e242416ac111219109de0008067018e1d147c041a180ce09dc0d08eff04823cfc0008067018e3e0434980631cb6016c04282d5044e114c88142d580c6396c01690f105a909de03182771cb503de0318e5b00ce01cc79f80f7200209de0cb8eff034318c413b41438002019c0638f811e7e02147688fa681ef019c0398f3f001619cc1108226810b019c00080631cb609140638f81049202147b440c780ea2492042c2450002018c72d8251200219cc876406780c6396c0428f810286019c1248317009a3da2033c1a1018e018c72d8ec900ae019c7e5803101ee025440b9017010a3e04273823506920eb4800865d0756068406380631cb63b2402b80671f9600c407b8095103241540a18311066641da1d6c0851f02018c72d8ec900ae031c0338fcb006203dc04a8817202e139c11a83490342206482a8143111e09e47b483ad0cd60c4410a44e78342031c0318e5b1d92015c0338fcb006203dc04a881920aa050c0428f810c5a1a1c800888f1ed2085418890f904f20eb219cc64d0f1506867d381a1018e018c72d8ec900ae019c7e5803101ee025440c8821028606fc0e58ead015a032426a8ff28343031c0318e5b1d92015c0338fcb0062))))) (q (q (q (ReplayFast.packedGroup 6 0x354a09ac1b1048a17bc3168099026a0cba0cac1bb0bda06e403c836906d623d42cc8194835306c40d4834f0a7a19fa1a7cd590aa6358a0d4c1b100a609140b3804d035235646b187c51ac106a61a78dbf035236ca1a7c2591afa06946d84053836209142f785e900a60d3c33c8167055e012402884f30aca129c04c83608acb1d6c40e82da894f15946b18d57049e35621b0c5ef069e09140b3800b065d0d3e02981b1048a17bc1a78099094e35642a983611ac5129e12281b100a60d3c04c85ef094e0d8433f44a7848a06c4029834f013217bc29e8361894e128c282434f8d2235546ab82471ab1014e029903684db06dc0de836080a70914029866d229e0d3a029c24500a6002c0b38135836217bc09a862c80a709140dd83c90bd206f4136805302ce0abc82e83350c6e40a47ad405384da06c412283c90bd2193c3ad86cd0d8e12a432386451ed218dc38b8713056a014c8a287d88c9f06c43168245124e17bc04c850684db06c4122863b0c7a19dc336867904da18dc316823f05de0ba411a462d8c9e18b46b146378bde17a406984f28acb159431b46918d22094c1268d988d23369c1248d9a8cff36cc12b8d9a8a7b096429e464f8c9e36ac1248da28c9f094412b8d988c6f36cc1288da68c5b355c1258d548acb09641268daa8aa7095412c8d548a7b358c1298da2894f1d6c34d86c886c30ad4070434fa22a3f2a1a3d1150a150b6e3ad866d0e2d0b163ad866d06c109b60dd81bd204108d61e485e90e321c5c33a87d8844f06ec0de864f0ca2009a0d8c1b7037204cc0f94167855e1ef2017c02f1b7904be33e834681930324411881a81472adc0628ad68087156c3c5402f8bde089c282812f008635d4025802f094201c4136402f808635d4097804b0842089c6bc81671b4a352c0d88d65005e045c02b82db069e0ccc6d680a3012a427c1628dc5046a370a199c1bb037a080c03e8026825f04bc16dc227225504be0b38da51b7219ac01e85e90bde13c41138d79008635d41e481b7037a0ccc088812f1aca121402b834f012a0b6c40c828f207e41540748431042a011c29b83111b0e08446e387db0e390d3e122822702ce36942f782491b5a01f419743338bd217bc2788db9044e35e40b38da5008635d40e890d1051e002c01f8d65022e121402b82db048a09246d6832f924e141a16dc66b007a216c8524227808635d4092903683a317bc0db85e9037a039c070804b09e1059e0218d75009206dc0de82ad02620382051cd650922121424790bd1b8636e46e08d950f5a028a09ac0750269028e0cb8d868087010c82b8d7881330b6c03a892720d9010e0518d6501da17bc2f480bb09ee0f540dd83c9037a1414283842300e207446dc84d502ce089c04c802700860af20b3c5ef0bd202ec27b80a31aca03b428281d11b72135408a846b094e370c75a832f115502662f785e9017613dc0518d6501da14140e88db909aa01c4211850702ce36b408a81bb079206dc1e985ed037a089c01380410086361c6d280991b8623b43378dc7068a15b418d853d1965026626a824b0906303c04c8a8c844f190c51888ed0906370a0e8c071008a401425086430885059e0518d6501da17bc7b08506826b01f428240a381da17bc28381351b6a028c01581bb036e0ccc113824504c2099c2908da51b86206432f903f20aa085439081d110060c446dc8dc71b0e013c2b28166844f249c03c819d1b2904d605180ed0bde141c13180ed0bde0b748278504814700ac02b8115015a17bc2f480bb09ee36b40ff862d1b2a028c126907d049236d46d2888f0ce6361c84981350012106c20c8dbb044e36e2051cdad00ae045405689311b8a0ccc2908add01450cce23c8491090a36ec6e18db9046b1d642a940a3815a045402b8dad126237143168d9503fe00ac2f785e9017613dc1e783d30a42206440b903f20aa42a44308dbb0d3e028c11a90ff0c6e370c4008759026a1a446c38db506e60ccc6d28273010a2ff426a8db8866717bc2f480bb09ee1c840e88db900ce013c88740a3805617bc2f480bb09ee0d3c6da86911b863ad46dc82271b4a1d4405142278bd217b413780a700a219fc29c849d068e089c199856a8d231a7c3ac8279010a1b1c6dc86591ea518b66d6802b00ae426485e85211032205c81f90a910c236ec3169017046a0d24859462d8c5a1a1c3488dc31b96001c24f8f531b7142f623c8491091e36ec6e1826b1b8142ce40b90a9037606e44308dbb00f6062a498c2c90d1a24c284ccdad01da17bc122907d0492369433990ed0a0d424e12282c921da3712051c24909221a1c051507d9b5a09446e150778d4611a2836c5ef209e140a814d02920af06dc0dc812b03e5413e03e9104a07b227420b48a190ee2282814c757205140ee0db81b903ed40de0db9033837207ca814c5ef0a0d40966ae84771abd1b2633686c888af1a4c22b50218c82190c01342b78cbe0ada803c4230a0540160dd81bd084201140134a8d95ee2a340628abca00311ac36242a3a07e41541514d8b832e362a7c0cf810e31217633687170c8a1b12065c85d01953e061e485e91f0108a602682289b6f400424584911b6d40066af84831ab53fee2c58ff38f5635aa7f0c64d0e353f2e2f785028f13013c3c44b098dae2c227e4c1bb037216340c64fa7822214727c0cf590fb1) (ReplayFast.packedGroup 6 0x18840ef885310fa0b441418c3b01be07ca108c2110a0d09b61e785f109da152c31542658c1612fc2098415079e0034005810f0a0e1e347808ab30c550986027854f09d908d6388908284631054114c62303f1089e06081c68423436c03b850283631fb467e41a988261ccc3f141a7a15a06aa0cac41503d1064e1df83ff082e0d2c165416789ca13ac2f8413986ba0ee41ad410782721a2204cd03f20aa1a82031c04f2249015630884bf04e100ee18d8214806702646b1803308d636dc6af84771aba12346b087b50f5635a46b591410d461b7a019c0991ac600bc01987571ace1a0c3a1813504621efc3e087b50f5635846ac8d691ad619d408387631aaa451432f8d510d6a00e4480903f20aa0854188878b0a6e156c2188d5a806700ec01985ef0a061a7402a8d6a807700cc233803300c63f246b0869f1ace1a0404c8d631abe1d24246823100661a7c6af80991ac6018c7e48d61091a00ec322863b005e0f242f4832e80c700cc7b480290d3e359c1e786a31ad61a9c6ab86450c7602646b18135005e06dc1e98d5306f60d5488b8865207e41540d387170996357c3a490a116ae356c6cf804f0882197c10a8d51029a3392019c0991ac6018c0198db6820f09bc19a405581321eac6b1403380c611ac04c8d63037606f4019865f0cb635546b4905d2282357c2468d608067018c23580991ac600cc6b48d5f08ee12346ae8d6122823fec234403380c602646b180330016357c2358477091a35746b084690f4a1592019c76f00c611ac01790cd1a9a108404c8d63020e359c341813507920f4c81284ed1abe12343a48d610aba35440198055055e059c332812f84de0d0202acd510666355c3b781bb07920f4c0de8d55068a0c6c4fd8215004e216402a8077202e064a031c0991ac6041c6b38683026a00bc0dd81b7037a357c3a48231007635a432d86b51202240c82a88cd00c6356c2108677025e35540d48195004e089c4c289d10e2e132c2778d4d017e14720d4c7490d061ad447f90170016015416f8d5d066601dc6ab81938ebe353a097c0991ac604d43a486830d6a23fc80b802f037606f40b3905d04de098402a8d591aae0b7c29d8d5d00f6354a031c0991ac604d43a486830cb61ad448188cd120240fc118802f036e06f40c985591aaa353409780e90576132c7d3403b8132358c6b386831abe1d2411881350352356c32e85591e863534480903f20aa00ec6aa803d0e8e018a01dc1b7037a08a40248d5101d200ec26590a080c702646b1865d026a17bc0dd85ed007a10c410a831100c6052c6a841a9835202646b18d671abe1d240d88210846302646b18135005e0abc0d382b71aa908462ad81b7058e2db469081491aa106c62f7849d0a0506a604c81a91ac504be014804d025d0656014804f042a0c6c6a84193807a064c6a881b7054504be1088d50820f02646b18ff30132358c083812f032a12740d4c7bf1ac10656097810708ba02646b18d5b1abe11ac01786d7032a1a1c6ab892704c61f046ac41958132358c3a8865d026a00bc2ac86b51a9a240448182b5207e233411a84cb032a147401481a8834f02646b18135005e0a3c15a8230825f3574083846b034e355c43080991ac63574342846b026a22dc48281b10852357c3a886b50f6a1f0432f8d691ab235546cf812e84630abc6a68d55006a239a0d8c0990969069e083846b1aba069c04c8d630f82356413185ca834f04d415f82dd0892355a083c02f0dae02646b18d5f034e1d4408387b5148a29041b08d68820f357c04c8d631b6e40942468d610b163c048a08106834f02646b1802f0cea041e3da8d68813300bc336875b04621a54800802f0cda1d6c1a781b11ab208c431b8d550d2a1b5c0d38d5d0132355c09a88611166041c6ad86c509521f0c6b04231834e3f2a04cc1a7005e17bc1338099068d069e01785ef034e099c04c91150a0d06c613c9156834f357c6ab8699005e1d6c09a81bd037215cc03b85011ace1a340d882c504e609e46aa8d590256043c15f82e7034e356c1188d5104da0992118c36b033221646a99017000e08c41a88d6a834f3564211849f1ac20c640d38d50863335646aa81bb07920f4c0de804f058e009c6b4833f063225144fd851913dd127e13587ad1aa606646a842658bde17a421484f31f0106c62808d6700ee1a640de81b908d6128c24f8d6120c2356c6af802f026a17bc2f482bf020606c4139827905ce35546ac803d04ca35441368d4d09e61c8416d88a70da2243c3a5872484db00bc023826c836306c401745738bde15cc283463784e644522b9c02f222a15cc2518d6104f21f0c6ac4107807a40fc82a81070aa6132c14782da8ae71a648b3802e8acb162c6b542bb836e06f415d80e0889301a4224419384220c6c0c94553807a19ac852453d8036431a253c3cf0fcd1126349892c86d719ac2b943618ec6195a1a7c3cf0fc9065632e90aa826b00bc0ca8134865f1f6438a41b18cda465a0d4c11104d9059e0288166832b1d6c3368245079e455c88a87e8826b00bc02981b1048a06a409a867902ce0abc0268335032a0cbc6b18d610f7635a2197c32f069e06946c2434f84a206946bd432f9b7e09446d44195805e04d412281a900a6059c026800b03620654224832f069e364c6c787b11b2d0d3e0cf81971b010cbe6b08d510336)) (q (ReplayFast.packedGroup 6 0x27be1838372925f20f40d6465d80da19723e8c92f0fa124e634b87e8921b116428146f18da6243437849258c0e0cbc0a48924926301ac04f892d801a043a493c1791e0924961b2902a92472214421490f845a0e34707490580da0642481c8e7102d23fe214854091fb04440fc48f782ea0d6247ac71f05a1175e30a85d69167103c3cf88b281bf037c30c8e0491db36842cd48e78222154a466c11103f5205e3f7881691830b741ba41cf882a073a45bc79f0fd122ce39887e8914f0fcc401488f8176070243cc845038121961db841690c303b40ec46f58dea0d8a42dc45b096520de3fc8be09063228449248238e0e18d240ec45909650b2e16585df03bd1a9e816907e839f1a9c0e785ec90371fe45be48178ff23522408c78f21f5200e38290828f970f7c11347c58e6208423dfc4590a111ef626d8f848f770a241eb42cb836a404443d82cb01051a3e06f868e8f6322d42834749881e1f9a3a3c11b102221e2364c1090d910b1682384bf02120b12399c40903bd14ee10c827e875b03bc204853a847708ec1d64725924a1c8643b88488da30e843684703a1b6002c86c46ed881e1b7e39887e680f301e411f41578f0a0d020a8c15102ae009a36ac78506851b461c58bfe8d93041401346a7848623f403a8194839f073c47e807903d11a860bc81aa87ab1fcc34843c787a20f1c1ea82d88d370f441e3833e8d27339c0bb8bb2844b0c243b6404d867e0d0402682248d2329d453c865686a7131437042cb85960d4c0ec468f8c3207522acc79d0ab117a626084c3051907462f485ef03a213da16cd031225e0f5a024c04905b11a2620083ff18d91a0e18483d68d0318fc31d87a08cff1094803466ba026105a333c04b0895199600e81908cbb01ac0ca465b8fd6345a327c84111c518de8228c78816b02d414645ed882a1fa22ebc15b03a915ce39f86568acb330c3f78ca68ab31e5c32b4553829e07e22a7c7310eb9134637584d08a7718840ef45298e720d8a28ec40d07ad139e0bd862103b913962f584f089b3181c60944d181860a7224fc72b0e5e195a228c4590b3d03ae20480ea889306dc46044318bae23da14fc67b053d0aee25f82ba807719a401d41db8c42076a16ac3e505a90cb61f7832c86d7011c376436180e641c2001c05b00050d7601a872086b71f2c36a435587d20cd2044c3ed01110d463058e0481eb01a407a40678cda019a042c69901090cae03690e4820f0fac333406f8656041a031c67b00c50146028806e8697186c49c407d80fa248a1a3c0510cc90cd63028f48866718144228f48865f17fc0a483ed03890ca611c90e686330f7420b429f86e2186414f42df8c02304a113c605044d0b1e208810d03d10b1628185f1057f1a8c2c8846885773d7427942b782ea402a151c7332129061e0c38f5484df421c0ee42318a0e179c31541e18c4205dc0ee41a7882a1f920a7c7312129022630381c6805b022420a8bb907fa104c6388ae901de078467b862103be214446f840f198e05ec0a7802d046233e41e781a70e6243ec3ae862b0f1e1a5c2d1857f0b061e84291844d0c7e17c405b8509031e20a425f800b215a0bcc13c90d91cf5069e5dc8c7115d203bc31081df10a620c415181a70e3e33cc1378e04811310545dc83fd082631c457480ef03c233dc31081df10a220f42078cc702f6053c016823119f20f0c05d8e0519e603045ac81d5027e0222151cc7117722ba407781a719e612fc10884f683c3053c016823119f2104c638841517722ba4077840f198e0ff41e187db19fa05d40ec8851101a18ac2d185c319ea42b43b881e104cb1fac67d41e18e6243ec273875c834f2ba467d85170235053e1188cf9082631c420a8bb915d203bc2078cc707fa17cc307860b0c1a2d640a78cf2805b08c467c841318e210545dc8ae901de103c66383fd04ca33cc01685f30c1e18345ac814f99fa03041f681c710864044090c17503b100b62098c71082a2ee457480ef07fa103c663817503b2214441e8853106200b41328cf3046233e41e1811b017603045ac81d5027e103c6638415177205d4044c62b0b46069a016c02d05460994679823119f22ba42078cc7082a2ee450a8a110826145c67d90fb0c56162c2c787950f36170c05b85092012195c6e68cf500161c0c33a8cfd02ea30ec86c877101863a0a016c26519e608c467c841318e210545dc8ae901de103c66383fd19ee18840bd81df10a220f444488df0112145c67d90fb0c561e3c2d1857f0b0614a429281f3215a06fc0f081ab035a04e4182802d029e218485488368113099420a8bb907fa104c6388ae901de33dc31081df10a620c442b840f198e05ec0da83c3031e07cc6c68cf3023a046c015808f0176030c0ea8c3b02420abc78d800509a21364194808885470994679823119f2104c638841517722ba4077840f198e0ff41e783c30e3e1cdc39887df0e7a33ec28b82a319ee18840bd81df10a62144418887d107a046c16980bb01822d640ea818f027e18ac79985a306a206aa151cae919e633ec28b8c71177203bc2b782a30be213ec27f8ebf0b423b14347845105fa0bfc157910311660a3c12280051d0e41542a98eba8547285450885310cae19d43ec826d8fd633f2132c23119f2104c20a84bf0c160994136884d04221cc40f980df05f909be5dc8ae901de) (ReplayFast.packedGroup 6 0x1814546452987be3d3a01dc28b0a5100e601c803a9d930f94764480b80f6202a897c58d222144a671684831c9944961f481c69e9f0fa47a7512386aa30d2869c67121a5445e33d844aa22b100c0f0473381de1cca888c07b08d1199e277866686a7195c1448352a1a3432c71690d11c991dee3bd833e9ab7024c6ad509fa13e15b2887c63b08d1441e1f481c4a20b0fcc3ee50ff87960f0c19f50f7803a003c07250f182760582873c61b0fb93d3e1f68c468baf0fc42eb430986123d3a86fc48b1f6914760dc851ca1a7012c8c150cba1963efc2398fd6a1a311c471c50cb88fe122c7d550c98bee17d467f50c7814e0dc43d9867b0685430e3378673067d42f60b5859aa16b19c48c150b38bf217d4687433387d20cca858cdd51c8e136c71550a987e637243ee44f18c2e13c27f0c63f1fc1428637f87050895427e05383429ef72e341aa8b1e81a7034c0134f6d88122faa7afc63b1ebd3d8e3c1833e9e9f1dec8674f4580ea3d122abc00d0016043a120c55704811ef63de8f9a9e8f3f347f1847f1c853d1611d913720e935c66b8802e9e8319dc1b846678cee199a5c1c3cb07860d12285c50b07420e2c5c14e1182b207726aac3072161091e1238f411c22092c12b8d549e83091c12c824f1aa9384670182511e81091e7088f45048e094c6aa4f459eda09247104e119e9e3d1c1268e089c0f3d8c703824b04ae3842703ce0704a23d127b1cf631c9a09247bd50998cf61e12849c5910585421e0608b368e1317e42fb8d0681bf1c2406f507d8bce140a838c15903bd142e5c2838f17550d062f5850a82af0d040ab457b8c3a15ea836c39115bd199600a8664a0c345dc2734083881206d40414d93882a364a82ec61321021f543ed908b07861cf43f34313818a1ba41895057881207822b0c34b0ac218d2166c283059940fe87b84f4a053184c84587d8a04b06ac41c883b110a20cc1ac83b518d93d762d98bdb82ee29540f0492f8eea3d72160d0112119020e8088885010607641608356919b044446681f8925b06dc496476782ee24ba349cbdb0d250c3e1878766925b186c35348f7880e23da29ecf5b0a7a195a185c06b125a02820f3c01d0616079a466c8cd0cb6365620a81b707f236521b7c36f0755408e1ce83a3194d22661ff8898a043007400b810ea01b40b485a453d8a7a00840874d93837240c46c9500b860a10be203842e83930f9430081c88d1f0fd43474b75828e2dd2803c3051eb940161ed8320a0030a4418e4ffb856a0bf27f9cda901393f2e35190b49f93052c81548f790a2222447b4fa78b8206ba402c28307c6201247bc305070623da7c0c5df21193da61c1832081b7036c0ea431590ea201418a82988ecf1d9c2b9489986fe22627b0c67b0f153d761f28ea71b813d6e00f8019021d3d4e2078ebf0e6e1fa2768c415037240c476887da9e930e0c1ac4f438eea40aa768c6fb18251a862d986a09d8b40d416a4dbf87ca051c6df82d49d7f195c2ac873d0fd10c3e3298025061d3ad61e990ce96eb052c5ba423587ee08d2753c14d1b753a0e38287d4863f0c7c44848b7881e22da700c14d1acb1dd419047218c2e1c1470243358c2e1c1425f8d6486271a2c3908334852f0c4c14b4ddf9206211a6e5c3ff06310b4e2018416859f0b4c1dd82ce9133371444c4dc78c0e0b526e2ced1082d370e3ac90949b830f94300814d0389139e20384e69b7f211c440831c885f05ec3108359085e07726dec0bb09e936ee81a83208fa3181c1f687d1011136e600f801101c536de7478e1d02263ae2097c12f068936d60c181949b631b642834dad8db2142a6d5c00b02c136a600a800b01c9369e1f987810c261f726d2c6b708b612d26d1c3910746333a68fc5c10b7a347a368c6d1199e0e346044d9f87fe105a6ccc42909c523b622c88ec97b705e40ba8bda815f02bc0ec48178c9a19143d0473b907a214216bc3f10bae056c16b45738e7615ca32dc8170cb502662418f43013224026cad0311b29365e2de8d3a9b2b186c0db863518261b5c84a4d938c2e420c37c8c128cbb19740504d8d8fde310a162c2c50bd908ce3c882329b0f14cc2f84d859b12201252ac851120720f40d548fd8ede04fc81543178a0e1424262831691cf294452a802685af0d0416b833c8cfb23341f881b70cfa186c31a88fd082a425481886d7182519f648188e686830cf433e834091cf239c32dc65b1a3135f639884bf04212286450829c9af7131438d4d5380f60642395c4bf0a0e1cac6a9451d860e1472508c6210b52284233cc2b11a85013619f8679009935e63b18d570f0935d6390829c9ad70e2420b4d6980e6062a6b3c3a5011e06ba6b2ce0509e2358602590e89abf1ba47534d5d8c2213c26adc3a50359356639082968fa3212c3e84d578cea19bc3ae4d559c1e380412a8e129aa7141c39786571e7e19ec27846f58e521bd26a8c1191bbd24e634a89389a9f1e446a6c52504df18841374add8e6e2b726a5d00d023d050e0a181ae98db18046364d499e9a342a659c60107be31b60a481c49827069c84a869d0d4d303e19b81d497ff05248154bfd802600940b04bb38fce1f9439b855895bb1cf46e44ad787de1dfc38687d6951b03040e14a7587da089a497c92f10a129061f690229463116c28443538a3e0d4c32b4a118a4a09ba4fdc4711c6d))) (q (q (ReplayFast.packedGroup 6 0x5dc508435d91aa214215cc73d0e6e195a153c48506b9044e15382b907ad0326056811301921482598c69d0fb61b5c4b04b2b8dae1a7c32b4437886e03742794b098c3e38443134add898a1cdc2834a859aaa1e8253fc04b0cce112c33d87dc8027004c89b435380260d4a53cc0132151299e009902882a3004c0a84a5b80264172522c0131d7d28be0098f528ae7004c2b949f380262b72395c0130e550c5e0098316893f004c24f49e780262eca364c0130d910b6600982d8878f004c1e34559802615624e4c0131611147e009851e82ff004c0bf49ab802637324cdc0131e7d26260098dc882a7004c0a9436780260d9a4bbc01321152586009907e8caf004c32b40278026009a4a8c04508891c4e336871286bb0d7485d9156929b028402081d48d6b201444e46858d0a1ad2454c041214508460099045097e06dc1fc834b0c6a090414f909d0e1621343c58add0421225629585c30acd0b160a481c285371cc416240d384160a6a067c013019e034a33fc39d07462fba324cb31165519060079100886310c43208ea309a63a6a320c4d709b63ed2218cfe51d5613547e044278abe0d2a212c13f0389108e1f48c6c884304ac28442cf88ee12447144013802619fa113c14f03e50296292814908622252010c66b2229004e8b78012803716dc4544013884a1084009801b0c2e253427981311335006e32480a480271924009801b0042089a052c0a50035004e00982cf00362724052c7ed0fee2a12009c0130043108c212812b0a09004e00980210ff202943f58a2e814b25dc4cd40218c82004e32489511312006c4b087ed150a02940098021133606e44a684270c2e038c52d80c114ce26245fe81491ce12546324801b014a168c3a089e7131217ec21184250a0a45d40768a791355192605286490c522532324c42508461414095899a8c831fdc00d4427884a1084213825b048227ca189c3e90625029621080a5084612c425986490c8209ec363422792a2258428a8a5a814b089c00d80a50fee29124a8c51312a129e630f840920e2189a531c47f1c5528d66368149028528961fb87da934b052c82d415982b2189a4c1c4092271256e0a381aa91cf157c0ea46538e0a18d229dc6011e8500961fb87070fad006e5318983144a269432983df00260094010801b12b628d429d88e70c0a0714419889d082e0e8c51242e587ee0b924d2c9a512b5298e4e48a348a77185c29d4a1587861b7a4fccdc106ca150a4f1c5bb012606ba4eed11502ee29524d2c4010806278c15189a49377035c2eb495b94f21fe451246539376194c30d8a348ca7194c51289dd027e2852329c13f0c82194c210842712b645c433e814b14c615b44e487869377260c0a389f913762892525c61901ae0752348c7f90d2128e61fc81d4942b0fe451c49bb827e26ec50a89dc947b39ec78384d51e1528e609881d4946b29fc3f78a24942b1084213878113e7184c2b649dd8fde29fa217c305070a1e4421749c9836e186c81649518a3625424ddc14914c5266e211801b084a008482290b89153052481c453b884a10844544227a2de14ec11384230036004c210899b096609ec04f49118a2e24424cdc64122fa089a29dc0a5084610942108505230e049c259853b148925de306894d884a109c8b6453b94961fcc50a42cf836e183c81642278846108425880a5142a089c115c60f0c55089e0528423084a14144bb899b129a0f7c076867f0e3e006c00980a103e6078c16389dd0456089c86b8a3484571004421883310f6227416882cf082e0a0c115837d073e0e544e489bb0a7627ca4cdc3df01da02942118421084e07bc091899b20a6100c51a86051472210c808911503b242f451e4a39814a0714636813f147145b60dc85f0947328e4210842720f502968bf916d08464614237848709023f3c13d80a4a30b45fc8b680a504f6108c21091851f5a12347d4518588f611d47db517fa2da1084052918504f645fa8c3c60d0c55461621184211f5602948b68fcd090609ec7eb40a5a2da11ac00d8013014945fe8bf8fb508e23f8a8bfc47708da3efa865d0cb08fa124c2448faca2f711bc23d8e2ea2db45b48bd517d8c921b128bdc423084245ec7168e3908da390a8bdc423084245ec23c84851f5545ee21184211f6a11cc7e6516da2da108c210917a93f7122c4fd517ba2f238a423a8e2aa2f312042378e36a2db12248b644f9860e0fbc27c516f884610948b741d38182074a8bac423084a45d28bbc84711aa15028bac1010a0945c64ad867d13f145be3988502a2db108c210848f08fa3ea2322c63b0c8a1c5a598c14b028e2cc2595cbf302922caa8b4c057022e124404a46b58cbe1ad28b3c7db0c6a18340fa5165826607e28afc1bf03e9456e2e4862aa2b309b467d50d9824a43627e5c4231f95455e01581190129403e308900f0ad9020e20183db060a105c041889aa2ab05246ef8c6ca0b705d4846838314a926de25f905a936b26dc4dc837f1369454e1398049855a01227c5cf8b0f9e3e228a8c3c3078a001c03e8372a29f1f3c706514b98aa1bac6974dab802e36aa8a3c13109e940e60e190390c4d44fe30781d4a02b18242e19014a27b29048bb81dca2730b548bb81e0a26f12fc0dc905d212a069c38586f90e7a403289ac73d0a050d8e37c83629e9f1c2c3be87dc951b) (ReplayFast.packedGroup 6 0x7da228c41105f21e143838450935b26b48168d731b7210b41d7840b05f136e64d6902d21d607e24d6cd731b7226b272ec721129d36e66dc87849ae70264609d16d1291017e81489f51441002602f80ad00111a1623f8684981f14b44db4909923a24242cd4bfd87f2439a330c66f0cda1f520c8c00f00160642139c6950ce609cc330429b83720a6a522d0b9148910de30c843693f7101c5fe42c58c020b1229dc14d0a7526d624189fa87030e044da4b578c12456a44ac609112929a630b8f4e878f0f341e34a47906a2d5a18ac3e30629064e1da819283cf06ec0f3430f840e0c3a522c1b918250d4e24f835291330f6c44c49fd881e2912119c39104651a861c886a089a30fac26849eb87ee3b424f3c40f13cd06f602a912b037a06ec23280cf004e110485349e59c221f92186c30d0ed90a2e045874105161562065c4031ed900d601a80cb214927061bf83052009269e1fb82bc92f7004400f82f301c11e16102820107ee1c1c15e44518c6a36e21c3c5eb09f6166204cc099022207ec0fc8415205903ae30f80ea87030e044f6838713d508461038201232102663c283f901320444306842d03da18d41a5905d03aa080c00880230402225c7ad87570eb60be48c3897b226609fa04cc785205a104c04c418b8b8e114204cc78503da1e14816840f013218d44e083f90c1a1fe4011801903160e8c0888f5b0422269c0ba89e51d620eac7fd8c0e93830d2c3c240998f0a0fe4816860d0222080c00c8201069618d44e08743085a417440187570eb627140ea8a1703da018c061809905da102c4dc918113ab0ebc1234099932a04441018011004608044eb82f91eb603bc1228e691cba399c72f8e631cca1a3404c49c18f0a07b43c2902d082626543c2863506960fe4816860d022200644eb82fd1eb603bc15a81d5081e27fc824839102ea3ac44c2c3370755010e30686430caa1c1486b84f500861f523c2c98507861b7c3c249ad912e0be24c2c111206640c420a8d7292f7004400c80a1094a14224b5c1471cd51e1682281111ae642e41fb82fc8ddf1fe44e046d58ff2261226cc3df0c0a07120afc9ad09b20ac481c83ab02bd13661038643135a136432a85c30f0a008c008816104020d141e186d506fa171c8c185a312f60f7c53487e50b161fbc523814920fe28d226cc9ad09b21bbc50686d58c86004401186550402058436a46ef89b226b40af82b12071057e3218011004619543c3815f202a27f44b544d9935a455c1588897075627544d682b122ae435c1be897b0022008c8b88a0d02c21bbc1d784d905ee43444a751718c861954506878494d31fbc5345101872e0e2c4f54a718c961954413d0fb104e1b7a4d6c7ef135925ae4b58ede8ddf081c10086ee93d314944fc49ad94e225ec1ef91570746225c4f48401082e226c8089115135a1054880516f8c3e423285cc1b921712ff60ba8bfca2db1fe44ae4e838c2e3a0a506c5c31215274e2d989dc931716f48aa44d98c86195410382010f0a0d141f884d90fde274a26cc4d9106622746e587ef1419136626c82df12f71fbc4c544d992f6136453451578fde1fe4540427d896609f4258513787e244fa85cc415206127d63fd87ef14f525ae4b590b913e944063fc87ef0dbe2a02868c33312791a2620b87fb0d11432e3c081609473186c51c5039a07227ac1ca89fea17b1fc451350bb8a9645724fed0bb13fa1dd453450bb8ee61dc44fa50b9828e25ea854c50f211710ac7db49e592ba03bc4f249d587fe10044ea4dbb83ae07ca520cdbb148125ae0a4814b12d541c6838907fa0fe3bac2428ee0a0ff11cc23c8ee2a0e337946f1846d1bcd4176008801f085a200c0724db98022007c07082351b710e061c0839313fd40e61c1838913d940b60db83f920613e9e0488fa6a0531fec3f68a2a9e930c147a4500b86fe402a370c6f30fce0f0c1e687db0bce1b82803c55920e93d4e3cd87e09e870dfc8034f3f9e7e37dc78581a31d953cfe79f8de7033a3b5a79fc199032e387275fd0cb21a245e48bd8e289a9f005400580e299cb11643c64c6f9bbe29025fec5a71a9d2ece3e485ff1125282e3028149058a10ac42488471192235426f85e10a810a2e1458362906b33441088bb289d316e421585fd0a91084610884e9230e33c2274c7ef19a108466688a0b0fde33c41fc8a11082631bc0f88ae71b2a2ed41a5876f0c1e0e8c2748ce5106a2ff4670911519d2171c10844e999a20e8c3f78cf11b2a2ed41a5863507f207c4573860f036e170c2e48f4d0abe0904674818f19b60eac0ea84e902ee33842888f0a906b17f45058a11106a104c6374eab8cde220a73dc7750a8538463cd87950cad2416482800f21452cae30f87328aa3185c7a781b9136e14b425f85070f1a384459585510fb9384625f85070f1a2cac6ae435da0560d740f04c3988b2166a3c4c5bd074645522b3c56b0f12159a52aca5503b920d666883a30b7a100c0778bfd0e6607842ed8ce9106a336c2e39186906b10ac28880910a7e047441a88d897fb03bc2018853202221f444d841706320edc61c82d10e3e2ff26e4c3f30fb12ff65fe8cd107fa0fdc50587e10f1e1fec676860d0fb61bec4b0879b1b9137363fd8cd09b9314846744bfd99a20fdc5058a1117671fec6764a118c1a1f9459887e693f318040a689f88a43)) (q (ReplayFast.packedGroup 6 0x15024a0c6210a92238c42b83f90c960ff40f0493d8b8e172409088d304ee168c310854911c6215c88a8a1a9277171c2e4812111a609dc2d186210a92238c42b9115143606d420f841d176628b2496c6210a92238c42b81b50f0e0ef40f042778b46106420f8a5f04ee29cc3b885ff0a7d09de49685fd0c02293c4bf83f9143e200c3fc8a6e824317242e385a3109e237409085d30a92297c2ff8601127629ca090c84f0b92171c13b862114be048453987ef143d048649688d9208a287c42589df1966100c4bf83f903e2192c4aa840f01de0484503427791ba213c2d181b50a92297c13b8a73125a23644258a1f196624ee846897f140e24de1fc8933881e192a496c5a30832107c29f85410ede05241a5897e84ef106420f841d0f921dc413b88e48a93107c20d81770af915162a285d50a91248e0c38f56922b1a6428449038fda2bd2475c2d512463d223c3c41d083e224a3c2c38f0a0e36843a3c1950e7a4442395c6f902bd1c1e03b891e8ddf1fac5b246d58c1a1f722bad0ff13dd134606182830e8e13422b8c5750ae23c22364ce1b1f22069476a46a78d4e051c0a58b668d4f2d340a48cae8d231b5c6d6465f8cea1b640af401180222792145c011051506f600881bc8aa300442a846578022401a15cc011057119560088e108ca30044598464b80222842067c011019d004e008801286a700441a94643802229e22b9c011201915660088a6682a300440a84553802224b229ec01114b5147e0088fca89df00444fe44eb802228ba24fc0110ae5114600889f288670044395431780220c5a1eac011093d0e4e00889e6871f00443644375802215621b3c0110d4d0c06008851e82ff00440bf42db802226aa11ec01113350846008898882a700440a9420780220d9a102c01111d5080e0088976840300444b0415f8022195a013c011004d019603291728253104c207823c813f04040fd40358cbe00d202fc25b0b9d008e48a80231efa0924728402384ae092c70a401f8eb618d200cc3f30f15004604f805f003e008c095864300221e3400c9183093a435c3484019803e008c095805f0f1a027c3258019086611a4506869080bf008c04f86430022110c2258b570d21008e02f809f003e190c008875b0eae008c38290a10886184c36f83c30fb229c42ad84590a1204a425c402380be1d5c00f82f5013e1944321871b09d613bc25f80190046195436f90fb0132140c1e782c320be1c1c15f405f8402007c0988e050c2e057c02f420182be080410283008403007c0af82f7071e017a0afc09f003e190c00890d5026238141ba8442813f007c16d820705ee0bd4108839307aa188c00f8203040204cc09881f102be154c51589c5013e26e43758e891d1609246ed43d58422017a1c9c01f05b6451a1c7c64b0c861cc436f875d07861f6c83e8a7108b21b2a108c207142a08421c0c3930665084616d801f0256081c3ed873110e1081e16d801f0422451c102c01f026208141038380840b081410089a6870318d41c7904507aa14f2103c01f0c6a07bc30691670c560f0c1f983f7071e411429e820707010e3e50b87f914ad0e0629e838f0daa0ccc3fc89d08603194432586430caa0e0216dc6e3003e0b6c17882f5056604cc22883010ddd11464dc8301826a0c04228469187aa289c3fb8a2087ab1fec1ea441187be211465943d58c86194432586550d210e061c08a2107aa29ea16dc01f0262007c099801f02561b8c32886430f0a1c5c3c3865105b6190c38b801f05ee1c6c1008203048e18b420883f32062103c1d744118402080c2084787803e0bdc17789b3136226f44dc872512ce07c43fd89be8e4b031439283548f0b1944321884d0c2e21c43ab87148e0f42442234035815a00d21bacb570895081e10180190046081c1be910106ea0dcc2c7818c8aa7285c0af8a508a7b289c4b889c50626275a228c2450c96190c10182010d8e2752208c3b1048d0e3e20084031321027e4e28971018a285a00fd045013e007c108438187021fd485e438194561ff45404301881e40c2108d157144e1fac515409f8dda0c041798381003e080c0088019040227d40af860f013e0ebc10882470fde270a108c64b0c8619543ac86cb0fc20844315438186020bcc00f86510c96190c10186551292275c4dc89ff045a0e041c783ef217214f44ca80ef075e3ada1c0c38113da28ac32182030caa1e1c1d487731ee10c0600f82fd060228ac208855286030bf400f8301029e1fbc4ca430183ae0c040fc441188220c0632a86430ca2192c29e801901321c6c180441183da057a180c731046202dc87d88b10eb908462e387a081331cc4823404387de355200fc099008625241fe83c3003e19441d187f90ff625744ab82f320ba1834522840f127a24dc0f9894707ba07540ba8417230e04fc44f85a31205010e04c8c13205a007c04c82ed05e625ec49e804306fa007c176902d12f60264179893d00860044011820704020c0410883f321960cfa180c949072a2512021c09912922504200902d12660ccc72e401f813224ec00f80430c1a26b41018011003208046b987db0eb6027c1234043803e010c81d81f905fe10448184043803e40ec818845103f1007e4d6809912760044100801f07ee0fcc1fc894905f20c0449e80e1128a24cc1c9820b1d0a03144a780430546) (q (ReplayFast.packedGroup 6 0x1b7c12d83c3227d22ee09085c306d6253a446c4bf0c52168c09081f1111a170c3f7895e902718c422487f9135118c62dc81ed0a8a18a431881210a8a18a414d85b88c631fe44618013135916e622481d3133a053c3fc8a588a8b11240e990d7133a07b42a2862a8893074c22485b91192242c52645b98ff2074c2248a590b721fbc52e8813149e18c44e58978902727ec3768a028893250c409811103ae435c2d18963141a07cc22487ef1175258e4a188130222075c0908955897e182c82280990f8a155c82982bb2305250e40981110ff21fbc5419045046a0bf249fc34b07f20a7a409c7f9127e250c4aa89631186204c5068a6e92c7255449f84bf0c16075c09087ef21ae258c2e1895e92c704841b5896692bf173c45d88030e0a0f2412087d492ab168c86b494383ae07cc49fc7f903e2257c2e0899112aa2834090836b13a923262d181d3149a170c464454583a618243058545149a18c44bc48c99322293a0dec12b0379151609086090c1628cc2dd8a4c86d712fc30587050e4213c43ea804b2035047620c841b0a8902be057811c83a7074c115836a8a8b390c7e6899f1f690dae2a2860906d515163fc85450242290c461ca650b7626aa2a2c1d30c56183c2a28a0d230e053c0f9897d0b7a26f22a2c1d30242151245ac7b30b2644fa2a2c73121f608c4315907d0d4622d21b5c62b03a715144618963085a225c1b585a30242173c7a681d3127e07bc46489cd1322263a464c6050832107406283551092232427186e30a79074e302812103a6276c4f88401108924fe4a1893f074610041994545918615141b585a312d1258e1b588c30a8a168c4b1896992fe26440a7896492c704841b585a312d226443f789af149207bc0e9896292d31fbc539488d911a2592461c7f90b460dac5378121148615144c381d312be204e0f789911351074e28881d2892f106420d8091092d15161b585a309961514409889703e207b43f788bb085a0d2c31a855f0eee28e416d87311b5243ec35180b6917729cc4c889ae90270dac2d187f914de26444d3454586d604842e7436b917626fc2e185a302420dac409854503a618c42888a368a8b04844ba87ef0a2215144d0842d018625a21b5c5a3137e132c45d89cb13aa0dac15881210832106c1d189d70122144424b88c310823e9c09f9137227e0eac1e18f8f13bf162c3f249d78fde29224eac7ef12c50dae2e181210b261cc430781b7112e048420c841b212a1f842c7858b0b0e3c642f8836b0a123b8418581971c5127466bc87e093970d2c31a8675138b1bcc32a90fa917726fc2e185a30ff2048420c841f0836290c53289ad12be26ac04885fd069614443b784970a7e234c45d49bf8b86168c3fc89bf03e226aa4dfc5c30b4625f42fe89bf0832107c15881f112de0ffc1c587ef0a8a1834216896907ba105c44e88d30a7e1dbc4e1c73121ea1f624dfc5a30c6125f64be82b1074628141ff87ef14d610b419989ca92fb07c44be49bd8fde15124d5c9ab130d26e622283710016443a4d9c3711e8226c633d87d49027204c49a49ad8fde2a0a256c4ad0a8126ae3188a64934f07b44d449a18122106420d811f092e22f4417499f808a266e03880a0932b22f446349918c4215248429114908b0f7c1ca884505a926261e783c90c95259e53585bb0a89224e209864a8a8b224c4c641218a8a07bc09048938c6229aa090c545112604840f88b5712ca267c4b389a112f7169c31849678242224c2e39187129f1fbc4d7488d8c62267a2a2c121129e15144469187135e07b44c6488d8a8a253c446918712c510ee21d8e5a911b15148c38545129e18ac305860914ba259c53545458b461724446854492a71dd44fc488d91260484318899f0ff2053c53246318832107c31848138832107c4a986318c0205248bb8cb28a8b253c2e485c70b46224c090841f083615144b289a1135e0e8c1fc89330c96264c1fe81790f22160447188a3111a105c1da82328a8b10640f6897d131a0e8c20a864b07b20fcc4b687750296151446c88a3102618c420b494f8fde224a3c3c78711ba15f2496c8c909c5224e4968973129e461c516889312ef242c50d49718c0e106420f814922ee0cba4a7c92d12e6106420f85a30b8e172450f8a1b128f18040a4854111b2210442586a1065e31b45008a2d07b224ca496c12103da265a484c36518d9224e30389608fbf236c46844d987f2192a0e9c419083a1f2c30281d282430484306894682431f7c09084d916ae106420f822b1126297c4bf85ff1259224e3e4881d12fa181c449481d8c4206d420f841d0b522ecc4a747df824218ac22c891d0bca43f42f3890d12121cdc3ef81270022207433884b892c3106420f892d8292258419744d98242106420f892d14e618ac50685f30c16183c5358a5d131a0524516896109b1259e0a485f30832107c5468961908e23542de8540925b048431586210be6182453585a90a9224b446e495d8c4244542d9885111be15224abc79f21f9224e0da841f083a18842d98893129f23742a44861a0222184284494983e2252a484c4590c56411415885e51211251e090862a927b107c20d817b0afa238c42b84e692771e44203817b04dd09de3c790f8824317242e385a30832107c09088d304ee18842a488e310ae445449d893d128225cc30089458292) (ReplayFast.packedGroup 6 0xf0c3f0835914fa14ac30986dd0ab21cb429f42a98fce129c1e183670be21b643ed4185823a1e7c504879b06b229f40908419083a106c530860108721cdc32a818513ee0fcc56b82110ca2273c3eb861707d21b8c52980c509c60aa44654185824218041f283050eea0e140a684e1030911861828385125d10e608e841b14c204741ac8a7d14461e7c50487950f3604843fc87e714ee0f0c16d86e10fae19543b7877f1e8627da20dc7950f3604741ac8a7d0c26106c16d87d50406107e39486e0883704741dec53f14450e3e2f6852b09ba0652145c43f08820ae41459046830b048420c841f029a151a090c11d02420e3c0c285bd14c1061608e838f024206142d98a6c830b0e3c08e852b0242168c2e08a3f12ae0e3c08e81851302288c1de85b10fde29f414f811d071e28241c881210b8228fc2d183ab08b2047420d86c9025a07e21dec11d071e06144d18a2314120e440ba81210b8228fc4c081b70c2a14ac2f885a30832056c4fb83ab077a054c23085990f1e22621dec0150992412488f8f07087219520c2c38f023a04842e08a3f130206dc30a852b0be206141de45b1871e04744c08a390fde29f21dec1210b460e3c08e85c1077a28fa21bc619036e12fc67284370be203e407e8533004d05fe0bf81e88af7402c50440dd848e0bd402840d181a2037401344958b6a286a21dc66f0cda2ff20c2c4c703090ef622c8324830b18540c2817f02a610ea1c7c5bf02410c5e0918316853f14ac30a84950f02369c0ad85d7219a15b20eec2c30b41048614f8121023a0e3c1de8a7d14da047451181dd0a7f1fe453b41dd823a288c1fc8419083e200c4118549112e07744e7834b056229841ee876f141214fc1c588d911461a221dec7fb071e28b41de829f0c6a0d2c33a89c503a5152631a834b0de6080c26fc72d1ea5137628085a0892b186c295878102b617142b543bd82421fec50f438f8fda0d6608e87ef14450a7e4b9811d0ff626020eec11d03ba29842fe8a5283bb17d42fb8a4c83a71fec3fb8a28824304840bb81dd02f205ac08e81fb0222074a0eec49506b20772145c38f136d077624a812102ee04740fc8111053d04860908495051604740ee811103f20d663fd83bc8327064c1ac43bd9b2a28b43f884dc83bb0774145829f8ff60a7a1c7c52f071d0a2e3fd897283bb106c20f861d0afa238c42b81b51322077427383bd0b7217dc2fc8973143607742048a2d1402276450c83f914d20a2a24ac11d1302047424a89a303d6256408e8497829e233224ac11d1322288a031c3f90c3629fc51c804f00c6112c33b8bfc853f125c4cb41d392ca24d44b781011ea9048609081d3023a26042fa861d0242259420c841f0836069c3c7857b11ba237c46988f30a82189c0a5896d092a26341f98d9312f2144c14f4495823a26043f8829f829e261a0e9c1d3053e125408e89a30fea265a24ac4950fe21fd426ec14f1451125e0f5894a892b04740a78a770fe6288a14fc11d14fa1fec516429b845a04e20e9c1d30bea187420c841f08360d2c31a8d950ede19d429f88d111b615f40bc83931325074e08e8d951345048608e841f083a06d44c8862102ee152447188df10ae07741de88e50bea288a08ec29b023a074c50f81211426169420c841f053e251c4b9429f853604740e98a1f0242284c2d281ed132e20744a08a2c8537074c14f899703a607bc4a58a1b0c12048450984950a22146450c829b145112560e981211426047450f85b103de252c04881b91436182420c84df143212fc4db862b0a5e152c3c29053007e38aa14fc11d03a6287c3108121142616c42a488e310ae0784204904513b1047608e85c30b46074c0908a1314360a7c24a8a2d0fd628a424b894b0a2225c450c897303da255224bc1d3023a170c50d8495145a17fc2d1841f08321dc429f88d9109607c41978972892b0a7c08e81d30b86286c0908a130b46106420f8495129607c44b986010292150446c884b0846271c21682351452143c50c449583a6048450985110a3228641b58a28853f137400581d3023a170c50d81211426168c20c8497145a12544b981f106960fe44a5829f012238ac317918b147113760e9811d0b86286c0908a130b46106420d8497145a12544b981f10c6a252c27680911f5238ac23280a0892b074c0908a130832107c20d86010292150446b88d9117e212c24a84230d5a271c2168a28892f074c0908a130832107c2ff87710a7e235c46c88bf1096125c197894912e504760e9811d03de265c409812109ba28a450688b30e6243ec3158a1b140216f483e800702ea3caa26ec1d3230e28b486b8a19023a07c44b98605102604845098419083e107437284dd141a231c50d88d50f0d04760e98813023a25da057c40502ea03bc057481383a6204c86b8a189027074c8c38a2d0242284c2888603129607c44b98a0d12c2286a26fc1d30242284c20c841d03da25cc30280c1092e265426f47878b76251208ec1d31296048450980910b760472318c4c102bd16e620f841b0f0d151649c86c488930fcc49941d38ff204840e984491466182c52185450b4616e42e18a3b12ba0a6c4cc45b9883e28dc4eb870521061f5431a83f30ede25d44fc89f08a8b048422481d321ae28ca224c6310b7212fc2a284490242204c44681f3036e22ec2e790450f8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f0c0ac88f6925f32a46868b6308c23342496c7f70fda346a495c92b0451056630f815892571fec28d90590562365443c83ab0e3a21947ce488d911a0d2c31a8f530df60842491d095034e1e5415c48f798f62cac5e145b58b6a3432479cccb199210ac66344b18962011425c44e58bca1392477d0fb0e62162c1af48e587aa118c1af48d78caa1f82321c6170c8517e62fc85fb16c913461fb85e50a621f6426887da919713ec0f248c98a621ffa463c1bb1b0d230e25f850305760ae245dc3a320d9228e398907c91331bec0558bfc911b186c1fa84510e7a2ff43ff865106cd21e61d1839110f106260c48181004d21e61ce8c9890cb43cc65587711945146e28d85151a0921861c88bf886f70c1c1bd470f8e1e1bf40af426189e6098427b48578ee2150a416cc11136a298c7d4482b87620dca40ec5310b3920160208a3885130a2415e4703801a059451c46f38682166a352c53121f91346386878a86af08b41ab44498fda1fdc5f241a986ea06a2168c017001605920d0c5bf1b2d02be16884d10c1a02bc21681a10e0a194c3ea81d11c0a10cc6b090c4834302bc11384d1015e0b440f6860d0c5618d437986ff06960fe421688970e6243ec2a986a30d4a1d8c34b8509016e1c0c810806b05f228e40d0914504fd02be40280af09a20b4422481f290270e540a3887887730e5c16f892f10660ee481e480589a202bc16881ed097e18340dc85f10026069c84a918713d61da439e82b90b12111c3d089230576003c8744449897e06dc306834b230e18d484e82410e161be40af85cf0527116c89a40afa08a02bc26882d109c60a4c6988c8f080220145bc83df0f9620cc44e8417072e0e2c65f844919d120161d183f91b2a24cc5ee8ce908d303bc0c9c40103250a4e3fc80afa08a02ba08dc01708d102be2718d131a02145c16884d10c1a31dc4028bbf015e2d7c3028313023631043718a24815f344c6808bbf07f224cc28b80af194a33341c28bbf031e0eac0ba8f0a815f0fe44998ccd0c960f341a581b71a02145c7a684510ef2018c3f08a85052602bc34b86a319ee020425a48059a2631dc16884d11a0218346ca89eb16be0c4c6204433897e4274219429790ea0f6c2008283052e2012400c13d1aa51ffe38686fb02bd17d66ca81f889a307e426881fa8b571fec68944d19b2a0b4224bd0d71a010a2e607828a85a34114400849705a207cc0db84d10c1617d2268c4d10ffe16aa403c13b20c5200626885ab029e1ffe3fc8d468f8b0f7c20b45ab89a23452168c4d105a2411464842d189a216ac5ef84e31a2a03bc20187c5081e33ac1c4819382ea064c0ec878f10a640443f0887d11361c7c16847c58ff21f120c9c403071205d40ec885310a2404443e88891136064a2d5d04509a2138c68a8d33192210042d58b7b07be1f2c419889d0fd30e8c20b47c58dbe351a3c3c0a9048d1e161ba81a6823b06fc0f94009823a00223b6c11d0ffd18e608e86388e67047440346e1823a2002268c7ef09a11b262018401173d046e060811a8d13152c4db45b186a213b482944d189a2089c2d846838b76282a327c149227913462d88897092e16c426885ab0c1e06dc2fac5f5097e17c425f90d712aa1f142a590528beb12fc86b90fb013217c42e487692042111a268c5b1112e138c24b85ab177e16c46808c77081203bc268851119ee2d5c68487710e621b7c4e8840f031e33340ba839103b23c5442783af1256041c1798c4089a3138c5df8d0118ee03bc2688c410dbe103c0c78ccd02ea0e4478582f3075d17b633685448b631fac689429381221464057411b81de046c415882d2022231414987328b5707b424bc5ab09c6125c0fc45ab8b6216ac0fc45b9880a3d222d5c14f0b5516c60fc8d15029e1ff46a342d190ca0b422d5c7f10fea344a2bdc6831509151e0ba8b0889c7138c2d58b0d112e2b3c57787ef080215ec5878ac30c1a0f742a38a911b2a18d41fc8aa30eae1bcc49987e115ca08041c586a3082e05d4430889a8a8f2bbc2bd8ac30b562c3444b8acf142a151a2d5c7f915dd15ee27187ef0ff22c3c2168b0c8a8f138c3f78b0f0c1a1fe458688030fb62c0437187248a7f0fdc32544e396161fec57744e191ee423226ec3b106ed027e04f8186899314040ca44958a56184c3ea87db0efa074e1e183c900221b743f341218cf60dc208ec11d03a6048436f44398c26080c3ea4121823a1fec1e783c3023a074c3f68a2d082a103c20989971402276409084950b56184c50f87d90fb609c439887771ea6197a090c11d0c3e200c50c893d143e04842868a130e6243ec22c8f530dc241f410041218242047430f85fb0c4e23bc478901110662cac1aa894b05ea271a1acc92d1091061611d8246823b0474511811d06b229840c28a6d12f6048220cc6130fb21f541e2870b0df20dd432b90cf093d0ef632781aa86b304741ac8a7d0c2610644e183bc883b12fc848441b881e1e5c3f44419823a0d6453e8a230f021df43bb89f7057214fc08e818514da053c3f0839313461e3c2bd43678a6208920c2c185023a1f943f083cb0786104c51189e106ce04741ac8a7d0fb2179430b876d14a61f5c090811d06b229f43718725139e1c3415c4367823a0d9c5308121030a288c1588a090fc20d6453e876f1e8611444fb4367823a06143f28a23079e) (ReplayFast.packedGroup 6 0x3edc7f184891c89236e2d28d4c83cf26843118515128d06a631a86ff1046186c20f83f9036e103c46d81a903cd251e00d89469343006c4b4814f223126561c48dc50aa5251e3fd8946930b05dc3324025834e00943d0495b8706199633282d4902b175440a48f182f205dc5d748db883e0c5c313c63b0c4d1dae3cb837505b625ba313c72d0cad17de203879104dd15ee4d088428a7b0e541ed84168a2b36544ca44cfa026048e1ee8401082d006e3fd801a82270e544ad401b930a006c6ca876a80371fdc00d876b130a048c2fb815116c6344c622861d0b5a0d541f488431066236c47886270a2a2bcc08081a7208a06543c78c7b02d60a0c2b18d0d0a7a1b8c2ca401b8fee1dac4c2812302a22d8c689861d0b5a27ac3098d0d02262bcc28a801a8227344c4f586131a1a149484a81a70d3a10545b183f70372254c6548ad70af611441e8810107261f5c0ca81130322425c1a244ad814a0b1426a84cf0959268646d8562924f08b449340a5908602944234985824626143fb8bc2930b048c88c876b0c6a0d2c33a861b036e05444c287170db21b5c3fb8d130b5a05dc3f387e10be20ff43c7852304dd26163fb862303f2048c88c876b02a2344c0bb85ad0c6a0d2c33a862301aa28e48398393031e33444c283911e19267e204899da08a31f23b5c12312551c0e8228c6685371e3c14d4665828e377a1ebc6eb07d61652151c7ed1a1d048e0a78122816b1fb468a4025a12a1ca415181a7082a06e43b1876b004a02d41eb428d87da1bac1418594816b0a3405a86648247188c0fc9119084241140a891190e0626742d6861d07e225144a081770e6243ec204878f03c2214446f8583089a142483e80f901fa048a4cec7ed08423452381c1512232267c37684210c3a24f44b8899d1289079e32b872d03ce156416d90690c4a1c0c146499f977e329430f86ed199a267640884e0933705e40bb8baa85c71fb45b240a591aa06cc0524017888e007400b90f705c526660bc87911e91143617a850c82730e2409c499782f22eda4cac1f908430fe430d873113861f6c87d876305b61a8c21041a9883e06a437f87da8ccb19940ca45b982f216e24c9c17902ee2a624c8d14b1a810d5e2028356931f04ac0ca42a1882a06e41f781a7212a205c340869d02be15ec3b182a10d3526361ce8ad289d744c427549878eea3f224c0c69d0af523f618383a704320cf447e832c86af0e341ab497f89ae375a4b4c7fb12d10546822815092fb1fec5b1497b8ff631124bcc6131dfe12524b9c6e91a3524d61c883e3060a052c6b2401b8182006a497c40b2181240e30d86350c8a0c5a384c7fb17851a163a0865a8cff0e9433f465b82061efa2b5c61f0ad50b36202822d059917160ba839114a916660a3905a8b2b0d540628d748ad716dc4d24553871a0a6a2a4ca9306aa2b12268c52b09a1032601580c88a8f0f9449a428b83720a2a28dc2570d09144e495865a8a1b056405744a18942267a041c37f0105004e309801289630fe42a942258802100c5cd41518ff605420d8c40108062e820bfc41f07e60c5c10885e50fae1bfc16d8655044905460bf89470a8e05440bf850d036105460bf854712561cc43df89470a2a04ac481412382a2048c0ea431787e608443ec417f82fe24bc0bf85470562146c2898bc31a0a2bcc668861f0b7e14348468175072233ec4288459107a06ac09f83171a1a14ac30984950b8a15ac2cc87d30f3619441544317827e05240a58b6319520d2c51c87790efe114418b417f829e151c20a851b034e144c6828af30a1a33ec080845903d2248c4ac85050b1e198426384b102fd144e28989688a8f1fec2a4859518e62e5c2fb82b118d2101c2a345498ff615243848595128a1024158854712e31fb46694549856225e4204897112d233242df81750a922c224b8c2b112f210242fb8971069618d433a87f7128620d42a3c5bf0a8d25c62df85f70562102430f8b090c4e05d447888330fee25c44b98cd092f316543fb892f178525ce17a8158925f188c398841f0fc21f9c7a983c30aa607d22a4c5fb219215245ad45958b2a053c49545958ff6165248ec7f718f516564b9810103d6053c49181a7212a06542c785950b2e247449786131dfe14f2497c1870fee24ba48ec3f3123a19424bbc5e70b2e14124bac0c5157525ce6ca905892e3448c5a9496f87e61dfc3eb496d8292328a4a1d0fb0f2a250a4b4c7f71a09259e311892b0beb17d40fd4805807e266a171c151147100fe01f8804818f031c1714939927210ea4b2c6990b31258e158823a92c31944518495f90e215b221dc43b0d8903d689380f492bb1afc0af45698eea2f62063c61304e1006e2fd801a8143031c7a2406d8a5615a403680a08ad30114020856880db01b4038832486a7166c2ce84630f320d4a352c8b70f3e1a9415c495988b224724abc63b2241253e6a7809c92973bc472181971e550596810855702c925262308ad292071fec48149478fda341a4a2c7ed1789250e20f865502be1cb43f0415982b2053c11449418fda31f249ec7ed195524d618281471ed124b624984871c5505660ac87fb0fee2bca0acc159046a24ae3fd892c82b3188c0ac87fb125a184c4f581f891ef0fdc30984950fb21bec10185b58e7a3d4a0acc7fb0a364324495892d208a2b5c49187f70b6a)) (q (ReplayFast.packedGroup 6 0x34421b7c0d307ee194218ac5f72046034c1fb87f90cf2103c15884cf19822f842d987e50c26186c5ba818306de058c18a45f781a60fdc3fc8679099e330421b86130c362dd22f4c2f501a5165606c87110c2e3812012c29d07e642540bf872d00491546398876a8a3b1c1420f880308720f0c39687e30d2e1d721a3c347207d145614184f187d21652275c89d0245137e60b83c3064313d410287e481a7034c190814f03e90d9e8b2824686431454069431d883e189c26f43158b9a3b62148c39517e9061e067831c830704040f440ff828e06ac0c3866481a7034c07f8d1682fb12fc27840d381fe310c82280ff01a607ac5b0817d18f20c4c68181830e7e0c820c1c1eb07e6154428e417d82fa190c0c14187902a20e20c1c0d301fe340c0f5836682fb03fc65380d318f213ac0f58b61028e06cc1ce83e302fa333c1828405052220ec350873f1a2105f606980ff194e07ac5b08617030e34444e18d0b082a04040f48315030605f406741878256061a275c0d301fe340c18981eb16c105363ba814d1b8240d440444e1a11a138482d884f0f4e17a212fc86d04bd0c3e1878a4a81a703fc0698c42853f05d41c8898a850316cc0d040d38502034c07f8bc109d631e414f86431a050a7e07f86e906ce03fc6678da30bee344407f829f1a1616f46d184130e82196c67c89390ba20bac35683af1f4117de30d8175080e16cc4fd84e71eba17dc685884f027e178429185d50bae1e04462856d01763662275c0ff17820a0466780d30ec20a1c2758d108ec303fc6678175080e340c1898b611b4613ac688829f1a1617f42de8761027e29540d585db1076234c45c834a8ec304c451c44eb93f63522140c28101fe2f0406983f30c860a1c3b08c791a222d8420481e1109e20cc21184eb1a150a0607f8d030dd203fc3b08b61138e0fa41aa8313109231e443b82eb050230223b0c0d307e6194630d84ce8bd321fc2a340d3a2be03fc069861716c206dc1fc80d7149612fc13084f30be2107440340d381fe034c62145d982ee044e2d9866481a7044c07f8ca7037e340c37489c706aa0c4c4248c7910ee0bac0698c08822703fc5b081130ac218d41a586750e2e18d436c834b0cea186c0db87e1018e205a089c0ff16c2186c1fc84ce81ff044c3fc80ff0c8634d220cc1b307fe0f741828147034e1e3c7a488eb110e22242ec883310fe224480081c085970ffc1ee84170ca2227201dc03b08321be43858777093e195a089c7f9022633b462e8c9308020f7407f8d3507160b2c5f081eb16fa048c44e88330ca2108c4e642cb850610041ee838b0246226c80882cb09ce03b41a78d4282271fe43b08be10372324c62e80ff1a6a185c0f585e916fa0e8c08981228ec31fe462e8c9308020e8c438812289d7369c3c08a690a7a13aa328c1b30ca10c8630b841506411cfe080834e8bd30fcc6aa85518c2e06e42f4830707e6103408081e9013e1544283817d0ec2189442690bf025e0bea089c89d106632cc44f883d081a04040f4809f02d6060c0be80cf062a24bc65c85b3022519460a38305052114ee22084f289870fcc32887db1392419222ac53b08aa273a01dc03b083210e43be873f0cad0c860dc84bf020207a42f888011b410c7627a84f70882130c01343158516213214bc833224a07042ec8296850f185c25f834f118e03f40678e0505761be414388d6852321fc41981c503820c7419085d9052a0a4418a434f8c2e12fc823878d118e2b7423280cf05760ae432a8531069e17c239eca690c2e411c56e873d0ca20ae41018eb5181d190e081904c8bbf26c4862453d8df21c2c1ba44cf8fb21f6c33a8392886f0e8c4e9430f81ae06dc25f843704c10b6638586428583226c2ef82c083270e54817853c81ff03fc3fc8ced07fe31740c98be11b4607ac1998b7c81ff064c15887f918ba2f846a183dd074607ac2d98b7d0c0a0d54419889d0246324c07f819502d619948aa89cc83270c3c6d182d90ff233041f984cb19da05d462e83dd208a3d346498d3f032616f48aa80ed16fa186c36b430f83ae103c4b783930fca18ec31e84b110350b660eb915f12860c4426584cf08261fe45be81b707f218d41a589c10c8a19d43bb8821061e0b62267c39506221fe462e8c93099e06d45238f8113a1250e20189430c0a44e433c494392861fe431a8b7c92871fe41c98b7d0cea0d2a438c89b2022078433cc7f90cf11f5e00284d71ea11dae87d912d10e2142435182a88dff1cc44a18d570dfe1f5a26fc41f0872080c37f89c505b505fe26f817e853b107c87c879d0ed50a0609a80d305020a724e8cc9318ba330435a8cec939f0f9470041c987ca07243ba8ea686cb07241b2853a92f325e481a81c892f305344bc42cba0220b2a4e0c63506720d2a4bcc775138118de295897886cf2d8462183130c6d0a1e39b8451057219541b340b9850e02e24e6cd3f1e9a33024b7d04507261fe462e81b119261c9419986e3072e25bc66049c7988603145b049c586ea44c24e1c5250b4e254a497cd3b1b8232f2140cca705020fcc49742218a760d9411048578a4a215a4dfd0cd0ab61f524dec71b0eb926be34a843a935b0fcc32549ab8e0e141a4d4c37521f1269e3bc82da934b03146ac83548d6b10041bf83050d6a048a36bc7d90fb619d438b86d71b610af629c82bc9347) (ReplayFast.packedGroup 6 0x79a064c62303ea079c06f80c903ce1fb430c88a70812343c290878f07e206dc4fd87af12e23d746aa9075027e18940ea40c9856e079a058c92b016208d41ca40b181d60da412a80b12232112420483f1037e188c4a3836f049e03243fe87f503ee291a064c9470c4607e40bb85ad0812078442788d310aa18640da81bf0c3a292c06b813f14aa032468d8a471a1a31143e483eb0a420a0c1a683c0819342cc3f88d0f057a2132058c2550c4607d41f980eb06d209540db861b03be0d2c31a877f0ef203242078d5501621b6c51c8657066e130a064c56f0c463d342e685bf069608a40c782fb025609140bb916502623cac51c8e7f0676032426584d500c63c72064c1bf1d6639fc6fc8f2b1e0603c406482a708d624fc78e4395803625a21c7c1310bad077e3fb870881d703ac00d81df01d61fec68041df82a203ae3fd81df01d61fb44538d1483bf0e3c0758369072a14343fd88a70812187c2fc82e3061e026439890fb0dbe16d40768795079a08f40ef86f50eba213c32a88330ce236f48924399847a1d721cac619036e026439890fb21260d7a1c7c0eb04aa0ade45382878ff625120acc62302b107de30f81f7071205d415b8a55202204fc44d868f024631820fbc5b71a8105661b781f481d70da412a80eb0fee16aa075c0eb02a2188c143851281d7188c0fb87f70e121fec31185130c6a186c0ac897b15e603ac4b486f90b6a0c5a1c1c3fd0dbd0da61b487fb18c50dbe4dd81f886d30da43fd891c86d3079c45383678ff6250218ac0c1017e30b212ac2550ff6053c3fb8ca884ab0c540f586231342053c12a8512868f15ec636431f843a3d8a18ac14f12cd0c3e3f68c46857b149447f429984ae0d7a12cd095034e1a7420a841f1d061c14098832081f703ec6da42578e5e12fc60783d5047a10fc6ae425587e6364a129c79d0f2e08f4069425187c618144d283bf1b7d093e20786df0a2501e603780790a25044e30c830e8043100c010407980f2329c03787ef1985034e27a9067087e18c203cc07905ee302403787ef184101e61cd80d305ee0bd403c86e3068e01bc1278c431a32082c3e78251082a263c0988133034e370c84a83690d3a1ca41908113229d09460378d190f920bbc63c82f518860a0c1f1820b178206d42048253063d093e0a7806f0fde0bd462f820b00f22f8c37681b501a60bdc17a86e3068e01bc1778c9518be33bc1d48d9d0d6909261248e0d02273d9c1288f4a80f30bdc08982ef05ea01bc03c8d1918be3254619824e80f3034c03c82ef05ea1f241f387ef188631e45e0820b050606d4204873504a70c143768cce80f30bbc17b82f5131e04cc0d3824b1b8601e42e583470045093e1058283053221d4275424d8126380a09bc291026d01d603a850884470f1480e40798342094c03c863b0445034e069806f0a25034e0a780d284971d5c84a42498492092c12b8e1684933dfc1248e5283430684126824f04b23852126cf7d049a3942129c2bd062a094c12a8e50862b388c12b8fa2857b3d447b282591c15034e09880d285230a4449689a285231204246848f1c5d034e03780d30a250a0613c83b083433e8c71182511edd060e7228f4708f638da09bd1291c85013e02784428227044c1488c0881ef01ec0c640d5832e3bd2069c0d500de0bd417b8137057a03dc069856503060a040d042bd81aa153a150d12d12bd028682780a10a110a061cd820b0fae3a120d0cd370fde340a0c1cd8d18bd04de17b83b0812f026c04b802681ab035403783b105e20bdc38c40d580de0354094c2f50a25044e1cc839f194d035603787191ebe01bc17b875b0dee034c1b381290dbd034e61087ef181101be069859500dd027e09b90be80df068406a83af013e034c56b806f12460a8206ac09f01a62b5c03781b907ee0c1c20687bb0f0901be0fa81a102261b44069861b05ca01bc41b8bc080df034c06a8a3902260d2c037809f0c6a1bec7a68183013e0d2c06986350df608443b780d5147204fc30d82e51e9a018c0db813312360a041fe81ab14aa20ec2e985db0c42234c2a1888d1a750a062d1885b1a3d080634e815e83430bc4069418382d6034c08981a10d25044e1b781f4813f027c17480d282033d0415e409f813e040463c8d030226034c6678b610c0a329c5b0814707ca0c14202838307ee07142308843108e342c44288810c2608cc2a38d110ede14ac3ee86fb0e1a19540fa838f02d6159c2d186648227034c0f58bc101aa28e409f8ccf080a329c1c183f71eba344431a85b50df6156416890490341040608085e90ff23302080c395013e034c1d58113104604041724113813e0eac1ca80d30226080441b89eb0203184c069816316ea07d420a89eb034e0a04080897703050a062e682811db1080689d811383d620dc06980d5147204fc0f5809f0756044c31a834b0df6080c1ca85b5086e063c3498ce7191a362404141138c6a034c04f81eb01aa28e416890491132186c1d5839507ee1c341a58c170f1608041a5861b01a607ac0db81a10d261734089909d0fc23c5c78684fb0ae10686386865503421744756859d08c623220d0c4590b4217ac29882b91219044e34985cd03423c3204fc5e920460c5463c8ca71a06103c2fb8bc103d6027c0c18b611a2205ac30281128bef329c811840906de2d840a38f5d0562))) (q (q (ReplayFast.packedGroup 6 0x9842f8813b019d026e00d8149178a346468a90e5031a36046c1813d036a01fc683407b9b5603f4766807b0a09010679584ef1de1007600d8d19012e33f40f781f1178a2d9404d809f1a1e16ec0a4801d014a341c2158e9b1dca03146238041212e43c478e859b0b3a05d43518cd30f3210c47da83010a1e346a020cc47012e33f46878d07085616ec0208e2d012602e61788c0c814b006c00e8d190136414a00ec01b1a3207c404f809719fa026c0f78bc5025a04dc00e860b003618ac68c401d9a1e2d9405d82c5108e23544219011029216ec3008d070d0610ac2878e2d1dca150468d80932292011c29185db181a058484686bf003a334c1a980e8813f006c04f409b8036026c687809f941a346204dc01b1a32025c67e85bb07c618aa04bc01b1a3207c400d8d19014a283400d8d19014a171c86b8b650136006c6838d0f0292180468c80a50b8e137c68d85bd0d0a31f40f78313178a311c05c80971d9a062c0ba879f19a5025e00d80a51a32171c3428c7d03de2f14204845902d6027c0c086a50312025c21e84b2813f16f466983910b8a06ac76c85db10760ebc46988ff04f9026e00d8d19014a171c04d8459187223b42998127217e12ca04dc01b1a1e16f46d58d071a3202942e384df2292425c04f809b08aa10c2052c01b1a3234542758bc50c4205dc05285c91a1e14942d181f112762d946698601029243e4274878f07660d1a052c01b1a3210fc00d8d19014a242c68740a5803634640f884df014a18aa0dac1490c0216a42928621036a12b2052c01b1a2a16a45b281771a3634643058d07014a3cac3a8874f0e963cd479b8f390e6e1c4a052c1490c0216a429b862103ae063c32090f9212e1e3c7788d830a4202941d981c489df36ac87244558e32255c17882af22261152275c01b03de346226fc01b1a32137c2f385dd18fa182468784c316ca07bc5e28409029213ac68a8459114513ae00d8d190c12343c2f984e98c4205dc2d4852106ba1ea452a44df803634640f78bc50c562d5c2e38d0f1a2a27ec3768cd28987006c0f88d1887c7006c68c860b0c1214e4214860f16ca341c2358371088a164c29a863b0016011422a8c47018a3aa46eb849107c5115617482f1047e381c606443f83de2f12219c4450b2601146ea43e39f6a164c751438d831e08b41c68f0502ea05e45df42d387c20e7c16943c1a0c229d21cac3951652030c5974395817e03045f4438189fa07921bfc40317b9036606c8350837706ec5d28771175106ee3b98568826f04dc0dd837f134612147df437f8922437a143c01b050d0736418812280eb073403a904a86cf0d9c60e877317e50d9e3b8877517ed0a1e466801b15e20a1c589434d8d5a248219accfd0b4a343a171c2e30fde1fac60542e398461fe460642a3803619f2143c01b0fe62c4212cc6e70dca30f2114c5a70771077e200866b0759061e00d88cc82a31d9422340f18ede0a42075c0eb02a203c41a6904682fb266c057415181d603c439e40d788120e7409f8f5c816b421c61e405586fe0152058c3350865006e05a86230a2602c46ca801b03f503364e18b06816b053c058c01b045101561ed8d9e80371fec02a80b100361fdc0a880d680ab02c400d80550562033405a81df0c3e1fdc2df897d0b32373205ac6230036144c05a8617062202c402a81a70f36044c24a87d5015608140be41138e161be432a40cd816a188c00d85130162044c02a40b580360e5202ac7f71a25006e3fd80b1003603341b48186803702c402a81250035015605880b5056225c402a82e31d92210c808916f06cd015612c80b1016a0ac44b881b703d60a1c2b5805505450966058801a819b0f8c44b80cc82270fe40894187994a054682280cc81f70e0410583bb0781006e0a8801b1a0102c682280b081af1fec65440b18fee1fec058845504b2035c6548b6318f616b44d085fb13060c3c5e18cd10372185c12c80d716c6069c84a80fb0f3a14f44e187d5087e080c0c3852f0db9115612c892a889325b4210c14702962d721f1c7fb1279096612c80d72235096606b83670c46268412c81f486cf053c143430f82f2256a0f3c4df1d05035e82280b103ce035c1a583f90c3615bc3118d95099e077c1ca818f10f20eac2d68177149641cc78641e78842035e495904503ce035c0f5836701620bd43fd82870812078442788d302ee15bc49e830f05060f8c224845504a7103c12987e488ab24f414381b5031e25c443c83ab060a3612224c93d10ca42cc7e482a2887f1fdc686430d861a13ba1f5c8d309d10f9e1fb8613099d061e30881868203164c08043c187d226921dcc5ff10ad0ea630989be85c71fec1714125824a1542148c60117fd06ee2d1829081d718440dd40b1862202c2066c31101d5006e265801a8173033405c439b87be0ee206ec24501b90aa615487e0870b1bac4b940c7897e031a1b7c74521f50496092872086d31b7c1e186fe869b0f2460782b9087e1c2c0be41c9818a0c141c281c886770c141c28454837706ec29788f882f734540bd8cd28653207c31c4309860e0ca216cc9fb19a10af64fd8ade856f152c0b342a7a1861b2a12ac55b09e907de31d863d05b1057e23c8fd682b30c240af40f9a21208da078c611097e03f407c80cf0a76009a064c7310a1102c605880eb06d209543fd80c902b2) (ReplayFast.packedGroup 6 0x5ec2d983a302c203343f79095034e34e43c7860d13d626b46288079017e03fc2a4816b080207a41708c868a2706fc6dd816182f615ac2d1857102c234bc2e18d31074615a45e8851313b915c65b881f102f515ae0bd8161121634ba0b0c56917a205840bd82b103e233845b883df053d0586698811102c213342b48bd1086e144e3f785131a7115a60f7817a8acb10544d6454987be204a2a0c7ef1a7114160888160899b04440b0834107be10661d1802086830cd41a081ef17ae2c9c2d9818d196605241a989c3108e103c03c88d5135a0ee45f24341822206fc0b0c0cd066a05840668341148e10640f88b26883310bc4fd807903e2025c7a68b768683058406681f1164e0e8c1a0809686d301e40a58b768683103c32583d90041058606681ef03d605820d5c3ef11f9033e0bc80fe819b150458a81ab154a14146ca8a93082a26b403c8341019e03321a0c0cf160e14142a08b150c1a06ac55284e303da2bcc5498cb3108e220420a89eb135a0ac45628079126a2b9a067c5050a822c548c385050a822c5430681ab154a06e42e184e3068205ac0bc8ae7081a07b40f48a9303663d3403c87e713d6051c2808ac500262c0c07384ff0c0a152406280cf04b6212c6b68e6f0a46152c73885770bc6133473643418a0a06ac5528541162a170c57983a309c6168c1a08ae7081a07b454987e5135a1e3c03c80ff81fe174c33243418a0a06ac55283410a0a06ac5528541162a2bcc1d1860d13d63d34562841900f10d060f68a92835715940eb81f307f2141457981ab112624cc568805515cd07562da87fe835715a403c85050ad62a4c30783f115e60e8c1b487ef162a224c31a878112662b445838ae70b7a0d044289011107a226c0d58123027e2b1415a81d486d314140ba8ae712660da22b5c1bf1b7515a6579850500f20da42b3c60d1b91159658a85418fde2bca1a0caf309ce138c203850502ea0764076834106d31fbc58a43418c1e0d2c2da845105521f842c88340858307bc037813b0fe60d5a0c6c3df0f11020e59b8083163210543fc86df1681020e59b818d0ff22d0202ac17500aa0b04041418d86d22cdc0c687ef168506368c3818c86d306340eb81f3166e168c1b48b3b141a172459e8b3902ee44541d18851107a06b404982f716510da659b840306d22cf4408852086d32cdc3f7836916850c261d383088a77182c8624513828e3d3403c44eb89d63b3c78881a31bf913ae2758edd032e388a275c19d033237b21a9c17702f22ed2151cd8b1afd09861d1839d06a60a8c13083350a760e8c1ce8353053a093a26fc06f049d0cd6037851284c30e8c26f40f181e213aa0dac1b50fde09820c5c6c7215e28c2078c7ef031501e6654803b80f22e9c19a8541198a159465b81ed16a200ec6598013197500ee03c8ba7034e15046628565196e08d46188335074607b45a8860d108e20cc46a889d1b96048c64e8c67056214f401d8cbf0faa03c465d456580f22e9c19a83a303da2d440f78adb0a8233143e58833113a105429f8c3102461c0a2a0c7ef1951040e31081770c9d01e603c81031b7501e60818b511952100c0eb833500f2168c2a08cbf0c4205dc0f0884f10a220cc41e88df196632ec2e48cb107461fbc0d68cc50aca32740c783ab0f223c2c23c85828acb0cd41038c3106aa03ac65b4541866a040c5a88ca907be28342a08cba80f332a40818b5100f232ec65988432022445465f83df0a830ac464e81750712262a03cc3350c1218ac19a401b803601e2037c01b00dd14ee00d8da28a1b006c64a450580362c42277c01b1a6d13ae00d8b7e89bf006c57844c380363362256c01b199d11a600d8cee88ab006c5ea443f8036342a212c01b1a890f8e00d8bc08767006c6814357803633e21a9c01b194d0cd600d8cc08603006c62f427d8036310a130c01b181106d600d8c20831b006c59f418b80362d820c4c01b16d5060600d8c7882f7006c69a416180362df209ec01b17c504ee00d8d28824f006c57d410380363304654810307f2224c4998c67193a049c096c38908d1049e0f88ada820732a43f78cc481fb1b6452240e996ca030468340cfa0f207ea05cc10303e5026e25c809b0969027e3f78a948137172429c40978fde1fe45c04041933a006c68c801d008234542e18d0f0b46130c5b2814903de2f141588cd302ea0e440d5915510720ed4294888506ae02e2020c01b1a3210fc04f809719a6101c2b7817b0082346c310801d03c2214446f809b089a1cc41af409f8036025c66984071a32010468d8d0703e22d940f0884f10660d5417a8c46812f01043768d1a80f70e7407f40418036007431081771a32010442888df013620f4427883303e22d943a181d70ade168c04b8cfd208a31f4204807b0afe236c2ea8d0f05aa32ac356809f072602946ad8c0c814b1e0c18383a7043a0c7c1a183d90849027e00e85a3012e33f4669818f072206b423c84731e663cb478d86971149026e2d1858300f71e3c3c890f919a5010682b899c803b026c03d801d1a2a025c68783350081026e00d890b1a3101ee00d801d1a2a34640f781771789010600d853709862d9468c801d1a2a07bc5e281490082026c6d5807b1b0612fc0da8d068137006c00e8d1903de025c29b84c316ca05240208bc51a2a026c6c78d911d9a06d4683860b097e)) (q (ReplayFast.packedGroup 6 0xc0209cc17507fe01bc8088885222a076421280ed21f61cc43c787bf0a1204e409d85970b160b242e08f38810b06cc1ed808481b3061c19a80cc810b02fc14b40358306021401a80d91c710ace2b288f119bd0aae3b987751a810a96306806e85131a343af40b5820602d405f8b5a84e311242108b4a847b01e40a3836884131824138420399b62db467d8d2107fe10420eec517020639c20dec6b912b9062e7c28f8f08e638720c2c2450f0d036e1fa80da826b17ac262865503b904a638088e50479040e06080c3010504063fc80cc81971c2c395404385762464702401d874e13e2008c209055604a410481bd0206007400881ef03e204cc095813105ea0bc417482890406032c080820301960fdc8b3870d054a08440c583f722ce1b8c09a820700860612108c5cf230d04061fb860d0fb218ac2e386cd020233fc67986af074a052404982b31c420cdc6f541018d9a1abc1d2810119ea052410882b382c60ec476d42118b6a0842080c0930a1e3912065c3f70c1a30146018b850bfa052406584e9180e459c31582a50b8e040460086cd0a1e0d34845420384062fac6018b850c0a28347a68c0713062fba101c2b3040631cc30283a5141a3d3463b85d918c5080e15983f70c1a3d341d882030e3e1f843ec80a121c2091a101c3a50d5e102414483f707620cbc16986e30daa057c3be820321da2452197cca1028e3d745068d0085a7102416983e704763264506838c85a7181489c82d51092203c3a9850f141a2d5c67b42b3856628345df42b38ade2e5c103823b17560ebc1c641bd837a04a40f882f5012e06f4155c10304e71fac02041bd8252040c0f882f1037a1fe459641bd87ee04a430681ef22ce0a94081801103e20bd417881bd141a18ac2e386cd02021fe45ad8b5d16b21abc85441bd87ee04a430687d90ede040c0f781f105d206f41048b4516be10240f086af074a16cc428880d099e1f1c3c88b5284131fe408141bd8ff22c7a081c011025207bc0f8813305ea0bc4081860d07ee06f48b382a503d22cd40b08a0d0c562ddc2e38b6d0d9a040404986b3085638ba0dec10307ee004417a8161025207bc17882e90412302c5e18c7b0812181430687d90ede06f46868781141a01e489c8d12837b1024302814906ba344c31585c7037a0fac67d420980220bd40b08605026200740818289025218340f782e90362211403c83171e9a082412fc3a30821082626685b51a79040e17a812903de040c1708bc282070bd409481f1020606865c087ef16c5040e17882f504be302c1d2825f05e20bd460582e9025207c40f782090256010420481031a262834686832f0292211c419883d037a278c315895919f5040e02081e102ee040c42788511a1a068441e85a30b9206b4049850484bf0bd417482f1025207c40f7820908120f7c12f87ef1846351c1cf802084bf28343f78c231a82026e1cf8410803b04a40f781f105ea0bc4174801d013608265d08b4918f62fb420183df073e10440108c8b141a323a04dc01105ea007415582af025207bc0f882f105d2026c8b381b105c2097c419889d0412308c5c0839f0f89097e3f78c2317020e7c1ef8cb3004235045068d4684130b4c171409b841207bc099812b18162f0c5b1840922ce010404d81bd10660cbc6868a0d0b920e946898cfb03c2024c359825f10a506f641d884f20ae344c50685c71a1a0e9467d814913c5026e0d0884f20ae08c4689862b141a256429c809b19f50686419832f121634320afcfa31f32135c748409b88d609cc09b401d813604a40f782ab055e459c3fc87eb0039026e09582f505e2068404d86730315026e17482f105ea04a40f7801105560abc8b381a105c604cc04d904f02be0bc41d883af043e0e4a0d0c1a1025207bc15582af22ce04cc17a82f105d20b8c2e786cd055e258c15883af02bf0e940af41a1825207bc15582af22ce04cc17a82f10b921b3417181a101261ac4728874f1c8906863fc850482bf06843a6874f1f31036604284771c9902160c18035091a11d471d40358922123c0af40118252182c2658133025604c417a82f105d20a3c088878d208e414c06c82bb209e1a7c04282af05661bf415c8011083a303c0de83d30c5a44441bd83af006a1dec43c40359aee35bc6d980351b35004615c860b0aee0f3c3158011093915de30581670a6218ac24ec49d0b9d04a603781288307060c7a3849308fa3f3a26ec3a310c10dee207837506f6137224ac345060e0eba021c3af00860ec2232c4a90d990b3e24a882d136a0b3a22ec46508ba173a2b8c58b093a41da2b5cde31bce120c6f545699f123e6c26a8e928acb23c40ba8bce8a833e7c74a84d51f19144e3f581608a0b09940204495905a1254242846d1c75125671784791f590ed63f58bc285c31fe43f78be485130fdc37d828883d32d8c2828b7883a70e747ae416182c234120bdc7df0ac505860bd8161019a074c5b881e91a620b846438401074607b45e8911503be21441da83dd07c222241198c511a72081c67042e183a62dc40bd841309b215020f4c1e9056233820f4c1d316e20584066817b0fde34e41fc88931b2a321c0968bd083a71fbc69c81e907be06fc0b0817b0562338407e8d2f053e11845e8856500f103f64c4860d0b8614ac24a86370be207cc0e980fc83d334c42898bd1082a) (q (ReplayFast.packedGroup 6 0x1b8463888190aa60252029c03b19e600ec0168025002633f41f6805319ea05242d48c6d108e23541dc405380760d5c305862b0076004c67e802d004a061c6e38053193d061e01d904518e2004c67e88432022415c097cbb9029e0992029c4bf00760d5c305802d004a004c67e860707da071c0e280bb027e414c27b855b0d120f4c1e48053025e3002009c02d004a00ec0098cf30c0a0d5c0d48f4d193e061c2d185c319ee0e7418789850cca0b4c5dc816b040e0c740ca8c3b19f60b040768910835300ec67a81c10352327a0e0c03b002633cc1ab860d005a00942b38779135a0fcc209840f082a1f6c63882d3177227ec67b817f19f60c4c0ea8c3a835300ec016802508c2270c16982b119ed004e01d835713121834016802511f2435c25f85230b46004c67a8953193e159c4d681f708a20f343f0835f06c6147a009c4bf21ae03ac00983e48313152c27241878076461c1ab410b83de2ee2045c14703a5021625f874101160d7c283810b057d00b601d802d19f60214093c03b060102160f88084805b00b4042c03b06ad00b60f88085007600b2042c03b04d900b601684d880ab18d41a5867509b2103c30687170c8a158415487e10b0e205a01dc7f9208a015401d80851906194c20e40858fde049c0e0803b010a2bf469584d9081e1054169812d1791021609381c1007601543298aff03da0e8c5e582f103be02ba01dc03b029e0704093803b079e015201dc421004a01540e08127046a061c0578189080206a457e8c4d010a213c44e83ad06322f241cb8415135a00ea0d4c055024e435c28e85ce831301548228c83114e147463289c31901061e02a8235004a070482282b105a6061c5658c83184e229c28e80bf18ca25e4640418785620b4c1c59045203e00941ef81c1082e2274419818715fa021602a8235189a20cc04282df00763d346904187804a0f7c02a8803114e1c14741851d083e0f0c3538c17111e0c8202ac1a9031200940938187024e062401281a900aa0e8c0f68bc704061fbc5e54203a08a2e64093842d0c6a2e3c37181e787ba0a0c06188a1024506a602a81270382062401283a3208a100c0f381a9015e1fbc88a901111360c6419781dfa22a214c43e840301de04b40ef82d3076e23d43a441e780aa0b940b041a9a08a272c178841c80ab049c0e08189004a0e8c8228acb03da2a740d48ad507b6015401082d3056202ba0d4c1c1024e062401280cd03da2a743f78aff1e9a272c0d48af9015e27ec1694189838206240f387ef15fd079e82281c103122b2c2008127019a2bdc0df860d085a2af41ae83330dc60e5c3ed83f315a906260c482d303ce080c0c482d307be1f2c17a8833113a0eec10884010fd1084682283eb1905080e10182f504220eee3f78d2b029e2f2a108d187024d080e0c482d303cf1bb40b0418983ce0e2c8228127190631fc3e588330fde22746428dcb0311079e1ef83ff0716105c44e88330f960584096814f178d07061088425024e0fd48c381f10b9e009415883df05a642b420b889d1066080c20f817f07761a9c1aa81c1078202ec401870503cd0846093842507460fd450681ef03e200941ef8417113640441088d2503c22f22108c12703e200947a683a3085a147418e82d307760b2c1084425824e10940f781f1204e28341d187ef179600846934425884a1fbc69144258746049c0f8802508220fd620083f488431fbc695441d8fde32121fad045024e100c0f78b9887d70c7415885ce8777049c21681ef171e07c401283df053e31247a68a0d185610bc62541fb819604c406941d186660eec278418783da2f22058c42d0e0a0744741860d0161049e093813b8fde1fe406c412787d6049c0c381fb035204ea0fdc1fb07d701bc09dc7ef02750f9e0f8806e87cb2624120834b03e50f3e86b90450c161cc44aa8d7d109a129c34443c1995a370468e42c199f60b04574438d99e60f045dc437b8bca18aa18aca8902062d3a051c31501450dae2b5836b1dc61244773436b89161214779436995da27a4569435d804a2ba455e8af70e4a2b2a1a6c4db09ae3b8a0d9c635213606ca172c7ef0ff2061c69582f5004a1364209840f05ca320a197cc27085a321217ac7cb106622741ef84030fd108466158333195906262168c26804b0bd45b7818916b20e8c3fc8b6d112e10b45a380830246227443f821105a600945b4817f169a24d402a8b67164207bc07e402584220b4c0c482f516de2d643fc8b6d085a020c1d18897168e048c44d888520221e4427385b9164200945a6421183120bd45b78b590ff22db4158831d04210c0601686de85eb1fbc5ac42f185620b9609682d3998e0b9426182f119b60b4c66a851d06d50b4e26182f119b6331c2168c3705a607bc5d6840303e22d54856833285e31fe466342d3998e0b4c172c7ef19b90b4e261860d0ff2336c1728c3707ba0b4c5aa8d95215a272c5d6802119ad0b4e261860d0ff2336c1728c37112e31ac141901f05a6335419984f1115e21ca169cae1098618343fc8cdb05ca30dc05f8897203e229c2a48c9a840b406c33d820520de130422142ab87ca290214bc2ab00f107666ca81fa836701bc0fd40d981b204f603785f48273018480b828881b304e409e814f01b1060e76285468273036448b904500de010423483890a1a04e444d81230022) (ReplayFast.packedGroup 6 0x28d204ccbbd013206d2061cd55074e1a6a04cc0f108aa225c07d81b70c1e030c5e690d701324084477836f11f1030e22a83a301f6183c44b8b9d0e6218ac06185cf13960362061c0c301e22a84361875d05e61b8c0f38b9081f703c40f940c383021cc40788aa1170e023c0618181112e0a243a48b9d17620ebc48740c381861cc40c040c383021d245d887e10f1e225c5ce8bbd01862f641f08b8701e202a449882cf02f21efc05740c3830203c422a80c301622f32061cb87177a06041d08455085a2e4430680c31646074407d86e320822e92061c455030210b45c880f11542030c5c38bbd074218d437181cd112e2e720dac7f917ad03c6078818197ae1fe45de40f1977a03c45c88455085a0362078c45503e2225c5918b9d0802036420f83a306662f3474188a710061c1460b8ba50786152405d832081b31fbc5ec406f806a156c085401b838a01bc00d824f01b1006e037824f00de070417b81b500360bbc00880f103820bdc1d7806f036a006c0fa82ef026604c46e1824b039e037427a401b84c2070426f801b027704ac04c401b80360e3c0e082ef038a004406c813b04fa12b41d98181087e1dc4083892910f6221416681eb0e3e0f8c0ba829b0fc103c607887ef04fa0ecc146818082b30dd40ac41c98eae438a089c7630401031e01680c7015e044c57581c91b2624cc15e8a9a8393031c05785a7084a14dc1fc83f306d22a2a089c0c7015e044c1fc83f307ee2a2c56982211575044e01680c7015e14942d3864b1266105456f893b1535031e19d802d0562072454589cb0c6a136445d80cd0cea104c0638aeb0b6a044c3b187ff05f9044e2da82b1131218343f082b905ce42741d583870b8e3d6417d824d1f31031e01686350cea262430681130fc20b9c06341c9805a0ac456f833b0c1a14dc0e482db0ec6044c00c877f12910b6e0e4823515760fa41588adf034e0a7c54d41c995d607240d3811c839300b41588adf0676183429b876305b600643ed877f07ee2b4c0e48aba85b71d8c3cd802d0fa61ffc16d8893157603341898ac8867700b430687d505be0d2c3ec8ad315160f0c1fb87e515760cec05782b102262b7c0e48aea867700b430687d907ee2aec1e187e506962a2c16f8ad30faa0d9419d80c515be14f457544258ede1dd43b88ad305be0b92210c2fb019910764c087e6812b11ac04a43f588d642aa009c49900250fae24d8012811b023400943e58912004a1e9c48b00250f3624380128783144400943bb8b82004a1dcc51900250ede2428012875b120c0094087810e004a1c6c48f00250e2e2d7801286ef11fc009436b88fa004a1b3c47b00250d8e23c801286bb11dc009435988ea004a1abc47300250d362388012866b11bc009432f88da004a18bc44f00250c562498012861b12440094301891a004a17fc6b300250bee356801285eb1d0c17140e981d20b92178c375061902c632980b085132084050406180c20a22174c1c7062d0b9e22882de85cb010457a42df8ace04f216ac9ad02790b4e0e3910485a30184144886712260b2434686d30e4d064e1ed8192859f10144ca42cb87120b2a160cef5069a39c215fc48100250a9617d801105fd0a1e2dd80128307051c20381750306174c2704183873a060c33287a711d500663ed80190fa909b601a810b0b8e170c1b8407380e623ea048c091002506960f783348147028c18a41458d2a183433085c90d8a1d543ea84390a9a1b7208ccdb7028a354473040178c1a198431a801709461a648b0401f8746263200bc1a5069618d40f8860d0cc2168c136846b0b8e12bc00f82870d76046438b83390c9a1b6400b85f082330b9c31a81f1015e0fe408c82a51ff644fa152c1f1019a183431a86fb062e07b409f82070a7e21e41fe8bdb0ff22a6a08cc60d0c6a1bec258831703da0fe40f882a505021e4c15a913f02ca0b44872837710f236dc08b81191cc10a96122863507f20a043c982b5227e0b44872837710f2383c70d8e2711d237c2143d0af21c21f82136c63504da1d544d7426d834a173c00f8f53087506961a5863507f207c430686610abe09047a685c90ab61ddc89f86d90cbe1a6409781bd056a1c5a097c0130cfe0ec4054812e833f16cc1d181ac8337252c0cf819b034a37da132c12f0025067e7788ecb033e379a09bc1370976004a0a8c2c3070215340a8424d8a1e004a108c06f054a18aa101cbc302ee344a0fbc3a503ed07e61ce807883ef0e8c60541df89ae1ef20ecc58d02150756009836b123e41c20e1c60506b2070a0e3c2a50c1a00b20e2c74303830cd401641a98c2a239a0c5c71d0c920d9c76f414385aa051c0a14187874a13720a2c117022a3742097c18b17f6386423c8f828127024c0094035897200d400941278ad23a342698e8e821712d4167801280bb3afc00940538856004a01dc5830bb61602016c1f903b2053c1434025802602a4126401380760d5c0298cf7141a00ec67a805d15d200b4012801319fa0fb41ab812705a60a7c08541278076049a02ec03b002601748ac40538076014c093c40f002633f436f826480bb0444093405385a600ec0098cfd0f2242b42d9812f007600b4012801319fa181c0bc8c6f0282051402984cb07da283c0eb862109ce0e34427885115d220cc41e888911be0d540e381ad0b0630ec05e805d05d2))))) (q (q (q (ReplayFast.packedGroup 6 0x8942084255803205843ac82f70036170c2e38255076e0cbc70d825d8b161f8212ace1901262cbc6018c15070610420efc25d04aa0edc1d68e20824f006c2e38011026604c409381df0eb621720efc01b0b8e042c2c5854103be09767c28e1d07a63e620efc7ab03bd095670c830d1f0d08b62c68f8e84030204085858d03f6065c77383b71de507ee79683b71e3d00663fc801b03e2006207dcc1b166a03ec5c541f7988a302c6868b6303ee0fa406c40a1825606d400d401980361d0c00881fb0fd62834020860d014218ac099827102c6171c17d89b300323bcc6f583b71dcd07ee3a181e081f7100c20840a18036004430683f302561b5a021c0a10022006c1d1839d01f60bac02180791852318c0fd8ca1062607c45a541fb804232940f0c011003604ac1a782ba808703ec17583a30142010c0f081f5803600441b782ba83c300846898c770022310400d8d01062607c45af404381f60bac05082b107220e8c6348011186a334400d812b026207c45a983131992182c1b78043208d03ee1d180a106fa008415281870cfe301c20583070f3e230445b40a180420bdc0c383a30562301a045d043008101ee38282548043004403d81e706ca10640f7802105ee0bbc03d81e70ade1cc437690fb0dbe0284285818f075e205c34083fd011603c42088b171636249c58e408ba1f61cc409d82f7003600445ab812b105215444de407b80f6008400d812b0e6208c203dc0210276168c045807b00420bbc008801b03e205dc31081e10812415c427883321f61e3c6a680fa83c32d146128c7507d220441a340fb96ba30fc1aa8cfe8117006c0f8807b0042022c07d838303c103ee010801b0b9216cc03d817705ee00444278851106620f407d8b2d17ce0d5409d8c0281f70e94224408b9216006a03dc1ef002200841778b9705ee2e1400d81f1026201ec5ab838b01260bfc1d2808b035a1bb44cd408b907620fc419886d1ef609745dd822d04a62eaa03dc01b03de00445c681f1163e03c4211884711aa03ec2008040804301ec0f78021076a01040f38b1f08023d345d1839d0b66022c207899b17561e4407f408b80f607bc01083b50082079c58f8bc308023d345d1839d003600445c685b30c961f943f383c50f1e1a7407f816b13361e5c045837307620bac5cb831303f62eea045c1ef00222e345e182dd172e0c4c21a407b8042079c2d981ef0022006c1d187f905c20d045ca8b271e9a01e41658bb5081e24cc87c8749078a1e3c07f816b00f606c417582dd105501ee3ce8797066615240b080bb0a7a034a010c1e7002200840fa87eb0082079c13b807b16a610bc4fd8b4b1e9a2d7203dc1770c4216cc100808b00f60ff443542018ade07bc13b818f03ea1fac02081770b66006c1de8f4d193221e41d587911e1a3c5c2e4820105f63c3a1dec277003607d43f580410c1a15bc09591870b9e0ef421f82e70fc110fe1f9856f102e258417443bd993227ec651427783ea1fac02081770c42079c2d9801b081e24cc87c82d507b21e3c13b843f04e205dc31085b316962d741ce83bd0ac509de87c879d0f2e07d43f58041081e0b543a4817703ce09dc5a5839d003626240f78131230e10ec2e4814516b60bec1268f2d229a3e6213bc01b21f21e743cb878f03ea1fac020840f05aa1d244c481770c4216cc008807b185204c48c3843b0b92051465082fb018a093475241f583ce15bc0f7801b03d209dc03c81f502220b940088c450036411415d8c7b04b2145428941f587e63d3449981f484ef05dc31085b3030601ec13b8cd080430e8c1b280208893024c0d6443f80f60d1c651443b8196034a21ac0eb177510060f78011171a16cc07885250c0205244a9910708022e8a212c4251c9d10ae1a881c9208d10961b18fd8883b0d5c7914401908e2354200829084ab006c84d825507c510063b782de87c7435c00d424b84963f4c72483571f750f867f483b71ca10e861d683d31c8d006600c83a087bb32943ba8d08876734cc1998c5a870f0e1c7cd43a18cc21b121c7c3b7071a3f021c3ce23076e3e2200cc6470c76191400c424b84963ec41b18e3284970edc12541ef83de006a1c2c39f01b1077e71083b71f0d049e2b481df024d0966008804104b23114373838502c10e0620e87e486df04ac173904686cb0f7c1ee808286773f947e8912f1e5d0c867548ff509ae3f8a0e2c1c51ca10b6e721897f1c9d0b6600d802c82b30c1c18f8158821b3e647c2834d1f1d04263b18f608173043405c41058c1643e429e85df0725038630581b9097e17c484a81a70b0e140434e87690f4207bc30581ed0726041408488c305b2172421a8745218a003c38780e085b310542e7862f051606242f6810a8577182c098812b06a20aec56e8714859f14040038194859b3c0408542bd8b8e435a14dd06f2131062e0b1818a851b0e04383427d850e014c71642619c6a0cbc720424f9f7a3f541ab8e4a849738fc1978e488453269c16f422193521ca43a442018d021b3a0facbc305b234320f5c6970ec61d243d0413d86f6166a096c7ef025a04f4277412d8ff205840a780110fde1fe40b0842d17a61fbc3fc8161112e3224582812d0dda338a0f3c1f10035073e7298feb06c63f720e2ce4509ae37620dac5c708b2423a0c0c9310a12129411840fb829208a206cc2870126) (ReplayFast.packedGroup 6 0x4402182ef0d9200cc01587ef02760eca015c03303de008400c801b00860bbc3648051066600ac7a6807b196a0b2c18e8cde80f70494021c07b003600ac050805103de008400c81e716f22f74201833302c203ac021407b8ff2006a028c01b0022006401081ef1726100c0f380830056014409d8c4f0c0a21146178f4d0fde316a028c0110036006401087f918b1010e00d801900421fbc6a3401b8036079c021401b8042006400d82731a25010e0988019004200ac7a68ca516be07bc00d8d13177e060c66690f90e921a743cb843b0086340200dc02100220064620802b05ee301c00d80411e9a0f9c652867f16be082c128813100f6340200dc01b03e20084008801918820bbc63b828300a22d7a021c02100220064620801b03e241145af831318ed00ae00d81f101b2022c0218019004207bc01581c501e100ae01582eb01b2022c02180190042100c06e8c1f013634f206ec7f9008500ae045804303de006401086c9014200aa06cc043004200640e4808b8086006401080a1011602563f78b7b02561542045c04303de006401082ef0d9200441b28417113a20cc06e8cb3066604ec696404380420064008801b188234245af804305ee0bbc6038c77029a0a0c09d8ca51a0213c437186eb0115010e0108011003231046848423108e203446a888110860fa43008149143a07bc5df80430b46044468985cf0066262c14f87eb146a05cc666804121f2103c3a4878f05aa1c7c65283dd1cf605344e78323041e08343e385e10a4e0efc04a86ab0e9a0d6c194405182760f5c6804043803607c40288043006600640108011003603ec6208b5f07d2036460382f705d606c207dc0510086006401081ef00220d9407d8b25070a071417b8b8881f7014401980190042100c20887ef04222dea028c033003200840f7801118a63424078840303ce2dcc1998d2d027603ea021c133003200840f780110066010c6298d0901e2100c0f38b7306660f8c6964043803607c4028804303de008400c819b05de070c0e281c98ff22de20e2c25f0ff20dfa0e1c2ef0032008400d8d130fd6461c020419b80360a943ac812b0461010e12282f705d6079c02180190042004400d819b036103ee68487f91a79014600d8019004207bc00881f100a2091417b82eb008603ec0d8cc411a262d7c63b8313092d066e00d81f1003200840f780fb8d9200ae3fc802a80a3006c0f8812b006a04dc00c802103de0044028819b01f6381c5998b89180e3064201825e81f7006401080fb0b7a306207dc01b006a04ac0cd8011026e014412380fb075d066e82782dd046103ee00d837b026e0044316918721f2435c31587490f2e179c07d81c9053610f484082f081f7445c3db824881bb314c2088082805700640108d3d082207a200cc01b0032461c06e8019003600ac09580fb0eb208c207dc02b01f61b8c2a740fb8032006c3158019003600ac09580fb0eae08c207dc01b026604ac304801901f63f947278959024f0c341c785351fe903ee095801b0c1200ac0f882ef002203ec0938959050d049e5ae8cff187e145463a40fb826604ac05080fb1f36388c4ac838c81f7071401540dd8036004430584bf025604c421584f281430e7c0214087892a0ec2015c01b003218ac306802b0fd6015e3fc8040805703740f38087047a058c0198019025604cc09880a11ce637a47578ef11db200ac02b83b107560a04131824506923be476991690d0e2ac2050c0a10775021e00d81f1010e0376506801a810f02840fa81610032021c1dd81ef002204cc09880dd05b610c429a90c7088a1ecc19083a722060c340cd40dd9e82217409b408783de00cc00886cd03ee03ec04983bb05fe04cc7264019810e078400c40878276006600c8033874a010a00cc01b0022006410a87190c1a19142e3885d010e03742e181330216162c2c6803307620eac19c82630446114a019c10b0b1a1b8c16f82e9066e1b640f2803305460c341004019803607c4099808701ba006400d812704f2042c2c6858b04c606c482183aa8363183411187da824f006c82183b0803303740938225010e04c46b8801b0c52037409980190b86171c0f7801105ee0bac13c810b03ca12f40e181b1045a2ddc4c881d118a908b63f784111701070e0088c451a1a2d8c12c8053018a05240e142258032058410ac1c501b9021e06e8019010e05840e2c2f7024f0ac41d740878036171c2e183710cf63d0406e812705a609d41b68b83062207c431d8659088a00a42c989510a6a00640088225038a00141168093010e065c10a885920aa240412a851b1d4a08fc7f442558b460cec11f8e7d0b1a3a7a11fc1fd052a020c05e81410ed908b613a800506e219ec7a089510866391c7248295010605243e78c56838b006c2e381c5061a0d744ef8dd309ae38f20e2c01b0b8e07141b18197045a163c2c68fdf0f463f72116ce8109ae3cea112c01b0b8e0894116830d1cea135c77e422d9b9e135c6f642259de61ed477b415f9bd60d746f2412785620eaa06ec0190036170c2e381270a6a2544863836d088a0dc47a08593001618ec33d80dd02be089470e8f3f06ee08b2112c30d1ba2135c71140dd82c20bdc177823f01ba30545f8814b0eea3b7a093c1330032049c0b082ef05ee006c2e185c703de07c40ef82551c3a024c5978c03182a)) (q (ReplayFast.packedGroup 6 0xb0c72c85f11bc200e427d88590272395a001c30d04ee024c141808900fa0a1c053836d137207142ad854b1dea065c1868315089a00bc7bc80051fe20cec16180390d3e3b0c42c8fef202e000a143c02f04f502261868315089a00bc0e9858500fe0db41b8863b01110a0e18683151fc909ee344811b83da01fc02591830c7e18ec08d844684ef0c347dc4261895625420afc15f1bcd093e3ac8274846f09e487c83ae833708dc0cd8e41061a3f5211bcfdf046e39541b18fec846f3f7c1dd8ff91fda0cbc7e290b7200600448a187b91f4905be13b853482db093c13083b706c63eca07cc37706ba379a079c0f302da05bc07c40f383fe1ccc3708869104a08dc0ba80f284ef07140c142758d2a04c2139c67f0762077a136c52f0b9d020e172808315a5099e1ae8f1e84bf37dc6f983ad1bf509667bb834d1ee50936048842080db071403640dd84b2093203dc07b01ba01ec12f8e2d065e38e212fc07b06c60edc7d5425984be0c0412c425f84be0d6415f8fac84bf3edc19a8fce84b309341b383cd1f51095610e802104fd094e1da8bc484a304c406b8964846314ac118424d849a3ed47d5835d1f7d09361268fcd069a3f8a126c32f075a3f5a083c10705b1092629d82d8847f410c16c40b381660b62032c06505b104f609e82d8846341ec16c418183020b620dac1b505b108be15e82d8820b041416c40e181c20b620a2c14505b1005e00b82d8816302c416c422da0a20b6202ac05505b108ae22982d8844b09b416c422386f60b62104c20905b101fe03f82d8842b136416c42138a7e0b62108c5b105b1083e49982d8841b224c16c420b916a0b62103ca0d05b108065ab82d883ef461c16c41f5a27e0b620f8d0d705b107b61a882d883d310b416c41e1840e0b620e9c5c305b107462e482d88393171c16c41c58c120b620e1c62905b1070630782d88377182c16c41b18d3204c20d2c2b709d9066e1ae83771c95064e1e090b0830718ac16c417382f205dc4cd87ef176d053638e818f15b2264c78a41479e363c8c1a68f2c827708ac16c40fb807a03ec016405d896e0172099d05305b104c636680210d8904b61a1832b0ae904ae48f800b119d044e3c18112824b0cbc6fa411f81220ee408f411d8fd6343a083c3f708a61f6c3ff8763103903ee126803d019903761c68359057e38a206bc6cd00421b3a016caeb020e2a7c01680d7151e0374571840f09b203ea06bc11d01ae033208ec7f915d5041e575814f0201037606e80fb8fde2c1206ec02d09b2104c56680fb07124454808889b024604b455f40d7829e0472041c0d715d60e742d9802d112e2b2406e8a8b03da041c54d808302ee102482b81d310a2052c179883d15da2abc0d68b57012503763018985029e2a6a06bc0dd112e2b24113802d03da1a3c06b8a9a81bb00b43b983110b66225c564812515da0da42ff8987151623440f6901101b904960168897073a1dcc18885b30f9a2d5c08881b9082a07b484a8a8b07f6181c187814715be0aac1298303223904461e7802c820f1dcc01681071252404444b81ed1592037682b8a9a81072aec06e8abb019e138c088808301fa2b040c682b1157205d42308a9701ca2ada07ec0fd0059044655d80cf01f7138c4e58100819f033c55d40f18a8a008436640cf819e03763f78ac6819f033c06e8ab681cb105416a40dd87e600b430687f91e9a0334560841f053a291455c89fb152d033e3f78ac7005a033c06e80e5126e2ae2072c3ff13310376067802d1116215488a80e4819f16cc1cb808301ba2ae43c880ce81cb07b454b40dd81061fbc4e18ac715820c7408040d99552031454340d5a10a00ea059c5c70c5502861a586350eee197c120409b813a253204ac0770215019e182819280cb18242e4855d0a96156c84f405b8aaa0c9a02bc14f03da070200dc01b00ad00f61dc83c102c1008601082790ce219b435f86c10c76016c01e81c080b73e6c7dc827b00ae391c22683e5033a0cea01ec66d0ce214ec337909b0ce6008400282790d82196412280671b5e3e747c28095007a004413d8267013638747b5826b00b63c2c0cb8ed70142216480b80651f3e22c42c580770d02065475c83490e92103c8a88373045e13ec1e8825b07022b6407781ba814300446d78213214a3a3c147804701ce36a486c80e50c1e247c2638ab280cf09ec338866f0042019c3dc8fba80cf0084338866f0d821ee41258e4900ce09ac0ce8f3081373e147cb83e51c3902567c28f8f04f60d5c70e408b8c82428a034c06908ad022606a833a80f701ec7da8e2b06d63ea203dc07b07ca0d5c7e6407b9c6e0cd4721405780ae3ee202fc4fb1196017a028c0510199019e72483e51fcd015e7e883571c8d01463fc82e4808700cc6a0402b8ada17c4023815b0165008635f81c10cda19bc84d86710d8214ec0158021038214ec1dc824d00ae2c12015c7eb0d7e1b043368671038219bc015853b02c20f0406681a503e2010c03380510ee200ca028c1c1112a242c3f787a30f72080c0008f8b229a3c82021c3c1019a070415f83b709aa014c019889503d202243e88847107a1fbc3dc8203035900ce3f78d0c8057070429d874f004305841e080110199006e00d832f06c638c200dcfaf076e38f200ccbbf02ea3332008c01b004200640f38043012a07bc01080190036) (ReplayFast.packedGroup 6 0x53c026415f84423f847af90dd0f421f820a3c3af21fd02f61c88ccb1756148466640b1837602c2026c0110dda051c0e490fb102e043439884a70062080444b804d05e6070c0f980b10e3602f4031845b1462369403580b6816312fc28f835e809b1cc444b81810dda0ebc0a381c921f6043436f83c3079600c410081f3009a02c405e80631b490136441833f055e01320a3c183038204e60a7805e806300440a7854f0d7a088436181870a9e1af41108141031e1b0c44b874302720ebc7888f0b03e607040c184a9095e3c1c6f886630062134c1fa875905f222ac789828f0de104e609c8141a0d602ca09cc0af0a9e1af411080f9036605ca093ce6d09a639da092c3ff1ad5046e4ba8a8a822f092c85a8115839e04541bb835d1c91045671f830d1fa501761188011064a22a402e410d8dda1a0207cd0fb0e6207aa079d0fb0e621a8c3d840d9804a1f043dc81ce817b08a411f40718e461f82014c02900e102b68b5878c814712fc4d5835e812701ac3c6408d86a633a40ba8bdc810f07bc0574083828e021c0418f1881133cf41ae8f3080e301c46fa402980523c941868f22805700ac78d841d1bed00ae0158363076e3c62043c3ad065e3c92041c267028d018601a855d00c101f61dd8e4d0f82387a030c06100b10096012807d1f1e0c347c9407d86ee0d8c7cc406180c23cfc0cb81a306c63c22038cdfb06ba37da030c059004a3cfc0cc8dfb06ba37d202fc01103e501660af80591dda0d8c779405982be03e41868eea8097006c2e74049a2160a9201bc25f03f60f4c1868f1a805704946f9401b802200ac00d83b1006e07cc2eb915303a2004400d83b1006e07cc1f8815b075e0c1c01586cd068a1e0c110403783a200ac6e186cc8037074401586cd00360044054803704ca19fc0c383070092370c0f940498bae056c1f88049067900de0e8802b0d9a074c34c86cb0c7e209a015c01b03a2004405481d3021609cc01581df030e0c1c01783c3081a07cc2eb815b05ae0ab419e402f860e01f440589ee80570ebc0e880110152006c139810b03a64114207874921f20e4c39b8113059e07cc0db85d702b60fc40438381043e1892014c36306ee3cb200dc01b005206dc34440298036008e008828b03e5006e008855d0a96156c0e881c5014e006c1d8808717060f241f883af0fca1d248ce85f103e613fc0ca401b8036074400880a900ca19fc01180fb1f32093470e402383a20044032801b03a615742a5855b038a153c054867f014e02bc8668677004600a4123802b0122046481b82c3004900ae04187ef156900a644b82210475009670e8e1b06ba3882011c0a903d228e401181850126009403e815f1c4a374418d80a28047008c5568a87005a03644b5402381220e546e8401b83a219c436588290d2a1f82007c10d001e0cbc1d68f92802b1a04414400f9f0e0d747c1400380e2232c78040018006000400d80090a6a42d402581ec801300540e2800906c60dac7f281d30002006c00187ad1dea152c017800f0be2065c797867103da131446789a903210056000801b000600247e8838d084a1eb4777867103463e5413c846504420eba004c0110011003e0258015119d002672380090002006c0018e3d06b21094017800f0096005685a818922b9003e0f680098002006c0018e3d1c8e0d6421287ad1bda19c405388cf0a6a03ec705800f0052012c2ad81d31bb602bc72c83170cd20c6c00483c1022a37841b08dfd02ee05e46e18221175d002607d802d002a002450a81f4802b07f40a080c5017a1ccc42f8216801303ec544800597061b7a001c001000638f4723835d1ca1000e001830d06c63f6a001cfe906ee3f42000c00300020e841f040038002000c0028e47057e070c72740058002000c1f283b703863f92001c001030609ac2148249004613ac001800500fa38540ff891f002a00bc1468de11bfa391c02f8e5705920044057816902e2376c01b81150011008e002891f005e00040c1828d04d610a4124869908ba04c4008875904f20a04896910d075e00ac7aa85d703e500160c1802f11960972001c0010306168c2148699089a0edc19d80610002060c017828d076e3b0c22685a30d320cec214807d1ef202440498197033a3bd41c3805f1fde0b240088279208a2aaa000c02f000207c412484bf03761a240f2811a8003000c00080051f723f0c1c7826b1e42008c27e84fb098e3af402c80618b16067411b838680b3000c7dc838f00023f0c135807d1eea3f1c164868d1f72045c7908059011a065c0798ee9015a3a740088168804700140018fb9071e00047e1826b1e4200bc01189ab00c2065c02f8ee880c3000c7dc81c3071d008e0178060800b000c000802f000a008c10485351fd20e34093806183860792011c02f137204ac0e28fe90be20e342a58ff4800b029c001800109fa13ec002807d137204ac7f48023071a3fd42ad836d1eca3b1c7fe8f7d1ffe3bf40309019007100162f380030002118c0c1912f03a60db429a8efd032e3cea001c0011c623944338800306e2110c0e2800b123e074c0c140038ce200bc0f6807f0096460c2a581f08003000c71880011c9e0c047234001800a074c2c58001011204843d28e58811300142c2802f00fd0016354802f04f601f470a802f014e0db44dc8e0b004637b40e2855b0a96))) (q (q (ReplayFast.packedGroup 6 0x43e43ce87970f861ee43d7837d074a0e8c1718029003a00cc3f5804103e500ce02d87970f3a007420782d51a36344c1018b6318f6181c01983c90091016e3cb8739093e08e4089821d025a0952024c1c50812415c137884f0a4620cc36e80a506e900ce3ce8088803b0c1c0db83f102b6175c6aa831f003a0f1c312402980c201243f580331a26080c29285ff0c4215fc01488dd16c6234c1f8902b027e055a024cd151a1e267c024402fa1f21e5c04187c30f721f041be809301ca0c1c02b83a507460b8c0178087037201443f58b651a1e0a4404688d907b214a44258157065a0b1402d807f01d1014668d8b63124a3432017c1c5013a07bc0668051037243e43ce8797081e04c40178091004a01f42ad80652176086c0d280d2813b03940dc90f9081e1fac172809d040200bc04883b9004a01f42ad8fea80fb43e43ce8ff700fa0114102409d838a014406b4093873a020c04581ef015e083c1ec840f042a07840dc874921f21ee43e080790ff230a45a58ad3017e07dc0468ca303a20ee41678145004a0ea4752408d92120a42045c08307460e740fc87eb1955022639b815881071f0c3d786ed0062001444b83a30722053c6668c6913362eac06a905680a307440c140498a422f12014c17b0521009e31980248003009401380290022173c0e2855b0a9602bc0f981b7069617c40308177000219dc0b38862800300040458f2e8053009c2e780250ab6004405781f301f606dc1a58441034a0184000817701163cec1ae8f26804f173c012855b0dc606cc03080270f6a0454014835d002202bc04581771e5100a62e780250ab61b8c0d980270f6a04540308fd3002202bc04581770111009e2e780250ab61b8c0d980271fd61f3c0088028808f1cec0cf402980c202bc028817701223cb40458e44804f173c012855b0dc606cc030874f0052011400880268053173c012855b0dc606cc08a87cf1a8e05dc06c87a3005245340cd4027815a03ea012c10b00220094013810b0022009404580830092011c057817700c21d2420782130ac207ca030c2e104a5011e008802502162414041808d0ff205f2012c01101ba173c0e2810b0372009448281a7212a065434088170d3a13fc2b94025802203742e781c5015e042c0248057129e0094002804700c2024c067802d018a046c18e809e8127040c18e800880c30374179804a804b042c02b894f01f600940308161019a040c06081e103410186030802d01261fe408d406180c2024e3fc87eb13d603a2030c7f901690096012804680b3109c51c40498022042c09980930139003e43c83ab001d011e74f8ea1075a3a5a002c0050022113409c8057004d00e60f4834b07f23fcc0d44027912e0c2c06440259d4a0d3474c400580221134002802503760d7c25f875509ee0924869903704ad00960028011089a0094037804b004202bc01385eb01620f542814027800a113401385ef0eb2140a013c005089a0094037804b0b9e07142f884c5037a009c3b1844d004a0014037804b02da15e4015875905da22b42844027889a009403785cf038a00142f884c7002215b401380390092353c023404981221134012806f0b9e001402586b9002202840b480a68073089c0ad801f00920992013c025089a01bc2e781c50ada001402585f1098e00440a9803901c6009c0aa8059000a011e3ad8091004a064c0d9800880730094226806f0b9e07142b6800502ba011c01c80610122029e3ad819300110186226802500de012c002801100b309e400f826480730094226806f0b9e0714002804b0d7217c4262875b08710096012816f0009009600288cf00160044226804b05da1d640a780b6800b113401a85cf0216156c08a87b5000a113401a804b05da173c085855d00b239140cb8029115a0322002c44d006a012c17685cf0216156c08a854b06ba0d8c6b1807f014e001413f802500c2090c3d48e54800b113401a85cf0216157402c804b048a156c08a835d06c6152c6b1807f014e382401c8859202e098c709886f069200141d5407b8fde265c5ef40778fd6014203ac3ed1a3500664cd801880df12cc03d401580de305a004c01102e2053c004817102ea032401888970616155c8109037119e1b7c39886ed21f635a401583cb0786140c83e8697056604d401083af054e04ba004c02d02ea05c40a790ef001201dc45890fa801305d41358171029e1a640188091112e1cc437690fb00ea0cc42c580150b9e0acc1228def1bba37fc3ad82d1001105d60b88175002206040c384c92129061e0b8801102ea06040c390ef00621bb487d83310b160acc01b418780621cc487d814f0eba43bc743800b0ae106060c0814f030b225c01880c90e62155c743875c8303225c018810b0192053c1854175802200c40a790ef02ea1bb40c74175840e0ac48818445214607620b9c137137200d20b8c1610ff2144c68341658cea1d8c1c987a082bf145c0608d4b1519053606b82750fc104660f380ae816314c429685ce80db14cc136404d83a601b2018c04d029e00440a0803100931bb41d5403180621d5c3f08749094e01241798011029e013410088170d0207cc08c80b102bd04661a58c1709610126398804d0cfe00440a780310402225c3f3874905120f0c3ad82f9055e01240f48141015e05340c082470232062c0b281f4809b) (ReplayFast.packedGroup 6 0x7040c181b707f228e431a822b019619d415a808f019e02b40a88aa681d71fac3fc90451a1e43e463e85250f1e027c844404782ee011c88a40d7812206ba069c0951abd011604883bb007a390c0228e490f461ed472580d71c8900a63fc87ef005103460eb805e814b07440f840418ffe0ae451880410149032e0e384bf213a0a4c0654031834e06e40f8803100fe06543b4858880ab03bc127835e801f07240e080d1036e0ac402a85b50df60ba4258800f09a201c2068c0eb00ee034a05fc0ef049e142205cc459027a06d40f18068807f07040f8834b0c6a00fc3488675120e023c083859f0d3a1bca051c133208e028c02080d1017202fa003c18f081e038487c8007000100561118015036903ce15c87e0809b06ac057401b803e343c683814901e5001600d80050099010e0028042802300440a04051800a0142024c005009103ce0af801a80c300140304001800a0002078c005029900be008802e81df00140d8409b8022026a075c0050261039e08f801a807b001401e801a81c700140d040e1800a03c206fc3b90035015600280548123024400d40d7800a035a06ec1dd0035036e081801a81b3001414b40d5800a08f204bc005012d034e0028956819f001436b40cd800a240a064c0111009031e1cd801a815f004405740c580221282060c005067102fe00880051ff502f60088d4e816f359c00d40b5800a20d2058c7cb003502b600890f68153004418540a7951a006a052c011016d028605f801a813f03bc00d409d8182006a04ac5170035024e00880e6811f001438b408d800a1c62045c08f003502260028a46810f00146784085800a3432041c0051a8101f60028b7680f700145da4079800a2e8203ac005178501ce0028c7a80cb001403c405d800a318202cc0051729012e0028b62807700145934039800a004417e402d800a0582014c005192d007e0028d1a803700440148039018e2bb41008f4d208a2b241dd801f0076138c00280110072031c5768f4d15a6006c01680cd00962a2c302898506262a6c0098aba8097004401c80c715da3d345698d95042a2a6c207842f15bd00ee01d80570b6a012a014c005002200a2025c0110a56071403281f30be20fe431a86d90ab100ee00880fc802f005c012403980220014080403788520faa00dc0050022040400d4031800a0382015c0110b9e12fc0dd807f03ca2acc298808511860c2c02590da8043004400281d1097e096c344807f0482403c11680851ff5006e002801100360414014401b800a004400d84e315be008454d89fb085e2bb45698f4d005100860028011082a2b7c00d84e302f20e442d9879100520b546ca8ad301fe2a2a00dc005002207c40e98aed018e00a200ac1e30029000e2528002802f074c02e4015839230e2009c1c713d5003600d8c22800b1cc487d8011029e43bc0188139000a173c2c585090dbe0f0c088820b2012006c3ca81bd112e010405b400b880e1712002c011001a04ec0e980050232168c005805721f61bb43c780150012005c35480210076238447188bf1082004c0d683c1117500860bb807b0031005e0088037030a009200ac011001a04ec0db80a1069600e400b8f4d0d460052006c0110276074c02b81c1036e003425f8c0f04ae028c1cc850708ce225c86d868909e500360db82988017081c0e0818300ae002c008811080170244005800d0056008401bc01b0e6243ec079875d021a0bcc6bd4021802200b42718057038206dc00d812b004209ac14684c509f606f4150841b02b6072c45d8993075628f2015c0f90e6243ec3ae86a302c90036008808100ae06dc329834b03d2016400b83a90abe43dc6d481d501ee065c01b400b8022015c0db8299005600340058897021e0322015c0110122138c04080570dda43ec0c78993021a110c015406f82924092027c3790049012e00585310b0e0724108804b21a645040cd87a3022d012e0e4835f02161a5425f822d021604a409840359f3e1eac7cc401b912e053c03e801b01be017a00dc73100620044877804b00de013c00d86cb0ce646648868011009604bc45981470dbd006e03a8073006a006c085407380d2012c037c58b21f5006e00d8f410eb9013e008807d00ea18ec397807300de020c231804b02e604dc0e28443009e036c0f94083806a0894025407380221cbc31d807514621adc6d2845b0aae112c00d803480df004434b86990a06142405b85eb0aae01cc467804b00dd01f600882f880ef019400b4075802200c40544069802243ba032c011206d0136008852b03a602441dd82fb009a0944726405b81ea01a2024c3df00e901162ad81208043012c01085cf038a26ac2f880b107a90106035809480671d9c0ed402f808a1972001c33100061f8200ec011003900a603b80cc803b0e441d18029003a0ac43e08cd110f222ec3f58cd3038e0b540728413175631a407780b3029a0ee40488ec106163912014c01d05621ee43d787c106fa00c4103887902fe0e8c1c88011117600a400490c711e60f047db8fbb1d563ef2014c01d11de07c200ec3a3003a21e401482d507fa3d3407287af017900a604183a30722334c3f58cd0803b411400e802f081e020c3dc808b03c2083c10a83d903e60e8c1ce81f9194a2d2c6148c63011a0c4c65180eb194100760178083081e0b5403083070e92)) (q (ReplayFast.packedGroup 5 0x5e3f5800a801b0004014800d00161fac0308c47212a069c20a80a10066029406f82fb0776024407380e1059e20bc00b88bd006d00ce006800b0fd6311c05081bf012602340698008805300040068529001600cc014801d0fd60184021800913160c4c0b582c718f900ce006800b0fd6311a014c1bf003f00c402f400d8ff2002e00580330072007c01e804307460634659800d02d620cc44e87ef00ba031c6e5812300ca021c1848028803f00e4019800b037e021400f81490ee200740288021015e072405c403d807200cc00581bf074600f4032871d02c6036406a87ef0042020c2de89c31df60724057403d807200cc005803d008600362de8149016e1fbc006403d8066012400580430c0232cc423883311aa22743f7803d024a021a01ec2b1009900e60198049001620ec4198c6d008500ce00080330046004c03a40338046071c00583a30072019401e8601031a32cc2de89c30eea050c0b58847015e024441e88d5039200cc083403d8002004c04c40398002008c005823505be08fc016876f0ef2181405887ff108e20f446a803301ca0262019c3a3031a16f40a48543052205ac0108523015e072422f859a8047411401c40218776035a005c201037e002c05d809d005a008c099400b838a060c0df81d30042002c02f402183a606fc02f803d012206fc01080451baa02f484a80f1059900860d380f1005e013a005c1b9136e0154344818900da005c05185010e8d001e11781188007038c04b86ee800303440eb803f00d2002c0db801d03ae168c0e98119012200cc00180ed0a9602fc00080c500fe0112001c00b03a6001c04081190b4606dc0e0801d006603b405f8003002d001e00581b70042074c08c81d7007a02440bb80071bed00fe00580470b9e15bc01f81b70382075c01590450086002401e80f100a601ac0389163000602a4122801d1f0a3aec7db8fa904d2027c02d825880e3014c0488e2a80d70984022404783ae01a2021c0430ff2047201fc00b036e075c0158069001f18d449f800f0b9d009e04883f9038209f404d80c900d600fc013402b805607c2005c1c10166046431081830b46080400e8047027e10dc0058f5d07fa01c43f5821501d6334a038c1c101660464023813f086e08040568072808f0704059811902ee18840c185a3040206dc047807307f228e431a822b0cce032c03b80ad008e445404088510216237c226845b0afa05942918070815b0fe404289fb041e02d2039c1c1016604640bb81830b46080482280430a4a27ec05a90f90f1e4224137809f080601ca047c1c1016604640c185a304021fe43f5808f1a1e03ac4fd8cd2811f) (q (ReplayFast.packedGroup 4 0xd2c3bc86350cea0b9c079881702ca07ac06686a300820092009c00d0012000400987f901ca00ea009c00101ca2c7a006c00d00be004c00b87f900c9005e0008013001a02640a58775002b0fe400487f9042a083c04483fd00cd004e00083f9001a001c5dd8075174602541ce834b041e305c05583ab096207dc03b8034801b015c003800902c6004c0d38093001a1fe403e80d500ca00b43ba80db1cf2042406081270581003604981630012012c13880dd16b5001e00381b70c6a0d2c02b80cb0055001e0008007001200c458f4007803e00041d1823507f2085431a8d95041e08341fe86e30ff2016403c807b0632073444f80bb107a28e409f80210d42001a004c1bf00be0024005c0130045002600587f90002002400b8bc5001a072400a400d8002005c5e2800b003a00a400682f50062022c00d40298002005c057801d1a1e2f140df829111b2212c162803101d100761008008801b00043b78017178a069c3c7801d015e16cc20a81b9001a343c43283ef04320e04061828519a631f40bc840500dd00260008017178a002c06f82fb012210540709095034e00241678025005e3912004c0010016003400b8bc5077602440d390950d3a007417d80df000a1e546878149004220ec41f8833117e029c16283eb001202ec214870f09e9) (ReplayFast.packedGroup 3 0x80570002002400580028003001c1008001001a003c0048b1f000e3d345d1839d00ea0bec00283f9041e03c41d58019031e3c3a007c00100c100363fc80010746001c004803b00c23d3431a834b07f20854107820d00ca1b8c3b783fd011201e41ed8015082e0c1409f889b113a28e44428875017608cc345811911ee0162003c001000e0184003800900ae000a003c001000e004c031800d038e18d41a586750ef2003c02b80991776005c00882e701e616d401385870551005e0068013000e018c00b400f8002001c3fc802d0026018c00680e50132006c08c8011001e009a00dc56f002f0fcc106820f01ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32467 : (runProg 6 (evenMask 217) (s32467,get4 s32467 0) p32467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h76 h80 h88 h96 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32467 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,Z7835,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4471 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5363 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2336 45),Z6793,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z141,Z3566,Z141,Z141⟩,⟨Z1042,Z4714,Z1042,Z1042⟩,⟨Z1829,Z5544,Z1829,Z1829⟩,⟨Z2575,Z6926,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z335 103),Z3794,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R (R u88 Z1253 88) u96 96),Z4870,(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨(R u103 Z2022 103),(R Z5719 u96 96),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2772,(R Z7312 u104 104),Z2772,Z2772⟩⟩,⟨⟨Z554,Z4171,Z554,Z554⟩,⟨Z1415,Z5188,Z1415,Z1415⟩,⟨Z2213,Z6206,Z2213,Z2213⟩,⟨Z2991,Z7625,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3373,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z930,(R Z4534 u96 96),Z930,Z930⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5410,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2395 45),Z6833,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z189 u76 76),Z3617,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1122 88),Z4777,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1848,(R Z5599 u96 96),Z1848,Z1848⟩,⟨(R u113 Z2614 113),Z7003,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z380,Z3860,Z380,Z380⟩,⟨Z1330,Z5063,Z1330,Z1330⟩,⟨(R Z2055 u39 39),Z5770,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2791,Z7357,Z2791,Z2791⟩⟩,⟨⟨(R u12 Z575 12),Z4231,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u60 Z1431 60),Z5231,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2241 u111 111),(R Z6370 u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3049 u124 124),Z7712,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3439,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z986,Z4574,Z986,Z986⟩,⟨Z1756,(R Z5458 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2509 113),Z6854,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z262,Z3658,Z262,Z262⟩,⟨Z1160,Z4806,Z1160,Z1160⟩,⟨(R u109 Z1905 109),Z5643,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2670,(R Z7146 u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u12 Z460 12),Z3994,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1356,Z5098,Z1356,Z1356⟩,⟨Z2158,Z5848,Z2158,Z2158⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7490,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨(R Z692 u16 16),Z4298,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1483 29),(R Z5263 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6634,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7749,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1016 88),Z4655,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1800,Z5504,Z1800,Z1800⟩,⟨(R u49 Z2527 49),Z6890,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z294,Z3721,Z294,Z294⟩,⟨(R u88 Z1184 88),Z4839,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1948,Z5676,Z1948,Z1948⟩,⟨(R Z2731 u125 125),Z7248,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z507 u76 76),Z4036,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1389,(R Z5143 u96 96),Z1389,Z1389⟩,⟨Z2179,Z6002,Z2179,Z2179⟩,⟨(R u49 Z2895 49),(R Z7544 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z750,Z4403,Z750,Z750⟩,⟨(R u29 Z1504 29),Z5303,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2306 45),Z6743,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7789,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z4495,Z883,Z883⟩,⟨(R u29 Z1567 29),(R Z5368 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2356 109),Z6800,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u12 Z152 12),Z3575,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u93 Z1077 93),Z4755,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,Z5557,Z1833,Z1833⟩,⟨(R u49 Z2586 49),Z6954,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3801,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1287 93),Z4887,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R Z5732 u96 96),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨Z2776,Z7344,Z2776,Z2776⟩⟩,⟨⟨Z558,Z4176,Z558,Z558⟩,⟨(R u12 Z1419 12),Z5202,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2219,Z6251,Z2219,Z2219⟩,⟨(R Z2995 u124 124),Z7692,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3390,Z35,Z35⟩,⟨Z934,(R Z4539 u96 96),Z934,Z934⟩,⟨Z1712,(R Z5432 u96 96),Z1712,Z1712⟩,⟨(R u80 Z2474 80),Z6839,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R Z193 u76 76),Z3633,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1131,Z4784,Z1131,Z1131⟩,⟨Z1858,(R Z5604 u96 96),Z1858,Z1858⟩,⟨Z2628,Z7016,Z2628,Z2628⟩⟩,⟨⟨(R u88 Z385 88),Z3873,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1341,Z5073,Z1341,Z1341⟩,⟨(R u45 Z2096 45),Z5781,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u127 Z2815 127),Z7367,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u12 Z585 12),Z4239,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R (R Z1461 u96 96) u124 124),Z5245,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u12 Z2246 12),Z6422,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u60 Z3056 60),(R Z7733 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3455,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z992,Z4583,Z992,Z992⟩,⟨Z1762,Z5466,Z1762,Z1762⟩,⟨(R u113 Z2513 113),(R Z6860 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z269,Z3675,Z269,Z269⟩,⟨Z1167,(R Z4815 u96 96),Z1167,Z1167⟩,⟨(R u109 Z1917 109),(R Z5654 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2677,Z7165,Z2677,Z2677⟩⟩,⟨⟨(R u12 Z472 12),(R Z4006 u96 96),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1360,Z5111,Z1360,Z1360⟩,⟨Z2162,Z5864,Z2162,Z2162⟩,⟨Z2846,Z7496,Z2846,Z2846⟩⟩,⟨⟨Z696,Z4332,Z696,Z696⟩,⟨(R u93 Z1487 93),Z5273,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2279,Z6681,Z2279,Z2279⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7760,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,Z4666,Z1023,Z1023⟩,⟨Z1815,(R Z5521 u96 96),Z1815,Z1815⟩,⟨(R u49 Z2531 49),Z6897,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z298,Z3737,Z298,Z298⟩,⟨(R u88 Z1230 88),(R Z4849 u96 96),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1960,Z5694,Z1960,Z1960⟩,⟨Z2750,Z7252,Z2750,Z2750⟩⟩,⟨⟨(R Z511 u76 76),Z4131,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1393,Z5151,Z1393,Z1393⟩,⟨Z2184,Z6018,Z2184,Z2184⟩,⟨(R u113 Z2933 113),Z7559,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z776 u111 111),Z4414,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u29 Z1508 29),Z5318,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2317 109),Z6757,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7803 u104 104),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z904,(R Z4514 u96 96),Z904,Z904⟩,⟨(R u93 Z1593 93),Z5378,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2360 109),Z6811,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u12 Z159 12),Z3591,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1101,Z4762,Z1101,Z1101⟩,⟨Z1837,Z5575,Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z6986,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z353,Z3820,Z353,Z353⟩,⟨Z1307,Z4894,Z1307,Z1307⟩,⟨Z2043,(R Z5738 u96 96),Z2043,Z2043⟩,⟨Z2780,Z7348,Z2780,Z2780⟩⟩,⟨⟨(R Z562 u76 76),Z4198,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5215,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2229,Z6267,Z2229,Z2229⟩,⟨(R u60 Z3009 60),Z7698,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3395,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,Z4554,Z958,Z958⟩,⟨Z1736,Z5439,Z1736,Z1736⟩,⟨(R u49 Z2492 49),Z6843,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3642,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1135 88),Z4789,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1865 u104 104),Z5613,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2647,Z7057,Z2647,Z2647⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z3881,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨Z1346,Z5081,Z1346,Z1346⟩,⟨(R u109 Z2121 109),Z5803,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 (R u103 Z2821 103) 127),(R Z7374 u104 104),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨Z618,Z4254,Z618,Z618⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),Z5251,(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u12 Z2251 12),Z6506,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u60 Z3060 60),Z7738,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z999,Z4602,Z999,Z999⟩,⟨(R Z1786 u39 39),Z5477,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2517 113),Z6869,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z282,Z3707,Z282,Z282⟩,⟨(R Z1172 u24 24),Z4822,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1931,(R Z5659 u96 96),Z1931,Z1931⟩,⟨Z2681,(R Z7207 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z491,Z4016,Z491,Z491⟩,⟨Z1369,Z5123,Z1369,Z1369⟩,⟨Z2170,Z5962,Z2170,Z2170⟩,⟨(R u64 Z2857 64),Z7517,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z714,Z4354,Z714,Z714⟩,⟨(R u93 Z1493 93),Z5281,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6720,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3183,(R Z7771 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3515,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1027 88),Z4686,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1821,(R Z5532 u96 96),Z1821,Z1821⟩,⟨(R u113 Z2551 113),(R Z6909 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z317,Z3759,Z317,Z317⟩,⟨(R u88 Z1239 88),(R Z4854 u96 96),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R Z1971 u104 104),Z5703,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2757,(R Z7265 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u12 Z516 12),(R Z4146 u96 96),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1406,Z5161,Z1406,Z1406⟩,⟨Z2197,Z6062,Z2197,Z2197⟩,⟨(R u60 Z2958 60),Z7585,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 Z818 80),Z4431,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1532 93),Z5343,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6768,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨(R u64 Z3278 64),(R Z7809 u104 104),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z920,(R Z4519 u96 96),Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5397,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2364 109),Z6829,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z179,Z3613,Z179,Z179⟩,⟨(R Z1117 u24 24),Z4772,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1843,(R Z5587 u96 96),Z1843,Z1843⟩,⟨(R u113 Z2604 113),(R Z6993 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z366,Z3829,Z366,Z366⟩,⟨Z1322,Z5058,Z1322,Z1322⟩,⟨Z2049,(R Z5745 u96 96),Z2049,Z2049⟩,⟨Z2784,Z7353,Z2784,Z2784⟩⟩,⟨⟨(R u12 Z568 12),Z4215,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1427 12),Z5225,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R Z2236 u111 111),Z6350,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3041,(R Z7706 u104 104),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3432,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z967,Z4564,Z967,Z967⟩,⟨Z1752,Z5450,Z1752,Z1752⟩,⟨(R u49 Z2505 49),Z6849,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z244,Z3651,Z244,Z244⟩,⟨Z1139,Z4801,Z1139,Z1139⟩,⟨(R Z1869 u104 104),Z5633,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2661,(R Z7120 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z440 65),Z3985,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,Z5092,Z1350,Z1350⟩,⟨Z2150,Z5812,Z2150,Z2150⟩,⟨(R u127 Z2828 127),Z7379,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4270 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),(R Z5258 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2256 60),Z6550,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7743 u104 104),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1009,Z4607,Z1009,Z1009⟩,⟨(R u103 Z1796 103),Z5495,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2522,Z6875,Z2522,Z2522⟩⟩,⟨⟨Z289,Z3715,Z289,Z289⟩,⟨(R u88 Z1179 88),Z4831,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1942,Z5667,Z1942,Z1942⟩,⟨(R u113 Z2713 113),Z7241,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z503,Z4031,Z503,Z503⟩,⟨Z1383,(R Z5138 u96 96),Z1383,Z1383⟩,⟨Z2175,Z5986,Z2175,Z2175⟩,⟨(R u88 Z2873 88),(R Z7540 u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4379 u96 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1500,Z5296,Z1500,Z1500⟩,⟨(R u45 Z2300 45),Z6725,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7777,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3533,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1033 88),Z4696,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1825,(R Z5537 u96 96),Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z6914,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3769,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R u88 Z1248 88) u96 96),Z4861,(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨(R Z1976 u104 104),(R Z5712 u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2768,Z7272,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z522 12),Z4155,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1411,Z5179,Z1411,Z1411⟩,⟨Z2209,Z6150,Z2209,Z2209⟩,⟨Z2979,(R Z7607 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R (R u80 (R Z828 u76 76) 80) u96 96),Z4452,(R (R u80 (R Z828 u76 76) 80) u96 96),(R (R u80 (R Z828 u76 76) 80) u96 96)⟩,⟨(R u93 Z1536 93),(R Z5352 u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2332 45),Z6772,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z7821,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,Z7840,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4479,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5364 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2337 45),Z6795,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u12 Z146 12),Z3570,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u29 Z1044 29),Z4715,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,Z5547,Z1830,Z1830⟩,⟨(R u49 Z2576 49),Z6929,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3795,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1254,Z4872,Z1254,Z1254⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R Z5720 u96 96),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨Z2773,Z7313,Z2773,Z2773⟩⟩,⟨⟨Z555,Z4172,Z555,Z555⟩,⟨(R u12 Z1416 12),Z5196,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2214,Z6207,Z2214,Z2214⟩,⟨Z2992,Z7688,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,(R Z4535 u96 96),Z931,Z931⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5413,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,Z6834,Z2435,Z2435⟩⟩,⟨⟨Z190,Z3619,Z190,Z190⟩,⟨(R u88 Z1124 88),Z4778,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1852,(R Z5601 u96 96),Z1852,Z1852⟩,⟨(R u113 Z2615 113),(R Z7009 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3861,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1333,Z5066,Z1333,Z1333⟩,⟨Z2083,Z5772,Z2083,Z2083⟩,⟨(R (R Z2808 u39 39) u63 63),(R Z7362 u104 104),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨(R u12 Z579 12),Z4235,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5236 u96 96),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨Z2242,Z6378,Z2242,Z2242⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7718,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3451,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z988,Z4575,Z988,Z988⟩,⟨Z1759,(R Z5459 u96 96),Z1759,Z1759⟩,⟨(R u113 Z2510 113),(R Z6856 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z263,Z3660,Z263,Z263⟩,⟨Z1161,Z4807,Z1161,Z1161⟩,⟨(R u109 Z1906 109),Z5645,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2673,(R Z7147 u104 104),Z2673,Z2673⟩⟩,⟨⟨Z469,Z3995,Z469,Z469⟩,⟨Z1357,Z5100,Z1357,Z1357⟩,⟨Z2159,Z5853,Z2159,Z2159⟩,⟨Z2840,(R Z7493 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z693 u16 16),Z4306,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1484 93),(R Z5264 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2269,Z6654,Z2269,Z2269⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7754,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1020 88),Z4656,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u103 Z1808 103),(R Z5510 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2528 49),Z6891,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z295,Z3724,Z295,Z295⟩,⟨Z1193,Z4840,Z1193,Z1193⟩,⟨Z1949,Z5678,Z1949,Z1949⟩,⟨Z2734,(R Z7249 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R Z508 u76 76),Z4043,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1390,(R Z5144 u96 96),Z1390,Z1390⟩,⟨Z2180,Z6006,Z2180,Z2180⟩,⟨(R u113 Z2921 113),Z7546,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z755 80),Z4404,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1505 29),Z5305,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2312 45),Z6754,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7797 u104 104),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z894,Z4498,Z894,Z894⟩,⟨(R u93 Z1590 93),(R Z5369 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2357 109),Z6801,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u12 Z155 12),Z3578,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u93 Z1083 93),(R Z4757 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,Z5568,Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z6966,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3811,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1292 93),Z4889,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5733 u96 96),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2777,(R Z7345 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R Z559 u76 76),Z4182,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u60 Z1420 60),Z5204,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2223,(R Z6262 u104 104),Z2223,Z2223⟩,⟨(R Z2996 u124 124),Z7694,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3392,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,(R Z4546 u96 96),Z936,Z936⟩,⟨Z1723,Z5433,Z1723,Z1723⟩,⟨(R (R (R Z2482 u104 104) u111 111) u128 128),(R Z6840 u104 104),(R (R (R Z2482 u104 104) u111 111) u128 128),(R (R (R Z2482 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z194,Z3635,Z194,Z194⟩,⟨(R u88 Z1132 88),Z4785,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1859,(R Z5606 u96 96),Z1859,Z1859⟩,⟨(R u60 Z2633 60),Z7017,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z3874,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨Z1343,Z5075,Z1343,Z1343⟩,⟨(R u109 Z2110 109),Z5784,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2816 103),(R Z7370 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4240,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R Z5247 u96 96),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u60 Z2248 60),Z6426,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7734,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z993,Z4584,Z993,Z993⟩,⟨Z1763,Z5467,Z1763,Z1763⟩,⟨(R u113 Z2514 113),(R Z6861 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z270,Z3679,Z270,Z270⟩,⟨(R Z1169 u24 24),Z4816,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1924,(R Z5656 u96 96),Z1924,Z1924⟩,⟨(R Z2678 u124 124),(R Z7180 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4007 u96 96),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1362,(R Z5116 u96 96),Z1362,Z1362⟩,⟨Z2164,Z5935,Z2164,Z2164⟩,⟨(R u64 Z2848 64),Z7498,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4343,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1489 93),Z5275,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2290 u76 76),Z6682,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7761,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1024,Z4667,Z1024,Z1024⟩,⟨Z1818,Z5522,Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z6906,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z299,Z3741,Z299,Z299⟩,⟨(R u88 Z1233 88),(R Z4850 u96 96),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z1967,Z5696,Z1967,Z1967⟩,⟨Z2754,(R Z7257 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,⟨Z1394,Z5152,Z1394,Z1394⟩,⟨Z2185,Z6022,Z2185,Z2185⟩,⟨(R u113 Z2934 113),(R Z7580 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z805 80),Z4422,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u29 Z1509 29),(R Z5329 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),Z6758,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z7805 u104 104),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z906,(R Z4515 u96 96),Z906,Z906⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5380,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2361 109),Z6812,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u12 Z161 12),Z3593,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1112,Z4764,Z1112,Z1112⟩,⟨Z1838,Z5577,Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z6987,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z354,Z3821,Z354,Z354⟩,⟨Z1315,Z4896,Z1315,Z1315⟩,⟨Z2044,(R Z5739 u96 96),Z2044,Z2044⟩,⟨Z2781,Z7349,Z2781,Z2781⟩⟩,⟨⟨(R Z563 u76 76),Z4207,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1424,Z5216,Z1424,Z1424⟩,⟨Z2230,Z6270,Z2230,Z2230⟩,⟨(R Z3025 u63 63),Z7699,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3397,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z959,Z4555,Z959,Z959⟩,⟨Z1749,Z5441,Z1749,Z1749⟩,⟨(R u49 Z2493 49),Z6845,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3644,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1136 88),Z4790,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1866 u104 104),Z5618,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u60 Z2648 60),Z7061,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),Z3978,(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨Z1347,Z5082,Z1347,Z1347⟩,⟨(R u109 Z2122 109),Z5805,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z2822 127),(R Z7375 u104 104),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4258,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1468 29),Z5253,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6510,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z3061 60),Z7739,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨Z87,Z3464,Z87,Z87⟩,⟨Z1003,Z4603,Z1003,Z1003⟩,⟨(R Z1788 u39 39),Z5488,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2518 113),Z6871,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z286,Z3708,Z286,Z286⟩,⟨(R Z1173 u24 24),(R Z4827 u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1936,(R Z5661 u96 96),Z1936,Z1936⟩,⟨(R u49 Z2682 49),Z7220,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z492,Z4023,Z492,Z492⟩,⟨Z1374,(R Z5127 u96 96),Z1374,Z1374⟩,⟨Z2171,Z5966,Z2171,Z2171⟩,⟨(R Z2863 u24 24),(R Z7523 u104 104),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z715,Z4362,Z715,Z715⟩,⟨(R u93 Z1494 93),Z5283,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2297 45),Z6722,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3202,(R Z7773 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3527,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1028 88),Z4687,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1822,(R Z5533 u96 96),Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z6910,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z321,Z3760,Z321,Z321⟩,⟨(R u88 Z1240 88),(R Z4855 u96 96),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R Z1972 u104 104),(R Z5708 u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2762,(R Z7266 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u12 Z517 12),(R Z4147 u96 96),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1407,Z5172,Z1407,Z1407⟩,⟨Z2198,(R Z6070 u104 104),Z2198,Z2198⟩,⟨(R u60 Z2959 60),(R Z7589 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R u80 (R Z824 u76 76) 80) u96 96),Z4432,(R (R u80 (R Z824 u76 76) 80) u96 96),(R (R u80 (R Z824 u76 76) 80) u96 96)⟩,⟨(R u93 Z1533 93),Z5345,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2329,Z6769,Z2329,Z2329⟩,⟨(R u64 Z3279 64),(R Z7810 u104 104),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z923,(R Z4527 u96 96),Z923,Z923⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5399,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2365 109),Z6830,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z180,Z3614,Z180,Z180⟩,⟨(R Z1118 u24 24),(R Z4773 u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1844,Z5588,Z1844,Z1844⟩,⟨(R u113 Z2605 113),Z6994,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3830,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1327,Z5059,Z1327,Z1327⟩,⟨Z2050,(R Z5748 u96 96),Z2050,Z2050⟩,⟨Z2785,(R Z7354 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u12 Z569 12),Z4216,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u60 Z1428 60),Z5226,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2237 u111 111),Z6358,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3042 127),(R Z7707 u104 104),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3433,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z983,Z4567,Z983,Z983⟩,⟨Z1753,(R Z5454 u96 96),Z1753,Z1753⟩,⟨(R u113 Z2506 113),Z6850,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3653,Z247,Z247⟩,⟨Z1140,(R Z4802 u96 96),Z1140,Z1140⟩,⟨(R Z1870 u104 104),Z5634,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2664,(R Z7129 u104 104),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z441 65),Z3986,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,Z5095,Z1353,Z1353⟩,⟨Z2151,Z5838,Z2151,Z2151⟩,⟨(R u103 Z2829 103),Z7383,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4276,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1474 29),(R Z5259 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2257 12),Z6582,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u60 Z3066 60),(R Z7745 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1013,Z4608,Z1013,Z1013⟩,⟨(R u103 Z1797 103),Z5497,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2524 49),Z6876,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z290,Z3716,Z290,Z290⟩,⟨(R u88 Z1180 88),Z4834,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1943,Z5668,Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z7242,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z504,Z4032,Z504,Z504⟩,⟨Z1384,(R Z5139 u96 96),Z1384,Z1384⟩,⟨Z2176,Z5990,Z2176,Z2176⟩,⟨(R u88 Z2879 88),(R Z7541 u104 104),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z746 u16 16),Z4383,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1501 29),Z5298,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2302 45),Z6726,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7782,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1034 88),Z4702,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1826,(R Z5538 u96 96),Z1826,Z1826⟩,⟨(R u113 Z2556 113),Z6921,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z331,Z3773,Z331,Z331⟩,⟨(R (R u88 Z1249 88) u96 96),Z4863,(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨(R u103 Z2015 103),(R Z5713 u96 96),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2769,Z7275,Z2769,Z2769⟩⟩,⟨⟨Z531,Z4162,Z531,Z531⟩,⟨Z1412,Z5181,Z1412,Z1412⟩,⟨Z2210,Z6182,Z2210,Z2210⟩,⟨Z2982,Z7612,Z2982,Z2982⟩⟩,⟨⟨(R (R u80 (R Z829 u76 76) 80) u96 96),Z4454,(R (R u80 (R Z829 u76 76) 80) u96 96),(R (R u80 (R Z829 u76 76) 80) u96 96)⟩,⟨(R Z1552 u96 96),Z5353,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2333 45),Z6773,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7825,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3321,Z7844,(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4487,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5366 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2338 45),(R Z6798 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u12 Z149 12),Z3572,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u93 Z1070 93),Z4716,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z5549,Z1831,Z1831⟩,⟨(R u49 Z2578 49),Z6948,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3799,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1255 29),Z4874,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R Z5721 u96 96),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨Z2774,Z7321,Z2774,Z2774⟩⟩,⟨⟨Z556,Z4174,Z556,Z556⟩,⟨(R u60 Z1417 60),(R Z5197 u96 96),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2217,Z6210,Z2217,Z2217⟩,⟨(R Z2993 u124 124),(R Z7689 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,(R Z4536 u96 96),Z932,Z932⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5420 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u64 Z2452 64),Z6836,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R Z191 u76 76),Z3620,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u88 Z1125 88),Z4780,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1853,(R Z5602 u96 96),Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R Z7010 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3866,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1335,Z5067,Z1335,Z1335⟩,⟨(R u45 Z2084 45),Z5775,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2810 u39 39),Z7364,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z580 12),Z4236,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5240,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨Z2244,Z6382,Z2244,Z2244⟩,⟨(R u60 Z3054 60),Z7721,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3452,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z4576,Z989,Z989⟩,⟨Z1760,(R Z5460 u96 96),Z1760,Z1760⟩,⟨(R u113 Z2511 113),(R Z6857 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z267,Z3672,Z267,Z267⟩,⟨Z1165,Z4809,Z1165,Z1165⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5648,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2675 u124 124),(R Z7150 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u12 Z470 12),Z3998,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1358,(R Z5104 u96 96),Z1358,Z1358⟩,⟨Z2160,Z5855,Z2160,Z2160⟩,⟨(R u64 Z2842 64),Z7494,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4326 u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5266 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2270,Z6674,Z2270,Z2270⟩,⟨(R u60 Z3072 60),Z7757,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3500,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1021 88),Z4659,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u103 Z1809 103),Z5511,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2529 49),(R Z6893 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z296,Z3733,Z296,Z296⟩,⟨Z1194,Z4843,Z1194,Z1194⟩,⟨Z1956,Z5689,Z1956,Z1956⟩,⟨Z2748,Z7250,Z2748,Z2748⟩⟩,⟨⟨(R Z509 u76 76),Z4123,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1391,(R Z5146 u96 96),Z1391,Z1391⟩,⟨Z2182,Z6010,Z2182,Z2182⟩,⟨(R u113 Z2927 113),Z7552,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z756 80),Z4406,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1506 29),Z5308,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2314 109),Z6755,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z7798 u104 104),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3333,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z900,Z4506,Z900,Z900⟩,⟨(R u93 Z1591 93),(R Z5371 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2358 109),Z6803,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u12 Z156 12),Z3579,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1091,Z4758,Z1091,Z1091⟩,⟨Z1835,Z5572,Z1835,Z1835⟩,⟨(R u49 Z2588 49),Z6982,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3813,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1293 93),Z4890,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,(R Z5734 u96 96),Z2041,Z2041⟩,⟨Z2778,Z7346,Z2778,Z2778⟩⟩,⟨⟨(R Z560 u76 76),Z4183,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1421 12),(R Z5211 u96 96),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2224,(R Z6263 u104 104),Z2224,Z2224⟩,⟨(R Z2998 u124 124),Z7695,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3393,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z941,(R Z4547 u96 96),Z941,Z941⟩,⟨Z1734,Z5434,Z1734,Z1734⟩,⟨(R u49 Z2490 49),Z6841,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1133 88),Z4786,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1860,Z5608,Z1860,Z1860⟩,⟨(R u60 Z2645 60),Z7029,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u80 Z390 80),Z3875,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1344,(R Z5077 u96 96),Z1344,Z1344⟩,⟨(R u109 Z2115 109),Z5796,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 Z2818 127),(R Z7371 u104 104),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4246,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5248,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u12 Z2249 12),Z6430,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7735,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z997,Z4595,Z997,Z997⟩,⟨Z1765,Z5469,Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z6863,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z276,Z3691,Z276,Z276⟩,⟨(R Z1170 u24 24),Z4817,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1925,(R Z5657 u96 96),Z1925,Z1925⟩,⟨(R Z2679 u124 124),Z7181,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z478,Z4012,Z478,Z478⟩,⟨Z1364,Z5117,Z1364,Z1364⟩,⟨Z2165,Z5954,Z2165,Z2165⟩,⟨(R u64 Z2851 64),(R Z7514 u104 104),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 Z709 80),Z4347,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1490 93),Z5278,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6683,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3158,(R Z7769 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1025,Z4675,Z1025,Z1025⟩,⟨Z1819,Z5527,Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z6907,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3756,Z300,Z300⟩,⟨(R u88 Z1234 88),(R Z4852 u96 96),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1968,Z5698,Z1968,Z1968⟩,⟨Z2755,Z7259,Z2755,Z2755⟩⟩,⟨⟨(R u12 Z513 12),Z4139,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1395,Z5153,Z1395,Z1395⟩,⟨Z2187,Z6035,Z2187,Z2187⟩,⟨(R Z2942 u125 125),Z7582,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4426 u96 96),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1510 29),Z5336,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2324 109),Z6759,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7806 u104 104),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3341,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z907,(R Z4516 u96 96),Z907,Z907⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5383,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2362 109),Z6813,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z164,Z3595,Z164,Z164⟩,⟨Z1114,Z4766,Z1114,Z1114⟩,⟨Z1839,Z5579,Z1839,Z1839⟩,⟨(R u113 Z2602 113),Z6990,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z357,Z3824,Z357,Z357⟩,⟨Z1316,Z4899,Z1316,Z1316⟩,⟨Z2045,(R Z5741 u96 96),Z2045,Z2045⟩,⟨Z2782,Z7350,Z2782,Z2782⟩⟩,⟨⟨Z564,(R Z4210 u96 96),Z564,Z564⟩,⟨(R u12 Z1425 12),Z5218,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2231,Z6274,Z2231,Z2231⟩,⟨(R u127 Z3037 127),Z7700,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3399,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,Z4556,Z960,Z960⟩,⟨Z1750,(R Z5443 u96 96),Z1750,Z1750⟩,⟨(R u49 Z2494 49),Z6846,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3645,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1137 88),Z4797,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1867 u104 104),Z5619,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2651,(R Z7087 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z408 1),Z3979,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,Z5084,Z1348,Z1348⟩,⟨Z2133,Z5807,Z2133,Z2133⟩,⟨(R u103 Z2823 103),Z7377,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4262,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1469 29),Z5254,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2254 60),Z6514,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7741 u104 104),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3465,Z88,Z88⟩,⟨Z1004,Z4604,Z1004,Z1004⟩,⟨Z1789,Z5490,Z1789,Z1789⟩,⟨(R u113 Z2519 113),Z6872,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z287,Z3710,Z287,Z287⟩,⟨(R u88 Z1175 88),Z4828,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1937,Z5663,Z1937,Z1937⟩,⟨Z2705,Z7239,Z2705,Z2705⟩⟩,⟨⟨Z495,Z4027,Z495,Z495⟩,⟨Z1380,Z5128,Z1380,Z1380⟩,⟨Z2172,Z5974,Z2172,Z2172⟩,⟨Z2867,(R Z7531 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z722,Z4374,Z722,Z722⟩,⟨(R u93 Z1496 93),Z5293,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2298 45),(R Z6723 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7774 u104 104),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3528,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1030,Z4694,Z1030,Z1030⟩,⟨Z1823,(R Z5535 u96 96),Z1823,Z1823⟩,⟨(R u113 Z2553 113),Z6911,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3763,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1243 88),(R Z4857 u96 96),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R Z1973 u104 104),(R Z5710 u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2763,(R Z7267 u104 104),Z2763,Z2763⟩⟩,⟨⟨(R u12 Z518 12),Z4151,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1408,Z5173,Z1408,Z1408⟩,⟨Z2199,Z6082,Z2199,Z2199⟩,⟨(R u60 Z2962 60),Z7592,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z4442,(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u93 Z1534 93),Z5347,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2330 45),Z6770,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3280 64),Z7818,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3357,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z924,(R Z4529 u96 96),Z924,Z924⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5401,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2383 45),(R Z6831 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z183,Z3615,Z183,Z183⟩,⟨(R Z1119 u24 24),Z4774,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1846,Z5594,Z1846,Z1846⟩,⟨(R u113 Z2612 113),Z6996,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3854,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1328,Z5061,Z1328,Z1328⟩,⟨(R Z2053 u39 39),Z5754,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2786,Z7355,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z573 12),Z4219,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5228,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R Z2238 u111 111),Z6359,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3043 127),(R Z7709 u104 104),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3434,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z984,Z4568,Z984,Z984⟩,⟨Z1754,(R Z5455 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2507 113),Z6851,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z256,Z3654,Z256,Z256⟩,⟨Z1146,Z4803,Z1146,Z1146⟩,⟨Z1871,Z5638,Z1871,Z1871⟩,⟨Z2666,Z7132,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z447 65),Z3990,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,Z5096,Z1354,Z1354⟩,⟨Z2156,Z5839,Z2156,Z2156⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7385,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4278,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1476 29),(R Z5261 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z6610 u104 104),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u60 Z3067 60),(R Z7746 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1014 u24 24),Z4615,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u103 Z1798 103),Z5499,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2525 49),Z6887,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z291,Z3718,Z291,Z291⟩,⟨(R u88 Z1181 88),Z4836,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1945,Z5670,Z1945,Z1945⟩,⟨(R u113 Z2719 113),Z7243,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z505,Z4034,Z505,Z505⟩,⟨Z1385,(R Z5141 u96 96),Z1385,Z1385⟩,⟨Z2177,Z5994,Z2177,Z2177⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z7542 u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4384,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),Z5299,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2303 45),Z6732,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3209 u125 125),Z7784,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1035,Z4703,Z1035,Z1035⟩,⟨Z1827,(R Z5540 u96 96),Z1827,Z1827⟩,⟨(R u113 Z2557 113),(R Z6924 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3774,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R u88 Z1251 88) u96 96),Z4864,(R (R u88 Z1251 88) u96 96),(R (R u88 Z1251 88) u96 96)⟩,⟨(R u103 Z2016 103),(R Z5715 u96 96),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2770,Z7278,Z2770,Z2770⟩⟩,⟨⟨Z550,Z4163,Z550,Z550⟩,⟨Z1413,Z5183,Z1413,Z1413⟩,⟨Z2211,Z6190,Z2211,Z2211⟩,⟨Z2989,Z7618,Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4462,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z5354,Z1553,Z1553⟩,⟨(R u45 Z2334 45),Z6774,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3284 64),Z7833,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3325,Z7846,(R u1 Z13 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4491,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),(R Z5367 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2339 45),Z6799,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u12 Z150 12),Z3574,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u93 Z1076 93),Z4752,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,Z5555,Z1832,Z1832⟩,⟨(R u49 Z2579 49),(R Z6951 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z343,Z3800,Z343,Z343⟩,⟨(R u93 Z1281 93),Z4885,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R Z5723 u96 96),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨Z2775,Z7343,Z2775,Z2775⟩⟩,⟨⟨Z557,Z4175,Z557,Z557⟩,⟨Z1418,Z5201,Z1418,Z1418⟩,⟨Z2218,Z6214,Z2218,Z2218⟩,⟨(R Z2994 u124 124),Z7691,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z933,(R Z4538 u96 96),Z933,Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5421,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2457 u16 16),Z6837,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z192 u76 76),Z3632,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1128,Z4782,Z1128,Z1128⟩,⟨Z1854,(R Z5603 u96 96),Z1854,Z1854⟩,⟨(R u113 Z2617 113),(R Z7011 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3868,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1336,Z5069,Z1336,Z1336⟩,⟨(R u45 Z2089 45),Z5777,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2813 u39 39) u63 63),Z7365,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨(R u12 Z581 12),Z4238,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1441,Z5243,Z1441,Z1441⟩,⟨(R u60 Z2245 60),Z6406,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3055 60),Z7725,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3454,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z991,Z4582,Z991,Z991⟩,⟨Z1761,(R Z5462 u96 96),Z1761,Z1761⟩,⟨(R u113 Z2512 113),(R Z6858 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z268,Z3674,Z268,Z268⟩,⟨Z1166,Z4811,Z1166,Z1166⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5653 u96 96),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2676 u124 124),Z7158,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u12 Z471 12),Z4002,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1359,Z5105,Z1359,Z1359⟩,⟨Z2161,Z5858,Z2161,Z2161⟩,⟨(R u64 Z2845 64),Z7495,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4327 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1486 93),Z5268,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2273,Z6678,Z2273,Z2273⟩,⟨(R u60 Z3076 60),Z7759,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3501,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1022 88),Z4660,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u103 Z1810 103),Z5517,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2530 49),Z6895,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z297,Z3735,Z297,Z297⟩,⟨(R u88 Z1228 88),Z4845,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1957,Z5693,Z1957,Z1957⟩,⟨Z2749,Z7251,Z2749,Z2749⟩⟩,⟨⟨Z510,Z4126,Z510,Z510⟩,⟨Z1392,Z5150,Z1392,Z1392⟩,⟨Z2183,Z6014,Z2183,Z2183⟩,⟨(R u113 Z2928 113),Z7554,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z767,Z4408,Z767,Z767⟩,⟨(R u29 Z1507 29),(R Z5316 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),(R Z6756 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z7800 u104 104),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z901,(R Z4513 u96 96),Z901,Z901⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5373,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2359 109),Z6807,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u12 Z158 12),Z3589,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1095,Z4759,Z1095,Z1095⟩,⟨Z1836,Z5573,Z1836,Z1836⟩,⟨(R u49 Z2589 49),(R Z6984 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z347,Z3818,Z347,Z347⟩,⟨Z1304,Z4892,Z1304,Z1304⟩,⟨Z2042,(R Z5736 u96 96),Z2042,Z2042⟩,⟨Z2779,Z7347,Z2779,Z2779⟩⟩,⟨⟨(R Z561 u76 76),Z4195,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u60 Z1422 60),Z5212,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2225,Z6266,Z2225,Z2225⟩,⟨Z2999,(R Z7697 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3394,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z957,(R Z4548 u96 96),Z957,Z957⟩,⟨Z1735,Z5437,Z1735,Z1735⟩,⟨(R u49 Z2491 49),Z6842,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3641,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1134 88),(R Z4788 u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1864,Z5610,Z1864,Z1864⟩,⟨(R u60 Z2646 60),Z7046,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u88 Z391 88),Z3879,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1345,Z5079,Z1345,Z1345⟩,⟨(R u109 Z2116 109),Z5798,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2819 103),(R Z7372 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4247,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),Z5249,(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u60 Z2250 60),(R Z6502 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7736,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z998,Z4599,Z998,Z998⟩,⟨Z1774,Z5475,Z1774,Z1774⟩,⟨(R u113 Z2516 113),Z6864,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z277,Z3696,Z277,Z277⟩,⟨(R Z1171 u24 24),Z4820,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1928,(R Z5658 u96 96),Z1928,Z1928⟩,⟨(R Z2680 u124 124),Z7183,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z484,Z4014,Z484,Z484⟩,⟨Z1368,Z5118,Z1368,Z1368⟩,⟨Z2166,Z5958,Z2166,Z2166⟩,⟨(R u64 Z2854 64),Z7516,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 Z711 80),Z4351,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1491 93),Z5279,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6714,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u64 Z3169 64),(R Z7770 u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3514,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1026 88),Z4679,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1820,Z5528,Z1820,Z1820⟩,⟨(R u113 Z2550 113),Z6908,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z308,Z3758,Z308,Z308⟩,⟨(R u88 Z1237 88),(R Z4853 u96 96),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z1969,Z5700,Z1969,Z1969⟩,⟨Z2756,Z7260,Z2756,Z2756⟩⟩,⟨⟨(R u12 Z515 12),Z4143,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1396,Z5155,Z1396,Z1396⟩,⟨Z2189,Z6058,Z2189,Z2189⟩,⟨Z2946,Z7583,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z812 80),Z4430,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1531 93),(R Z5341 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2326 109),Z6766,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7808 u104 104),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,(R Z4518 u96 96),Z908,Z908⟩,⟨(R (R Z1627 u16 16) u24 24),Z5386,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2363 109),Z6815,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z174,Z3596,Z174,Z174⟩,⟨(R Z1116 u24 24),Z4769,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1840,Z5582,Z1840,Z1840⟩,⟨(R u113 Z2603 113),Z6992,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z360,Z3825,Z360,Z360⟩,⟨Z1321,Z5057,Z1321,Z1321⟩,⟨Z2046,(R Z5743 u96 96),Z2046,Z2046⟩,⟨Z2783,Z7351,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z567 12),(R Z4211 u96 96),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u60 Z1426 60),(R Z5224 u96 96),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2235,Z6286,Z2235,Z2235⟩,⟨(R u127 Z3038 127),(R Z7705 u104 104),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3412,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z962,Z4563,Z962,Z962⟩,⟨Z1751,Z5444,Z1751,Z1751⟩,⟨(R u49 Z2497 49),(R Z6848 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1138,Z4800,Z1138,Z1138⟩,⟨Z1868,Z5621,Z1868,Z1868⟩,⟨Z2660,Z7096,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z434 65),Z3982,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,(R Z5091 u96 96),Z1349,Z1349⟩,⟨Z2136,Z5809,Z2136,Z2136⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7378,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4266,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1470 29),Z5256,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2255 12),(R Z6538 u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7742 u104 104),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1005,Z4606,Z1005,Z1005⟩,⟨(R Z1791 u39 39),Z5492,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2521 113),Z6874,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z288,Z3712,Z288,Z288⟩,⟨(R u88 Z1177 88),Z4829,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1940,Z5666,Z1940,Z1940⟩,⟨(R u113 Z2708 113),(R Z7240 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,Z4030,Z502,Z502⟩,⟨Z1381,Z5134,Z1381,Z1381⟩,⟨Z2174,Z5978,Z2174,Z2174⟩,⟨(R u88 Z2870 88),(R Z7539 u104 104),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z724,(R Z4378 u96 96),Z724,Z724⟩,⟨(R (R u93 Z1499 93) u125 125),Z5294,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2299 45),Z6724,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7776,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3531,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1032 88),Z4695,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1824,(R Z5536 u96 96),Z1824,Z1824⟩,⟨(R u113 Z2554 113),Z6912,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3767,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1246 88),Z4859,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R Z1974 u104 104),(R Z5711 u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2764,(R Z7269 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u12 Z519 12),Z4152,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1410,Z5174,Z1410,Z1410⟩,⟨Z2207,Z6126,Z2207,Z2207⟩,⟨Z2978,(R Z7597 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R (R u80 Z827 80) u96 96),Z4451,(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,⟨(R u93 Z1535 93),Z5350,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2331 45),(R Z6771 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z7820,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3359,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z927,(R Z4531 u96 96),Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5404,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2386 45),Z6832,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z188 u76 76),Z3616,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1121 u24 24),Z4775,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1847,(R Z5598 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R Z7001 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3856,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1329,(R Z5062 u96 96),Z1329,Z1329⟩,⟨(R Z2054 u39 39),Z5769,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2787,Z7356,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z574 12),Z4227,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u12 Z1430 12),Z5229,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R Z2240 u111 111),Z6362,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3044 127),(R Z7710 u104 104),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3436,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z985,Z4571,Z985,Z985⟩,⟨Z1755,(R Z5457 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z6853,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z261,Z3656,Z261,Z261⟩,⟨Z1148,Z4804,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5639,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2667,(R Z7137 u104 104),Z2667,Z2667⟩⟩,⟨⟨Z459,Z3991,Z459,Z459⟩,⟨Z1355,Z5097,Z1355,Z1355⟩,⟨Z2157,Z5843,Z2157,Z2157⟩,⟨(R u127 Z2831 127),Z7390,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z671,Z4294,Z671,Z671⟩,⟨(R u29 Z1477 29),(R Z5262 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6630,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7748,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3495,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1015 u24 24),Z4651,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1799,Z5501,Z1799,Z1799⟩,⟨(R u49 Z2526 49),Z6888,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z293,Z3719,Z293,Z293⟩,⟨(R u88 Z1182 88),(R Z4838 u96 96),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1946,Z5674,Z1946,Z1946⟩,⟨(R u113 Z2720 113),Z7245,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4035,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1388,(R Z5142 u96 96),Z1388,Z1388⟩,⟨Z2178,(R Z5998 u104 104),Z2178,Z2178⟩,⟨Z2893,(R Z7543 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z748 u16 16),Z4399,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1503 29),Z5301,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2304 45),Z6737,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u127 Z3255 127),Z7785,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z139,Z3564,Z139,Z139⟩,⟨Z1039,Z4704,Z1039,Z1039⟩,⟨Z1828,Z5542,Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z6925,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z334,Z3793,Z334,Z334⟩,⟨(R (R u88 Z1252 88) u96 96),Z4866,(R (R u88 Z1252 88) u96 96),(R (R u88 Z1252 88) u96 96)⟩,⟨(R u103 Z2019 103),(R Z5718 u96 96),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2771,Z7285,Z2771,Z2771⟩⟩,⟨⟨Z551,Z4167,Z551,Z551⟩,⟨Z1414,Z5185,Z1414,Z1414⟩,⟨Z2212,(R Z6202 u104 104),Z2212,Z2212⟩,⟨Z2990,Z7620,Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4470 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),Z5358,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2335 45),Z6775,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3317,Z7834,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32467 ok32467)
