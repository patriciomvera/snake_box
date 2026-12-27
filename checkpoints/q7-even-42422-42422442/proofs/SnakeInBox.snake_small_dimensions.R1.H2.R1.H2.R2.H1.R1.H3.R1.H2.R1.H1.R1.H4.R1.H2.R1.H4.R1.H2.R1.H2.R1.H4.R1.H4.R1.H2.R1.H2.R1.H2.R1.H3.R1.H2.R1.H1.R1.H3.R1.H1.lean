import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s35950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577896681) (lf 101166881636408) (lf 57349)) (node (lf 828746454143238280) (lf 900818886352986164) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 417835) (lf 8855392005370522796062) (lf 417835) (lf 417835)) (node (lf 1108003719927611542) (lf 96766150770696) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 40133852274697) (lf 3522845) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144912192639614982) (lf 7822122127965194256400) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728707) (lf 112161863598126) (lf 1728707) (lf 1728707)) (node (lf 1843408) (lf 82472901722126) (lf 1843408) (lf 1843408))) (node (node (lf 25840603750411) (lf 3211601) (lf 25840603750411) (lf 25840603750411)) (node (lf 34637770711055) (lf 98966247473176) (lf 34637770711055) (lf 34637770711055)) (node (lf 1044949476249747592) (lf 112163071557696) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1621357445551800420) (lf 792724803948953622) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 117110136283283) (lf 734173610880778264) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322458773) (lf 7896071240443822080028) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206733) (lf 1269888) (lf 15101206733) (lf 15101206733)) (node (lf 62129856913489) (lf 134152767569976) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1335443) (lf 1949886) (lf 1098987172541661254) (lf 1335443)) (node (lf 10478164998020038606868) (lf 12214362166) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 7896017206044386557996) (lf 4362575901) (lf 4362575901)) (node (lf 761931) (lf 8707754990291166740488) (lf 761931) (lf 761931))) (node (node (lf 110511187435657) (lf 3309863) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637880999) (lf 6715398548333900709904) (lf 15637880999) (lf 15637880999)) (node (lf 8412634141899923931268) (lf 7379562419573154644020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 96766553423886) (lf 1892515) (lf 1892515))) (node (node (lf 11745222791) (lf 3408225) (lf 11745222791) (lf 11745222791)) (node (lf 8781442908838841073806) (lf 8855392002071987912728) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 8855392028460266979400) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908937) (lf 8707800033984021921814) (lf 1908937) (lf 1908937))) (node (node (lf 7822230220957885309060) (lf 810737553593761820) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107859607) (lf 123155772080156) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 5460866824533992112136) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 135253218738246) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 882806687940509752) (lf 11074084997)) (node (lf 104464276209814) (lf 13691543628) (lf 104464276209814) (lf 104464276209814)) (node (lf 4228309023) (lf 8855337969871575646252) (lf 4228309023) (lf 4228309023)) (node (lf 120960373571738) (lf 8707529812508821061644) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 42333143965709) (lf 3473719) (lf 42333143965709) (lf 42333143965709)) (node (lf 1044936280432214152) (lf 105562780467216) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 48933166964805) (lf 8855401024664405458996) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 107762072190996) (lf 16443580645) (lf 16443580645))) (node (node (lf 114910844559503) (lf 3244399) (lf 114910844559503) (lf 114910844559503)) (node (lf 132504104607917) (lf 8855148809891132719132) (lf 132504104607917) (lf 132504104607917)) (node (lf 8117504253868195217548) (lf 123159664394326) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823949) (lf 130852890460196) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118209782161559) (lf 918841536971112478) (lf 118209782161559) (lf 118209782161559)) (node (lf 1405154423445291032) (lf 7895990176750040891422) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 102762089264516544363790356) (lf 666607517547266056) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 134155988795496) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2617434119) (lf 3408145) (lf 1062963868517204048) (lf 2617434119)) (node (lf 12148121765) (lf 5756068777307456864272) (lf 12148121765) (lf 12148121765)) (node (lf 1441222253865320508) (lf 98967723868206) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 6510338079) (lf 9396289548) (lf 6510338079) (lf 6510338079))) (node (node (lf 95118293082253) (lf 3473729) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532865973856010252) (lf 7379409281792660979736) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48933703852041) (lf 116560447045686) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927719) (lf 1062930883168370708) (lf 7449927719) (lf 7449927719))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308920467) (lf 8855220867485170778140) (lf 16308920467) (lf 16308920467)) (node (lf 130855844003982) (lf 1441819) (lf 130855844003982) (lf 130855844003982)) (node (lf 16175194347) (lf 13154779204) (lf 16175194347) (lf 16175194347))) (node (node (lf 31337759301653) (lf 810743601377476654) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416622745) (lf 100066161770526) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254295) (lf 108860778528776) (lf 65426915254295) (lf 65426915254295)) (node (lf 65428660084791) (lf 8707908128071660404772) (lf 65428660084791) (lf 65428660084791))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16510779624) (lf 936856486444400708) (lf 77978150488493595035746308)) (node (lf 101165338640520) (lf 1080971125033140276) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548467) (lf 117658348077086) (lf 1548467) (lf 1548467)) (node (lf 53332287348809) (lf 1107982274484158472) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 9740205143286557491204) (lf 3473695) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12282290311) (lf 7084261372214724771856) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115941660810297348) (lf 116559910174766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827427) (lf 101164599672846) (lf 827427) (lf 827427))) (node (node (lf 96216999387275) (lf 3408215) (lf 96216999387275) (lf 96216999387275)) (node (lf 11142328842320922066958) (lf 7527136356769936703512) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1679563) (lf 116561118134336) (lf 1679563) (lf 1679563)) (node (lf 1621357445551784008) (lf 882802294054748182) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 99516071190661) (lf 878300893584719896) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 7527172387765978988572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16174948553) (lf 101166881923128) (lf 16174948553) (lf 16174948553)) (node (lf 70926084186193) (lf 114362363281476) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 872488965) (lf 211114890494016) (lf 1062963873080770640) (lf 872488965)) (node (lf 846763051944411276) (lf 1080971125838446656) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559221) (lf 7822239236948668891180) (lf 12953559221) (lf 12953559221)) (node (lf 1007711) (lf 8707800026287440527368) (lf 1007711) (lf 1007711))) (node (node (lf 1006739467) (lf 3457325) (lf 1006739467) (lf 1006739467)) (node (lf 15637815461) (lf 95667175669776) (lf 15637815461) (lf 15637815461)) (node (lf 12027736550504451858498) (lf 8855301945472603127860) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990819) (lf 882783598196326414) (lf 1990819) (lf 1990819))) (node (node (lf 9346855575561) (lf 3514795) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751783085) (lf 8855446045267516456984) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114897932) (lf 131954818023496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 8707908120375079010326) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447000599) (lf 1080949679992365084) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 6715389548831227346974) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309199059) (lf 6789032397843495747592) (lf 16309199059) (lf 16309199059)) (node (lf 8892402629997261095088) (lf 129756331606096) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 13221601413) (lf 3178761) (lf 8707755023276515573828) (lf 13221601413)) (node (lf 352291) (lf 14227767363) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 8855355984270085161004) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 90169349013516) (lf 6510321693) (lf 6510321693))) (node (node (lf 42334217805837) (lf 3211577) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234443) (lf 7822338300747308433424) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 131953475846196) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 127553281785876) (lf 15906676933) (lf 15906676933))) (node (node (lf 114910844559497) (lf 3482023) (lf 114910844559497) (lf 114910844559497)) (node (lf 16174686353) (lf 6715389547731715719196) (lf 16174686353) (lf 16174686353)) (node (lf 8707854109071898083468) (lf 96767426232328) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080994218402152652) (lf 11812519974) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 100615985488007) (lf 1008895937332641822) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639157) (lf 7084360459103108497438) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206597) (lf 792716006916276232) (lf 134705007206597) (lf 134705007206597)) (node (lf 1675403390463148084) (lf 134156257230956) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 10134560903) (lf 3178773) (lf 8707908152260916215888) (lf 10134560903)) (node (lf 15369412773) (lf 7084234350616960499728) (lf 15369412773) (lf 15369412773)) (node (lf 869299194305118384) (lf 8855256906177794457646) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 70925010329681) (lf 891809492638416908) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 112710479093893) (lf 3195205) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577765) (lf 6641602569237720039448) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147973) (lf 123157516910646) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 91269531746326) (lf 16040927463) (lf 16040927463))) (node (node (lf 29139004497941) (lf 3277185) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 7379508363183486566428) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395977) (lf 13154607172) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194287) (lf 15570698344) (lf 16175194287) (lf 16175194287))) (node (node (lf 48932092846103) (lf 918829992434565166) (lf 48932092846103) (lf 48932092846103)) (node (lf 1581241) (lf 7896071241543333707806) (lf 1581241) (lf 1581241)) (node (lf 103367511432038939215151126) (lf 129751499767816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1684411689229533238) (lf 1044931881714122790) (lf 1684411689229533238) (lf 1684411689229533238))))) (node (node (node (node (lf 1335429) (lf 16510681272) (lf 1071964475265761348) (lf 1335429)) (node (lf 221203) (lf 864791188510081078) (lf 221203) (lf 221203)) (node (lf 1564843) (lf 7084333445201925619756) (lf 1564843) (lf 1564843)) (node (lf 53332287332377) (lf 7674674271766769500168) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 9731907719) (lf 3195173) (lf 9731907719) (lf 9731907719)) (node (lf 8486322024707295297670) (lf 6641602564839673528336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377215173) (lf 8855446057362144362542) (lf 125908377215173) (lf 125908377215173)) (node (lf 876579) (lf 9530179598) (lf 876579) (lf 876579))) (node (node (lf 96217938927759) (lf 3211609) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524477583) (lf 8855301930079440338968) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663115) (lf 8855446067257749012544) (lf 1663115) (lf 1663115)) (node (lf 15638257865) (lf 1107982275423682582) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108525670533) (lf 918823944382414872) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772796967) (lf 7822338307344378200092) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948497) (lf 11812429952) (lf 16174948497) (lf 16174948497)) (node (lf 13577380161132323242064) (lf 134153572876356) (lf 13577380161132323242064) (lf 13577380161132323242064)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 129754184122456) (lf 1409392645)) (node (lf 8117414155484147122316) (lf 13087801408) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 7379562415175108132908) (lf 12685058205) (lf 12685058205)) (node (lf 1007691) (lf 1107960283043397640) (lf 1007691) (lf 1007691))) (node (node (lf 11476787339) (lf 3408175) (lf 11476787339) (lf 11476787339)) (node (lf 15637881009) (lf 8855247882485865283600) (lf 15637881009) (lf 15637881009)) (node (lf 14430052551) (lf 8855337974269622157364) (lf 14430052551) (lf 14430052551)) (node (lf 7852597349) (lf 82473304375316) (lf 7852597349) (lf 7852597349))) (node (node (lf 1224988445433233416) (lf 3309923) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11879702673) (lf 6420178592157042720796) (lf 11879702673) (lf 11879702673)) (node (lf 121510062301381) (lf 8855401037858544992332) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129722712141) (lf 11812503588) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 87421443301523) (lf 774708756708950046) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076626847213796245654) (lf 7822194193255813709854) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16309182611) (lf 8781280757807751200776) (lf 16309182611) (lf 16309182611)) (node (lf 7986913395) (lf 13959692368) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1105927) (lf 3293449) (lf 1044942872669519940) (lf 1105927)) (node (lf 1400995) (lf 14362001475) (lf 1400995) (lf 1400995)) (node (lf 1564855) (lf 8855392013067104190508) (lf 1564855) (lf 1564855)) (node (lf 15101305045) (lf 107761535320076) (lf 15101305045) (lf 15101305045))) (node (node (lf 95117487743115) (lf 3440955) (lf 95117487743115) (lf 95117487743115)) (node (lf 1417261) (lf 116557896908816) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 105565330604086) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 135249863294996) (lf 15369543845) (lf 15369543845))) (node (node (lf 936845489248256136) (lf 3211639) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3691421747) (lf 7895981168451274506268) (lf 3691421747) (lf 3691421747)) (node (lf 14027382927) (lf 85221547442188) (lf 14027382927) (lf 14027382927)) (node (lf 1067481769849749676) (lf 114360350015526) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6715326495144419672198) (lf 10603749406) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719513) (lf 7896017198347805163550) (lf 106115288719513) (lf 106115288719513)) (node (lf 990909030104334484) (lf 675614716802023432) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662549) (lf 15972958318) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 11208351879) (lf 3424537) (lf 1099008059235991640) (lf 11208351879)) (node (lf 125905692565637) (lf 83572547584016) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115490054320) (lf 8855301942174068244526) (lf 106115490054320) (lf 106115490054320)) (node (lf 12987084341976450695256) (lf 96766419533836) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 7526974222789667537028) (lf 3260743) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 7822203197156533583896) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035269) (lf 7896107289032050409536) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 114359276273686) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190509573) (lf 963849490866397200) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325255864357) (lf 8855247889082935050268) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395921) (lf 1269848) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958119) (lf 16510222454) (lf 1958119) (lf 1958119))) (node (node (lf 48932092846089) (lf 1008901984982138926) (lf 48932092846089) (lf 48932092846089)) (node (lf 499763) (lf 7822320294045380313118) (lf 499763) (lf 499763)) (node (lf 135804116164807) (lf 8707601867903835865096) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 891803994274971686) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1597575) (lf 16577847487) (lf 936857585956028486) (lf 1597575)) (node (lf 1269899) (lf 963877534855512118) (lf 1269899) (lf 1269899)) (node (lf 855787295240175770) (lf 7084360466799689891884) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 12691792317210438467608) (lf 8560172030501967134728) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 84122371432581) (lf 3326245) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637733541) (lf 7527046280379342618640) (lf 15637733541) (lf 15637733541)) (node (lf 117111747289221) (lf 7896026217641687826484) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 134149948997646) (lf 1990885) (lf 1990885))) (node (node (lf 10671480971) (lf 3440987) (lf 10671480971) (lf 10671480971)) (node (lf 131403384971407) (lf 109961363914776) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 7896125307828606435400) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908965) (lf 828744800714293270) (lf 1908965) (lf 1908965))) (node (node (lf 7822122132367603810436) (lf 10201096216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 30239992635415) (lf 8855392004271011168284) (lf 30239992635415) (lf 30239992635415)) (node (lf 132506252353737) (lf 114359612211280) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 13288276038) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 4630683653) (lf 3293443) (lf 1071984266475061352) (lf 4630683653)) (node (lf 10551960982613777399830) (lf 13422362691) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592311) (lf 8855301941074556616748) (lf 4362592311) (lf 4362592311)) (node (lf 1810587) (lf 1098953084459974664) (lf 1810587) (lf 1810587))) (node (node (lf 24740957888523) (lf 3424565) (lf 24740957888523) (lf 24740957888523)) (node (lf 1044936280432230564) (lf 100065222246416) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15503909063) (lf 8855355988668131672116) (lf 15503909063) (lf 15503909063)) (node (lf 7852564549) (lf 90169885884436) (lf 7852564549) (lf 7852564549))) (node (node (lf 79724190736521) (lf 3260777) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953460909) (lf 7379409283991684235292) (lf 12953460909) (lf 12953460909)) (node (lf 130306960629957) (lf 117661971955796) (lf 130306960629957) (lf 130306960629957)) (node (lf 59930162339885) (lf 114360215797796) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 100615985504407) (lf 878301993499017246) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558581) (lf 6715398556030482104350) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327403610181) (lf 5534689829625983565832) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 16375513176) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4764803079) (lf 3162383) (lf 936857582734803014) (lf 4764803079)) (node (lf 55528894341157) (lf 15033983072) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 8855446056262632734764) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 127552744914956) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552835723) (lf 3350935) (lf 112711552835723) (lf 112711552835723)) (node (lf 11068316684945203691532) (lf 7379400274593406222360) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333745221) (lf 7822338321638029361206) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 936845489449074708) (lf 7986815079) (lf 7986815079))) (node (node (lf 10134659219) (lf 3309943) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 7084333436405832597532) (lf 12148170899) (lf 12148170899)) (node (lf 16040681615) (lf 85222084313108) (lf 16040681615) (lf 16040681615)) (node (lf 1648379043718709350) (lf 134151559610406) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 7896026205551489900678) (lf 1080958476085461027) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639129) (lf 7527091324072197799966) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269653250196) (lf 91268592222216) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443416757) (lf 891809494249029668) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13356032135) (lf 3391773) (lf 9003074085033454960744) (lf 13356032135)) (node (lf 56628540203047) (lf 6641530507245635469328) (lf 56628540203047) (lf 56628540203047)) (node (lf 680003) (lf 8855337970971087274030) (lf 680003) (lf 680003)) (node (lf 15101296848) (lf 1062926485121859596) (lf 15101296848) (lf 15101296848))) (node (node (lf 1171471) (lf 3457357) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 7379508360984463310872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249747652) (lf 7822338327135587500096) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15503777959) (lf 130851950936086) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516071190675) (lf 10939924496) (lf 99516071190675) (lf 99516071190675)) (node (lf 93089501971846011145191444) (lf 100066027552796) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843385361) (lf 16509747227) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946281) (lf 114361557975096) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573028832560971784) (lf 11677491246) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516147) (lf 7896125284738862252062) (lf 516147) (lf 516147)) (node (lf 135254360342726) (lf 828759097586679816) (lf 135254360342726) (lf 135254360342726)) (node (lf 16577781975) (lf 8707908129171172032550) (lf 16577781975) (lf 16577781975)))))) (node (node (node (node (node (lf 155653) (lf 16577896633) (lf 1044936280431722552) (lf 155653)) (node (lf 84122707067016) (lf 918833290969448500) (lf 84122707067016) (lf 84122707067016)) (node (lf 1007667) (lf 116558836432926) (lf 1007667) (lf 1007667)) (node (lf 53332287348821) (lf 1062946278210371592) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 9739988966106397196292) (lf 3359007) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811120685952352403462) (lf 8855139796094808195088) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 7896161322331974303790) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 90169483231246) (lf 843877) (lf 843877))) (node (node (lf 9961376916589078724614) (lf 3391829) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 61026049777679) (lf 8264961083723387158552) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249731208) (lf 7896161332227578953792) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13282160193960349040712) (lf 7674593214670058078230) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 86321931657349) (lf 878288798956634136) (lf 86321931657349) (lf 86321931657349)) (node (lf 6936804533563976614036) (lf 8265006121918684200988) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16174948557) (lf 1048699) (lf 16174948557) (lf 16174948557)) (node (lf 70926084202577) (lf 135252279214136) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 1597587) (lf 16510730430) (lf 1107994371796418630) (lf 1597587)) (node (lf 10478164998020038606860) (lf 13087719478) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074925) (lf 8855247897879028072492) (lf 4094074925) (lf 4094074925)) (node (lf 1007709) (lf 891787501600555016) (lf 1007709) (lf 1007709))) (node (node (lf 13490069641) (lf 3326247) (lf 13490069641) (lf 13490069641)) (node (lf 15637733513) (lf 7084333429808762830864) (lf 15637733513) (lf 15637733513)) (node (lf 8412670170696942895236) (lf 7527136372163099492404) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 1044931880103510030) (lf 1990891) (lf 1990891))) (node (node (lf 11745353871) (lf 3440993) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715651726) (lf 116558433779736) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344237589254090412032012) (lf 116561655005256) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 8781587010278994346006) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 878301993364799516) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 131951865233436) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839167571) (lf 76974940848136) (lf 5839167571) (lf 5839167571)) (node (lf 132507057660081) (lf 13288603718) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 891813887195267128) (lf 13221568645)) (node (lf 104464276209806) (lf 13690830915) (lf 104464276209806) (lf 104464276209806)) (node (lf 4228243487) (lf 109962706092076) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 82472767504396) (lf 1810525) (lf 1810525))) (node (node (lf 42334217707533) (lf 3506487) (lf 42334217707533) (lf 42334217707533)) (node (lf 1400875) (lf 7527172381168909221904) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 117659824472116) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 108861583835156) (lf 15638241477) (lf 15638241477))) (node (node (lf 97316510998665) (lf 3285391) (lf 97316510998665) (lf 97316510998665)) (node (lf 132503030833297) (lf 86871887822876) (lf 132503030833297) (lf 132503030833297)) (node (lf 8707800064226900869260) (lf 131955757547606) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823917) (lf 134151425392676) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 100615985488019) (lf 954852741804097566) (lf 100615985488019) (lf 100615985488019)) (node (lf 1405158271937331224) (lf 8264925058224903012382) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 102762974726248130400632852) (lf 8707529810309797806088) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 64329148440629) (lf 135255500439656) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 4764917767) (lf 3457297) (lf 1071971067906162768) (lf 4764917767)) (node (lf 11611185285) (lf 5829855753602429288464) (lf 11611185285) (lf 11611185285)) (node (lf 1441222253865320504) (lf 7084369475098456277038) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 6376054815) (lf 738667313292935180) (lf 6376054815) (lf 6376054815))) (node (node (lf 112710479126669) (lf 3506497) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 7822131139562495524888) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874249) (lf 8265105215404137693238) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 81372451110932) (lf 7986798663) (lf 7986798663))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 8929043885775664726162) (lf 95667980976156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130855843971214) (lf 1441947) (lf 130855843971214) (lf 130855843971214)) (node (lf 16175194343) (lf 13288996934) (lf 16175194343) (lf 16175194343))) (node (node (lf 48929945346069) (lf 878300895061114926) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515701) (lf 7379562407478526738462) (lf 1515701) (lf 1515701)) (node (lf 65426780905495) (lf 114358336749576) (lf 65426780905495) (lf 65426780905495)) (node (lf 65427854778423) (lf 828759099599945766) (lf 65427854778423) (lf 65427854778423))))) (node (node (node (node (lf 1106053) (lf 135256306679992) (lf 107763951403076) (lf 1106053)) (node (lf 101165338624136) (lf 12080930868) (lf 101165338624136) (lf 101165338624136)) (node (lf 1548459) (lf 8855446048566051340318) (lf 1548459) (lf 1548459)) (node (lf 53332287348761) (lf 96766151098376) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 9740205143287027277830) (lf 3490079) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15503646887) (lf 7379409277394614468624) (lf 15503646887) (lf 15503646887)) (node (lf 117111747322053) (lf 8265105211006091182126) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 107761669537806) (lf 942183) (lf 942183))) (node (node (lf 9731956875) (lf 3424599) (lf 9731956875) (lf 9731956875)) (node (lf 11142328850567594852366) (lf 7822284261949826400280) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772262603) (lf 8265105220901695832128) (lf 15772262603) (lf 15772262603)) (node (lf 16175145191) (lf 936845489583292438) (lf 16175145191) (lf 16175145191))) (node (node (lf 117108257235077) (lf 878301993096364056) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857884217955877012) (lf 7822320292945868685340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027399313) (lf 114361021718608) (lf 14027399313) (lf 14027399313)) (node (lf 70926084153425) (lf 13154058308) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 1409359877) (lf 3162371) (lf 1107999869354557520) (lf 1409359877)) (node (lf 990878240020267148) (lf 12885426211) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559213) (lf 7896026213243641315372) (lf 12953559213) (lf 12953559213)) (node (lf 778267) (lf 936823497874341896) (lf 778267) (lf 778267))) (node (node (lf 9597722763) (lf 3506477) (lf 9597722763) (lf 9597722763)) (node (lf 15637880997) (lf 6715425569931664982032) (lf 15637880997) (lf 15637880997)) (node (lf 12027736542807803314182) (lf 105565196386356) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8929278100447367282850) (lf 9076680867865308987406) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361898509) (lf 3539297) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318524526737) (lf 123155503644696) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912724082885) (lf 7896161338824648720460) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 8781713111068560949270) (lf 16040943787) (lf 16040943787))) (node (node (lf 30238650327059) (lf 10940022812) (lf 30238650327059) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 7084324430306089467934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916691) (lf 7231754255613330292744) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919390896) (lf 130855843250256) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 11074183301) (lf 3211529) (lf 936856480538820676) (lf 11074183301)) (node (lf 417827) (lf 14228676692) (lf 417827) (lf 417827)) (node (lf 1581247) (lf 112161729380396) (lf 1581247) (lf 1581247)) (node (lf 6241820749) (lf 91268860657676) (lf 6241820749) (lf 6241820749))) (node (node (lf 80999653353768227677749252) (lf 3277113) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15772000427) (lf 8855355968876922372112) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 7527136373262611120182) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 129752305074196) (lf 15906676901) (lf 15906676901))) (node (node (lf 792713258540826760) (lf 3539315) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 132504104607889) (lf 7379472334386467536924) (lf 132504104607889) (lf 132504104607889)) (node (lf 14027415751) (lf 1071931486360158216) (lf 14027415751) (lf 14027415751)) (node (lf 1080994218402152620) (lf 101166210285606) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 118208171532423) (lf 1080971123556745246) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107974297) (lf 7379508364282998194206) (lf 101717107974297) (lf 101717107974297)) (node (lf 121510330671253) (lf 6789077433839769534472) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724904574675183108148) (lf 135255768875116) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11208302727) (lf 3277077) (lf 1098992666878574672) (lf 11208302727)) (node (lf 15369281669) (lf 7379382255796850196496) (lf 15369281669) (lf 15369281669)) (node (lf 106115624304824) (lf 100067235512366) (lf 106115624304824) (lf 106115624304824)) (node (lf 70925010280529) (lf 936845488912203788) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 112711552835717) (lf 3260741) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511117) (lf 94568200896536) (lf 103915728511117) (lf 103915728511117)) (node (lf 110514274869385) (lf 131953610063926) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 11812388886) (lf 16577798375) (lf 16577798375))) (node (node (lf 46731190542357) (lf 878285499884830736) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987412517) (lf 7527082315773431414812) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843418185) (lf 13959299099) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194287) (lf 15839133804) (lf 16175194287) (lf 16175194287))) (node (node (lf 31337759285257) (lf 954858789453594670) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526425) (lf 8855301933377975222302) (lf 12953526425) (lf 12953526425)) (node (lf 103367511405016791359471638) (lf 134149546344456) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1684411688424226870) (lf 1107982276497424422) (lf 1684411688424226870) (lf 1684411688424226870))))) (node (node (node (node (lf 1138823) (lf 16376463544) (lf 1098986073030033476) (lf 1138823)) (node (lf 1286299) (lf 878307492667850806) (lf 1286299) (lf 1286299)) (node (lf 1564827) (lf 7822203208151649861676) (lf 1564827) (lf 1564827)) (node (lf 48933972287513) (lf 8707691939896383438856) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 110510650499207) (lf 3227941) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879637157) (lf 6715389541134645952528) (lf 11879637157) (lf 11879637157)) (node (lf 117111478853765) (lf 123156980039726) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 127552879132686) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10671497359) (lf 3277145) (lf 10671497359) (lf 10671497359)) (node (lf 131403519221927) (lf 105563317338136) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 123158187999296) (lf 1679437) (lf 1679437)) (node (lf 1908967) (lf 96767090622486) (lf 1908967) (lf 1908967))) (node (node (lf 117110136348821) (lf 963877532842246168) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772698647) (lf 7896125283639350624284) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178579145) (lf 101160975794203) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577380161132323209296) (lf 135253084520516) (lf 13577380161132323209296) (lf 13577380161132323209296)))) (node (node (node (lf 2483134469) (lf 3227907) (lf 130853695766616) (lf 2483134469)) (node (lf 1302559) (lf 918844280247222307) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 7527136367765052981292) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608356753915930) (lf 74775381344264) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13624270987) (lf 3457327) (lf 13624270987) (lf 13624270987)) (node (lf 15637815433) (lf 98965710602256) (lf 15637815433) (lf 15637815433)) (node (lf 15503794375) (lf 109963242962996) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 6789077440436839301140) (lf 7047258181) (lf 7047258181))) (node (node (lf 1225023080250851340) (lf 3342691) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16174686383) (lf 6641539521041959993372) (lf 16174686383) (lf 16174686383)) (node (lf 130306155323589) (lf 117661435084876) (lf 130306155323589) (lf 130306155323589)) (node (lf 59930564993069) (lf 101166076067876) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 100615582834835) (lf 878297595452440606) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 7895981169550786134046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929188018558074372242) (lf 78074452492296) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111830139851395719213236274) (lf 15570108504) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1006706695) (lf 3326217) (lf 1062957271447437380) (lf 1006706695)) (node (lf 1466531) (lf 14362894422) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 116559775957036) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 108861046964236) (lf 15101305037) (lf 15101305037))) (node (node (lf 112709673787531) (lf 3473723) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403964965) (lf 117657408552976) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852101) (lf 7527172402059630149686) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003074085041038983332) (lf 9933160468) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 936845489248239752) (lf 3228023) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3557187603) (lf 8855211860285916020764) (lf 3557187603) (lf 3557187603)) (node (lf 16040730767) (lf 10403037198) (lf 16040730767) (lf 16040730767)) (node (lf 1080994217999302828) (lf 11140792358) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7895918115861830975622) (lf 13087522846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526455) (lf 8855247890182446678046) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269653364884) (lf 8707538817509052563464) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662517) (lf 135256305746036) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 13355835527) (lf 3490073) (lf 129750962896984) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 5829873768000938803216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 105564793733166) (lf 565315) (lf 565315)) (node (lf 12987084341976450695248) (lf 882782498684698636) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 7527046280383705464964) (lf 3293511) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 7895990173451506008088) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455598217) (lf 8265042170506912530496) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 10067050518) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801187861) (lf 963877532305375248) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864341) (lf 98966515908636) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843418129) (lf 1007704) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911023) (lf 1441920) (lf 16040911023) (lf 16040911023))) (node (node (lf 10330573011789929414664) (lf 1080959579020197934) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 499755) (lf 8855337962174994251806) (lf 499755) (lf 499755)) (node (lf 118211661586583) (lf 738665114269679624) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023655) (lf 936839990548758566) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 1204363) (lf 2015470) (lf 108863463030854) (lf 1204363)) (node (lf 1286173) (lf 1080963973643788342) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 7379508371979579588652) (lf 1548349) (lf 1548349)) (node (lf 12691792317210304249880) (lf 8707745983091911983112) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 10268778629) (lf 3162407) (lf 10268778629) (lf 10268778629)) (node (lf 12416589991) (lf 7822194185559232315408) (lf 12416589991) (lf 12416589991)) (node (lf 125907840311429) (lf 8264961099116549947444) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876131) (lf 135249460641806) (lf 1876131) (lf 1876131))) (node (node (lf 11745222795) (lf 3539291) (lf 11745222795) (lf 11745222795)) (node (lf 131403384938639) (lf 7822338305145354944536) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 8265060189303468556360) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145161) (lf 882787996242837526) (lf 16175145161) (lf 16175145161))) (node (node (lf 7822230220957885309074) (lf 13087473688) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424633159703) (lf 116558702215196) (lf 65424633159703) (lf 65424633159703)) (node (lf 132505178546321) (lf 10402922584) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107185) (lf 127556637229126) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 4630814725) (lf 3326211) (lf 1108013063494090856) (lf 4630814725)) (node (lf 10551960982613777399822) (lf 13423370312) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592303) (lf 105564659515436) (lf 4362592303) (lf 4362592303)) (node (lf 1728715) (lf 78074720927756) (lf 1728715) (lf 1728715))) (node (node (lf 42333143932939) (lf 3359031) (lf 42333143932939) (lf 42333143932939)) (node (lf 1044931881714614408) (lf 7527136352371890192400) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14430036103) (lf 112162266251316) (lf 14430036103) (lf 14430036103)) (node (lf 7852564517) (lf 91269397528596) (lf 7852564517) (lf 7852564517))) (node (node (lf 97316511015053) (lf 3309929) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879686289) (lf 7526983236581629083676) (lf 11879686289) (lf 11879686289)) (node (lf 121509793800333) (lf 123159530176596) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873101) (lf 11006574628) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118208171548823) (lf 864777994370547742) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813337) (lf 7084333437505344225310) (lf 31339772813337) (lf 31339772813337)) (node (lf 48933972254741) (lf 81372987424776) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880243) (lf 16509747288) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1543626759) (lf 3211535) (lf 1062958370959065158) (lf 1543626759)) (node (lf 10773132750418740527108) (lf 16107462768) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1441187619047702584) (lf 123156845821996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832738461) (lf 129751768203276) (lf 14832738461) (lf 14832738461))) (node (node (lf 86321394720901) (lf 3375425) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068532865973856059428) (lf 7895909108658213191704) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933166948361) (lf 8855355989767643299894) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 96766956404756) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161191059) (lf 3342711) (lf 14161191059) (lf 14161191059)) (node (lf 16308936883) (lf 7527055294175667142684) (lf 16308936883) (lf 16308936883)) (node (lf 16040648847) (lf 85222218530838) (lf 16040648847) (lf 16040648847)) (node (lf 13503521126143666995246) (lf 135251071254566) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7896026205551422750854) (lf 11544059948) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526453) (lf 7822239229252087496734) (lf 12953526453) (lf 12953526453)) (node (lf 1761367) (lf 11812274184) (lf 1761367) (lf 1761367)) (node (lf 134705544077493) (lf 96768030146596) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1122313) (lf 3440925) (lf 1122313) (lf 1122313)) (node (lf 10846928735012479320070) (lf 7084252365015470014480) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1614019) (lf 109962840309806) (lf 1614019) (lf 1614019)) (node (lf 15101296848) (lf 76974404599820) (lf 15101296848) (lf 15101296848))) (node (node (lf 25839664226315) (lf 3490125) (lf 25839664226315) (lf 25839664226315)) (node (lf 8707709976289488437388) (lf 7822230218754297856024) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936859236700815496) (lf 7896125303430559924288) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9076870068535266164902) (lf 135249997512726) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108257235091) (lf 9664225296) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 7379562406379015110684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192721) (lf 16510050422) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926084202605) (lf 12348751928) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 84122774184073) (lf 819754099167117364) (lf 84122774184073) (lf 84122774184073)) (node (lf 516139) (lf 8855355976573503766558) (lf 516139) (lf 516139)) (node (lf 118211594469526) (lf 882802293115224072) (lf 118211594469526) (lf 118211594469526)) (node (lf 16577781943) (lf 882806693846089784) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 286727) (lf 16577798329) (lf 1107986675215024184) (lf 286727)) (node (lf 101165338640532) (lf 963869282075574307) (lf 101165338640532) (lf 101165338640532)) (node (lf 94905178124558540946620442) (lf 8265105202209998159902) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 48934106603593) (lf 1071953477465128968) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 79791760533807327459983364) (lf 3408159) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282355879) (lf 85771570872336) (lf 12282355879) (lf 12282355879)) (node (lf 46734412161093) (lf 8265096203806836424750) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 91268994875406) (lf 876645) (lf 876645))) (node (node (lf 9961448974183116652550) (lf 3424597) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11142112669538808283150) (lf 100065759117336) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1663051) (lf 8265096213702441074752) (lf 1663051) (lf 1663051)) (node (lf 1621353597059760200) (lf 8707610882799672016918) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 99516339658901) (lf 774708756306296856) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759972) (lf 8855301932278463594524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432081) (lf 90170356400164) (lf 14027432081) (lf 14027432081)) (node (lf 70926084186217) (lf 12349079608) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 7158066364012550996100) (lf 70926084087873) (lf 114361021169744) (lf 7158066364012550996100)) (node (lf 85837127663780156267462668) (lf 918839888039215168) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074909) (lf 98967589650476) (lf 4094074909) (lf 4094074909)) (node (lf 761883) (lf 936823495189987336) (lf 761883) (lf 761883))) (node (node (lf 13490135177) (lf 3375405) (lf 13490135177) (lf 13490135177)) (node (lf 12416589989) (lf 7527055287578597376016) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172895966150788) (lf 7896071253637961613364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 96766553751566) (lf 1925315) (lf 1925315))) (node (node (lf 6420178585566483398790) (lf 3473761) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 8265105198911463276568) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827885064449117683724) (lf 117661166649416) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 936831194455736342) (lf 16040960235) (lf 16040960235))) (node (node (lf 30238650343447) (lf 864780749122306076) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418967) (lf 6420241643651337650206) (lf 135801968418967) (lf 135801968418967)) (node (lf 7718215763) (lf 6124949611188743929864) (lf 7718215763) (lf 7718215763)) (node (lf 1085498367919587536) (lf 13959364688) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 936849883469054008) (lf 10000375941)) (node (lf 303139) (lf 13691805772) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 7822338316140471222316) (lf 12953575607) (lf 12953575607)) (node (lf 6510321749) (lf 8707538819708075819020) (lf 6510321749) (lf 6510321749))) (node (node (lf 24740957888517) (lf 3522871) (lf 24740957888517) (lf 24740957888517)) (node (lf 3154485291) (lf 8855337954478412857360) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 8855446060660679245876) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 114359142055956) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697043081) (lf 3408241) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953460881) (lf 6420241642551826022428) (lf 12953460881) (lf 12953460881)) (node (lf 8707854109071898132620) (lf 131956428636256) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057627309) (lf 135250937036836) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118208171532435) (lf 963859941058854942) (lf 118208171532435) (lf 118208171532435)) (node (lf 1405158271937314840) (lf 8855220868584682405918) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 134704470319301) (lf 666607520231620616) (lf 134704470319301) (lf 134704470319301)) (node (lf 64328208916533) (lf 15570305128) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 4765048839) (lf 3522833) (lf 1107999865461997648) (lf 4765048839)) (node (lf 15369347237) (lf 6641512492847125954576) (lf 15369347237) (lf 15369347237)) (node (lf 1441222253865304120) (lf 7379517380278345973806) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1843297) (lf 747674512547692556) (lf 1843297) (lf 1843297))) (node (node (lf 112711552868493) (lf 3522881) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 8264852997332330070040) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745161) (lf 117659958689846) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798631) (lf 8707908119275567382548) (lf 7986798631) (lf 7986798631))) (node (node (lf 29139004465171) (lf 3383707) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 6715425576528734748700) (lf 1482805) (lf 1482805)) (node (lf 130855441318030) (lf 1441915) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194343) (lf 13960085584) (lf 16175194343) (lf 16175194343))) (node (node (lf 31337759301641) (lf 878301994572759086) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416622745) (lf 7527136360068471586846) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215151174) (lf 9127526408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1684411689229664342) (lf 882802295128490022) (lf 1684411689229664342) (lf 1684411689229664342))))) (node (node (node (node (lf 1138821) (lf 16510779576) (lf 1044942877501489220) (lf 1138821)) (node (lf 237595) (lf 12080144436) (lf 237595) (lf 237595)) (node (lf 1548443) (lf 123155906297886) (lf 1548443) (lf 1548443)) (node (lf 48934106505241) (lf 7231952413996934955016) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 9740205143287027277828) (lf 3522847) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 100617059360903) (lf 7822131135164449013776) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840344261) (lf 8855401021365870575662) (lf 125907840344261) (lf 125907840344261)) (node (lf 843811) (lf 108861181181966) (lf 843811) (lf 843811))) (node (node (lf 87420906365063) (lf 3490135) (lf 87420906365063) (lf 87420906365063)) (node (lf 11142328850567594819598) (lf 7896071238244798824472) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758980235) (lf 8855401031261475225664) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 96767090294806) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117110136316053) (lf 878307490654584856) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424645268) (lf 8855337961075482624028) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16175079633) (lf 127555160989800) (lf 16175079633) (lf 16175079633)) (node (lf 13577380161132323242088) (lf 127556503011396) (lf 13577380161132323242088) (lf 13577380161132323242088)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 114361021497424) (lf 2483101701)) (node (lf 990895282651873428) (lf 12886237248) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559197) (lf 8855256905078282829868) (lf 12953559197) (lf 12953559197)) (node (lf 680011) (lf 1044909887320686600) (lf 680011) (lf 680011))) (node (node (lf 11476770955) (lf 3522861) (lf 11476770955) (lf 11476770955)) (node (lf 15637717129) (lf 7084360451406527102992) (lf 15637717129) (lf 15637717129)) (node (lf 98531217821732469624815622) (lf 7527172400960118521908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 1062927584633487374) (lf 1876069) (lf 1876069))) (node (node (lf 44531361898505) (lf 3162467) (lf 44531361898505) (lf 44531361898505)) (node (lf 132503030849709) (lf 131951596797976) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886871749) (lf 8855392030659290234956) (lf 130305886871749) (lf 130305886871749)) (node (lf 1071986469458493610) (lf 1062931984022339606) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 47832447049751) (lf 10469531676) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 7379472335485979164702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309215443) (lf 7305541231908302716936) (lf 16309215443) (lf 16309215443)) (node (lf 1085498367650955440) (lf 134154378182736) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 13221666949) (lf 3227913) (lf 8560226106682844512324) (lf 13221666949)) (node (lf 1351843) (lf 1080981565829988419) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 7896161321232462676012) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 11812306956) (lf 6241820701) (lf 6241820701))) (node (node (lf 81000834017453136398098436) (lf 3359035) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 15772016811) (lf 112159850332176) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745223) (lf 7896071254737473241142) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 130851816718356) (lf 16443547845) (lf 16443547845))) (node (node (lf 936828446616682632) (lf 3195253) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8855301943827497320592) (lf 7527046286976412385308) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040730827) (lf 85221279006728) (lf 16040730827) (lf 16040730827)) (node (lf 8855504637150434525356) (lf 107763280150566) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782210711) (lf 10603487262) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 7527082316872943042590) (lf 12416639157) (lf 12416639157)) (node (lf 134704470204565) (lf 7305586267904576503816) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724904574675183108148) (lf 15838740588) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13355786375) (lf 3277079) (lf 1062977062656868440) (lf 13355786375)) (node (lf 99517413499013) (lf 7822104113566684741648) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304816) (lf 7527136368864564609070) (lf 106115624304816) (lf 106115624304816)) (node (lf 106390194929471084095537232) (lf 96766419206156) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 112711552966797) (lf 3342661) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304812916909) (lf 7084333434206809341976) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035271) (lf 7527172407557188288576) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 101165136543766) (lf 15638257863) (lf 15638257863))) (node (node (lf 46732801155093) (lf 878301992559493136) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538930286629) (lf 7822230220953321111580) (lf 33538930286629) (lf 33538930286629)) (node (lf 44535388905489) (lf 13959913552) (lf 44535388905489) (lf 44535388905489)) (node (lf 1958123) (lf 15973351534) (lf 1958123) (lf 1958123))) (node (node (lf 48929945329673) (lf 963865988708352046) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515673) (lf 105563719991326) (lf 1515673) (lf 1515673)) (node (lf 103367511432038939215052822) (lf 135249057988616) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023667) (lf 96768164364326) (lf 2023667) (lf 2023667))))) (node (node (node (node (lf 1204359) (lf 1007731) (lf 1107993272284790852) (lf 1204359)) (node (lf 1302683) (lf 900819985864613942) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 95669054717996) (lf 1466539) (lf 1466539)) (node (lf 53332287234073) (lf 7674728314962298044424) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 10268778631) (lf 3260709) (lf 10268778631) (lf 10268778631)) (node (lf 12416508069) (lf 7084324422609508073488) (lf 12416508069) (lf 12416508069)) (node (lf 125907571875973) (lf 131953073193006) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892581) (lf 129751902421006) (lf 1892581) (lf 1892581))) (node (node (lf 11745239183) (lf 3359067) (lf 11745239183) (lf 11745239183)) (node (lf 131404458762415) (lf 7822320290746845429784) (lf 131404458762415) (lf 131404458762415)) (node (lf 42336231399437) (lf 131954281152576) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145189) (lf 7305739397988488773654) (lf 16175145189) (lf 16175145189))) (node (node (lf 117110136283269) (lf 1080971123154092056) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424767508519) (lf 8855355975473992138780) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912724066449) (lf 101163324866616) (lf 114912724066449) (lf 114912724066449)) (node (lf 13577380161132188991568) (lf 13154385988) (lf 13577380161132188991568) (lf 13577380161132188991568)))) (node (node (node (lf 4630618117) (lf 3260675) (lf 11812208728) (lf 4630618117)) (node (lf 10551816850382935736334) (lf 963880284506996808) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 864795044384964764) (lf 7822284272944942678060) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1810643) (lf 8707908112678497615880) (lf 1810643) (lf 1810643))) (node (node (lf 7453250302387237781643) (lf 3506479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15637880969) (lf 7084369458605781860368) (lf 15637880969) (lf 15637880969)) (node (lf 13490512007) (lf 7822338320538517733428) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 7674521155976508391444) (lf 7047258149) (lf 7047258149))) (node (node (lf 1225023080250851336) (lf 3178857) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 106114751783057) (lf 6715326497336932417564) (lf 106114751783057) (lf 106114751783057)) (node (lf 114912724033677) (lf 123158993305676) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722662957) (lf 107763145932836) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 118207768879251) (lf 810737553727979550) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 8855211861385427648542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 792711608869699592) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 15838576728) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1543577607) (lf 3195149) (lf 1107993268392230980) (lf 1543577607)) (node (lf 1351717) (lf 15033720928) (lf 1351717) (lf 1351717)) (node (lf 1564847) (lf 8855401020266358947884) (lf 1564847) (lf 1564847)) (node (lf 15101304989) (lf 114358605185036) (lf 15101304989) (lf 15101304989))) (node (node (lf 95118293049483) (lf 3506491) (lf 95118293049483) (lf 95118293049483)) (node (lf 59927477723173) (lf 123154966773776) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874309) (lf 8855337975369133785142) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 828759098391986196) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 7717953587) (lf 94568469331996) (lf 7717953587) (lf 7717953587)) (node (lf 16040681671) (lf 96766553710606) (lf 16040681671) (lf 16040681671)) (node (lf 1957999) (lf 127554489745446) (lf 1957999) (lf 1957999))) (node (node (lf 7896026205551489900690) (lf 783720904101576748) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639129) (lf 98966650126366) (lf 12416639129) (lf 12416639129)) (node (lf 1098995421161226388) (lf 675614719486377992) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443547861) (lf 16375611508) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208417415) (lf 3522841) (lf 134149009473624) (lf 11208417415)) (node (lf 1368103) (lf 6346382602065745772560) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 7822320302841473335342) (lf 581699) (lf 581699)) (node (lf 12987084341976450662480) (lf 8707745985290935238668) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 7527046286980976582794) (lf 3342663) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488486564) (lf 95667712540696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595131529) (lf 8855337980866691924032) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 127553416003606) (lf 16577781959) (lf 16577781959))) (node (node (lf 83418980840614172431630340) (lf 1008895936393117712) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325524299813) (lf 7084369465202851627036) (lf 64325524299813) (lf 64325524299813)) (node (lf 62128917192777) (lf 15838961772) (lf 62128917192777) (lf 62128917192777)) (node (lf 1958063) (lf 107764488110136) (lf 1958063) (lf 1958063))) (node (node (lf 10330573028832560988180) (lf 11677319203) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499739) (lf 109961766567966) (lf 499739) (lf 499739)) (node (lf 135804116164759) (lf 792724803009429512) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023639) (lf 1062940778773020710) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 1335435) (lf 16510730430) (lf 1044943977013116998) (lf 1335435)) (node (lf 10478020865789331144716) (lf 1080971125167358006) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 7527082324569524437036) (lf 4362575925) (lf 4362575925)) (node (lf 778333) (lf 882780302345797640) (lf 778333) (lf 778333))) (node (node (lf 110511187370117) (lf 3211559) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879637129) (lf 8855211853688846254096) (lf 11879637129) (lf 11879637129)) (node (lf 8412670172896167502018) (lf 8855256909476329340980) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 9530507278) (lf 1925351) (lf 1925351))) (node (node (lf 96217938911367) (lf 3318163) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 7896125281440327368728) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162573) (lf 8855355999663247949896) (lf 59928820162573) (lf 59928820162573)) (node (lf 1974505) (lf 891795195497594902) (lf 1974505) (lf 1974505))) (node (node (lf 7822230218758660702340) (lf 878288799225069596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93694038668630720082395158) (lf 8855401011470265925660) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132506252353681) (lf 134150821511284) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 129755660517446) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 130853695914094) (lf 9463472261)) (node (lf 855771350710796430) (lf 954875276826345539) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592287) (lf 7527172396562072010796) (lf 4362592287) (lf 4362592287)) (node (lf 1728667) (lf 792711609138135052) (lf 1728667) (lf 1728667))) (node (node (lf 24740152582149) (lf 3408183) (lf 24740152582149) (lf 24740152582149)) (node (lf 1044936279761125512) (lf 7822284257551779889168) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8486466154191170060422) (lf 8855392017465150701620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 11812372500) (lf 6778560549) (lf 6778560549))) (node (node (lf 114908697059469) (lf 3342697) (lf 114908697059469) (lf 114908697059469)) (node (lf 16174686381) (lf 7822131141761518780444) (lf 16174686381) (lf 16174686381)) (node (lf 130305886822541) (lf 131955623329876) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 127554355527716) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615582834823) (lf 878307491057238046) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558553) (lf 7527055295275178770462) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327403610133) (lf 792714907404632072) (lf 64327403610133) (lf 64327403610133)) (node (lf 16309182643) (lf 1048664) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 2617368583) (lf 3244303) (lf 108860241805382) (lf 2617368583)) (node (lf 10773348923200854310916) (lf 16107044931) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11806492703664705601592) (lf 131952938975276) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1008927826794610844) (lf 134149814779916) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 95117487743109) (lf 3408193) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532857727317475340) (lf 85772107743256) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729259970569) (lf 112162400469046) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 7674674278363839266836) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 7822203199355556839452) (lf 12282388627) (lf 12282388627)) (node (lf 130855844004038) (lf 82471963025430) (lf 130855844004038) (lf 130855844004038)) (node (lf 1648378493627318318) (lf 11141120038) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1253401) (lf 11543273516) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 8264961087021922041886) (lf 106115288703129) (lf 106115288703129)) (node (lf 65426915254343) (lf 101164197019656) (lf 65426915254343) (lf 65426915254343)) (node (lf 1103514964915290292) (lf 1062939679261392932) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13745036271623) (lf 3473693) (lf 13745036271623) (lf 13745036271623)) (node (lf 10847144912193109418018) (lf 7379400270195359711248) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1630403) (lf 8265060175009817395246) (lf 1630403) (lf 1630403)) (node (lf 1843420) (lf 1098955283483230220) (lf 1843420) (lf 1843420))) (node (node (lf 25839664226311) (lf 3539277) (lf 25839664226311) (lf 25839664226311)) (node (lf 1433647) (lf 8264952076524132401176) (lf 1433647) (lf 1433647)) (node (lf 8560226109437932765320) (lf 8265060184905422045248) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 10067378198) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626131) (lf 13087408144) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322573477) (lf 7527136358968959959068) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396716465226405969936) (lf 16509788278) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856946257) (lf 127555697705016) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715094462613) (lf 878307492533633076) (lf 101715094462613) (lf 101715094462613)) (node (lf 516123) (lf 112160789856286) (lf 516123) (lf 516123)) (node (lf 135254360342678) (lf 891809492369981448) (lf 135254360342678) (lf 135254360342678)) (node (lf 16577650871) (lf 891813893100847160) (lf 16577650871) (lf 16577650871)))))) (node (node (node (node (node (lf 548871) (lf 16443580601) (lf 891820490170613828) (lf 548871)) (node (lf 828746454143238280) (lf 963877534721294388) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564861) (lf 8855401012569777553438) (lf 1564861) (lf 1564861)) (node (lf 48934106603545) (lf 1098975075229401096) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 9740205138888510980100) (lf 3440927) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503581351) (lf 6715326490739862650896) (lf 15503581351) (lf 15503581351)) (node (lf 97926681079912863791333380) (lf 8855392014166615818286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 11812323342) (lf 942181) (lf 942181))) (node (node (lf 87420906365067) (lf 3359063) (lf 87420906365067) (lf 87420906365067)) (node (lf 11142328850567594852390) (lf 7379562404179991855128) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5167996939) (lf 8855392024062220468288) (lf 5167996939) (lf 5167996939)) (node (lf 1621357445551800392) (lf 828759098526203926) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 117108525703317) (lf 878297595049787416) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759956) (lf 105563585773596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206729) (lf 91269868027942) (lf 15101206729) (lf 15101206729)) (node (lf 62129722695761) (lf 108864805060676) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1089541) (lf 211114890494048) (lf 1044949474571255888) (lf 1089541)) (node (lf 103914386137229) (lf 963875879145463872) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094009373) (lf 7084369473998944649260) (lf 4094009373) (lf 4094009373)) (node (lf 778315) (lf 8560226073697495678984) (lf 778315) (lf 778315))) (node (node (lf 7379382255801213173892) (lf 3391789) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879620745) (lf 7822203192758487072784) (lf 11879620745) (lf 11879620745)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 7305793436785970806798) (lf 1925283) (lf 1925283))) (node (node (lf 1187857) (lf 3490145) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 117657945423896) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114947084) (lf 123158724870216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 82471962738710) (lf 15906726091) (lf 15906726091))) (node (node (lf 47830836387863) (lf 918823944650850332) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 6641602572536254922782) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430150867) (lf 792710509358055432) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587504) (lf 127557308317776) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 891820484265033796) (lf 11074117765)) (node (lf 319523) (lf 14228414548) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 7896125292435443646508) (lf 12953575599) (lf 12953575599)) (node (lf 6510321741) (lf 675616918509633548) (lf 6510321741) (lf 6510321741))) (node (node (lf 42333143932933) (lf 3178809) (lf 42333143932933) (lf 42333143932933)) (node (lf 11745468587) (lf 109960827043856) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852103) (lf 123157382692916) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 9932832788) (lf 16443613413) (lf 16443613413))) (node (node (lf 114910844559501) (lf 3457393) (lf 114910844559501) (lf 114910844559501)) (node (lf 16174817457) (lf 6641602571436743295004) (lf 16174817457) (lf 16174817457)) (node (lf 8707854107422429315212) (lf 10402988040) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 11006902308) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782145171) (lf 963877533244899358) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 95668115193886) (lf 106115288719541) (lf 106115288719541)) (node (lf 117112149942421) (lf 82472499068936) (lf 117112149942421) (lf 117112149942421)) (node (lf 1675403390463279188) (lf 130857722298476) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 9597689991) (lf 3358995) (lf 114357799944272) (lf 9597689991)) (node (lf 12148056197) (lf 6715299469142098378768) (lf 12148056197) (lf 12148056197)) (node (lf 869299194305118384) (lf 8264961095818015064110) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 53332690018385) (lf 882802293383659532) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 95118293049477) (lf 3547567) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 86871619387416) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614661) (lf 8855446061760190873654) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 90170020102166) (lf 6912794663) (lf 6912794663))) (node (node (lf 46731190509587) (lf 3211649) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638579237) (lf 7084360458003596869660) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 12349038648) (lf 1712209) (lf 1712209)) (node (lf 1974511) (lf 1441880) (lf 1974511) (lf 1974511))) (node (node (lf 48929945346057) (lf 900815593925050414) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526425) (lf 7822284265248361283614) (lf 12953526425) (lf 12953526425)) (node (lf 103366625961301253300994070) (lf 127552476479496) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1684411689229664310) (lf 96768164036646) (lf 1684411689229664310) (lf 1684411689229664310))))) (node (node (node (node (lf 1204357) (lf 135256306679992) (lf 1062957276011003972) (lf 1204357)) (node (lf 253979) (lf 13087703092) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 131951999451166) (lf 1564851) (lf 1564851)) (node (lf 53332287332425) (lf 7305739390291907379208) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 84122371432583) (lf 3178789) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005875364007) (lf 86871082516496) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 117659421818926) (lf 112713432342661) (lf 112713432342661)) (node (lf 942187) (lf 114358739402766) (lf 942187) (lf 942187))) (node (node (lf 9731956871) (lf 3539287) (lf 9731956871) (lf 9731956871)) (node (lf 105015240155303) (lf 8265006119719660945432) (lf 105015240155303) (lf 105015240155303)) (node (lf 1925323) (lf 117660629778496) (lf 1925323) (lf 1925323)) (node (lf 16175145191) (lf 1062946279149895702) (lf 16175145191) (lf 16175145191))) (node (node (lf 99516339626117) (lf 900803493190197272) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 109961632350236) (lf 1499191) (lf 1499191)) (node (lf 15101206673) (lf 129754184245356) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488510992464) (lf 129755526299716) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 4630585349) (lf 3195139) (lf 127555160834136) (lf 4630585349)) (node (lf 990895282651873420) (lf 12885450816) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058221) (lf 100067101294636) (lf 12685058221) (lf 12685058221)) (node (lf 1007699) (lf 1062924286098604040) (lf 1007699) (lf 1007699))) (node (node (lf 13624254603) (lf 3359023) (lf 13624254603) (lf 13624254603)) (node (lf 12416589961) (lf 7527082309176361648144) (lf 12416589961) (lf 12416589961)) (node (lf 12027736550504384708614) (lf 7822320306140008218676) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315726437) (lf 8707908115977032499214) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361882121) (lf 3195235) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953460911) (lf 6346391615862070296604) (lf 12953460911) (lf 12953460911)) (node (lf 112713566560397) (lf 116561923440716) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 91270471270436) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546404981246148614) (lf 13087506460) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 7527046288075924013086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134419) (lf 630578720528236552) (lf 14430134419) (lf 14430134419)) (node (lf 1085497268139327664) (lf 135253889826896) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 13221798021) (lf 3260681) (lf 8707800059272789360708) (lf 13221798021)) (node (lf 1368227) (lf 14362632278) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 8265096202707324796972) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 101164465455116) (lf 6241755165) (lf 6241755165))) (node (node (lf 86321394720907) (lf 3391803) (lf 86321394720907) (lf 86321394720907)) (node (lf 8633859947400709554314) (lf 8855391997673941401616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 8265006136212335362102) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 134150351650836) (lf 16443547813) (lf 16443547813))) (node (node (lf 7674638247921714299016) (lf 3277173) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1466419) (lf 7822194192156302082076) (lf 1466419) (lf 1466419)) (node (lf 16040730823) (lf 96767426265100) (lf 16040730823) (lf 16040730823)) (node (lf 1080994218401956012) (lf 108862791794726) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 118209782145159) (lf 10940039198) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526455) (lf 7822230222052832739358) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269653364932) (lf 7674521149379438624776) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1675403389523623988) (lf 135255903092846) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 10134610055) (lf 3326231) (lf 1071986461069115480) (lf 10134610055)) (node (lf 125906229502117) (lf 7895891089861657165840) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624272048) (lf 7822284274044454305838) (lf 106115624272048) (lf 106115624272048)) (node (lf 12986944728738600517712) (lf 1044931879969292300) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 6346382602072256233604) (lf 3162439) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 7379481339386699038744) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147913) (lf 7822320312737077985344) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 108861718052886) (lf 15638257831) (lf 15638257831))) (node (node (lf 29139004465157) (lf 864780748316999696) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638464533) (lf 8264952078723155656732) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192781) (lf 13959651408) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943791) (lf 16376004724) (lf 16040943791) (lf 16040943791))) (node (node (lf 48932092846101) (lf 963877534318641198) (lf 48932092846101) (lf 48932092846101)) (node (lf 516157) (lf 7527172388865490616350) (lf 516157) (lf 516157)) (node (lf 103367511432038389123694614) (lf 9127854088) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880279) (lf 882796795020214310) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 1335431) (lf 1007723) (lf 107763951730756) (lf 1335431)) (node (lf 1269907) (lf 954870335600754742) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 6715425585324827770924) (lf 1466523) (lf 1466523)) (node (lf 12691760790363645214744) (lf 882780299661443080) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 110511187370119) (lf 3309861) (lf 110511187370119) (lf 110511187370119)) (node (lf 11208532105) (lf 7379472327789397770256) (lf 11208532105) (lf 11208532105)) (node (lf 125908377247941) (lf 7527091336166825705524) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 130851414065166) (lf 1925349) (lf 1925349))) (node (node (lf 96217938911371) (lf 3391835) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221903) (lf 8855337958876459368472) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551710733) (lf 7822338331533634011208) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638241481) (lf 7674674279463350894614) (lf 15638241481) (lf 15638241481))) (node (node (lf 6641530511650192507012) (lf 10939990040) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424767508503) (lf 112160655638556) (lf 65424767508503) (lf 65424767508503)) (node (lf 132505178579089) (lf 1107993268728021060) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107241) (lf 114362497499206) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 1062977067220303976) (lf 2483200005)) (node (lf 10551960965571011592206) (lf 13423108168) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 7896071249239915102252) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 9003074032256896827400) (lf 1810635) (lf 1810635))) (node (node (lf 1155085) (lf 3391797) (lf 1155085) (lf 1155085)) (node (lf 828759099600830600) (lf 7822239221555506102288) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 118210990497927) (lf 7896125296833490157620) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693605) (lf 675621313871790100) (lf 7315693605) (lf 7315693605))) (node (node (lf 1225023080250834952) (lf 3211625) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 132503030849681) (lf 7084261378811794538524) (lf 132503030849681) (lf 132503030849681)) (node (lf 121510062301325) (lf 131955086458956) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129722466349) (lf 108862657576996) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87421443301511) (lf 878300893987373086) (lf 87421443301511) (lf 87421443301511)) (node (lf 1515577) (lf 94568603549726) (lf 1515577) (lf 1515577)) (node (lf 48933972369429) (lf 7231763262812585050120) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662547) (lf 15972810840) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2617319431) (lf 3244301) (lf 107760730177604) (lf 2617319431)) (node (lf 29140078338053) (lf 15033172035) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564831) (lf 117659287601196) (lf 1564831) (lf 1564831)) (node (lf 14832804045) (lf 9395961868) (lf 14832804045) (lf 14832804045))) (node (node (lf 112710479093899) (lf 3522875) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926403915789) (lf 131951059927056) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120437257) (lf 109963377180726) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 891809493175287828) (lf 7449944167) (lf 7449944167))) (node (node (lf 82814444134824463330082835) (lf 3277175) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12282405043) (lf 6715398554930970476572) (lf 12282405043) (lf 12282405043)) (node (lf 13624729743) (lf 10403086356) (lf 13624729743) (lf 13624729743)) (node (lf 62129856929839) (lf 129753513033766) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7896026202252887867526) (lf 810742494416699427) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515703) (lf 7084369466302363254814) (lf 1515703) (lf 1515703)) (node (lf 9003002017000365523092) (lf 90169080578056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547829) (lf 16509829238) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13355901063) (lf 3375389) (lf 8781713156148537688168) (lf 13355901063)) (node (lf 30239724199943) (lf 6420169578360718196752) (lf 30239724199943) (lf 30239724199943)) (node (lf 614467) (lf 7896107279136445759534) (lf 614467) (lf 614467)) (node (lf 12987084341976316444752) (lf 936825694213242892) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 7527046286980976582788) (lf 3391821) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8707655931444491223180) (lf 7084360455804573614104) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035209) (lf 109964048269376) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 129752439291926) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321931657363) (lf 1080953530431176720) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987297813) (lf 7527091322972686172188) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750363153) (lf 16375832692) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974385) (lf 108863999754296) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028832560988168) (lf 11678277678) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1007677) (lf 7822338308443889827870) (lf 1007677) (lf 1007677)) (node (lf 135804116066455) (lf 747672313524437000) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023607) (lf 91268055760934) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 1597579) (lf 2015422) (lf 1062958375522631750) (lf 1597579)) (node (lf 10478164980977407000588) (lf 12215148598) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575917) (lf 7822230229749414133804) (lf 4362575917) (lf 4362575917)) (node (lf 761939) (lf 891787498916200456) (lf 761939) (lf 761939))) (node (node (lf 10268844169) (lf 3227943) (lf 10268844169) (lf 10268844169)) (node (lf 15637815463) (lf 94567664025616) (lf 15637815463) (lf 15637815463)) (node (lf 7822338331541218279556) (lf 100067638165556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 936845489046421518) (lf 1990887) (lf 1990887))) (node (node (lf 10671480967) (lf 3375457) (lf 10671480967) (lf 10671480967)) (node (lf 8781505959783715651750) (lf 112160387203096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 112163608428616) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145161) (lf 936831191771381782) (lf 16175145161) (lf 16175145161))) (node (node (lf 7822230220957683957892) (lf 783715955829489692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855638) (lf 117658213859356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855446076609772716176) (lf 5239505895649074839560) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057856721) (lf 130855172161606) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 134152230797428) (lf 10000343173)) (node (lf 87421510402190) (lf 1080976068271767587) (lf 87421510402190) (lf 87421510402190)) (node (lf 4228309039) (lf 7896107278036934131756) (lf 4228309039) (lf 4228309039)) (node (lf 1663131) (lf 81373255860236) (lf 1663131) (lf 1663131))) (node (node (lf 24740957921293) (lf 3424567) (lf 24740957921293) (lf 24740957921293)) (node (lf 1044936280432230536) (lf 8855301925681393827856) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1646665) (lf 116560312827956) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 101165002326036) (lf 15906709733) (lf 15906709733))) (node (node (lf 97316511015049) (lf 3162479) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751766673) (lf 7895918118056491204636) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132676) (lf 8855446079352376918102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 129753378816036) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118207768879239) (lf 900809546275553310) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542169) (lf 7822203200455068467230) (lf 35737953542169) (lf 35737953542169)) (node (lf 102762974726248130400632900) (lf 7674512142180183867400) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1108019665060905138) (lf 129757942218856) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 4764852231) (lf 3375377) (lf 1044949469739286608) (lf 4764852231)) (node (lf 10773348927598900822020) (lf 16107724912) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11806492703664705601592) (lf 8264952088618760306734) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6510338135) (lf 135249326424076) (lf 6510338135) (lf 6510338135))) (node (node (lf 112709673787525) (lf 3440961) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068532865973856059404) (lf 7084261376612771282968) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57730333810761) (lf 8855392018564662329398) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986864231) (lf 936830094944108564) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 16308953267) (lf 8264925057125391384604) (lf 16308953267) (lf 16308953267)) (node (lf 114362766901390) (lf 11007123492) (lf 114362766901390) (lf 114362766901390)) (node (lf 16175194347) (lf 12349472824) (lf 16175194347) (lf 16175194347))) (node (node (lf 13745439023113) (lf 13087637548) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 8855256897381701435422) (lf 12953526453) (lf 12953526453)) (node (lf 48934106488855) (lf 107761266884616) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 90168544133156) (lf 2023543) (lf 2023543)))) (node (node (node (lf 40133315338247) (lf 3490077) (lf 40133315338247) (lf 40133315338247)) (node (lf 10847144907794593103878) (lf 7526974222785304559632) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663171) (lf 8855355985369596788782) (lf 1663171) (lf 1663171)) (node (lf 15101296848) (lf 81373390077966) (lf 15101296848) (lf 15101296848))) (node (node (lf 25840603766799) (lf 3178833) (lf 25840603766799) (lf 25840603766799)) (node (lf 25841409253391) (lf 8855247886883911794712) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044945627757707400) (lf 8855355995265201438784) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282160193960349040712) (lf 8707601875600417259542) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108525670547) (lf 734172511369134104) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973625493) (lf 7822284264148849655836) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 1048603) (lf 14027432137) (lf 14027432137)) (node (lf 70926084202601) (lf 129754720993336) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 101715094462601) (lf 900818886352863267) (lf 101715094462601) (lf 101715094462601)) (node (lf 1007679) (lf 7896161313535881281566) (lf 1007679) (lf 1007679)) (node (lf 135254360244374) (lf 936845488643768328) (lf 135254360244374) (lf 135254360244374)) (node (lf 16577650871) (lf 936849889374634040) (lf 16577650871) (lf 16577650871)))))))
set_option maxRecDepth 524288 in
private def p35950 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22fe4ae88bea2df1964232424388a6090a8b6c5bd15f508be109822ea2d702ac07851698b521efa4a6c9611299459e12882c90049452e02c914aa2cb0e541405163888e119a8b0c849105b20b447784aaa2bf005c355515d8dce12ae23a84aaa2b711d403284ac8f9b1f348acc895129f250c4a75157809a06628aac24f0de61aaa8a9d09b1091454604388919122453e4b0884aa29b426c49a514b88ea12ac043914991de257c424490592ba24128a3c775024a157a8a2c0430945450e35587b90c81450621d845ca27f108422f448788e6121a89ec6d908ea12a289dc95f11dd44e631c863f0a8129be122825c94cf01a4053489394de299c0d68a6290af11cc35984d5090d03360668857112544de28485408f6f1edc320513586de1ad401b825ea2671acc26c8704a2630f0444d895f118d44be0ac819881ef115c41040f581ea003407b512d8ae204ca850c44f214144ae4388670a23b195c2458540a1cf1ffc40f50e5841e11040d282389197112c18848998ce621c62308621924e24a44714241842a0902294c2c706520c8a292c5250c4214a241bc6450c1e19b2418c44b104120be2f48471907e221a0d0c50f0eda2084208872c8337066c00781a088df11c4203846e8ddf013424f43c3801220c441743118fda207a187c95d10e101fe22a882280fb1b0c24e400580aa015c02c8053024e01fc03e812f0dde0c3c7cb8e8d1dde3d8c7a7831107861b5400243a78d6a0972002c29f1f360014000829305363cdc7bb86b5074d0f0e028829f1f36093c002800105360a447bb829307523cdc7d086b50db20e9e3828937127220c441b8891119609741e182d105ae11647ce87a306990c3e097805500a60c3c77885511d010c3e097805900a60c3c1d38e8f21ce3eaa1d3c30f00a615442a78e96861f04bc02b805300a20c3c7b28e8f1ea20c4414f90df07420ea4408430f80ae014c88e830f21ca0a7c2a88e92861f015c029830f21ca1d5402890df07520e9c411430fa23a01fc02b805321ca0c4418786f90eaa11f40288899097a17dc411489989ce3a2c44c82931d0544a61ec8810a24f114440e45c9875e17f41ab85a7033d17162e285c90c8144961af8418a247195c2a251218fb2203a88fc47d09da1bb425e511986ae0eb2880c04d033943f688488c89227257c49a4617906e244c30b4f9f82b2075a3adc94311951bbe02a805700a601441c786ef0eb63a047748eeb0622437a377c38f025e01fc02b805900a6014400280011f2e3a347b18f4f0622093c14886950d3a1b5437986ef05263e7c7cd8f370d6a226438290fd126e20c4448825d05a20b5c88c8f9c8eb704bc02b80530eb63d44872c5511d091d6e1c7812f00a6014486f875b1eca0c44747475b80a20e3c86f82fd0df211f4097807f00ae0164029911f2202139c25e85f70be643942a585510a9e3a6c14f8333064e354c74b8e930c8214c43ad8e950d921d4a88fc38f00a2437c03f8053223a0c4c188829f05263a5c74988991d054476097805900a6439288dc5a70c81446629987a30e99445e36485390949445632b8640a22744343825111926a24fe4af893ea21f152c2f98640a21b442449b510b8da2013c250475b8dbe1abc3bc87230e0a24d4416893f0eb544264b08890a20f16ec58a50db80960e040ce48998dae1acc002800121b61c14061893d04ba20f641e8898816b086405a51058182030c5a951039286244a879c6530a1216042a04845911a19cc422892a910743cc44151019d163d841888f4ca1ff0a4437986f7104543f67c390df1e9943ee1278290a1f305640e850f7858e0c9c19150f5886608b2879c965123d43c60c8817f004943be0bd818b004943b61638322845b196411650eb8cae1742874c1830049439e2a9855b1f2d43967b28e870aa23d8a871c57f1ec9090e10a81230485434e10990d2a1c31dd441050df849e1be414850dd885a11b242bc95510ad436e36b800690d7250c43550d992c223a286bc91f120f2594483490d90f22482453c963114d242e494890c907f20fc48550d5921a24a446150d38cb610b41174469865e11a2868c7210a05422632d9088917322e44ae887a800f001c00086b3090e1c14867c8e912c224da866c7250e95432e163831e928f065424c85d8908321044a350c987ce119a863c3f1073d4316074822ea18709441298418908f211c45d839ea14b10e485250c19082218c09950bf91ba21e64b18878a17b098421782f2a177057c12048b791ba258c45b50b988fe120432050b78b4617a285ac357216142ce2108b8ea1630b1c2178418a15f058c0fa50ad8862061423250ab885e098417c50a9845e08ac218819ca14f0c2c200839ea14b0d441cf50a3831a082a850c2150372090284fc6cd09454276447909b92be226a472c84511c924b6416892d0d2522ce4a488b2915f2594457509982b2009284bc215048542562d385d2a127236c848c9651105222e494888aa11f0f6c2148466a11b10bc17a508b8d2624d44af892ca113084c0768433045d421e21d887f8842083423080bf11c6088c421c84310fd421610680bf0446420e099887912c62182116c213030e08b2232c2130459118e23283ef08c5420610686490842088283fc20f0cc210f411c4677814a082a33ac6770c3a19d283ec3bd0872118a83dc50f0ab9) (ReplayFast.packedGroup 6 0x1f2a854c6c9094125960ac8964a14b18ec2af5085819e00924b4c457212d25960e981d7089e425a37cc6f90979258e37684bc92c342e490044a388f6128a4afc0572365255e26891b89297084c8544949884e42124a3c6dd242514f6032853c9287093c87f493388f64892498c4cd23e91a2603086888f6b11ec3da492980ca479a1d3c245074d249e32b8946844308341104235841e08d211dc20f0475247632d90c484b7091412d425f848a097a111c20d044508961068224843b083410e421f841a087a48dc3b9214908e61078238846f083c11b4283848e0a0a13dc24704f512b623a84ac84ff091c13f427d848e09f2257c475095d239e26c921c918b239c462488d91ce2232440c8e7110121d6473887490cb239c43248fb9252249a46cc92911f521ce49488729077236441d4839923a20e2479c91d11e523e64a488f890c7252443148d192c6234241ac963106923de4b188f691a72594469415792ca055a45dc965117524664a18968922f250c4ab485592c22152415c95f10551ece4a587b28d2724cc349491592621a4a319c91b0c65235648c863291a7245431948d1922e18ca202c8d50809233e468840490cf234c2024835919e10120abc86702ad002641a8008906720cc004482b9056002241cc839001120ee41d8008a4531a8c3a551dd84264772913c6550cf5474e03291d2876711f41d95191849a464212ec6b704b94576032915c8ddf11ec377511788f6445a03ec47b00f9058610b8160859f09441674229842608a2115c213045508c6109823084e70934139449f88f6127a252c47b094912f623e84bc86c7094c1b145b3890216ca11fc215047d08f610a823c894311ec250449d88f612728f6c6f523d9439e22890e6a1bf01e486f510b88f6442a912c5350941471620a8411075912a636d8475238a12a2911c5a70bf148560d8802485f7136490a42818dba091c908828085ef0bdc20582faa44318dc2b0521f82c608128ddc4d923751a163428700a43b00e48dd49138c6e157a44dc6db1136244c8ca453b8d9214ea85ac44d2169486e1b2819c91df248433748a391b2228a44dc24708ea226c4778281095a0e3c2ed81d6a43314242a25217a29a1c0a1e2c459078920b636d882ca42b00e489990cf2375484e4749211a29a1c128bfc6b30db645fa907c5090ab91d3e32d874ea41b16fc905c9211207258c48151bb88e61acc8dd5209849e0af2903c0570e0a47cc8fc5205a17e116a8fbc47523ed480e2878748a4031edc320815f0b65463e2e5918ea3ff091c181827e891311cc24451fd848e0a028edc2470dba476a8b0c6db22c10ea60948086852301d412783a9052147ee36d84aaa3f300ac0f680888237046c01251f78bbe12b2057c0af0c8147d63589194927b1c943a4485390a624f438151f3927a214a8f8c77500fd47be0aa81e3035d47b623e80770bee12f28f5c6570ba5128e02684a30942172c4aac5090c8121664af8858928325544a048cd92ca233420251e9889611b229ec5df0a7921be46c886e8e9b1afc39287970e9914f623a86e70a7a479e1c991d2a3cb00fc05351e38896423a47ac06511ea474a2ecc7fd076117562ea86350bb123d647a88a2a3c31ff42ff51df88f6128a29ec53d0959477632c822a8d131a2434191db87260a028ecc63b0bf114ee23d80490a75474602c9165a3a20222488c5090ac123a612391648c3723a42dd89611222186a8e5c5ab0c8114f68e588f28a7714f4250452f8a7614bc32051d7838208228eac7ed0d5545963729164811b1c943a6408b811600040464f9f83fa3e7a8a7c87911091fae8a788e88fd31fac34587e8a3a7091c3738280a3a3214c47ac8d911ea45728e7c4750dc6177425651cd88ae09028d8c93b0e090bae36e8393236245348e342e385d60b8c20c51cb923a22828e1c8f323861bfa8e4c2ef0a7a03ca8e3c6af0e0947168e08704a387247449d51c1a27624d28dfc7210a01451623e84eb228946f62d385fc8f6b1ed436686aaa37716ec244509f88f6427a8dcd19500b224ec8dbc08910a3247442843b38dea01b425e43b18762103c1d94139807a04e48bb5135848a44d28d8c247236121764aa885ca36b003c00581d0a367091c13f9153011146c636e8061050121b64a1886ca35f163c33d438d8fea1fdc0ea4389871a10241c451ad896217e28d5c1870cb2174a8d4c58d0cfd24be34987e5125e25844a851a78ece206a870c45521c1469665591a3883a107c61241d983b23afc0f68f7a83b307ac0f88ec683ab076400a81d4a24f1fdc89351a19b7637ac1bb8dd6a33f10f4330912aa33b14242af519ba3363b1c7bd81e11de5466e8cd8ebf03d23ac28cdc1ef03c63bb28ccc159032d465e2cc86808ea7194433d474f8036035c85446978ea61a5c3a748a9929222a2456c8e71159465636d8704a3270b1418551918da209ca8c7c5c70c81463605580eea31704640125189889a0eaa8c3c6a900494616364853d0ea5418e831905f0ef2418249ec8d91279460e36490cca30301948bfc705105b20b449a425d848a00cc16b825ca2fb05640ce517b83260e1a8bcc0ab024945de05580f2a177085485d8640a2df05fc8b746f7849e0a4637b82908a53111c29451758c6e15728b9c47b0ca2194c252517187d211ba4aec33908d9235e20288e711ad)) (q (ReplayFast.packedGroup 6 0x4d3e025934e895b176c25653999096020a9cbc6c9272d46660269198a72f14cc04644ad80b212b29cac381033d4e4e3929154a723093412782b8a71f1b249c4538d90a224ec9c5c6d90e094e2629984a0a70f01649c2c1f101114e0e3bc8700a7034e0412e4c3d952e2d2c0608c3ca703225c428929ea6ff1f4c1c3537d8cc24d629bdc43d08bd4de60648222a6ef06341f082068e831cec3a086aaa6eb1b2436385cea6e710e41ce845f26e322fc46f536f8c924b1a9b6c1c5039600929a7c38126811ce639c8733269d4dae22781cd04814da63249354a6cf06ec12053658c924d544868670a6c719249aa890d0ce54d8633a813326bf2194495535d81d208c29adc63b0bf94d6611d82e1910619c216ec2e107e60b729a9c33326a54d5e2c18910a6ab109c05f82228f3314242a3408d8f3202329a9c28506414d4608784bb0ac54d3e8458702a69b168c30385c2a5f7027c1a492faa6971fdc228881ea69306141c45347883e4c029a2c09f0692054a9a1c585226d1a8e363874b0d461f729a0c6cf04e54cfe38e8810a67b12ec2b2533b8eea0c82192c7f5103d0c86192841106414ce60da85fca66f061c8ee47b988621ee299ac7f5234d4cce3fa91f0a66301cc25e532f816e0532996c769264d4c4e3ff9312a657061c2e85329850a471418f532788aa2082992c65521594c8e071822aa643112c98c531f87ce4c0a98ec4bb23394c6e1f5846aa60b0fac982531988520f742355317858a1cdc06482dea62b47b437c83aca62707041d753118a2202d23dcc185045119fe3dc85b288db1954236867ea61f10a4235530d8caa46ba985c3df08d54ace1f492b2a613222c45a466d8a4e189c336530782c6082a982c42d08d54c0e1a3846ea1a7038c8695301858a0b7a8d4c65523514bfe284853ea1d3027c1f682090296082c0ac806f021243a297ec769224d4bee1f6871d05814be604f83e104154bb628892ec8e7b1d0c39e86aa88cf163434043cf879e119a97bc26106b20e0a1a0c34123d14bd60d1921ea5df037497752f3858e0cac08a877508aa0c8a978c26107054bbe0688024a5db042c05a52eb8d92477a144c2890755435686a839ea5d303940a952e7831a174a972c8bf110d4b8e36684a0a5bb10cc96e52e18ed60c7a96fc5ab02c116762ce8680a5bb195495752db830a0e1a96cc26107094b5e2d385faa5ab0fac23752d38b1e1a02968c16307114b3e0c68386a59b025416052cb8caa19f2964c44507a611aa95cc45325714b1e0b48220a58b105417a52c38b4e173a960c6270a4d4afe0c98464a57b0b4c41a52bb86a22332958d2b10a450896211864b019205cc11252b98222425a95bc6510cf94ad61f392b3868a11ba236c44b0caa10b4117814708d94ac647c887ca55f038411752ad85e64aae1658748a5530a1418e52a78caa08ba1e8c44507a211aa896c0c301fe08ec89692a590c62222951c057099e1b9c044914909594876277921ca54349dc1b890fc89471b0c251509980de4262929c6e704fd47e60389252a3cf1ad4016884b1092442484d83a704be479c21182c523f14a7e0448005011547e636e805723ce47f41a8843f10cf0c2c4598866a37700ac8fc87eb23754a76093914aa537214449d92998dba1c12899c6dd22654a5e01584db24c14a561b7825aa5071b449415293a1aa17a2948c083251f224412f521b8d7a486a946c04508f6173401284a501ae067a945c9090bc94a26024849ea50f1b4402784a48e571cac1675285805e02221d4c02900a60ea21bfc15906fe0672941c04f23bd214e01486d7025e1e044298086a4b7496c12f51b190a246c2940c30323cd470e36b91c2a4ff1b0c2788932a13f013484f4933809224ca93ec6c324dd49ee2ab8640a4ef0dc493b52798d7a121a93bc6bb04bd480635e9200a4eb142c396527386ae0eba87ed0fd0781496e92d8174a4e31b8413f51538dc2015c0968303010e454c13f526f89d21282936c6ff090d49ae01c836f04bd49a601b825ea4cf01841c991fca4cb497449b5263836a0582476c657243120f601d86bd24c20dbc476883d04bd49862dd84888c2f018c2ef861711e1497e36e9113a26a1ad4889525da212097a92dc86b112949660c2843124af196c232525580761ad4381893721b244242438a6f0a260b4409c523b8dba48ea90dc03b0912097c2da921a917b20d445e839e8a93015c8fc45438a8618dc2a45253863647de37990faa37346e487f406380c647da928c67111a22482927c35f22d10b3616686aaa49b18ec2b042fb8dae0bea31fc63f0abd492e35f893ca493173425250cf8d3a1d22056c72b015a0b3a37fd0cf0dfd491e224846ca48b112484b48578a32215a921c6530cf1490622884188c33473c2ee8618a47f21e484051db80c2476a473c2ef0d2d186e30d88e6a38712ac3c091c2a47b44ec8ae523b8d661c1291cc6b3050148de284911ca46b1ac438250ff806a43fa919c935213647f2419c833020948c6021922f8d861282881c42d08c9186647891030c3148b6227823ca457196c115483390ba20ca384c5d10c761502383c7090d061c1a912c6c92431427e2e6909ea43b01b44b152138a1a02d2900c51b090d46e686791b8a3eb46e43598039126e436424451e78dba09fa8dcc6b30e0546ce37884bca1ff146c42b50c5929a) (q (ReplayFast.packedGroup 6 0x430444454d18e3a1e92a67c1b125bd462e08f918aa99b424c11c52cd8e3a0cf413094cb259a1bdaa65c71d067a098415c51ab8b4e46aa090c4430475046e090811aa163085c1ac90b0a9931c5ca4c54a5823a5292a63c26d03120e229aec18f26b9531607f844328c1530e9a394c1915221f2a5fc88b1166236c9ea54bd81f208faa5dd179001645daa5cc659217152de0be818f004952d638d87f7102152ce85f8460a96306e4a1054af8cae51caa56d09308c145ee218917aa957424c11d4bc3887610f45e154a98e4a0bd24a1c94300e2425a9e8c65b28b51bce379824f27a21aac165841905f201143524b258c8642e2572cb25035a2b92a53c41508160e12a52c1170049528e0bc802499c7090485d81d697bb2c0c67181a717b952861ad87be90e721cc47150f788aa048c87b549f8fea01faa4ec50f0e59526e1ac8024a9331f5c405544b8cae122ca2585cea92f0c141cc8234a92b196c1185493816e08c2a48c18d2885523e2d085e8859f142c28682cea9131194a44822e859b430c1668418a91b10f421c8bdc98cf10ec633548b835217a2a44c04501e5521e85f8462a90b39347b2812b1d0d520e3b394818e361eb2633c43918cd51fe0978e4ca1db1154876547da8820e2aa3dc41921860b2c3555479a7564392a3bd09308b551d600d81d6a8e7122c29f5471816e4862a37c457104551b60c98230a8d71dcc35554698fb2510aa15c6592855519e3fb91a6a8cb0b2c93a54638fee47c2a30c6630475517e46e887927bd51762bf911ca8b715fc90c545981fe069411a432d8ed20cb43d35457889e1062a2ac1a30409514e165872ca8a3122c97f52bf88624afaa27c1ad289b198c11c544b8c7614faa24c42f032603b41185447831a1752a22c19328854fe613482c08da70cf49fc448d891a1b4aa21c48b0ba90a3e35587fb051e0eb2a20c41505f11fee3f887fb0d5550fe18588af11b51d863b087650d5550f60c28431046150ee2c487aca8730984160541f896217fa896c44322594a36366928ca38713248e1510789b6441a9d6c6dd27594e1602b9384a70f133c9c3538180664e028ddc4d92375186e26c861aa473136491c517f898645fa3a7c00d0e9d4e6e3ec939aa8031964a0f52258a1248929dac65f280149be9da926ea86f1ac49c553c78d764f1a255c05909554ce62289312a5b716bc99c52d98b4e4caa963c43125b54a7e21292c6a52b00a494f5281885e4b622a4c4e50a91498601b9294a403015c94051c98066480201cc03924c1084602491c882af08440ab47b3902a1eca143c327050d50d62139378a7eb194c9fa5279807649e2929c06524a54abe21992aea57f196495f491d84262472a19c42d04590bc636582f0a4931b3492453b588fa4ed2918c4f524611be603c86f8a323013c8c850cb8b5a1aaa143c4550ee60a1c86554318c8e15bc33953798c9e4de2a17c64f240a4de2a16c64f08be42fc9bc542b88ca08bc05590f0a8530644118539b86ae064c9cd5189850a4622a13c5090b021582a12c41f08b51ce639b8738a84719349aa53df8c9e4f7aa10c453024608f2a0fc1930fb2174a912d2250a81507607087b8a837038c99b5419834a41faa0bc44f06ae06e41e594158fee0ebaa09c65f0c9219c2a08c76901ed48b60e6922ca81f194c2c08678905f20bc11c52a584764a9409a540d8ac218dc33c540b886208b2a04c663034e08e2a03c60b0ce9431e863845aa80b03e411d54038226425aa00c603216d4aa622692a8a7ff115c40f52e78fb24b9a9fec1b9089e0eaa9fdc76701ed4b1621792c4a7f310bc1f18261258b4b1496c53f78ee21fcc40d478381fe21dc43e8879212222bc43188dd046a04cc22d878307260c329fac5090b0215129f9c57302654fc63fa880ca7df04cc42f8861212223dc960823aa7db1fd440d53eb80e21bda9eed3dd0ac14fa6026918f25d54f9e32d822ea7cb1db435553e3889633da9f0c58324314f7e0608222a7bb45e4039855ca7b71c743d353d988aa1da440e51d58fe647529ebc45701ee207c3b191d4a7a7100421c93d308b54f5621c82c508b610149e9c39106090bc602382f104e514e629685390c814f46363939292af00b435a8956a4374364884921aa493013492453cfa43a13bc3619145279a48c2244c03b0d7a1222937c6c309d249bc03c91df12c64f3632b850922354f2e034815903f6075a9e4d10904b94f1e1bb825ea38701948e153c58916140a90bd21704fd4f0e3c58706a71f15fc8ce526b87260a028dbc06f03b529be01d86bd14dd457e00c915e94f313c49c7489794f207ac8db8896a20f07b48834a798d7a49aa530ca6114ca05ac53c4a6182e605b453053c1a21a0e9a243c6b3090d4efe273853322154ef625a84faa77725043ae4afb8b7a0dcc57d43b58ffe0ed29dcc1c104091a9610b82190d4a1a9c01253958b9a4e5292dc6bb06ee496a9dbc2b305e912ae26284aaa76b085c10c824f00f200928a8d15114dd4ece0f2808aa763015c04353af8dc21e048dcc4d523714eb63578702a757424c22f485389c61ad442953a99152238228ac51511a54e9e48f866ea74b1fd42fc52a383ce177c95153898d92010c2799388a747085c10c847b0086009253ecac314fa032454b53a18d4e1d429cfc3e1056d4e7635f87250f2e1d2a9cdc3cd070d) (ReplayFast.packedGroup 6 0x564685f845eab1f168c417c663105d563637e82bcab0b1934ac2558ba2f2002c8b55589836e08faac3c64d084256160b5822086fb10541be82f4ab07112423555818182087aabfc7c1070952862d687ef0fa65282abec73d293a1aaaabdc3951e9155e62d1882eaaef3d741ca8f84a80b198ca0255758ab617faab9c357075555c6120806f212d55be7a48e8706063db2ab6d18b04793a7e2bf92029c7b36d471e812f1d3d55ae31b8564aad336d46d3812b1bfd559e2848564aacb01a40e852038abe467490155638dd6208aab0c4b10ab9557e01e80a6a8931964a24555d8ab63e8aaadc5b30c8155663aa8830a7cb4fdc9f28820aaaf15e409a5555917621daaa9c163040d1e0e1208783212d5546217826d031e0e0aaa7c1e51c6555361ab954b8fee0eb2aa4c75510415486a90806903ad551e225846aaa8b53141928d40aa8709bc9625529aa52344c19c91e2aa830ce4237553f85820ae403586f6a3ef01ac8fb50ab8c0e42ac409428983920a22a94c4592a5154f63fb93feaa77120c2e0553981ce0bca85bc607216d546607f9518aa6f1ff40e683aeaa6b06941cf543b8ece50eaa36c65928d945561d6875f22a9543e22887ff2a1d54ce07695318cb64862a97d0a50bf554b621c83bd08bd54a61f1934b03722caca8f81b9085e0984a9493f72a5a207c40d840f0eda4a04a6f87d314aa2964355552d96560e347768ce92a570694606552988ae4ffc12090970fea047ca93d52103ad549646d909116563034a0493331a81250e22b8942aa47236c84894599656324c606945919d154861ac81590705547e1de8ce8aa3b0d641c250a781ee4ffc12090970eaa1f7c0d180f9214d546e3ff8822aa1f1d9c411550d834608e2a6dc40f06b25372a38c58328e152fe73881291d494816902821c827304e4105549987e6116aa20c1bb04094fbe39d9274a6931f641c452cd8fb249a60c68388a197508c69d4843817e083442182d904aa0e0c1c4834f0fb2233469d88772845210e10688a511562334421834f28460e1c855c7d91a75313e05b882692cf10bca208382904f098419e82f68da71c6c28041b9a1c20f9436983571926114499c87f7087635041d783ad037209d460680ff298a2224459830d0eaa449a369c6d3030a10c463383e519d2295452c8c93189e316c20f82c52156209c6a2896708c25444a4c8c0d01fe525c42f88a502661e2498049678862061485588dd114e4c0492c87371a69209e218818518b642ac64982c5083e0d943bb951b27f6217c45288db181a118407f882712ce442409882df05b200b435b825ea15702dc06182310cb634d2627c18508620f94a4a94d7259a313c3a4872526922082627c1850862525469a8c9314aa29646278c0d01fe4b346a2857319d2319c1f292690fb234ec85580b702664fbc42f88632a1a1dec84888af11c20c2c11a830d07e6536a855c431219642aa966c3e5259a469a9a4c40f25e149a61309348a19710549784c4f88ae1ee4120909701ce1e0e0d8918a8da7319c0938ce91742324c21086d318b602fc16290cb24d235141a694bf031a313c69d887d0f0619344548c0d05be115c84b878901f22522a5fcc671742324c3698c5b058a10841068ce907ca54746068d6501fe543ca4b94bf11115476a889514a4d3324c62d82c5174202fc21083650eee209c4b391092a3621dc452821d05be0b6435b9268aa37324c62d82c5292e54669fd8c0caa231f5c1348388a197316c16280bf08420f94230908711ba193443c88a71a76313c16c87d929d11b4e6498ba10842296452a8ce918ce432c05b86d31a8a546c0bc81892a2221e446e84610f065464606551b87ca535ca8a8c0d01fe543c4448863026201ec105551594b22954a4cc0f727fe1db48ea46d397421b4c9fd95148da71084442887927be088c69a864d0e8a34ec3ec86d2a197319c6748c931742108452c8a552a3605e40c4951110ee21e484888dd08c252646a29519181a03fc3c19497298a08d406082c31a82068c69a90ab27ee1fd42fe873f0e8e432aa8cc45729b952661f29519259a1c74a4c551b99262e842108a5914aa0f94a6b951b181a547c855950f110a21e49ef8d350e7e09841c487d32a39547ea6b841105960c44a8ed3f70d55546e07b93ff23aa0b2c39290aaaa332e842108a5914aa4f5ca8a888510f24f7c69a833d04c2545e3a282f6aa2b303464994c5266a35029ebc0f70ebe4f5aa89c261071154460b1818d0442193469d550f81fe515411a545b8a12151ca2d9282a7df15cc32593eeaa1b217c4319091115e238411a846308c20e4c1f983048e5b143c3b6872caa174ea49a35509896213eaa4bd09101fe525c314823aaa0f52cc9ef550584ce0e0aa81c2550709313e0b1818d0442087432680bf189d420e0609082aa031f7c8d354ff8ece2082a7ec189070553ee21093dea9f303e49ab54f782563ec2a7ac76727b953ce14283aca9e31c8440954ef8962158a963c7d3258d53b60df84b70bfd14962428524a9d718d431d8546a9d309541c454e784a6526aa72c7f703460eba87bc77521ed538e32190aca9c30b2c20c54df885e09bc3eb8384a92f083c84888af292e233290ac1b7242953768c59096a92b03b4a4a54db8726116aa6cc45701f2425aa6bc26f0fae0e22a6ac7c12501534e3fb946ea183)))) (q (q (ReplayFast.packedGroup 6 0x424443c886328b208d411d95c527be068c30e8d3b1a6a0884098816300f6080aaf4cba10372331ca9e95e32bd157ae2858640aba3195c21f8457042a03dc9ff87550fbe246c0d1823f01f20c2c16184192ba22552af4c42508ae324c6898ce908760ee422d88db115e22ec85355e78772116a4aec42b12b957961dd839eabc72294af0c42b067247a295dc43f2575577e35587fb0ee2208aaeec7ff2379576e3de85af06c557661af83ac8f7f3034a278d408b6316c43df537386a20ee49b955d78b3e157a9e2c72127890f3e22283ceaa0f1084a8347af8f5e154c3d355d5877233a2ae7c3bf2b224a7aad0c26301360b02200c401069e573a1bdc17306f5432622490c8ab271f7c48d558d8ffe47c2a8dc07b04aa5632a4bc4cf0dce257aa28c3ed1ebd010615c8041057d0c5e07b831712d1055e0b28156a80b1144a8d5379a9b20c2a865d30129824de2452c1b9024e5684ac98ba118b6303466394512916344c21e949719260ccc7268d6301ea1da44528ce90772509446d88dd212221e4a2790cb279a3502452c455087a06e46638285280a0c7c84882c31149525e606843d084e06e466382c5114a4244a628d41292e543c67448a5884e21dc45288db043a0b641b7845a86d30da416c5451ab4251448708127181a564c649834d01fe3934ad68e86a8a3316c6a295a1181a2e84ac9945121c2324aa02d1f10eea1ffc19094051a81514621382c501fe110ca289091115e525ca62830b19d235043aa84452a354d4e39082be8ed71dac9a95597ab2e21eaad0cc5b2b42344c5d08427041a06e4663953d19d20d441dc84392b9650bc46d88dd1a6a21e49aa8623119a0b14a108c92999f0eec1df8cceaba70d748c455d18b5616a41b155cb8872509218cc21508ae25a407b8325048255c40eb815d083202c618c80b0ab432e84ac9953d19d20fa4ae895a12b96324aad0cc5b058a10fc07b89690eaa03e4ad055d1a6063512020c0412681573e1d695cd84ea0c1aae5c32f08dd45a61af830d8fa245a2098c657026204d405b85670af244dc2458d2686130c341fd8308ab9356f431d911ca6e3246c9b8845aab8f1f5440955c5884a19340b98220aa5310e422f544f8882513a972c879044122e60d68663073e4b9411c437b91720dea3e7c7d50d551f263e786870f91549620f82daa9fb1594258859e8e1b1c9c2b244fd80160662259c26729f90c1638684b309f906e61828243060a518cae28d1303722cac606843d2a52316c20f830519d20ef4a92845aab8b0f7c1828447085211a2533d1b514cd508609194210a121dd48f895678ac2559c2bf91ecab8710e422d52d18f824b42ae0c4b12a5d30160d481a5180956fe2d395bd891643aaaddc6c70e9551ae287911a8edf1dbca3541c98392070c012431d80ea0c72adbc657212955a6022804707111cae32b911a816302c4395430587c60c1271ed5691c7a04a40968e6aaa17542cad554bd834652f29aec65b08624d72ad8d5b10ac556d62d78640aa0b10c40c79504a9bb42e4a6e55ab883e1182a72c35708a25392acdc8872b2f0c3c0fa55478f82058c9a65537889e54da8bdc7d922f555163ec86592b350c16a9495472b6a06e41828127069a3d7c595934b2a3d0c169fd8304aa330e0c3678386860b0c1421881272b6e551cada8c9303722f0cacb8d3501863034a8c95ab2a8a1144a2c55b78cb656dc11755b98d2e3daaadbc7670a12160c9ee55b5aa8e344aad9c71d102556c603b81d68513113c144545786ae515aad5c2c5110a22244538863116604cc18585670eaa534439793471a25551e18284312a8d55e633186072af1566e0c99094aae7222c202550385720b0403590faa9d3530416f4305860a2e828aac26910871c6415e4305a2aa54a4093820d108611640dc8421192610ec62d959316560b14a7488af060a0d346b28f5f119a0ef41a78ce92a06101cad5959a860b4554a948c5b2b26210c64982c529d222bc8488459037210ecad5830504ea4fec6069459046a1144ab948ed8b0623b2ad7c3bd08b5210e4218d12aae7068cab955a980de0742a74c42710ee229410e94e905b1540e2138385070e09540b195ae830306041c3548b889653fa421cc9308524554a94884306ae0e141c3825502c6316cac984272b6142ae16282d8908756a4649930308524554acb82c52b6633a4595843f108618a4311862f26aa21dc4838449064a4ffca8a8d410fbe1c64855948a908702fc213820d1086058c10e887710fa2334454834f2a060b62ad9c2c5017e109c6068ce91a8a03fc221949728a156c616295afab320872a74c16329d156a69908d12ab3f18b42f4518d8e36204a8aacba12b3e54a409395a922aa0d346498f5f2b563a1c62d80bf1c9a4634022803d1d7a376c0f58b2aa2ab4fecacf95a9024e324ca9495ab2b2e02fcad78a591656344c1de8ce90fae1f4c1ab91270fee11448aa55af9c9e3a24ad6d17900164632ad5c0f901fe25a460655a98372344aad3c51924f1569632b853eab4715e409b55a1861622bca28559f8852551aacec443115e5526aa4830aa8a3109c42f8877114a04cca11935527be4c042b385791a76190c69a872f28a2349aacdd54d04ea0c12accd4c105b1565ea948c5aab2b1624369559398b602fc5d053ef8ebe4fbaab1cc9301fe3032374c6e92ac5) (ReplayFast.packedGroup 6 0x58e679982d71efd58de364849cac6b108420f8b54ac673a247bc812b1c9d36ce6d996311caa04a46f15631825604b46d1562f910608e26d9ce8f1c7604bc6d942e18cc20b8411c547f818602fc59d524186ae4902935c06124d551f62178049009a51f26edcf6528fe376ab13c64717f958963238d00ac3f4244872561b8862084ca4dd0c329361062affc40f104556a63a285832a654e7e130939ea7cf038c9f3557b8cc210f4ab1c673110608eaa95c44326f9545621d95ab176d544632386451a5d53862c880e102a54d66330843d26b1537620f8a9ea97f197c2f25475802651d2a4bc659255d514619d809f0296154c0a953c1ab8a453ca275371802a002c0cf439d8886083c1ce47cf8fa21f3a96cc50901ca161489150bfa86a42fcad55247889e500a8dbc11312d1432e06487372195461e2219408a303066c75e515fa1de082a77cc3e91df143d622494029df33be4237439da12222ec466823505fe0e7277cc3451deb010456a428d837a0a341d84ee98d7e1b1c4054d3fa97e382a5eec18704610c6618c8bdc9a371104aff48b98d7e433244bc65925b1210e01788968f7f196411746cbabda457c3554041a1c20102139c3d7050a471495441318d9609ca020c1310082558c74380410262558c45c934b19d21efc40d91f91ee255eca2847bf824e3dc47438ae510363bac8fc839b1e9104c68708130857300b4a4b41318082558c0988843024e0d3402088b91036296440f84110eda0ae487a908907da06e4219934b1a8a34fc39082a905661c643a48d1b05f2217c07380d521221efc96d880d04121f740df91869a7f0ae41f688b910210e961d284189a371d2417c80b702664fcc68d47bf8f7e33a2602d623236d22e63fa934b008233a46a088b9035a303245cc843269633a43ef81b926e10ae6421934b00820ae445c829b054a0ac41578127069a06e41688ce91656558c6028d3f0ab62b94a958ee71dea371c77d8ee91dde1b6435a8081230134fe74d8e851d063a4c6d986e5005a1ad404093c0980b1fd4b1248b9808222e409381b92c3633a47c195631d1247e45728f4b07363bb2572d6232b510ae6572881b05360ac4157804103721f7c3fa838d10060ae46028efd1eba3f146f78fbd1faa0c6403086b109ca0a02602cce906323be43bf8ef495cb206c45cc04103721fd4b0d961e908704c41d1c42d0896537218ccc0515c90ae65948cc519ce302c69f8351077622e20aec3e32a21010609880f7074629644b4953d23f2115c120821302ba01043dc84312c3202ac86192148083057409883a32a7a03dc52c896923f2115c12093ff04260e9415c843300821c64a8a42e58772331a15cc96908ae03dc8618419108602c20aec457064a04c407b83a3248e29644b4953d23f20904ab893ff0426075c010815d02b20c6421994e1083208a48ea82c705ca1c6415c83e32c4d0c66a9e90e102620e8c92383190862115c12081a327fe1f7c9b88ce8aa73098ca9c562799d2068c3ef9370ac3b0b14433561b999e2caa1d1c3a308ae04c410981272c3658744b482410866589c8618a59231658b6073962b830608a2b0dc4570262586cab882412c4e58a622b953d064a075ab13c433042605740ac82e304514f069e08704ac4b1f7c5958ce91a8206a49b8ccc71926344c21d841d26e1586e1d181272c390e961d2961a999f333ca8f8ca6ab0710e49b843a3826210b4ac183df27fe10b4ac1845704820e8cab8896901ee084cb0d841901620b8c11483251f3d210e22b878304c64ffc3f683ed214203dc4b491f908ae1e0c9f2809b1085588e00d80150249450e85c9142a2bf457c00f8124ac431b343ee561f99d207545958c051dd901061f680411025587618b834cac3705741b1561987c2099c04d82b687230e4443343638f760d8ab0bc09b04d60af2b0ac3511173110445c560d87da0822aa0c3e72a81574e32d81832c194c3e0d995d2a59f1f6496743db87b64c3aa4ac433292950a632c843301ce50a2b09c44904814a9607f92a4ac2310ac964560fa44a1d2a1bdc35106f53fb61818fecac1b03a411555fb86ba57eab05c2ef06995756aea8cc69a3715e468d56098fde16b42fc56078cb2446aac4d18b2b120092b02c6f52285580e2b68136ac0305b49a655ff910e22fca9a55fd858a108c41a5247885a491aa9ac351077654d2a81c6950d96540aafdc3d7231157e631490e4a9fb53f42b055f7801a006c0ce42db914e20d41b582daabeb10b422494dd87d211aa85dcd3518b61cdc6a2491d8426430c32d891d0a1242eca6e55f3877e521c94f4131a1c204c2af4c3b928ed578e8499528aba3154c90c552387ae0eb2098c1b9198e04c4af495e3080e106c9a58bc319d20ee4192845b21261efa9b8c3b926e1517e3bf8f6882632e840dc8cc70262578ca2f8bc308424d2c67483b908b65144a91545fabc606e4ae88cc7192654f421d842119d20ee422d945f1a695746ae881b9198d574664995e32a7a06e4ae855e787da1c7415f55d198ce108467495e711b6237445788bb10f25714ae88d3aabe31d9ca3755e3abc6344a1bdc42506f65712af7c0d905f157b600e80170249516622895df0eda208a098c131174122963fa91bc8263578caf488a5067a06e49a58cc71926344c6a28ce9181a10945e183b901fe116c46d88dd11c2)) (q (ReplayFast.packedGroup 6 0x9c1338ff7053e40d2133c40d097e131c27084a304ea18e48f685f103d2099a31cc2ad053237da251ce2305463fc2133c2670546361c9e7426789c212fc6fb8df30df249bc1b88267009a2bfc6e282072d6245b2206cff3053e40b2013c7c9004e3ec21e0c1e90781009e7de8027098e3e8a013c7c9100209d4013840d1b32366c6c284e1055a3532206c8010f9209d401384bf23da17c48ad93cf094638cc7ef81e5250616d41e08373081a3b8a251c8010f9209d401384bf23da17c48ad81e90946138479c92830b6a0f041b9840d1dbd128e9e788010f9209d401384bf23da17c48ad8df3250616d41e083731b8a10362e384a287830e4c1e088c70c72426c3444275a0ea41ac6ce84e1279e38e2013d15b0f9212fc8f685f107261c641b886bb04ea10349e7802723be16d431c83c103d2553a31cc8c9118e253484d868a8be33c947938d5b09c24f3c6ea42758dd620044028719097e09d412a915b13f618e41c985f08c7311ec1338389070a477c25085c7082e1eec32b95eb0d5517c68ad8371097e47b43e4871d0e3220142f8921d004e477c2508509281e18e457d8aff231e105c20983aa95ff5b1c1038aff0aea2bf257dd0671c5607a493a4639993a326464d85750c12419a2f8d15b06e21f2423d871d097e1c6440086eb0fde1ff42f886ab193a18e49e7802723be12848f5850b231d009e013804d2d8e4a8231cc6391b3219e42ba8c9a93f709548f68253002e004425e91df09421ff49e6840d1b3a356c1c28371072627ea3e4cd510f9212fc8f6915b100a20047238d9d1ab6366c0f48afb24de361c6ac8d4d0566358a6acc39300524a846c882a91b092bee6cd8d5b03d2367431c863d04ce013402182071ab2174c57d4e47897e1f24375911f00161fd425e4d51a4fe3544732829f1ce1354693f8e7b22b612fc3e491ed1c8e07a46a888011cfa0e4c88f8027009e4a84731511f8e32200437591df094229e4298852b231e425488f80170a9e450a3e4d27f22620acc7389131055a1f240198f468f931c6425f91310086477c400915b2d923f542da87c8ad930ab47a351319bde3ef42678fa2a0b344c48e94e239c46416482e84cb20cd416626784e120b1388e7198e2b098e388ab63d6c71c6607bc6e256c783e207ac77156c589b640d293ac02d2541387670e8e33098a415a70ec4c1099e3872494d09d1251450e32b914324ea104441056c3805a021ab0ec43f2c39456e4028f848f971b9c8ad468b8f961a2c93347c986e21f2493b56c1a9664202b5fc60328252ca62b58d34964318ec31b85ce95972c84562856915952c862bb85711a392c5e5908b290c1e2c5ab5ec6570b9d5aee2ba857b158513f600a84fca2b313140f2905d23da3c9a3e4d1590f915ae6486866ea69b191432f934d2d6f482c33756b5834a110417056b38caa08c2b58c65121295abe8a78238ad5b4a7c8a79408ad57161c33d54a588a625a412081b129495a9e3c88841124956063048674aa9b188433a54cf884a0882a65c3cd2a9952d63279580a88b0fb4a78542f879a52d29eac3e329954cae32c932aa78f1f64a225387805a4e1a3a7c2130e9d4e6e21096a6a61f0f54987536f82f6533a98ac431273522d601b93c68b6310949b7436186c216c244dc8b527a90196032889a9727109ca174b9180ee4c524c0c9c50c162602585cb930c062e42583cb0b19de18445834b0b8c2a183c585559188425642aa1c6c12a8538b636184e923bd385e70b84d51c595aa62138222ad4f109c61d56a5ad4a34943018d22ad4b18243078d38a59b0f949665591ab22088a931c17924c55a8e36684a4aa5703fca9556a1887a502289fc43d227d5a7e07f8120ad3b01dc25e569bac5e19cab4ccc890c06323ab4bcd090c06343ab4acc090c06300a888d1110e0151f6a3e849eaafb1aac165957cad271a5425e56918c7618dc2e9568fa3da08fab46c42704415a2e207840707095a2633a96878c42118ab42c7d90bad539e0ad819885eb093417a54db83e24a828b1c42922c509b63248a84832b19245c74181885e06041c2838904a60654a6d4181885e047c08c824d04da462ca738180a8db10c4a365683810207dab40c4dd2095515e10a9456a85b109ca16567fa96e11921bec42f04da531c1be8382acfb108411142f584a20bd2b3dc6470c8a33e2b3cc185041559de941854294db2b1c30a860f14d959d656f861517c559ce3088d16ac9b01648bf5649ac9a5922931c5af24c559c6885849d0dde1b341c446c58d821b141c2566f8d86477ab36c6451a1159ae20f8bb684cf099c02683889a07424cad54b0d961a2c2c3058d02961b18443018b0cacd359a4591860b1a7159a63088603164d599e86f82bcaccb19243238645172151f6027947c86fb10bc1be566394c61844546555b86b20d6caad56618862539c1c38385049a52dab2fc34902a1597614885f8a4130934904563d849a58f2b2dc0c1165d59663308845046d037e06f8024acaf0d5cb2ac45107554e8634d93a0a4c70d64931565381e236cab28c6490c8e2e5ab27c64715990036006800b024959362b485771599592e2b88cecac932b1c2b88d1eac8b51bc22b9644ac8f015c4295645a3da0902a3dc42f28f5590e3248645173559062038822ac7f3344a278d0ea9470114a51563d849e0adab1dc8792869) (q (ReplayFast.packedGroup 6 0xb5c7ce498d8e3a1eb2234c44708d1262ea3b96a0931344542d84987887a56aa4bec33f12f9260e21d846092fb10ac8f4496bad4e19d2300d299229a09f22efc163016e087a240c427219511fe860823a8033419c00c8a5888fb068c760447b887a008e2108460803f07ac75b40199cc6007c8db8e7108ae38e40118019133625a412081d70fee25f4529946f0c160f6e2a98fa4803f398c71c80230032007c1ed86012696074424089830cc211f44ca8a29143a282423d83bd083a424446d896b2a5111f64c1847d131a20944c3447d9306198471c847d08fe11ec44490911166236c48f85df0abe157407c81150eaa262c4c48a131fb617c44f2498b93fa278c41285f093130eec5188825083a54a24c1ce391396260c4dc89b7137a271c1dd841d104a197ca9488dd11c621e447d85b12862267495889c0930f262c4c4899307721074af1944e92e7192498c496dad42424c9bd46019cc625b4300899a92db008c00c83cd22b639c40e946019cc6008c00c81d109023e4451d8ef2890311f424087f50c0125ae4128a5e88f7439423d843d14250f6e4e990e12696398c4cd83db08824c8a1edc66107821f7c225832508f6221c45f883f07b625ac30581a70bd24ed430f8a0f2d5a54d44d18a17042652e24b5ca192a6a281a2efc5670b161614522866f1fe2182c51a447ba1ca502450c401f9cc6274c33089af003e11ec225883126960f0419285530fbe261c22185df12d625b44b990e5034a182c41790910c3e4e9a4c3c47b07821f7c870844b064a4d2c4d789d30cc2398c4d9898713de2794848860b034e110448f866f0c3e20ba2efc9af0cc203fc221823b2122247c00c802303a211f46a98e8d1d0242e4321866f0bbe264c7938a1888f726bc23d8a30935f159c00f447b88f638e452f447b904a274c4ef847b135d277e3248421094511ee73189d3104a266c21e8213164a107420f8a0f13be11ec8448a4b148a1844b5a82e107c653945114b25904a2c942515035ad7257124d9c44b269643844d94e639cc640d2982c1ad2b1d451e2259304803f11f400c847f003e451c2ae4acb959615bcb5d544791f22492a0ac60b11065a82191c455064538e6996847d003211fc00f8e38a763188422f53a5ac76248271cc7670aca38e49fd81249be705cc6f9447b832611ea9cac457064938e62c88e38a70719244a44a458c8e2912991c44313c909d60b68274a63319bc48685b09107220c33752b18426196c85c52a588865ab271cc47d08fe38e2942c4432549485e3ec9446a3c70d2c8f151fb81c651b26f9cdf31d8d0c8e3b4832288f711ec24086592d0947ce32d80e304610f1e21483c6a2db115c9b351638cb64c8a8adc35708a250528acc4c51bcd4546050820a878f0d5c1e38386a2871124985513187c6544a88fd435222b243433a50d78af619ca7dccfb91ef60dc479d506b88a2532a7f9c0a12cf13bbe0d1907e94773bbc51d8ff314961844731899a9fe711ec3ec85d5031a266c3058ff2a0cf40d482ec5870d01415e39b8e5aa07f154c34050359dde28ea7fbc5dd1de53fce7388a529fe3182430a89929fb3407c7ec82d71cd13c4e1ee91629ddf3fc47778ff31fee11f478984d91f353fde23d84c1099a3e327f9c47b05663fcc2608f609fe711f47b14ff19dde3fc41598f669fe33ecc23d8ff109863e2a7f8c47d1f310d0621583409fdf00b493b4fdb9426209450e4f9194463c9e0d281a9138d3c4e23e847b1f0d3bbe23d8eef1e26133c792c4c11bbd3c4e23e8de11dde11ec23e84db1f0d3bbe23e847b1dbf3e2c7cc84c51bc93b0633084412d3525f652f857b12f9092e124824b106926ce4f289b3289e0c944f74e7d8676098417b4e7188fa12049d24e6581824ac2731c47d08f6391e39080a509fd38e63b3855c8dff43fc26a86fe810704a40414e2380a604b4271808680ab01547114e3380b200b48a84e2b8d6a1c0a711c02d03ca02226e2cdc51f663e942648f989c3b3bcc778866b1df937de7488e8f0cd63a722eec5dd1dde17847d045dd8bbe177477d4df39be63b042dc8ece9be716f42dd8f909bab174497185d29b8b37147d384cd1f2d371626f84c71f35367637c855e8f6b1bd43da4d9b80ae1baa6ccc05f23f536460f486169b0f24d489d84aa9b0b435c33744ab8db612aa6adc059005607ac0444d5980aa0794464437f80960dfa6a8c9370e0d20b641689309a9b1c0c8f993b09933011c1738aff827645da57dc47d2c090f161e2834c93f7013c9ca494d805204bc04348c989ba4a12463c6af27051f263fc85f88f772b5c39b8acc8dd71b7490b468b8a96446a1cec43d083a0d4422d839d11b51a260b595972b0918e604f965e8be310ec23083f30615128e21e86611131103622b93188783112c40f4275834a43941dd959a84cf142488a402784ce009c1518f5c804f009c133827507820a7c7fb84db1bed0f06013826704ea5b146f742759fde0a7c80b4267804e3e54400915b004e099c25f84c104ea47b47d142759002456c013826709b60f0413a82ad1bdd0f06400915b004e099c26d8e39056640fa13ac80122b6009c13385b909b609d41b883c11baa0acc78942759be60acc7ed4267897e415c83a82671c3a38cc82e802f22b247b479383932d8a4a841548fde84cf0acc81a40278e3a456c40288010f92) (ReplayFast.packedGroup 6 0x2c9449b910904be49dc89a836513492c9638193c30dae3f423cec0b7002200840ce922b0f392696353869b002200843548751246e06743ee8ece93432e441db84f7049e094c1d5897f0ace02dc353869b1bb62c943a5497f876e02dc4bf89a1134a376c592c7a1241126961db824f049a1e8c15b49a18d4e1a6c3a5497f817a030c09386a70d36004400b80a70e9612fc1db824f002e008412687770e3e4e443d18f511e723e9c35a86dd24da3e2403284eb1f2d1e764d0897f077e269227bc0b7024e093c0088017049a101c222844f089a57b46f5812b02521e741a682b72722521427b80a68f3b093c0088017049a1ddc5928f311e5e375c79c82b3014e1e8c3ce8f3d097e3cfc6828f40964b0b5c1278011002e093459280a72c7a351c15e4b258eee093c25f871f27222c947ab8fbf1f521ad4375879d1f8d2c963bb87a30f363d447d38b251f5537ae227844d2bda11141278011002e09347418e8505ae3a54743834d1bd61e8c3cd92091d263a3c74b80a70d6a4ebc8e18e8b09d63a325c8c0bf172226aa6f5c445089a57b41a687a11d29351e6a38de921861e84222844d06992e4606183b7016e1a6c127801104a609343dc93371bd62904505865b1f5a0dc41178dd7057a101c3909313075628dc8ef8b911cc63cea7d6c24f04a6196c915822f03f6101c1d54deb816e1ee434d86a9266e1f74353824f04a609347a182d71f923dbc3a8874b0cb648ac3d1822f1f5a101c09783ab03f637aa4c2c445085a430a4bfc97f017e2612af1c3512bc9577e1dc961486f70ee41bd51198136098c15b4edd850a446275ac06f00ee244a3ddc7bb153d36fe6df8dcf1e2e07ac75a4dbfabbe36fc0f28edcabbf07840ef8e108027004c00580f0ab4f12c49c753aba75608e2acdd21722164b32ac4c35707960e1aabec43b217d52b621e94ad2d3d44863fa881b0cfa1a0431a91208c43184433084630c424992abcc585243155b630495678aee19d2aa7c6470ae2128aa9ac1a70c160b823b9c113047d114e2298111047901fe3f9877300fd14a63ba8528a94b182c33852a7885a195495394a508c9544e84b95712171539632f9264838b16bc0e285fca997182ca0954b9816e42f2a5bc5ff0bfa153ca59c6350cf15296b0993612489528e330969ea93702fca749368a7af0efc9eb520b896217ea2e1c6030b4619bc90585c2a90f1424ab3519992d2154c07b51218a9e17e2876c77521d9174e2e991990b9d21ce390912083f307e4439845ea9031214290547b83465166848907ea88f169c8d6542ba88e14829f2d0e118d14f5e21e93a7ab3608e29c9c09f04154db60d395789fd71dc43b686aa9e03201415b430988860e5c1ca823526120c221c9c39707263faa04ecf11072a3c0204bc09d012e0092773d0a52359251e3fe81c10bfd17de6af86ad0d663adc79a42eb8d5e0bac4a382811dce3d141c7806902b24f2c03285f71e6d4d86055804500314d7e84b8407045d0a3e34e83cd06ae1a7c34a828ea647521c9aa531982d20efca43821ca3eb00dc38191f5126e05b492e52f18e4a1bc435552ef80a600a404152b19f5e3a6c0968deca2531fdc89452658c8a19c291fc48f01d2150290ac5a30cbe179a908c6612c5e19ba8bbc82505c11f0e287876d0ac11ae635c847314de097c3e187388ef31acc36b87790a3e49b284cc13d22ed006600c9098a3d30064a5251e7803259fa8eac0192cc1472600c947aa3830064abe4181803206028afc01922bd46c600c949aa3170064b0d51678032528a8a6c019296d1f3e00c87ce839300640e4514b803256228a2c0192429443600c95dea1e30064a2c476f80321dba3b0c0190ec143be00c93e4a1d30064ab6478380321e0a08dc0190235432e00c918a8de7006437942cd80320b32864c01927ad42e600c942aa10b00648ea506780324e4a39ec0190e790a3e00c828e8ff700643fd503d80324db27f8c01921dd1d0600c87409fdb00648784fdb80324bba7c8c01921d13c9e00c91668d570064355402580320092792c4d72b4d2bfe36e80570d6a00b457f91fd1e4a02241dd926525313c9635a91b095ff1b7435a921085df0bbc57f4ebf80ae479c52c4eb7808601b427584bd228a3a969e684a09ce704b48a54e719cc63c946f04e6389b6133c7c34e39827608ba6a9c043093d342e0ac81fb007e486a463c6d7221a231a682c6af0dd52c9635a86ea961f2394586c3b92a51297e65d8c250e6e33224a6c6cd101d1fae8e487eb1299186602c84cf0c31296602b96c294a71ad414046eb860601743754a4babfa2372522d1c1126128ee01f806903f6029a51ac43d08421924518d4b3044525b61df896c843f05ac10f4a298a8a4fa489b4a238af6226206fc41508160e0a069c01901a6037a50ec01901b6421250cceed1bba077c75f451b961a286228cc51b143a39dc28c8e72943b147428f904a8a37418473c851b20a528666828d0b0c0e2c3a50bc58b0a05284eae28bb0941f06149784a098bc63e62503c1ff102127f62bd968893df15ec33a49e5a47e24824f1c41d077e117a4e9c60b034e3bca4e5c42b067243224e3cea51fda40f24e0cf5b1f9e0c0c74d49bd81c20bca4dcc59b290126de0d28ec093674d7c33749af82c608824d1c4272b09267630893609337020409b49958e3620424c9ce531e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x296c4c293fb139d2616ae288772122093c12996a1278241fc4cb8a1f03460f64b2a4981926620943fa91a714b524ce17c8a54876b10f421c89cf076a287a17cd1210572293c4d5824f126610bc2fb89cf281e0be443b9091289e41ac50f42f99482193c21086a70d36094412694fb044625e405b82f905e60d0c3a4497f87923b72499c9db149e26ac9a58a1f281e2904a1a88772122513c4e788f581ee40fc4b448e98fea511a3fed5771fad1e764d28e5b1342393238fc24f04a61144a9146018cc243922fbc2150bed0ed6227824f04a607341da45f788ae430a1c9c43b225502762fb8393013a3c1a1c9c39b07263f8a2fbd00507263c4227bc59328e513be4ed8a5b0e6e2902222c169132d0eae7388ede85731a6c00886a9141619f496592b722e60ae44d587dd1be6291a17ac6a70d364224219874905e90ae6008802105710bae1f693928573194432a819e84fb503c520427b87ae1c8440740f38a9e17fa05ec71d2721001e0e085d8800b1094ae74001824e093c008801704a6093400e838f000a0f5c00387c1017a03cc22883ab04f60e148ea8389085203bc0fd8e491c96029c35d84bf00023934159834d1cb20bf436e8600800312fc35d87770e3e39643838281126e000492e427b941603ce1eb800701e61f04a7840f3824e005c1eb824f04a602f400880a727fa001c13d81fb038203cc1eb8253049e1134aa540f3849a1f047dc81270d360044af680f3057203fc4df89c50c0a18244e1827d13910ae634d801113ce27b4302860913d627c413ec5d5281e128213dc3d7049e094cb2a40f39d120dc474140bd800e0f5c0028127049a093c15b82bd04a60e3c38e8721017a0d3417e844d23120eb48f680f3146e09f413d8dd91ea6133c7a7427d9ef63ddc2678ddc84f7093413d8de11e6e3e640f8927484f71a6c12691d3113a442413d8f3b1fde379213dce71099e131c4998de281e7093c1268e491c96393c72b8da31ca607c415c40bd849e0044129824d003a0e3c22283ad075647b4964842d01de39247258e4f1cae368c729837103e24162003c3d7024e093c126827d088a113400382b7057a1c741a64007800e0e3c00283d7017a09f409384070d421a6c1278011002e1aa400e80a701e60ec410285d91002427c25e898504f603bc0c287dc84f7392c7278e571ca6390c72c8e5109b214f2079c007024e004400b80a703ba0e3c00283d704fa113c22684070d42094c12681fb03820e0c25e827b01e6393c71f8e531c920dbc82c40f380220074077925701e509ee09395ed049e09347a58f2f1d0a13bc75d4007824e09f4222844d07ae0e3c227872127220d343bb897f014a12fcaf6824f049a001c7a58f2f1ea63d5474287010e0e3aec49a82eb227613ac6cc8f4e800f049c13e8445089a0f5c1c7844f0e424e441a6877712fe12fcaf6800709d609ec47a8f9a84f71b7438389352136474c8fe805d1d19001e1c7800507ae09f4222844f089a049c3909391069a465c3bb897f014a12fcaf68011003a09ec36e8707126a426c8fe805d1c763a2c0798513000d09ee0088021049a0e3c7be8fb31e7a3a4c7c684f700ba486c44e88e904f63f0c07f87fd13022722175c4bf0eee264402e85f709f21e8c3ce82ea9323093c0088021049a3cbc7aa8f4d243635422fbc6a1049a1b748fe909b126a1c0c71585f692ff093c126897e930b093c0088017003a029c11681fb01de390c7258e571ca2018491c8e4d056639624bfc2b7057a1c7c1a6479d80ba294a175c24f049a3ccc7978f3d1d063cfc02e82ea89df0dbc277470186de44d40f790fc84fb093c1eb827c89ef3df47d98f3d1f1a20f476440bd9ede007400883d7002e049c0028e5d01de475405e824f1eb209347a18f811aee0944129838f0e020d3427b871d089e4ff49048fc10832029c36e8227097e444c7674701849a3d0c6bb825104a6113420c82271d9e0dbc50544f7849e3d641268f432bda0d3474c87770e3a01747e086b50dba48cc38044ef936a03fc4f040bd84262612002d463024e13bc11995ed000a02fc06180bd016e004400b83d71d1258cc09480ff1bba27a44cf84f71f5a029a27bc0c30afe27a2277c9cf042a428400280bf017a02dc27b84ef135513de12693a107ae58e2277c5090d4e1a6c32d922b12fe463c89b85470b061d2a18fce8305ae3a52002c3d7017a049c00289d5063e113c4d895ed01fe3a2218fc24f04fb094caa54005849a02f4799824f1e961a9c34d8253071e0bf42269189075a001444e910904ba0c7c7bf4005a3a609f413d8f770dba00148f68f7d09de377218fc74b049e094419993910f2e0c7a05ec9db076e093c129838f172213dc1d683ab017a093405b81270022005c3ce80a723da264c4c882d71bae265c0408a369323093c1268f3f1eae37a48e988a110a24e1c7da479d84a2094c12689910f3a10624d2cf6b13430b5c79849919abe0b5c6ba479d817e030c05b879d27a226aa4bfc0110042196c4a5479d934e2644218842d14060efc51240bd97220edc27b824f04a60eac353869b12fe26843a581270022005c0538567017e0edc353869b049e09343bb871f27220d1c3cd87510f3a02f479786dd241e46e42758f348f3b049c0088017014e159c05b8fc50a1244743408fb30f3a19ac0dc40bd897e159c05e80b70d6a) (ReplayFast.packedGroup 6 0xb402b8fbb25320a0449b89351276442484d8851074e097c13f808906d60dd421f82c503ce22f2033cf71055e019c6f64059853a3d6a015cf7100b23e0c16a802b1f863dc402c8f8305d23eec14c8ded09ca3b4435a84cb240e3d6a265cf7100b20dbe14d8f8285d31b74153c29b1eb5016602c8fa100563f0c7dd82991bda13947b88ed1054e3d1457f91130e023d6c36b838f1f9e0c4c86f42a780563f0c7dd82991bda01647d084e51ee23b441498f5b0dba1524428893b238e1c1c7e5877705d24efc7d7878123063f3a02cced11f760a646f6802b1f86139402c82a71f0645846ad42a780563f0c7688fbb053237b47b882a705ab0a947a242a783da255a14ccfbb04b63d1414c8f7100563f0c768829d055e3d6c92f8f8285333dc40158fc31da2133426f8fa11f5e4e242a78fcb1f9e0abc7c188c72269096e1538f7080cf13947dd402b80563dc2027c4cb1ce500ae01582b31bd900ae7dd804f1d363b4403d8053005607b415882a9053e3e0c1058f4506de020c7d792b109c20214033884b1f424424274825f14d61adc76f814c81073d6c74d805324fe397c041884b1092442484d825b04be097416886831f9609fc9cb89c080cf014c04288492276457414f8f5a809f3b44027806f00ce01cc0388efb1bda3e847ad802b0a79013e7dd8d7b05aa3d1402782991f411d6e1548f70809f013c274896324fa4f34941429985aa3d141568ded05323d6c76881ed0056015c267916485ab3b4416a8f5b0e070a7c7b842d59ee20acc6f687031f4213a44b185511f5e0ac47c18edd05a91c0e7b882b31bda00dc6858e9723a10f163738f71056637b41e284cb253914f69518fba8993055492d43c59ee204fc7e182b31bda3b7409f8fc31ee20acc6f682b11f06084401680570112212c424910924ee3f4c1e28ed1213e13a426443c5827e3f0c7b882b11f060acc6f6802d00ae0844044884f0eb6212c884836f24c2097c16886830d6e257c7e582fd0f420f12264d23d1f410b567b882b31bda00b402b82110112212c88492771fa6212489d909b0d8635ec2ed87cb1f4213a484f855b0aae3b447e785c506de1b8424e825f24ce1adc77d8fcb0be614e2108c1f11f7504fe7b8813f1cbe02ac09d82111f961e1c16a8ded1dce019c7b8813b00921b7435a8703126e24d4884909b247a3e8427580a7055e3e0c89a92671e210b5609f8e5f1ee204ec05582111f961e1c36e86b51af235f402b802d09c64eb46cd8937126a24ec884909b10a20e9c12f91fd01120b541698351087e233c45f95e303ce3eea09fc0f91af235f409f8ded00ae138c09788531d7d04fe36e86b51ee2019c09f8f2f1f42132479a8fbb014a0abc7c1853d22263bec768815900c93cd60218f71014e0abc7c18fbb0dba14f48898f109e5f010c7b8813f00ce1b7435a84eb014e0abc7c18fbb09be444c9358f119da207ec77d4ee789be3eea76fc53b1f953b762708fba9d9f136c7dd4e998a9e3f3a74bc4cf1f75342e0f68fba907b1acc15782a7053a3e0c7a28f5b24d620f48998efb1da2342c49b4e938fe20d7c1d74e8d8b52099a745c7192b8d3a26406802710253a16007800b03ad3a0e19d92e89ce316c448694ca9cc70cac16392a89cbb10848954e598ace5702729d12707b21fdc3af87630f9e2032728c42111b62374848887920fe078c11044f78cae13da727c6032429392e32d923e92db10744b6421f8c9a087a724c4292285390e0e095dc9be71984896488f8686223a38fc7f70e3d37ae32892c286ff0f348ad41fd83fa0dfa6ccc4c91b31376e39f946499c710fc85342db88460b6a44dd57119c51006471889a87f30fe42004dd987e24f4a6ebc3311f21368e21d950a86fb06241be4d77ac6e51f26afc43123cd35463b091c09a8f105caad4d05883a560a5c9c41d26e52e46228910c964b1afca814a538d7e550a523c3e5259d12ce1f084b28c7f16149e6863f0432085c25d80d3004a126489c4a378a1216142b04a25830e5252501c44b064927c63ef83c0937b4ec4338488f81ca545a40cc40728051ff612882530896106218ac4331379021e043831514b63f445168447904a29549658932862b021c224844713ee273c95995ed12f203fc74b430985f228b2043c44b010e115422b84511032287c0968a2d14b620944998a550caa46bcaf689f7139e25e407f8e8906123a6a096ca5b145a20941f182b914a9021e12780871f8a3dcc228881905621ff2043cf73049a3d1c1278f5d062a112c22b845110323f5c5018def005a27c40438127069a57b41688e9d074e04b44478fb1247a153c7d14a03849e0abc3fec7fd143d021e1268f470d6a015c01689f1271a021a4f8c4d109c63e8c2a78fb093db193cac849eb887a57a4a2749e98fbe577a4f3c421087a19844ef8461025652aa4f0c1272bda03fc74e49d5884205ccb60445f849e094422f49c987722e4a4e2c0c11325270e21096c0937f18ec2aa85f8936b21e449094309363192484349a7884a4f7a4d2c4b11dcd26862b9908329f5267e2109318932f0c0c7d54993a946264607f90c093031084327822088bf115497043b58c12504a003c9811356108412789330c92291c50595c510f2237449096bf149e0ed4ae7845f132e0edc1dc8007143d2616aba946e93030be452a8981135620945278a471416)) (q (ReplayFast.packedGroup 6 0x436442884870a26016472f80651f5e215c7118fcb1d36156c7e786d70f023dc40148f9300563f0c359805519320bbc4648f45008a47d47684065809e37b449a909b00ce3e840318f7100aa15442a7829b00c901660158fc300523e4c0278ded126e436449d885100ce3e8487f83a900b23eba033c0291f26013c6f6802b2c9a3f0a031c04f1bda00ac7e180291f26018c0338071ac9a3e82031c0631f5e00a47c9804f1bda00bc0158fc31096214486c893b090e43fc42b87070a26397c7e5877711ce3dc2033c0631f5e3e0c0148f93009e37b4017802b1f861acc7118d591d363bec2ad8fcf0dae1e0438286ff126e397c86c8fbb252e4e147688f5b049e4d82031cf8300523e4c0278ded00563f0c031893b1b0e3e8442885511d36014c10888c880c700a47c9802b1f861acc8ca80578e0a015c7d040598aa23a6a02bc02b1f861b5c74c405580ae0a9a027cf7100b2013c12d8f44809f00ac7e18055126e013a02ac0291f2600ec0158fc321b2442424383a70a260b4402a80630d2e3f2a031c05500563f0c0148f930d6600ec884825f074e436424484871ee21b74123807b08e6215c39c851f0e6e1ae47d785a506aa1ecc0a48865026e2b1202ac02b1f8600a47c9803b22120e9c359825f21b212242438f710dba091c03d847300aa3f2c42b87390a3e1ae47d785a506aa1ecc0a48865026e2b1a02ac7771ee200ac7e186dd00523e4c359879b0f463f3c7d793af0dd6397c92a8e9a809f00a491d8f928057013c0158f8305623dc2015c02b0eb63d12015c7031eb6015c0148f93005e1af401588431da20154425884921b2442489d8a6f04be49dc168836706da018c7d780670aa245747d040679fa61b0416880291f2649e428984892276426c3818f5b0d7a091c2398d791afa3a6c032808d1f960b4c399854f1f421b9c92987cb125a0c042d188d70f6501967ad8fcf138249c2031c0291f2649e428987031eb63dc402b802f0fd63c9472f8fcb008a1d341778fcf22a63a6a02ac7031eb600a47c9802b005e01e2015c0291d9e3e4a014c02b1f8600a4027cded05663dc2015c02b1e8a00a46f6806709e63ebc0278fa100aa24d489d8d991d3604fc7ad829d1ee101560158f450d6a019c25f804f232a3e82015c067005237b401580551fa61734924934f07024224052819a80ab019c25f804f1f421b6c7dd80551df629140314055805237b402a82971eb501560148ded00ce00ac0ac81fb00aa3f4c3588069097e013c0328fa080ab173486d404f805237b46bd93cf09d6019c7e14029809e3d14014875b1f85013e01580291f863eec361804d1af601540278fa109d2477c2e585c700ea3bec0f3927b00e101d637693cd2d3901c6015804d00523f0c0278fa124de3dc4274909f1fa600b40388faf01060ac41b88f8280e300ac02680291f86013c7d0926f1eb63dc402b84e9213e3f4c0168fbb09c20224425910924ee0ac47c1404f809e3d6c01487031f85013e01580291f860154361804d1af6013c7d784f10a56463c8ef404f805a00a40278fc280ab00b401580291f861b0c026927d09423e842788faf00aa3d6c027c6e7009e0f1474d4055805600a47e18fbb009a49f47d092491fa601541508f8280ab1aec016938706e24a3a014c02b00ce12fc0148f5b00aa3e8436d807124923f4c7dd808b1e8a255c49881f103ce24d47c18efb227601d41d084ad1f3d022e03880671f7600a47ad80551f421b6c25f827f052a4a1c03a8f830b6a364477d407180523d6c02a8fa100ce12fc03d808b1f5e06647a2827f052a01c403a8f831d364ac477d8d9922924eca0ccc0291eb601547d086db005a013c74d807104fd022e03384bf005614d42998fbb1cbe3f2c0458f45270207740f382991df5022e298853500ce122c0148f5b00f600ac026827f052a005403a820912960662014c067097e00ac36e80290116212c424910922760a4c24582d509ce14d42998fbb1f42397c7e5806304ba3bec0fe8f4485ab00a416a8faf0116214449d86dd00ce12fc715878b1fad0a4e04588511276019c25f802b24923f4c35892988117015c03384bf00f600ac0458f45005a296404481dd0526139c7dd8fa103ce3bec14c9249105a3f4a14cc159009a122c29a8531129644ba149cfaf027e4ac2045c2990053019c25f802b1f062bfc7b88f45049a0a4c0148e5f05ce46449a78fd30d6249ac77d9361011614d40a39287257e03d2045c4bf00f64ac4108808a85271b7403384bf00562124428909b1276476c91a8efb1fa60564924934f211227ea014c029097e01e69c28fba80ab01e402a427f9ee201547d08fbb06de07c44ab82931e8901561278067097e00ac2738fbb1f5e09fc7e786d70f023dc41498f45005a38ac49d88511c463a6c14d8f8303e2015494a8efb26c2397a13fcf71005609fc2e68fd31f760a4c189829b1e8a437c7c1802d071e536a13fc36b04fe3e0a1b5c06709ce3ebc7dd824f097e00ac0268d7b03e23dc414983131e8a437c35a802d071e4a847e9924906d63f2c3c393810e0e397c49b893b2212214412f805506ca3bec0ac928c86d71b3483391170a5a1eda033c067076e1bf4015909f101d019e7c1806705ab3d1414cc2a51ee1019e7c180671eb609fe14d8f7080cf3e0c033802b213e3f4c3588d791afa1b747b882af1bda) (q (ReplayFast.packedGroup 6 0x1c0e1db92f48c7f119c31f8a5c8e03122494546ff9332294436b89d08dd7127c24e800b2d251b9e021806d014d18fe965863e8daf198c29e84712d411b2e4e886c188ae500c4bd463fa0ba26b451c856b0c7e4b4c4bd46b99216238a359c1a91a091ac618484648d570ac415785028d5315cc31f46a78e5e1e92350c3572a6d0f2e1ab83cb26711a6e24489090bcd1a0e28884f90a02010c066463f88e611dca7d864f1cc917de107847908ee18cc44682388b9b1fd48d645cb8142080a2e3c0a10299169605082068a93198c29e890f111a083c24483ff281114f623c8475034e179a296c5670d0113ce37a8eb689e306e456a44ef81822644b4f44e9904a277a273c90d134d132e19e82612a7d132694f95552bc512ae02b8659042612aa256c0570cb2084c2d385f9095712ec88d850f0a220002244c47708f22342182c44d265101962458657030e4cac03287090b5616a404680d7012e0c12243c71b0b26140a22fc07312c511760bb82ec888f0c9c95444458e2609848468a53258a0b2c3e98082878b14ccb1b43a1883e11721c0c64f1291065e0128197033a03543df4375a112167a1b8c433045d0dbe2bd936286db0db41b78ad902e62c521b7c16902da2e2a1b6cb6915f205ac657436b8e4a1c321aac3770f9a097a029c6c70e4e020a000c00100a5013e000804e863f00047294313800218fa184c00126c1025e00080968603000497842f980023faa147c001051d0bd6000951285df000495342ed80022872069c00101a50ba600087b48033000400c42e3800247a216ac0011abd0b4e0008d50857700048af42b98002459a153c00122990a6600087ce852f000457d41c98002072214ac00122950a4e000914484ff00045c8427d800243c212dc0010edd094e000876084a30004877424f800243a2126c0010f05046e000811a8423000486541fd800243220ccc001217105160009084827f000439e412d80021fea08ec00127450336000903c817b00047f8408d80021d02045c0011fd902260008fda810f00046eb408380021aaa012c0010049019627b863b2b7901662de80370991005e44888b480231fd4a3740018002004403282330cca020c04340118002004452a82b9086217da000c00104a200441268017062a1a9c34d80590e961d449f3840729fd0166008800104a2093400b8315049e02244ed808b00b20232044c01100023dac128824d002e0c547b280cd01c602f404484ee819b00047b5824d1e62004400b812704363934045803304ba147406640bd800209441268017062a038c38e84ee811b051415d4059800209441268315049e022c071814500b20ada045c001049a1e72044c0010ece1eb202cc71d00ca1a9c34d874b025a13bc7e64017802e0004353869b2352503c17a874b09de3daa00bc0650002021c00b845f00b1005eaf689f700023a1c127956f002e25bc4ba88250ece25da032c00122e100460009171002226aa010cf311d7a0ddc7b74011810e0c2402c80650002004401080bd07c6065c505844500023af2032c08900ca28b2044c00107da02f402c808780023dca041c9cf27f6016203cc43127cd01d6872909320f9019615c932505f1018e20e89ea800300041a48063000201941a2868100b1019603180010b1e019402cc05914a901c606494c32869018e038940f000216140328063024e1a9c34d824f049a0cec198874b00ce3d747a38fb11f9a295452d87870aea3f1415882b31f0a37bc03a8a590276212c9e48e6080eb09347a3802d0d361a9c3a58fcd0d6e3ec41278f5d1b023a7402e8075010e430c21a83651f7a07c494840758efa0c0c4f9407180c60004353869b0e923f3419d84ee80cf1614071953080cb0d1400040638692000202cca2d104a296a00ec76726ad005e07f89ce80034384000897913ee1a9c350869b002e008435493fb266a4d2c4e786cb03b6293c50f80ff035a3a02003c42f2481000652d897900b228b4003845500ca00044d58933084219242bd84a300c5000602c8a2d000e115403289790d4e1a6c0088251002e093400e82132316430c505841b08661d2c4ed8001143e10e41a883b908ba23746bf8f471b064af47e640658022094400b801d104a2954499918b0571001e02c8a2d088e016451689f708760d344bc86a10d361aa41298065042a115c2fb8969239a0b8c8e4843305da068c0038a0b1356541c0338a410cae5742033ca2d28de1f7c682871f143d01964fb89e1139d018e12189ce80b325e402c8a550af61a9c350869b0d520934197833913ee1d2c4ed80630d96273c4c980ff063d018e10a87fd12d210b407c93831355016602c8213085a1ff202cc9ab065e0ce44fb89db090209f2029c7cf00a5015e2d384b90f9101569ef93691895014e32c8fed2129013e08e8117004a0724afd402f82aa016c415402b80b602a4419402980563f0c0148f93005e13647dd402f805600bc014804f0a06013c6f680291f2600ac7e186b300a62124428913b127612ac02b4053809e37b4017802b1f8600a47c980550aa212c425a8fbb1d36014c8dd88c91da207740f389651df501560148f93009e37b401580711f85013e7b8802b1f8600a47c9883d1f7500be0148f9300563f0c3598063005e1c141748f70805f019c7d0806300523e4c0278ded005e00ac7e189371276) (ReplayFast.packedGroup 6 0x1c3439e86d7117a22442bd8738917b4ffc3f684570e7a182c301899914920fac43a4891847a1cf4324847908ea3614a5f470d8e7a197c36b447194ba1c3420193fb266a522c8d38a2713761f7c39e865f08f211d4238470da696100c508948b1435100e201843d08722744a9e8a2088071cf441288650e7a20942018a5d14922944301865f2696288438693fb13a121d6745825088071cf4412840314ba29444cc831f14421c0450691a707da1f7c74595df03fa2742380c3e50e3a1bfe3ec881288071cf40ee8865080629441de860b144254f437f440383ba08f439e8649041a11e423a8a510c16197c37f93ff2a7a1f7c51094bf0e0206a44878403118a0e7a432d33514b9215e3fc87ef0105214e05b872f2af1213e1e9846e909710e44e44849884206b433193aa90871424a2e483d83762292419c49709320be434d824f290e51ba416c43b2a0d1c9e32b8726905712c4284857f0ab9206632d859504261424ad38e4b0c82042c08785af00491b2e109857f0a12569c3208e4b0b5e0842296c4490d96491211ec52d047a295a113c6590a1256f4245857f0b56150472587eb042212d485241998866038411840af844e06440578309033201cc96b47fda7b201023fdc57f295d1f3e4c2823e8f931f64a484471835a513c23885ee847b26b43e487cf04791fae06b80e900491f3e52486450c22183c30189991472294436b87f522da4cd44e88a5d104a173425892db0b5a251c2ff8a2103461f34760856f14851f3632d85090afe569c725956100de009417c80ab24491f26109823d0f92290c3e693cd14a11f363e78999286628bc3e68a5d104a1f24521941b12f628944ee841f0fd6182451c93c7141a1c244e894ad00c627e4a318a208f9b1f2452187cf13324cd40328a510c1228e23e4c7cf13321faca198a2f030e196432387cd14ba4cd418f8a511442182451c87c90cd64fec239847713a2513c44288f70a4602dc99b47c9a86628bc32c81870fd61f3452e831f144210e499a8a510c8e11cc3e489d1035a360c2fb47cd904a1f323f5c65f0cc229448b689d08f9b15bc323847308ee1f34a1887371242277447b84332926148a3e7c6150c1628e44748a508f9b11cc23b86470ade50aca1847cb8916165459085408f9307f42488f948f7f1ccc2fc47b58fea12b2032c59300c91e060c292630f720bb40df808f040502be2d38659042608fc9af80af01991b2e18482408c7f112c31f423d935a08f436586d68ec711e423b820f0cc2494236bca51140628ba365c52d08e611e452b8a510fea4cd452e88250d960b8c4fe891f124224ac1db9091115e240c47286d713a251bc3aa84ad23e229244fc86450b8217c40b180f9288248b44cc907d14411b5e296878114ad1b2e3fa852d14ae20943658661095a292432286d707ee467a38fc76327d915269e683130432085c6b4810f0e3d14f608a831285c720944f7423d935a14f4171823d0a5a11cc23c897b1486295c2b8865f0c8e15240b1818714925adc2e045498a5a295c323865f0ae211cc23b85490cde248447b8523018627743c3c433045115262968a570c8e197c2b8847308ee152211ec53d0f0e061c11693370812101c06d80cf047a14b452b89d10cbe1c3451083d90f471e743d0c09f04011e760d981bd05d908f69b7879b052608f23c3c53d0f0e1e740c1817713a21e6c4b4479d93a21e8406d80cf0f391e8640c82288f3b0a4c3b947878a7a451c171873d0f0e19143238a3c8f0f1cf4331879d123e28bc3868671144211443c3479d8cc6083c23c84771ae6234a3cdc10d020e0092171c2e30a791e1e41294ff14b90b8e3c389d124b24224ae98a0d13ba4284510879b145e0ee4ae588db08ae0b8c45788bb19c627e23cdd5d3089209323c3c73d0cbe1e0e386934b14411c3623c84750e191e06a5191f113f114f629e89988ec310b496446d788f211dc10792508a7b14f40d381a3239a274234dc6d704cd14f639e853d135a1a6cafa89d08a7b14f439e89ad0d361d823b7cdd9073d1d8623a84790cbe179c48788c5145e29244e892bf26964ffc506959314411b5e2d582108d3711d423c865f0bce243c43a888d041e1b5c11c83ff0d36190c4d68239086e28bc881842d02c607d41db846a8eb7022c8ee475182c606440bf81f50346093a3a6c5592396084239ec52d14ad1ce64e890f512f5152605b852311ee23ba29ec53d0a9118fe1a590dc8a9314b423c847514ae274432f854924ca247c48385e7034647322a4c52d14ae1914239847908ea4ffc3ef94bf1212240c2e0816302da28347248a2f104a29740ae81fc8a7b14b423c8477041e198c0d3853d121e20fc446823907fe23543228a568a5b14b496589ac8a5b1ce4528852d0e9a198c39e864d0c7e11cc23c847507821f7c2f28909120615244cc85c1264205cc506474d8c7e1cf482e86050c0e263c990934b14024f0450a452d93a218fc922905d10621ccc2a9852d08ea3e5a3a0c6050b811c0623c84750e011cf695b8a488e73280c31fc63f145d1a6e23c84750d3507e604081f88e6725a42ad96448e4f142488d85a70432085c2e881bf09764b5a2e8c0bd004a12642e8471f89320092386c1ad289e11c42f34709aba61c1e22b824c8c7f18fca078a428e0b1bbc94496b28deb1d9c8d3858d281a19e48ba86f52661)))) (q (q (ReplayFast.packedGroup 6 0x99c2d58e8d08ae20ca48ac50923e219fc320432986523c4a41cc839122925768a7936891ab0fac22490a1118f250c319824d0e32585a177c15b2201047608e940f022d047642f82ef18122c9c569811d1a1e03fc21e88c708a233941de876f834a1dbc11a87df1112424440d88b311b61d5446a48c781fe207c3ef88bd0edf10f41de81a5046a22244439091116622fc46d876e85df43845938ad3023a343c6998c8f08760bbc5cf842129f621e446e88c692af1a9c03842ef822e4664913411d9a66045c56982ef023a3022177c2431a66045c1778b9f15a60304647895718ae03d42408e4d068e350a4abc44912b9252e39b8da290c303d434b9056823b112c9658b9f023a217e8708c8e823b030407f811d27e653fc6a1411d81fe217c430959d10f20fcc9ef402f823a00ba015c11d0055002608e80089077047441d4915823a2452349c11d0d2524b608e892c9073047441c43c3823a0f0a497c11d125d16662cc867a927710f421d8bc0926f117c3d649338102555a498d3f525d643ca477c0812c051b6608e88ef0f621e4c36c908b286d23be04095a291cf03fc099885f10c2424447b92c12d3d121e2458486822f045c6a048d788660bd241ed0f72842311a246c43f2bc5045e41e8243107a2b4c08b8b27091a343c9fd8d4308ae2094647843b11ae10cc47388e311f60b8c17a96688a4702dc241852291cf115c10a907d08c6278c67283b71986001c3fb927306ae0b24a8281c891af12346878c8f08762b4c41e93fb1a8620942bd8b2718ae0d34ad588e311f60b8c30a8d2521c634cc39b80c31b452356a4c830a83af10ec162943f2849060685890b503ad045e2468ad3107a08545938d0f173e19249fd8d430af62094af98cc308ae47344b4957101f24e0c62b842f0302323c1638117216a3a148d841818af61924210896901f24e0c62b8457164e2094af98cc3087620b4b608d3302d634e428487d90cae06041e6889a891b3504870883d2bea323ca9e8ce5087e0f043ef8ad3164e522c6a1857b173e19242468cc30992068c11f80f91292578462b448daa7a250ca45844907be57845cf8d4315a6323c2bd8c57058a109c9c184810c66526c07c8d330e3209a40ae87d70e5e08fc15e848d147523461218c8e907b20f46a04891877a51e241ec83d21c22242467c0f90039232ea0c8ce49193159c23b489195a62c9c6048d0f191e198421e94a301fe222484888b311b6247c4488c571192231e463845a9193108420e8b9f1986422495f8d332cd254442b8866e918f0ef445ed34b19c92246162942506160ef43aa912719c921d64f38a34907b3504870883c8a5303e4294483d907a2b4a432c44b261520f66048c8f294603fc221844b111222ccaf08c57058a55223b1c1a524211cf606493468daf1cbc03846c18e3a132c40846a99a364392319c81f0fda09422fbc3e529ad13ce21d889889131c6c4b144798b1a11de8d387670fda4fdc09f82d30e2a1e92239c17f2b79100e9d29430847b0bb4b15411d823a122423b87f528de08f42398a2f0842100c3ba898313f111de244811d08e611dc5178a4308f210eca1089f888f308f42398a2f0842100c2304477823a11cc39e823d08ee197c51393fb149a46dc354897088ef08f439e8649041a11e423b84f311a60fdc319892110f24f7c2fb4633847a1cf432484030ce615c42fbc6c1023913ce08e8403047a1cf4324891f0ce615c436044898912266446e8879047a1cf4279908102c6238c47d811d08061924a65929f14a21fd4a378a0d2942057417c44f388e628ba244c8e311f6122408e8457080608f439e8a492d7e4d9c5284489823a20f447188fb11ba21e408e8473080608f439e8649145e2944210967d2102197c1da80b702c619cc51c85672b92290c9ef86c088eb098497d411d823a2742239c11d13a2112c84b840308ea557407b411d847a1cf43248403023a35cc3b1411d823a1cf43308403047a192452486030c22183c528899914721fd436b8421087a2194511897b014212c42c5950923b21404b04855d078f1b0c17c411d823a0ffc1fb83c714a21cf43308403047a192423988a50dae068c4328a2320fe25ec848891f0a9250c452143c7823a0fdc39e8661080608f4324860914720f1c442909110f2247c11182210ce602dc0b185672b92290ca1a94310ae2277452e887512f50f1e08e873d0c1228e4305899907fe19842398239289e068c2f08a2108a20f643fb8e931b2e124413e411d8e7a198411e8649041a11e423b8633111a0f1c08e8489289e28843fb87d50fa209f2244c23d041a11dc23c873d0c921984319888d14a21b5c83f83dd834622921e3c23d041a1cf433086490912248423b84790c66220420181632102533c506818d1332532c36b411d847a1cf4324866108ee11e41068633111a175444883ef084210942fb8a2f141a068c1e38a2121ca513c4cc8a5107ba169c8de820724d217ec036811d0da213ca448c5d50e7a2244521848b23d628e42d3860914a1224611e820d08ee11e439e86490cc2100c24489210ce6159c3198881286a4f7c2b4943113ba25ec51c8a5d10eb0d0ca41470d8d9a1272238c2612599100e20186d7080611c439e8a2f0e1a182c301899914921e0e1f587398896232c43a470d8e721c343c189d08e7328bc9ff87df0466) (ReplayFast.packedGroup 6 0x289e6ab8077221e029c29b8a219b7604a471f4a1f8fea25a408c946f0e66473450d80cc943b15dc2bd8d28943703ac3b887f52c1217e417c89e7093653aa505c66503362b2c2cf8ec506da3e940cbc60f0c2a2c8a073c07d09823e2206ac433032e039c2d38659285228940c389f3046203544fcc97b241527ae20e84f290731b0c25243c789625584a8483c70a011e1e50e949486eb0b8421e837188862a8a073c1970cca4cd41b8837501cd0dc63fa92db0f0d039e84481970fea4b6c073896506e21e1ea7685cd107227aa1b8c49f1415065e0cb837114351b2e32d86ca86e3039c3fa93350f0e27e425885cd2c12476431a8371033a0c2450f856493f3039c3fa93350f0e29b499a86651442289c50e89f88f0f1e1c31a91ad0cca52545368a2f8b3e27e65658fa481cf10cc0738659285222940cb818712f603541184197914a1fd42d385f900ee1964aa2942908661e1c0bf81968f0f10cc23240e78fea039c96d87870bfe27dc25d89f8945b1984ab147878fea039c96d81bf10721e1c4f591ac8f0f1fd407392db037e20e40d1916d266a19943c3818303f625ec79390892622167c56586ef2a2203e46f18f891f4a596426d8bf48f0f1fd407392db037e20e43c340e7a66a1fd43328a1b0d6228b4a4a859f159628bc03b8a3101ce4a240538ec51f4a378c8838f889463286c3588a2d0f0d28be21985f9045216bc852806f107128b699a866502b228ec51080771072289c39990f91b66156ca024a278426167c32d910e94434cd43fa85f913d603b4184859f21491ac63fa8433096246b4b0486350b5e1f341b8819d0d6212c4b0487f523b24cd433294fd143f1db417c87110fae0f8c4074a1b8fea17fc4fb85fd0976286a50ec2130cb603b42848a28943716bc4fc4a158af615c467f4a11951618545314a0b95a22b3456384850c1e282a507cac90c1e2b0a506ca8b0c1e2a32505c56920951a861e686a0940312c44a349fb94e2184456849f990720dc24f9c9f3112d27de31a85fc93e74b8c8d549eb8c6a0dc24f3c7470e7e020a4e4c9c9004927863228ad093bb143404549db881e0f8ca6f49c581aa27124e8c2110b5e49ec2fd427184e20bda388c7110e2e020a3fcc4b90ff217fa4e7c4972d7927267939212938b039c06649c18aee592a05ac637016926b61638327135926ee8ec84ff2bad26b62199538935712c47234999883a2c32255c5a7095617ea4bdc1bf12f520e606a8838833b10cc31a85af06e21194073819c85e70b1c19382f29323169c32b92e6931f12ec2ff48378ad220da4c2c769293d25ee0da802492f306d40bb820492ef12c427f49359e4e106235fc2f305ee1afc955492d8866283a422c661108a528a473c3971d81187623f861d11cd07ae0f5813691a30a141ea95d8915b0efc0b492048edf10ec3b7486d925a24d242fc42114610da6453841d08760b141b495fc9073039c012425984ae096441c4827835e21b400444738b5611ca313c41f0af6191c061873710be50c4313852711fa2394456882690bf107c490892b114e2394413c2df07f656aa40ec16d03e90b7e061873705bd1d5e1e4826106ae515c06f82892aa20b240be80248e631d5c3988790865b24ac20e8b0e850f0a1c3b484550e3a0cb440e87ed027d1fce38e83ed2b411e9e38e86a7a7ee469c3b387ed027e1e9a194c1b104810476194846702390ca608e940f15a61a9c5cf832918ae350c05f88611a651a9e965811d8d4e522c6a08ad31a861a9c194811d21c215ec62b8c8f0fe64e0c4bc47f381f203fc4b48c088d4f350468787f3265a0ca462b8ad3191e1a9c5cf93690ece21dc84880f729463022353c32918ae323c162843b15a604749fd8c091be603fca518d33110a2224848865b114e22cc46d830b284a1d548938ce50772330c0c284310e3a08c405b8993268e159c35347f386522b4c08e8d411a1e350c62b885f104a10ecad588db11ba2384848887910c6528c9b48c09173e1c244b48d3301f2030c9f94329823a5504194846721c2323c56983291a1e350c47a8c0901fe4b2c5cf89a1281e34ca294c42504450d062b889c486530ca41a090e11a822b4c6878329023a323c21d85291812528c442909110f2236c3f98d330e8a23445cf8649084259f422d80b7104e330cae283b91a720c7c67248d195a604746a083291a1e323c2948c090fe6422469947f3a946424448f88db110a21e4330843b0c8e15c4a7d89930cde2e7c05b87f31986107422d83b919ca20f638e91288fe710cc0c2946d07ca17dc11896a5231a18dc38d87d310221fcc0a2813f0ebe514a294d3fb065357841948d4115a6350c2bd8d0f104a14a4468851305a220f2294cd411a86343c4128ad3065215ec29488d19812277c8448b9e8a53350c6878825191e10ec8448b9f08ae270c0b182150a52330c0b98d3912be3a34128c7d504a114a622b811d0bee18ca194cd4115a6350c2bd811d1a6623444bb8c0912f6323c1948cc3130a2e7c06089a710fa218c2948132930b2b4c08e8d33228e23424bdc6610af613bc4bcd147173d25de08e8ad31a66272c468cd410c8e350c2bd8d0f104a2344604957b01f203fc647832721d923464688825105a25bc5cf46998d3248a24bac06903b525c63408553106124be3d8892e92df115c1268965886658b24afc5d51067)) (q (ReplayFast.packedGroup 6 0x33ac21b8c951992303ca51841d2bd1126e63894a317d5000e298800288f715ec2bb8cf485f7528c63941cf8fea528423d87f5283e52840e7849b05f514de38580828a6352843fa881b103e276c17c45078fae1c54409449ba36a44ba23dc357079a537c13e437585964fba1b8c49d0d9a35da1b6c7db139d0c9e2d385f900ee46f217dc42f07c609840ae838305f257fa0e7c4b10fea25a422b9333283e07149b3836c838f19245c341af8c9219145bf412f99de2decae28ca0825714242c1855c82534454ae240d587da3a2a065ca070bfd029e2b8884480074cd4001403997e2184457040038006169c2e68665000622940d185a701aa04a4053872703822b2c2cf87f5266600a42fc90df2ca23d440658039151d032e06586612cb23b0433980ff1256318c5ab88e508f5032e1f68f79072a2f5c5dc8bd9105a2cd2053c5a7071a029c9e68657082e104c2e9830d10461f5417c40a781962b2c2d381a3071a4ccc2fc9651014e28443308673123e424411c907f06e1029e03b9651034619942cf8acb014e50142ad8e8f025603fc3308673123e24848488879047241fc1f78c6d27be2d62095d65117aa2d0cb3a95f315cd029e8da8ae503a2029c00d96528253169c3fa87be81d706d40df897b1e4e57ba065c665145d00d653d95c51559004e2108a848007004c06a803504da03ac00184b1128e582454787f5283e47640d180390ace55841e3876d05f207fc388894d09f100e633086731d82247ca2c8ab4800703540758013006a000c0e781a304da2a3c99983750cc22b1c3078abd15022b3c55384210aea13ca001c66501d600d4565859f1f4a283c50680d5006a09b43308673124221e448f90911ade35ac0098fa503ba0b442ed8ac10fea4cccabd907f25b600a407c805b034654bc2fe80390b421fa4469895112b6141c42a886f23de06bc76290810006067c02280cb1ca903ae8b6801281b3036407584c322b103ae7cd84dd1bc103667c38f8d09a2377a01cc38f0736437c7a8403581b200e400981dd01aa1fe401a96090bfe17ec4f385af1f7a3bf47d180eb033e3b4c1028803100a3f547e285bd099a1b6c30b40eb81d6065ca75403581b21fe401c850900260354258812f272a3ef40e392db092a1fbc4f380350a6e172201acfcd1cc200d474e85512c46150c941832705ed00d609581291f623dcc6f7854f0a620acc7e88f951f8a00d426c8778838f067c1f6820480d30844034412f8ff203ac09787ef13ce06ec7de81971cc23a747ca85430252153c7b98def1fa20acc01f8fc505f63b4a0ddc9e701d615442ad85431bb6126c041412f81d627dc2fe81c70b5a126c4f380832432153c6ed40d9802606ec01c812f0fea25ec06c81b5037e057e2fc86352c12206c0af80e683771fd400981bb007206fc0da8554825f06fc0da84b1025e01a42a885c9943a3ec2097c0eb1cc2026c6f78129025e3a742a88fb08aab03ac7309333103600340af94f71d39125610b95b4839f1fd42ff87f90fea17f42d689e70c7a27dc96d85090976073c034811b0aa227448bc8544839f1fd43fc80eb032e071e4fb85fd0f3216b44f341978086013410140e78a12157491282f880c32024b1084fe8073004c01c87f5014a26ac39083ed04164924407403980260354332859f1596176c3fa933300524b6c01c8ef10bfe01847a890df08a20f64104820501361722030c0610dca0e6c3f4895b114647f201cc6650cba45b42cf8acb1f4a070401c860f1912065c6e280e71f2d065e6b685f321be190493d8f510aaa265c74740398346199432e9665007247642af80f92b16596472a8b3901822fba01ccd6d0be6437c320927b1ea215547478fab060631ea009c0d50026065c25884bf0ffe00a4a02876d071e066c2ed96090fd21c4417c895112b2245c86c910911e624e401c8ec9227a3b0a01cc6ad097e00a41eb880f0d9e1b3401c8fb31e7644d47bd4039a71600e47c6419781aa004c0cd8a1f0ffe50144df87711416065c2fe85ff13ee16b42d784bb0a9e156c17c89e700d2126c29f4197a80a1dc422887ff26d656340e781c702be065c2ad91792c1217e417c86352449065e034919d01d636cca4286e7053a0abc2a195d913cd057e2a78553143601a64e480d90049004e0cb84b1097e03540cd866505a21fd4999941f235a4764b04815f06da25a4ad389a529fa07442b3876d05f201a438886ad1376004c94383ab1d723b0c7198dba86db2b94a3782110aa61db417c84950e2213e2009d6650fea507c8d6815f034612c4b0491d92666066c332896929fa07443b682f9002601a4388836d13764a1c3668a2717aa28848d08a311d21289eb2c8ec101fe31aa510cbd5234207b4573419781aa066c0cb8a1f94da3b1c1d5ca6115a10db65108e7e832f03545058a1d143e1fd401493330bb60eac2fe85ff0b5a437c25c89e706da065c7798fa51ea63ed42a8854f07361b947488fb70fd21c8c18193bb12a50db686f819b06da3b147588ebb0aa2153c1cd8e7f1d9a0c0c63243ab9416287499987f503362b948da8a271d223e94763836d146a17e40af81d100d237941d581290a6a395a51acd7100ee443c05385371bca28c60948e56944f46d49998ae50346282c50e96430fea00a40cd85db032e0db47628e7f144e3b0c02f91cf11e2245c3f48ec117e9) (q (ReplayFast.packedGroup 6 0x2be620f954e80074ccc0014aef97c20ef4b35952895c30f5c198828501464d4a56ccb43286a2eda524c42115b229249bd887703d2516256cd081084229240f7937a9593261c5a34a6f82d629ba13ac66104e92b1694f9435184919b639b856f0cda22ac980466d8c8e23ec46c866c8007280c0014ac3921a28ba545d4350ad25ae2541c737174529be0d293a6936750d406494e884eb184413a415f8ad2057a477c615136623ba536c5690ae22a5a535c5690ae22b1a530d29f183929768be822894b750d45424a578186596a52ac1a3149b162cae042f185e21ea24c4caf51312318250ec09102a1286e5738bd513122d0a3ccc73715d51b0639b8bb68c43043c87d44ad8d8218543088c7486e3199458b86150f310a2e8828a83286a2a720e7c6610805000e0e7828b0006209499a8d368007286c00185670516073c5269395143a4cd413d87f514a212b4a888a550c420efc1b886152ce50dc61c7837105c118863108d3694ab29541de8cdb0aea334a52ad51114a2188452a86151a392956b5a8cdc94a32fec2ba8bee93cb07844f24a1ba66a0a2c0e78a1b1443209469b4a1b8516073c5108a1d149a24d4b2880031436293c0028d1f0aea185465c8bfb0cc222441708a0f19b5286e50d8a21944225a2527cb950aea2e22526c1cf163d1d5e219875693fb20944fe4849888221223e5c6570f9508f6007823c888b0f8c2224a498c9239422e1c65f0b85073e28981ce91a3084cb034833842a20ca226c44d11a1291621792f6925b0f84496467787da19da3f9c33d0fe51e9e19e87a69487180ca724555883a1552432c5c902391b9e214886489d713ac3734447858e111a4bfc44d12fd0a3e226828e873b0ee41ce4a41803a3a7a200c41f0801170e32285c2947b10f49d54a3b8c164d3251cc427293528d621e91769463198ca0a4a2f8c9219ba513c6df0eb1288608985c9143f0d347b946218aea2fbc3108d16943b10ec21e8bbc9437000c2b3827a839f000c0e79335142315bc2b48d28839f000c2b3827b0ade15c42b381cf0fea2b5c08989a4928f10ec21e8bc4926b10845cb486f8c9210844de428b9a02000c14587af8ad233da145c0030ace4e5413dc4b12c121fd42e6941f23b216bc2d39561078e1db4ab2871110aa09ea0e7c4b10e36565414581cf10de13e415789350d921eba341cbed2d6a33420e7c4b10e36157c34195c08007000c4a381cf104a4cd464a494780064e540e7843b104a21ac4a3933521ce34dc6758647034a484430a86111a5223a469e4947a66a303a435d3351659215e32386451a590a2e2d384b10b121c6c8d6960909f2124442b825320f5073eb12939516262fb41928437081e4fb43fa90e719a20694908861127ee1db4684830d0532073c17c400390d6000c330843d051617cc339891f12564244472823903462bd4a0c89e30bb331ac1bf8c608517000c435828b163e1fd42ec9651095a54422ecc43d0cc219cc48f892b2122239411c941913c60dc60d18cdd06fe32ea145c86b00060a2c33086470ce624ac472843d13c6247c84894190472068c45287f5108a0dc4a0287550ce6247c45784f307ae0fccae685d886e3507c3238673125623944e78c2f193e2ae46708cd706e21844242833b20150a2e21e86610c8e19cc48f90910472068c1458b0506fe27ac580428b887a19843238673123e424411c81a3114a1fd449588e5108a29c44e78aeb0346507c4cc8b0116462c641b8848508c60e5c19d901480074e545e3886b272a2b9c0018a11176e24ac47289ce8007000c21d8a11125623944f1907d08c611845ea8be1076e106c19d835720d6098494094050516251c4cb4a118cea18543088bf511d2300a507c1a306fd21ae8738a0f2c4a1984339891f21222c4c8728cd0801321ac0044a0fa72a2fb2506cc81155230543138a0ba7f63252503d54d08c1276e0b589c293a350d494f8c18939f10ecad540cd819a09024e4c41f2281063e218818f045126ee21c843b18d526ae4cb968a816b425c20880b526bd265ea5087d70105256e79991911ee9106620c8640929b437c28046c7a1be1b1c2fd47638c221d8a49ac04309490d8e1b189348d8f437cb2e438b8d8e0e2a4a3c2cb295103ce0e080f29147079478f48838b5a14e23ffc0df217903cea0287ff01e521be409885589f21fbc28048038af634da3f7c0432d4507660ec8dbb1bba07bc6f247db8d2a433a31ec63d08311efe70081e91b911e663088d208ef34ab417b470b84c2529c85e46f7a1be1bdc2ff46db8c8e2c7a367c6611106528a360caf10c1e2bba358c65b01da54cc30bd2eb226d01be8bc806f131d06762d3819c8833576c20c45f38c8e32022e4ca03000515562128b868a631924307903488f7139426c8e1482bf1854908406187c61b02001d33500060184065cac1104a2b5a030c0cb0aaa4e5419284130a6242240af93cd2c8611ec030415f8fea4ccc9ca95a70962507c037962322f2057a065c0cb0fea0c949f6840f061a0be43ea81cf8e322022065c0cb29421554b3d8a1521c24e543fa832527da103c17c85c929be4f8c1f2941f0d62073a065d3950aaa59ec50a8061a7da1db419287f521c2439c2e493e30962507cb0485cd0e2216bc03080cb2ac917266398d0917da528c30786611105155629893950006209487390e1064a) (ReplayFast.packedGroup 6 0x2f82223c65f0c1619c448f90912d4224ac472843b088e075477e85e583522f8228ac65f2949111e32f860b0ce2248448189e3043f087c5ea43c9883e0b7e2b784a2858f42444658c08850310ec44c83f30f220c1c3578280843f10cc1e4844683e715bc40e84028127024c00c8647000658d40f98b9f0cbe182c338891f1256424447296a1168654b45bc87f728de1dd41c98b6283e7024c00c9635000607cc32f860b29962484495887911ca50d4a96821f182a518c617421f8c8e0e4a0f9d63503e6323ca31821f11ba54b4672421f90f22e2a0f9d57d18ad024e00c86470006024c2f2865f0c1619c448f8921212221e448196a105be07cc10f90f7058d087e305865f0c8e2d8c10f908107c60984644816326910a2660790f7192907ce21786470cbe182c338892b11ca10ec0f984570a2a15bc279842108c641f45bc83b706ae09841ed906b0fee537c14483830fa61bcca3745159cba2e8a16fc6470ce2248443c8a1b05be15bca3185148bcb191c08e8b9f25e6323c21d80051386330c0b1816b01be34e2049c6470126197c3058671123e24ac84888e52d424feca7f8b4308a21084a968be081274fec049451f8b2211da163c2c7168653ecb3e8a8f016e0cac85e45158a2a2d8c4f58b728a2b1084279898887b7085400383cd04c2529a16fc92b11ca0b7c5bc899916e50b7e49588e5124221e4210929f2a5a327a0f9c6470cbe182c338891f21225a84490890310f22d0c10f9081253e300c0b18bd501bf1f648984093981227945cf40198006024c09382df0032037c08e860b27f6438434b8127069a30ec68a87372061037e00c82df0126000c09395f501ea047430593fb0d2e216c0608e7a803357843238093024e219430585710cbe19bc491830f124a210443182df00064fec87b83db1286006406f8cd11a2a06a413083e301ee1d543c987910dfa1cbc15e807b026e07cc05b816312cd037e87b8647024e219430585710cbe19bc491830f124a210410a80df0fbe51bc3aa851f0cb250a43a6823f034628ac6398cd11a2a32ac1dd87e30fc21cc4b4187930f22471c357886c81bf191c30585710cbe19bc48f88bb18e633442468caa80330f6c09388650cbe182c32385710cde248443c8457042a14544b491cd2ae210bc08c8e852362006413083e301bd147e323860b0ae2197c33789251082218c4908903123e241c5158c731a2a342465587310b4658040b687c50b821e4c3c8851f133a1b6407e917f0bc90f6e3fb946f024e2194305857107b625a2246c1a909190b7e049812705be1c2c0018bed0c16069c51d946307f7075477942df935a049c001811d0c16522c34b82df181e1b0483942df8c8e182c2b8865f0cde2484453891f21225314a9a83fb07de438464a82df1829111e1308357088e0e0c0c98c02935b049c432860b1f790bd62b78c0e81270bd454180928303513c613409385ea024c32380031a1e182c0c087f712fe26b252dc1a9034e2a1a341d43518290bd6373809381260bd4541864714b6182c04982f51476518c3414a5b81260bd45e049d1822a274217ad5f500064acc5698a8f21c22fba049c0930c8e000c17a8ad30cbe182c338892110f2296c57f42f5a36e0bd2135c26b04b5207639b92c085eb024c00182f5103927461988285267520763238d0f0cbe182c338892110f227445c342f581260bd23cac1a910390bd6323800329160bd4305865f0ce2248443c879516b22b142efd0e116c50bd63238c091a861984a18892110f22b145cf41818c8e1a0a049d34b01261b9c560800305ea473419d8457042a177c16381110301177e217894304c20f8ca9082b685eb000c97982f51476191c2ef856f1a190bd60ea864705ea31940d48efc85eb191c46485de81274d2c32380032bc22e5421980930cbe182c3388923061e297455a8aad03525ad440e8a89157a115c17a4a5d94ba4bcc51d4c6598c62d645eb4093972a2b4c6668a5d17d211040494a5d81c210cc8e694971d0a2972049cccd0c8e19945f485df2d6a06940af85670ade146c67880931a192e563238b951a1d286e66485b117451e56323860b0cbe19c449088790f2a15bc50d4c4796b22fb25f7c64716b22aa25e0c0031a1d2e56305865f0ce2248443c8514950746dc5604a3b8c8e26b65f68b5918e5145665585b1170d087e10685a32b0a087c0b585148f2b2d0494f8bd28baf2e7c94f8cc28a47196411885230bad111e1ab83c904c20e0caa39280870f1054205838680eb3394b348075088e302218ec33b07c60c72223d247022608fc8b795b08127196407084330686024a16ec0c30e6e1e5416e951b026d013e4d6804f088d235e22788d68a2b17041fb8514936f55fc51d485b95062d52385c0030239177e5f489b719990e261e1885a863b098438585df0711060618e818097233394b5a8c08812750a4118817f0126022c79392ec8127043c049814e971750d462b4b69a1ca33925acc4432a692d5e1de89fc964315d433a4a49887210f45ec49e588421924330843d149219c44de89e505c12c5e94f8ca2955f15d46764891883e224253fca7f253e2aba58acc970b622dda587cb3b253e2f32530ca6116990cce19993da903b0eec40e49b38e6e26ca586c7371a292a0e0618a831cb52bfe53a929f152126ce20f90bf07f626ca57dc0570531)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc00c805501be057c464834f0cd619a42b396a1034e221c41f94ff0ece469c20387df0bda129c264855d0ac645d40599488869f302462b90e12696323c67283bd28320cd684982f482bf191c3d3815f0cbe182c518866f176e247c49588bb120e239410f82f5178e1da49ec91270fbe2f8421c81a92bc642dc1cf8bd518060d3c1f1917a85eb107c21d845a843f0efc1de8bd505022f820afc647023a302421e821f0ed20cdc89389b919ca34940d2815e843f302408e8c8f0ece469c9a584c90b220e3467290df077a06943b78f0306063c8a06fc05500064fec10f80df2c6a0bd45a1843d2d42424446d934b2b5e2de217ac2f50ace15a43b391a721c20e3419a81a71c390cd65db8bf5178e1c6c4ab42f58c16197c3238a310cde4e945db40df8c8e037c5a188c91461037e464860b0cbe191c518866f12e624845ea88791302561c0b180df1805087e323811d18122e7c330843d05ea087c30a8d250b360cd462b943510ee424483f90e503d233941eb8f78866b04742cd847685eb159c2b48d250e361d9c87084770f4a323c36b8c56843f19844b99211198606941408ce480ab000c00c83ad00aa343c17a953d19a206a410f831d27fe1f7c305865f01ee0854323866f123e241c85b85e91a12168432c86410ab225a218ec571236e032a10fc055075a191c0018d0f0cbe182c5c3821f187650d443c89210cde0a2e2b78d14843f006417a8055075a03dc001953d043e032c4b491cd0ae23a148b58b870182154c72a421f85ea01549ff87df0006343c305865f2a7a191c10f856f0cde2e1c668891f124225cc0d4890710f232ac85b8d090fb20c7210fc055075a34520f5c1130c6608fc38c84910a064f2c2ea405585ea57d417a864700064ffc3ef828b0ade578419a865f0c1619bc48f8921120e23dca9e90f500aa2a145bc8b55018606a439b821e80ab191c32f860b0cde2494431892110f2247c45d9435153e30bc02a94b5018206a41f783f103d50cd608e8c57173e4ae42408c8e83d707ac1cf428b85ea0eb400195e1066a0a2c2b890f515ad0a2ea9e860b0cbe4ffc3ef80f70892085432386650cde247c490890710f233ac0d485e90b4243d407a828b07d239dc2a686330c823a2c32e4335a1ea047217ac2f50c8e000c1d18d0f17da182c0d385d7075a0bd41d18d1485eb0eb417a8bed00060eb417a8d0f0c16191c0d383350baf15bc90884412696334219ac3ad1a2a0bd6af080030bae182c32f8647066a0bd456c43358bae0cd4373856f034e197c225934b0c660f0435787df110e0fa441f8ceb276a1aa47458cbc866b069c305865f0896191c337921112420fbc22188790bbe4f7ca1a8ac5153e305419a908e85eb21e449082f50cdd1abe872940908864f922ebc44b1812175c3578647173e315c06496a88d5f21dc848934b0ccd175e604811d0c8e0cfcb08908f0cce453c2eb46678cc22da2293c1692b2d145e21492c887eb1c8437f43ada7f6519c1d6948b000604741f9860b07f50eb600183ad07ea145c305865f0c7e191c14083f329fe1d9c8d384c9086e1f7c25385ed121e20fc4468923281219bc2b48be3069226e2291c7d90a45145e31f9467199a18fc5f481a50c8e11040af8cf10e360d24a1d43f580060eb431f83f528ce18fc1f9860b0cbe53fc8d384370fbe132425385ed121e223446294091792578c5eb44c9a9fe101c8d385910ece158c83d9175028a1c5471c87ac87eb2fa4652866128ce3334a8086a8875b000ca3381d5075a478c1fa860b07e63bca1facb8117d2333433081a521ca221443c9435186e0d0c77543ad8006519c0ea948b07590fce0d481a717ad0eb6687864729fe469c21b87df13a62cdc5e4807517ad0a063fb83cd267d074e1d883ad06ba074a10fd59f0a4d024e0b1913080eb06a426440198c8e000c00c8093043e01d414088e311f6145408e91b711c623ec32385150db10a0687080930502006410f800300ea0fd48db86470a2a247c457860b0cbe118c83e83bf0a2e15bc506843b09e60fcc33389cf185d199e3fb946f0eaa25ac52f95cd20d5145e64a89cf18b90a060018019043e191c1408515123e4244b508aef28c6145a140cc57130e302203ad3fb0c8e53fc87087672696101c21b828111b6238c84888fb0a2a04742c886af083e2e4460484a30cce01d2357cbb3283230aa140c647050254d428bcbb7088f273c5e3428198ae273c647421f8c8e000c10f828111c623ec28a83f5a36e0472140c0030032024c10f93fb046646dc87b811d0c160a041fa828915520fde5ab8c6a87eb43dc9fd91b7023a0a044a182330c16197c3238671088e2494420891f115e10cc83e8ceb193e15bc13083f50eaa03da1fac463076e17c43c980f90dfa08fca9082bc850308cc8db90f70c16197c3238671088e2494420891f115e0e3c46b87f70eae51bc3aa8c61197e332455985a30ade13cc2f8896b0f260fdc1fa80fd0502494428b88ee888f0efc4f1843b051227f4554421f812600643238003088e197c3058671123e2484495909112062394b5090e1043e2f1a223c647088e047497986af11c623ec36c46af9276278c35786d99a8650c43308c088d5f302448f9091283241fc0d18cc306fe3392223c28708ee53fc9a58591086e075408e95351dfa111c0d48bb8843f10ec4f1821f20fa) (ReplayFast.packedGroup 6 0xf9419d809f051909ae397826b0f0a4d2c674833b07da3da47af844505c909ae397826b19d20cec04f83ed1ebe0ee41468cc685870b0cae691c484d742841358c0c8223114c08881b1036e022432a42739a8a4bcc19d827307da3dac1828c0d26962c9467487490e4a4fb46a083ed067618cc40d840f0892018c4009281198d09ce13983ed181a0c1619d8969239a42844a1810d020e06c433d427384e60cec7b5428d888a50e2139c43d0676324c1f6826b19d22c943a482cb04e62e8421084611ebe23741dc8879198e52e41ed42738866507407083150452331c12a8163083a0ee41a88379116e4502135c43d013e0cec22887f704d62e84210846111ba21e441183db016e5142135c0e10296054c2a9882280e3351403890bb0d2e0cc47b5410987b21fdc146809f066209cc142930f056e1134182810904d60092038cc9301e242ec62d86b900e2331ca0587b907ca34ec05b9347115623642928ff31a4d1ae69a58ce9077203c434b90bb07da3dfa357c7b90f3a0dfa33dd119004919a605090a28cab027c198814a8a4b15ac292464b87864e6230ece0d2c6e384a0bcc179031200922e3c58b0b8d17b60d1955284b7096c993459d88420ee422d88db11ba424443c95c51a76167445240719a2642ec5d090e10bda31640388c908bdb316c2408c928baf0cec13083e10ffd0b2616492ec8b3b068c11c862907391666a6684608ac7244c75a91b28a9b4c049d489c88a4f043c50e4523a66647c41c687f70d2e0c641988f0e88ff06840a244798fee09f21c0c45f0ac103c61c0948b01e10e0659580f108f203c49968b2b01e2148c58f8b1315ea4fec575843b08fe465c5388ae715ba2c6407f856d070111fe3bb86550b3229c45738b19018603fc2b6847f10d6198c08e452396561674078449181925664a1a446d88760ee41a88a4b05e91126a2f8f6c87e30ee442443db8c9e59f21d1d04d20be136c713438b9e12178480a42f38a061bb427d40f1965603c45968b1f05e629c49658add0182578407a86970f32396a179c46d15ba25f4575848107dd03c65958b1f165a2c4c9a5838b15ce03dc1d18add01e22bac240877515e903c69a583a315ba10849ca8457160a10e45968b1f236e29c42b994fb0182268443e887901f2218c46e823f026e116c742947500f60edc1dc80f11602098421782f312860af438c863287172c4c5958b2d26962c1421c8b1f07162bac3cc83db14e215cc06190e115ea03fc30e43dba61a438456e848115e90e2e1198b1316562cb49a58b0508722c7c1c58a710ae6438457a80ff13422b7432a84332d562c641ed811d0cc6513c031847f110a2c0405b8903046251b40b18b230c96168c242874087b71954b558b19042643849a58b1f27da0f6c3fa8ae514ce19ec4df910f11a22c8c38284851d5636dc75486191d4d0e2e96e8add08422c7c327823326962c14596858f07e215ac58c827b164e513c0318885160221e41118221016e058c1c543f18b1e08cc9a58b1f07e21d4c1ed827b164646d458c849f090a0cec80443f184662c1459381d5035a0cec785438b885e0cec13090bd1cfa1de420a838a87df438457a43a381ee4e5432a83a287b71fd4a5b93ec879b1fd49f681a3296d0eb60fa80b302be00641cf934b19ba0eb43738cba875b0e7cafa8bfd0cc227c435443a388ae25a42ac889a8167057c00c80b303ea0e7e5108d0083eb4feca33800303aa0064699860b03ea3bca0f5c4412b1d02ce37380b30cca000c1d181170c16594400c953d197633741dd81a903d502ce373866500060e8c08b860b2ca200649a581f5073e02ca0f5c1eb172d0e8e22583a3068a423a1d1c003003234cc3059651016606a41cfcb9719760c761dd81eb8a4e4a7a0afd34b0032000c3328355022e182c02a8cdd063a2b3468083bd13fa4fec69b412388ae4734ab89526816700649a58cdc80ab1b9c00183552696006402a831d19760474305865f19ba06a41dd8d01083a10e44cc89bd11b6238c30f890711f617a405987df2be1015602a95f5063901560f5801906aa000c33281172ca2182c28a8921125621e44728a7f073e01544b493fb0246057a1cfd6510a2a248443c860b0cbe0e7c5b593652bc229821cfce71172d0d568db831c869f1aec1aa431da696000c0ea80191a663bf40fac1a9034e2f620f5d34b0032000cb288d330c1614544908879161e5ad458a418f831e1e6a0afccbb077e278c21d8aa513fa31fa059c60b0a2a19d4401964e800f0f341ab821507b6001c16594df0fa609fa03acc4b26aa2b3202acb1716f9006600186470032015422c8825016601d40af93ff0fbe350ca9e865f0c1633ac1de81a9063a19bc48f8921124622ec48388f7061e246c85b85e903ea332469e862d0b42058c218852280eb000c00c8055016620940af834f00ea54f4305865f08ae209422c8647174633ac21083bd03521a2469e87d9073e19bc2b385690ae234a40f580ca873f10841de86891a7a1f644908879130250d40b1913118b901d69ff87df0c8e54f45d18cc919d610e403a434f8032000c02a80b3043f20946a1415f8006006402a80b3104a350c3058c0f034e037e9a583fa81674fec06f801900aa000c0af85710cd219ac464834f01662edc547821f234e43849a584c90fbe2f1c5f084a705ea06a435c85ec8167)) (q (ReplayFast.packedGroup 6 0xb3c08b865f15d64d8c34e8adc859f00443aa8aeb087620944e788db11ba238c457887911f6464c9b482e301f22b74ad395451632183c59142c3883e2baa091c2610245056e2f4882502be08541678ab318c215ec21d850907ee21942e4865f0c16501c4fe86cd123e0edc1de8b73115e327c32d94950866113c46b87f7224e19043aa815b058644942d943f7956631842bd882508b24694612898311ba238c43c88fb26d21744a038b7319661b2c08e42cf8bd220940af82cf155210ec1fb8865000e197c3058ab90d9a0ef483e81a9150a237ca4a830f215d0fde412815f08761994a6e8a9f08c2236c47188af11f60fdc54286a1022e501c28a85750d562782350c0112a8a1d544fd91930cea03e42ba95a7158d0fdea6e846111c623ec46e8879153e268c4e194cb15a2058c08e83858fb256da167c5e90dba0b3c43280070c160fda167c5e90dba15ec412815f042a305437284310cb61ca44fe82e3076e0ef44928c6b0bb221041ab86a124824c5489382cf015a1d544b08791070a1cbca2d47298c16184408e954519111b965b1896901f24e0a36ec57b104a057c21d86dd10ca172421780070cbe182c4fe86cd076e0ef45bc85090cb65254a2482611a8e058c4db8ce08dbb10ec2bd882502be1ddc22c8215069a1b7421886e5123e24ac45788e52b5641f42318c2f076e49043fb91270eaa0b0a372c5d1280e19d408e86112a8a1b2c69146dd8af62094b1a8969130603e447088e310c623ec09a867503e20f8c7af45e98bd24fec59645e9aa7a17a2366c6491cb91aae9e38ac68bd34fec10a8665075a33ac21c939527fe045c3ef865f0c1617a42d085a304ce34f22f4c3bd035217a448788e5118a431a34ec4311239174630a95668b3b3ba48664523887a262a038c21508ae03dc9ff896900e2473223fc59b0a0511ee2cd8500874b195c2e84033868a00cc6894389a5b23a344f3434b8a12195c8919183226d0c662c292ed089a053215ec3d9040d0a96abc9137244a210c24191830e9615742a489110d3a043c25e4033998e0cec1988033239a03dc9ff953d03461d543ef8c6718b6324c67482c512362304459937880670cc40198c0d192609ec21e80631a820c942ce840717420a6e32d873084f74d2c6744149860a05220a1c00f0016076a038c0b1074900ce8db803306963be2019c34900e20cec1c490bb00660ac438c829f06320af2019c349067642ec1c480710066050c1528047057a4d043fb880e82870d2419d90bb071201c40a1934b0579050e1c48349067642ec198807103ba00cc0a18147024e0a6c1eb847b07ae0edc85d81dd04f61aaa23dc6cd0dc90ea63e18145234d0c16182847b07450c1626984df09c23862019c03308fe0e2419d82b10e320a7c182831988a21fdcaec827c860b42ec03882bd999e3dfa14ecfb51bd207b47654033867600ca0e9cec71d62079c6dd41499c2e3892048c04d094100ce23f8071006642ec0ee8522806700cc23f90bb00e20e24048814903a63dfc66786dd224d074e2c58d2681474bb40124091806611fc03881dd0712028c048829d057a11443fb90e703a50af685d81dd063205063fa88108147028c019847f07124d2c25f90bb00e2077436693ed0fea202c0a082bd26824d3c8da8dbf060a547c3bc4141a3f20532051c0332696349c0518d27028246448684141929a0af2019c47f07120a6c15282af0066050485d83a91f7e37a42728fb48dbb153c7df8de909a23e7218cc31903aa3bda1d4ce951f7e3cfc6f48e5b1eae1b741d446e5863207547828eff1ba63ca452c86dd8d6a4a6a019c47f07ae0abc1db90bb00e207741c480330d57349c36e83059a4e1de45948305181500ce1eb82af054a0a6c09384bf04f61aac18c81d50fda3c147948e451dfe374c7968f211f961b9435a878b00651b76714906909ca4182366c31903aa3c8479484e31ba51aae14d82a5055e0f5c3c98d75024e12fc355831903aa3c847828f291c8a3cb477f8dd30d6a1e2c36e803380663532355c2af0fea1aac40485010d9a1bc404187dd0e5217123c9d3ed063207547908f051e52391477f8f2b2c8e374a23fc79307121c5423f91a68f2716441c487670f491e163d2880510351de667e8d110ad633ca1c4c33b06921a5a081c05d0712040a0e4c0f9039208fa15cc1bd036602220b0c2930c6a090411f840f021a1e6c15c81608edf164431c475786ba05ec96f474d8ace05323a0c3d923ad1cf621393168e631ae48f9472d89321502392d52510a60b62385c0f910cd1c161f68d668dff05540b8802a8dfb027c997436990f25aa410e862306d11bce0b388268db34c248c94689822a1a2236bc17b017a034c90946b981c6084c2848585103228a2344c775146d181e16289cf275254922a6c6070d1111262b59480866b107c2a6430598b2324419a820f19d657e41824379889202641bc467b84aa4bea32ac349013e579a038c0711a690f6e04f83da8a4b0384219822902ee259404f84538676052c164844d821e0092224d4030ee610440d881b70526022497644458e6e1cf21edc33b06f31dcc08981b1036e02240a543158c9e217a182cc9118b233142368ce685cb4244015823a80e301c468942658e32099416042cb8276051c910427385961cb2135d337030e1e8a038c0f100e209cc1358d44851b) (q (ReplayFast.packedGroup 6 0x123c01245d985aa50745b18649000e2f1c1f285d9192a1c043f086e50e51176616a847105aa50745b18649000e2f1c21e8c890e3e323cb4c85d905c11c7ea0e8b6329421c7c640875f8ade277a38fc6490cc21c7c33886730c1e159c63d85090e6302841e3471f88421c1e21e88708d0720e428044ad86b20b5400384ad031a1f64a05809f26ee068c5e38c7316c641fc442909110f2247c3419443132231ec64783b50e0214b2256c2d507ca001c5e38c73191210f4256852d0fc21b9464787070dff4d2c63546e587ca1c7c9f893ed0ebe265a256c0070e622f1c1ac8b6319121b940938c73087a27d433084ad11b623748488879138641fc11d86ff2cf91cc61ac82d5000e2f1c6398c89087a1e0464796990e6214b4357870718d51cc61ac82d50f025a640038bc718e610f414a818507ca1cc417047298e52323a1acc2d507ca001c3c4842f0b921ea40c687d9148e56241ac820512ea428a3d4c7890b92001c3d486e5178e1ffc639969911921f123ffcbc718e62aa45b1852d10e91ea63c488650b920b540038185292a2f1c6398aa9052a5a64640843d0ae248442ecc1a3035a17623c4c2d507ca1e2496687d921460ab4409478985aa0f940038bc70cc21ea4372878918e62aa460a8c8916c610f4a1187e110ee1f14848857104761d9ca7c8c808fc721d45b147898a5a1b943c48c148f53001c5e382d507ca10c40c287a9155231cc14a87e10f8a159c2b88c810cb61424a7a82308f8b10f490887c5034617623f0cc890c1e5a6463d87f513291f1621e9211035a4cd464747a98a5a322460a86450f1319846398aa9192a10f420f8a228e63068c3d04729887a0b840d6946718d51c1e0d686f3aa02563a372c6490c8a2d7235cc4272d5202e411080310de50fde2b783f685ab0b5463043858d72525216ac6e7000e0b5457a852d050231cc5e38c6b03ea0694300888510f21b945b18649084208840b187310fb20e14a2181d50e0e3bca372cbc718e60a0463586012122236c1de843d03ea4224a128c148a5b1ca463942d595ea001c16a852d02be2f1c140908918e610f43308c15112231aa16ac00705aa14b65e38c7313ca2d8a256cc73130e305216ac15f000e0b548fd8295178e14b425688190dc914b633096b50ce2247c8488c731dde176216ac15f0cb610c484492bf0e9e08bc1a682d51ece12b437287f5096e01bc9c743f7835a3b0214ac645191104e620f8645233d001e00383f718c1045e4869368800f001c87a8138800f0a5408b83f7000e272c655429587ee0a54559442d8c921f1214ac117000e0fdc9fd829511aa30645b38ca90c9215eca6c8948852b045c1fb8007228e32aa08bc1172bc204e61fb80071955045e1fb8ab307ee2c041fb80070a5a1ea422b83250cca02cc9fd811716e63094324860b0cbe144c1628139017e109c9b4872f10fa21ec43c886311522414490842d05b219bc2b3878919620a5428494af197914b61fb8ab307ee001c58087a90cca1f8432f860b0a591f8608b8a0319551ea6afa8caa8a5b2dcc9b28c24885b266c2ba857715611036216852c87ef115ca01840d07ee1ea2206c7a9081a1ea49fd834d282e250c22b961904991f162bd89488f5b1f5c17c47a988ae55c48e686332c5205640ae47a382be2c4a3cec575158d1e6e30193648f331f2467a403d807a082a3c9c6031a111dce301860919dd1b762d1953a8a5b196c881852d045d13de2bb866e852b05ac2d185c124f220a448c88ea847b15ec88a9368836f160c28486dd09ee4d5c095845f0f51044e65b957d184101c621a8070816b044ca018773080e06c40db82ed047a02d414a478b8b2e03949a247799976006458047658676053a3a5c0e50e8a59dc447473195ea05ac64446838d063202394c82519291c1e305861518ed1b96372860b0c22320a372caf10c062bca36ec7650a123a34129808d092e5692081c0b90205001e8db80068d3b02cc0018b1f15ba2cb4593856f0842209434e46ab8c1e2c82350c82516591a7632f84f28617107c8554161a15a1ee406d80cf02c1040e183830b048e040a2f4c64916e5170e627967c888b180cb5c42cf8c061b3209cc2c51471001e00382cf027211144328ab318c2197c21d839112de2dca222c007059e04e455982cf000e04e46308459234a20944c188dd10f23094313936919761c245b9413987ee04e21c8c8250c9210845114139904a04e41c88aa9182a2d8c2bd812326c50e4621d8825027258d423088e311f623744538879042a170c54f8a8504da11144e1807502c645b408e8a4307222b422e1c1390b86048e8b6812282730f9409c45c38af6209410a963509e65944b21818d07231f644af42cf94160e4400382cf07ef115c31985f703121c1a167c2cf07234fec66442cf8876001c22c83e527f60d34a9e80f7128633ac62e8755083e0b144b48d651ac23d7c7a480f9072104e692c81850f7204e44b4415bac6a590c89541238cbe0472003c15b14e217a40ad8af5160215ec41282cf10ca1724217865f07ee1b6c339892b000e239423183b70245064e3ec819322610fde2bd865f104a14241fb84f30ce610844958add11ca196ca4a944908c6058c5918d47076e53542e143f78c92191456e944916450b3e2bd88250cca0b3c00186db022e197c16184f2859f115c2bd88250cca) (ReplayFast.packedGroup 6 0x4fdc087855d0fda1224247c08d0f49104e27b8cf68797196c03380e30c2d0dc62bb86ce85374cd402840398072183c30a8ae282fb2ec43078bac80af19245a140518a8a001c02880571a8652840be94a10fea439c19293ed082610dc9e68c0f1a2a33ac1b88ba3053634f43308b2d072e0ef453743718d4a0a9e3308b2d072e0ef40d29419274e42440b188db292a0bd462e4057904a343ca50805702fb000c1f2809582fa4fb202bd4a1104a439c19293ed17da33442098437279a3424b368057170e0254589829b87ca05f63d693f0812b19843fa94a10c2206940b58763274e15d41db8cf729920be202bc825064a104c3fa93cd2cda342421b90e719a22fb402b87630d4a2c4a02bc57b0536032a028c0511a86014408e8545000e025460482a71a1e05f41f28057173d0a9e08e8d0f037650743dc80b70fc106ee0af8b2680af110c21084e9138611842b7857502c6236c02b8d1882fb057c56d8b1d02b715bc274409580a204742a280071812110c687809502b60f945cf8421138611840b188db2122515483f415b973e27945934095886247ec32d935d23e6038c0be80950b0a019c35882c9244a0a9c08784b514810256071865b042614242c280670a821a642d9853880a3151400381bb1a2a0144607815b06e2219400196510cc20f94931843b012a236c471909111f608ec83f86710ce603e40d18567149a54bcacd84bb04de02244e182c902c6123a1b8c0070a8a06ec0288d1502b6303c3309635295a1cc4b1a96510cc2000c1f2843b012a467c46d9091047641fc07c81a3149a566c13789c302c61e82137cb990c1e2e320adcc0f00061e042e4834d00061e042e4954510ae06141f286650fea173c1e5859f159633ac7ff88e72055015e05090911dde081a028c0070a8a06ec68a8c0f00a2015c43280eb04de10ec04a866111b6238c84888fb04761f1407c95a706e1015ea50805724c62644b2196350a12198421d80950946236c2b39091047641fc07c81a30ac2157c25d85f50cc258d4a568ad680af015c330843b072e056a04ac43b08c210845d14051800e0a6c04a80508a23191469e43979a7a184459640518b92551402841bb8a8a001c0dd85110b761b04b28806f0e62594400183e529421fd41e585f12b3659c43c48421216624d45cd8b790aea12143078ec120820e5c82a4789aca2128c2b7874f8aea347a398c5c9069a1eecadc46c18b76000c3c095450b92544403794dd094618ee2b78acc8b7716ec31d843b1686108423088e311f6000ca5085f12b361d3a31dc5bb00061cc4474959a8b77000c1f286650f0255140c285c9069a173c34b86650b3e2b2cb3890291db2409480486c10b762fda2e7c7f5086252842e694c90c6a18ec17c8231297653f2288d4a10b9e1e249318991012a590c28880eb10c9144603786610a2210ecb1a84a308c2159c2ba88db212208ec83f80f9034624448ce84bb158e17d606987f505f227dc912409587ca498c28482130862196c0c286a50c8208c42fa87eb012a081a3c4c5cf0cc2144402b87a910ca0a6cb2187891a4615d44ef8b9a8f1310ec3c486610d9a28d456e81a3034a0dfc5bc47a98876173c33085110f520144b219635094615d469147a98b6a01440ad87898c22183c58c405185360d3402845cf8b9e264493187f50d4a1cc41ac80eb2a2a238c47d874f97ea1aac601473186da1724a8a88dd10f258d45a182230d8b2edc05f8a8e8d4b498c218865b26ba061411880d70fd625ec4c745cf80ae173c432829b180610ec57389db1685173e02b951511ba238c43c88fb0b9e0a6cb1a8ae71686561460145cf80ae0d3402885cf0f52298c546958714e5173e33a8f652cc615fc3c4860f00710db63228c02837715140038bed03760db2232c4b10b1602848df436dac4a0db400183e524c6110c33094a10fea17c44018673123e424411c81a30ff217fc25d846501120b240bc848f804a026410344658fea0f94a50869708ca1db417c89970e32203a232c7f507ca5284411840f080e1044a4e899701061b14407436dac4a08ba0ddc0070a8a2fb40dd846486b31614247426f8fb2169c32b85cf090615220ddc58529421fd402b966d06da0f941e585f10d4a3422075d4a107ca498c02b8585085e06ec3b8876d05f2265c4f3826f298e03ac1ac41bb81ca0b242848585146e4d442ae8025097206ea352ccf719a215d43078ec120ca0e5c822436d8e62015e3fa94a10fb2169c02b93cd124e0c9c1b686a501051cc6221966d1626342430882e12d6a068c1bf8cd0853710c414d4465800e15145f685c9069a358c9e6966d045f2b04037c57b108901463fa80290a125284218865b08ca1d3c11782a700a212ec7b186e3095e23c448b87e50f623dbc3eb82f900de4cf22f8c5cd0b1618ec39845118886569c41580f90eaa08ec44490911166236c2f844938b4e12c42c580a109f6124c4fc85110216157a247c4b10142569c27d810f0216123a401c56f155d1ffe2c2931c8fc3315c4a58d328f8b499469e47a98af62fac5da8c01168219148434789976226c459e4729883e52b238fc1ad242117660d18163076e1e822a2c2d518c113de30784f685ab1b9c16a453f8fee4cfa256c1a3283d0d661f287f50bfe203c9ad89f70a8a14fcab48e2c85ab0b541ac84ad18e6176423a852c891f)))) (q (q (ReplayFast.packedGroup 6 0x1cbc05b851d22462ff21e7c6e706ca438416a838706ae014432f80070ce224ac47289cf17d90e1e1ab836521c2001c5db43578f5a0d5ca7183650f5a0d5c87083e500a2176c1e785cf079e16641fb87ad06ae06141f290e1070e0d94028860305aa110c3d683e50cbe1e4c20f89cf10a652b446d8acf212214fca278ab6879f16641fb83ce8b3316641b290e100a2180c3d68357030a0f9462983878fb24b3490b946d280245ec380838704d216a4207918505f252740a288228b330d943d68357030a438416a844307ca54ac17081a30f422a7a1fbc7ad228e0d5e3d683e506ae590cb28818d0fb2510c744819486af0d9487082d508861eb4028865f06ae223c1fb86030b321f845cd885f034608e484888db139e2e1a3f0c36521c2014416a84430f5a0f9432f85db0fc21c0404f885f034608e484888db123e273c43386728fc3110cb4b96a5139e270c05088db02c64244a8682068b330d94870805107ee180c304888f06ae197c16a87ad0b321f8438085408fc32dfc5409635295916663d6886b15a2063433b8ac687ef223c1ab83cf86ca438416a844300a2197c2ed82e10ce2068c495837f11ca273c3f0435786ca438416a84430f5a014432f85db06ae0dfc3fb81a305c208e4304909111b60f3c1fb963508c10fde1f2884910e630c21e7d06b08520f3c14f912886af0d9487082d50f5a01441ab8701104e0fda1abc36521c20b5422180510cbe176c3d6888f07ee1824413818d0fb20d5cb1a94ad111a217c0d1859886af0d5ca218c3087ef110c1fb488fa6421eb2446c677152d21ee28485a51b3a595a436c9cf27520c2a435c95d298921a642c8a8f05c6303a433c5671a2a185c20193c51a01217e04f93768fc31f8442dcd0f035a33423f0c661123e424483f87e10471037e06f8b7890b324ac47295ab10af10e45f04853883e288c56843f785c206b461743579872309c61983f7186d0b36a278cd0851f11541f281850862084c1ab828f2b1254641664849986a180c61b48398ade447a062c8750c9210f433095ab1386236c46e909110f241fc11d96a900b6055406280b902ea041442c8868901f1c4440746d381421b4a0c0c181186d20ae38c93f88da712c4369447b8e360284258847a905333ec3018cf8904f180c629481da666047240cc64916a91fee52b947f175d1fe60d68a3c8fc3110466847d78c8a290c2d1920c81bf2ae406f9363185d1f162bd8ec08f1319145914333811a0cca1d6c3ad0d421e2432f86db165a2b9c5758b13163e107c21e856f11311e762bd879c8f5b0d9487080928f531fdc4bf4789875a000c59347818b2a44723b1cb9f289e2de2398c5090ff51cb69e6811c822f045c51746fba5ca2482166c7d30599178e7188dd10bc6387a374c6e90df51b76213864904411b0682a85e31e351a9632286ce8587180c58d42a78c922b72140c6570a12043c08580d30e5a009200fc01f1ba1024e373809281bf33ac2bd8ab8812701442a2800701be0a9c161843b15ce0a04582944f035a221443c86a50fb21b0457592bf15ba024c84046c18fb20a04582944f2122236c17a83b72b651a962ed96690de62c8a34ec00715cd0feea338b0485872c4c153c0070a8a014406f82a7058601440d3860b0bb6001c14083fa8587176c14081d517c206a41de83e31dd90a9e0fa8bed054e4afc0e382c30e8a182c22181a72422159c3ec944b19ee0dc496c8ac0858707d495f84432812221443c85db18762e1c9b4848915810a9e5f684431a1254049b640df80a2151400382a701be1a8458982c30d3a2b9a160c72105811a7621d865f0d4a18243608add1632192443a87d90d3a29c407287ca8d83176cb3446a58d9a2b72161cb13257e2b9c59685db2cd22c8c3228a35034606b435240df85861a640d3860b0bb6037a161c60b075a1b0416186dd16b22794b50964321222e8c48f940705c6159c2ba8a850a120654072911c8dbb182c32f843b0d9a2d0a360c2c3038e311a161d08907590a9e028865f0a8a001c15382c30d422c4c21d963508c2236c8488ae7289e08e40d186a586fe2c12161c2a70bb6182c16186990886069ca04909111b61a944128c5d05ea0ef4358d34b19d51a9634c81c72422159c9a581d51c39185e67b85751a290b0e161864900ae071c5aa84431a065a82161cb590c2d0a9e15382c30d431a8458942c38d4a110c58982c3257e2c8a161c65f0c8a180c161912a854f1a942218431075a4afc358934b0d8220941538cea8d83069c1d685db03aa1b041a68eea8d83069c30584432cda4844a0488851206196c8f980e302c6159cb368d090dba44da358c4432812424448f88db16b2290cb3689cf18a51a9657386990c2e4afc1b64699981e20945f646178a2a24ac472951517d917d643c89af0f41014637380508be321e403a45bb8aea2e3a2a4d2ed12f5023e93181850f72033c06d82ed12f6023c1004541950a01bc5d144b98a12160c09593dd097202349f0423d981e2a3c5db823d168512ee50180508537161428486570a920c4c9e684950906043c069913880a3151402884bb0536047468785410b7617c423a963518ae0b145cf867b092117c62dd87b9215a1644264876724420b2c4dc89368b9f502c7f996a48b770064593454189760a6c69944bb80a20a6c08e84898b2e142400e8767234e) (ReplayFast.packedGroup 6 0x1084324843d0cc221bc1708671076e068c2fa892082330074b328119169e09bc3078603169611ec5a8426f80ae2d1c20e843d0cc226f433883b912562394382415b87721fe208cc66d003a177c20f9665233e128c08c815b0cf621b428e860682b72c2ca878b768233083c6c1846c8213040c33081192cca09bc1d2810902b6312462895c510ee21e4848892120fe290c41b81a318aa2934620415b8736056c622410982060464b32826f074a10f41e483f71a5a55f4a168c870772042466f43f7acca09bc1cd83a487930e9421e89871366236c4ef89c3212215d40b1817320fe345c0d180a1040e2934695944f07aa33621d2c4210cc2015c1d28c1d18461264a1843a58cc2015c2ec86710ce633244c389b30aea236c65a8cad2122180c83f8a55196d09beb328399083a09bc5a682df16a509beb328399023e19841d286730ace0f245cc826f0c0616ac5ce43c9acca198433989872862236c5858a4f21223bbc526439980ae2dc45b583c9168d0466081811907320fdc1cd8c5287ef040c08c84210c92261c46e89df10f2159c37e8222873710f44ea439987ee015c1cc8c1f0c06183c61095a718350e661fb86490cc2015c2ec86730ace32fc09381dd0c06183c3cd860f0c061084324843d0cc2083c4c3876b11b6237447088e513860b1484888af10f221042de816702e216dc83f823b00b604044888755060e091c35c883b073609e41cc87b3106a205c34987350c0e1ad43c6479b9962569c660476b8842192421e8661130e236c46e89c3212221e40b3817120fe08ec111802b13fe569c50245d98842192424cc91f124224ac848887911ca41fc11085d926f50fde2108649087a198443782e10ce20edc0d1892110f2487c110411982062e6c08c86030c1e2e3cad38b9e874b10f449588e52b55046601a84990231040e01a810305e209441fb8c030c060e921fbc24d07ee504c60183a5ab8a21e487088dd178e273c99a8bb28207040c1d2876b006a2edc5fe89b3181d1dae01a8b3d0c06183c59f8b390b1616ae3fa89a489cf2f4c5d38bcd13662cca1d2c103006a16ac2734103803a049c01a83a50f42107434485850ed6083448887550f362ec45df89cf058a10ec46d88dd138622bc1b4816f02ca040a3b5cb3d0c06183c3b547a180ae2f3c301860f17a2569c5e543a5806a093434482f1074a504c33a879b18022ffc2ba95a717e11e6e0b989c30f2710ec5e3476b9672569c59f47098876275236ed5c5183118c6a1a86dd19f205cc65142db8e6e240c47b82da88932cdc5d58be510722faa16dc449090a18b431882db0b7d1c163828b63139e519c5a44705a5fa2de233bc057184919b602b8b7287ef24841fb8879142516ae17883a5079e19d229fc9cf177a26cc5e244e780ae2f4c08c8ba713662f3224cd643023d0fde490892b10f22394ae28999139e2f6c3b58bbe874b2484495887911ca57144cc8bdb1762273c0848bbe85e300d45a14251806a093602b8bd482734bec38e82f0823f10748cf411980ae2db45a38139166500d62d493fb049a46dc01a8251159625a408f8119017a19da128d1b704860d348cc8f64849b00d4055c2151d1a115c1288457015609321c9ce8b03f90c5e32b86410a1a0e920c5c4e70ce503be43c89a68157062c24c85d4807b0ee4382846c806b00d48b690a10e1202ac01e811d0cbe5444afa93fb18a634246708d3d0872214a055c243000e191401a8709214245b4afa803d023a197c30180ef27f602ac0918c3b1a02345421180c30cd9048e02b91a3072502ae3228c6b182a31cc0558c9481df00d48b6803d023a180cafa82430e124fec1a686970f7640c2055c4230f3500f605a8035a36e048c01a824307ee115c01e8c3521420fac463403da36e00d4121800707ee0c5c22b853f017e0dbc2d583eb0482425c73080ab01de0c2401e45aba7f6341a29fc03517350c5e54d8a81157a108c10690a1156e360c1a8831687ef45b41218007083a00d48db811d0cbe0fdc54d8b4f1826192421d8a2327f631421fbc65f07ee14fc324836f210e4fec643453f800e10745ae843b27f62e64b218a2287ef197c1368aa708764fec4298ace806b45b422b91b7006a14fc08e865f1486247c490890710f257141fb87928a7f115c8db85ab048204740d1853f148516ae5c38035806a19148db811d0cbe180c521892110f216acae2842126ca001c02b94b12822305c611879b8872288a2d5d1b7023a290c49588e50b56001c20e898316c516ae8db811d148624ac47285ab133252c45bc45aba36e0474521892b11ca015c5a395ab087252c45b2403588ae46dc02b8ad31486247c490890710f216ac01a83f78482068c1fb45aba36e2b4c521892b11ca248443c879b000e57142d5479ba36e2b4c521892b11ca248443c8057150a5714548879b29622aaa3cdc4392b551e4e02b811d155a1e6c60c45ab94ea273c53b4317a1422adc4b480f925aa03dc18b87552c3a2a9a2d4c24311a916665d1857b150914fe48f890707ef27c49da43cf981e15bc5fe435586aa2b9a1c3c3e51fe50d5e1408910842f085c2d5895480af0e1c1ab836521c2001c3d6962724b2015a1c3c35706ca43840288007079e180c601836521c2014437382d5070e0d5c32f80070f5a06343ec92cd2d2209545f6843b083e2264303886d0ace)) (q (ReplayFast.packedGroup 6 0x4204381913e817b00d454740b990ee571456840a986a255cca2740858ece488492683a90e2a4dd43d2402f8e3611fc8c892fa80131dbc004402b834628f2004c0091a2a02a40158009010a00ba054c009187600ac3308009020600bc32484270b0a2444054834b016e088c43c89210c2e19ca054c0a109161cc49ce8a16810b30ec33084031a01016e61c943519fd00be0048b86805700d45f680098056317408180a902ce00240158ba3087a016c0178105010a55f44e78d31018e236a042cc7f191a50b472183b918d100be210843d0cc2083c09380570c123254abe89cf13be270c65c8a3f11b623742be816f21220da447f907f047602e4017405b8842083c02b805b0b0a0c4c4888c8d1982273c46e8369016e0d2a02dc05719920fc42c285090abe15843b881f30c12176c66a969d0df20f643fb83b08057059c05481030056016c04280bc818f51ec45240bd8ebe312a042c085018a031c62b80a10b2a122c27d85a72b7e02f425b817b04320c5a063c29b187d03162ba84e8810b18242c2891103e6310a02dc1030152059c015843d1366261c4ef89c311b615d40b1909100b641fc0d185cb1a3d016e324898711ba21e4b3e80b711b6424421e89c302c6277c2ba85672b92016c14d8d2480b7058cae4944f19ae0d2c893402b887a198402b802b168e107408984612862236c5a6829b21222d44a27934b169100ae330898711c623eca188b97130e236c848907f034600ac4528b9e8057261c46d90910c12513c5bc845120fe068c1ec87f7075e2e3c20a80a1091616542d284fb096a1b5a004c167087a19840548103024e015c17e800900b600ac21080851846276462480c518aa390c61683b9133228f44f688db0356031c17240c580ae308c30483f118822b846164085810a04140628421087a19841dc8a3d285a068c4528d30820b192433080571972176466086730ad2124c658408580ae182404283f1018b518c6754085997232c4a1a887721222b84a278c9c80b70024054810300b614f46a1405b8c1234a4050848b0b2a4342015cba30013059c08185b503ba1a240ba864900560024a31933323e2315c3ef95df185d00263308057183a15bca18957b123e2484495909110f22394004907e8057108432482fd087a1984107812703ba03144d9898713be270c46d88dd0aea05bc0b2909110f2229c83f823b2cfa016c05c802b020a0924122824b14662174a9280a1109a1df404287751a9505d6330805702ea2d345a38113286105d6330898711c623eca188b96817b028424585952b7e13ec25b80bc82cf040c01a8167181e00d40ca8175176e26cc5fe417580ae00d4273841d02ea2cbc59d8b310ade13cc314862b0cbe11b459f8e431669065601a82f10b0a2edc3248911069602dcb3e887911ba111a0b3c035181e1a2417881011366047e01a8bfc820300d45db40a9820602a408081672ca2047a0b3c03505e2059c5da8947217e2fea0b3c057006a139c20e8167175e2e942b7843b140d059e01a82f10a7e26cc0b341018152040cb288101023f09bc08f8398820300d402b84e705e204045da8bfb286a21e446e89211332504c5ef8e43180d05d632486471675040601a8bb705e200d44d9810102cf238c47d94130cea2fe42498a50820356ac4e88a488153040c09381dd00ae195c3448167041e198421e81750152188c3248b6113522d4c5b882c508da107cad58ceb11b6237484888cd114e41fc11d835300b60404392825706ce192c04f83d51bb902a6081816702ea1984338811f015105d62da8175039e044c33a85750ace24440ca81f38142122c39888b90a05073e2da81750c9219b20bac66103ba4d6451a8671124224ac43c88e5130e047c00441678d12040c01a824d083a059c495815511ca260c5d24167806a0bc4a0983131811055601a892b11ca111a089c41d0e0d02a602b85d916e1002602d80571592275c840967d006205540ba80a90011040e0818d0902ce040c0898603035f4cd468741678206342408181190cc206bc0e74119806a2fb2089c103006a059c0f982250cc2044c5bf8d07186a100c67c4113806a040c0b381f3044a198402b8113023221e44908d1528623402112cb3717562fac5f28481177507ce08180351a1207cc3078603044a0e6c33081af00ae0e9443c89210ce6343cad38616874b04bcae295a719490e6e5f195a717d108965bd95a7170107ce0d78bed1a1219840e7c671124221e402b8b872b8a32aa0b3c103006a1a240b381f317ce2dfc6838c35039e33e20f9c1af00ae180c5c3811910fa21e447c892102e207cc9998d0c83e71984a189333105105c65d58beb17ca03240f941678d12040c0d7803500ae11243308671124221e40b38b7f0c6230d20b3c103035e00d434484490cc219c4490887900ae2e1c08cc6310db9044e0818b8682130894a60873c8207040c0848119022619dc1cd93352696469c62689e91851044e08c8113073600748708167191255f49a58cd882cf10f41dc942d1a5d044e08c805702ce32fc137860300ae05c42a29335022505c602b83a482cf046402b8cbf0a261ddc21e8661024e09bc30783c9139e0b1446d89df138615f484888af02ce05c448088ff20fe08ec49f805b02020f0c12386910d1a1d6418343c980ae09bc3018545074b1da4a4f8cc284df) (q (ReplayFast.packedGroup 6 0x16c01a811d003a0194560956d27c653fa00ec65b042600744aa40978012084c09593cd006a002402d806b02562b04063865b042614244aa85ad02421254258857f078e039c06b8096824359b409c86610826048209ccbeb17ce1aac5f1412b818e01ac02d80090cb6047432f8a43158255b4090821719ee14240c3884328861cc42bf87eb0faa433425a855c824359b486b8d06820325543b385ad21c212e2063c91f212201ac01a8101018e4ccc17d8bec8203247c848806b00b600d408e865f018e2fb4b4f944f18e6518c66840c780d6016c560406b8256015c8d1812100d610f4004805b0202236c84880c68203015c080412b80d610f402b892b11ca04068d1846080d701ac08041298aee560408e412180d6016c54f40bda8c63252035c0bd083e016c004806b130e236c471909111f6031e330907f034652b410980c7030e229408e944f1d1a43846358479092e1f542ea40c78cc252b4063811d26660494644829509ee31ea063d44f14863384a318c8880d702f402b800900b62acc035811d0fea4cd44c3812111b6031c4f04121887a198420f898715ae236c84884a30476159c3ce80f9134901ce0ad8ab880d704840c3865b130e236c848806320fe2ae40d183d902ce1fdc228820707620ebc03580728243107c4f08ad101e7180c8cf40bd8a12016c004865b006a02f42c190e129ea469c9f092250e76051205ec0f3017a016c0048213006a04ac0948121023904ae32d85670af615dc6008bf3030e085c095412981e6002432d80351806061c10b81290c122fd42bf812b8e62510c42195bb0fd61db425a907a825300d402d867510d2518c0aa4121a79a300a079c05b0012196c10980350b6a03cc4aa9335003b438400e96230cfe469a079c0bd00b6002401a8121023a4ccc1a6812517ea15dc30780f2824b084c32d89550b5a142424a87f50f9a507a079c0350cea409407988588243191432f8a430c0621640919463178d02f602d80bc813711543fb94f280e71fac204823080b70024011d3e70816458c0bb95d301c6506c2c292ed0632025c1e54009801203e4011809b00b601cc0b8866129fe10dc11d8885187621e4a1a8d0080e7016c04d8023001200d428485830252048432b8767025601cc87095ad024a23b491282190e760a5c8d3412180ae438400696232b5a32ac0cf81208253044c02d41219cc23b4c0b9813880b7026c011800901f200d40908129022a08943308175088608ec442887900b6002401a8023013604840948115044a198407c817508861924516856f1a0105d66368c11080631c2090c0231a2a026c011800901f2048461d842d1581048601a80090046026c0908657042e05ba0b8c03500462fb2090c05717da30ec07c842d0242045456041218cc232ac68495c510ee31cc848812082df16141404139957a02fc61a41378a8a5714637411ba24e0fb4b3341198c8e029a05cc6550636041204dcb870047026c08c81370cc2002407c843d0476424446d913f076e221443c908102c6247c43a802300ae2a444cc8a93277204e4446409b826e008c08c8661001203e421e823b2122236c89f83b7110a21e48408163041621d402b89cf156602e44cc809b15722aa40b3811a826f00d45db8023006a438408c8649026e05bc46e88790d8a59f20b7d5ab139e10e4a338bb882730ed408e4137826e2a3a011c119001203e409c8661087a08ec84888db004504e60808035023204e40048115178e55f45fe416783661d5a09cc119001200d402b811502722e9c5d2843b138605cc2c28bb10cae085c140413984a204543248035088e2374471887911f659f4ae280b718060a6c4218c09076a2fd208cc00901f2015c1788661087a08ec84888db159210742304113a66a1222082c34902724d12004c03500ae002408281130c9204640b38bab152a30cc60c86610ae2062a0b3c03500120414089811901ea2fb43308ac1017e4d8c71d89c1014a58c2094c05702522eac54a8c33183230e433089b5134d04a6094866102ce28549b141679576100c55f41298c9205c454488fd11024d5208cc01d0226192408280350012015c08c8bab152a306461c86610af601bc3398c11123e248484888792b8a30d43939463030104660898105001204643308ac106de345208cc1050231044e5c38105822600d4004810510ea04a43fd80f51cc104a608281130012007443a803500ae04dc5da8ba70af6059c32f811d0e4e569c5d8817d0251059e43a8bb50af61084324839109e610e45d29463175104de43a8649017e4d5443f932310fa10e41db8863181e0dbc2bd865f026e047403d820903822f82089c1050c92002402b81130cc2059c0ba816f15322a4408186730ace29b43b394ef15a60fc48938a9282eb059c0898661020a00240b78a99153a040ca18416f82ce002408981050c9210f421090bf08c217c446e4167803a0024082811313be159c4888775143d044e01a8009151d041601a8009022603d4082816702de2d3432380a721c22d120b7c661083e52b4aa790e116b5059e3fd8e608227015c08282f1003a044c5a98b470af6107440c84a28227198420f8987295a236c84881130c8a2e6c5b1872728c61d8a089c661083e52b400e843d0946288c2b38b610eea2442082c0091509040e48f89211256424443c88e520fe) (ReplayFast.packedGroup 6 0x8e411d81a301f22e3c4218a4d01b507ce330841d03b704045b141cf80120cac0e785670ade04542dd80a1029e03945cb41cf8cc255ec33980f9125623944cc8e6316f106d600483db168500765d1801d039e191c2b78b73036605c40da41cf96e600740d9817100a2002421780d1037a073c32196432ca24b9c0ba818d148e4b642c287bd02de17dc90183011221073e0da8575039d06f61bf81bd057205e42eb41cf887a2e5c5c78b7901ca210c0d680db05c106d621e86610ce6247c8488239141e1d8a0d9d2f300110076004801d168506ae004896501c210cc1148177013e114c0044195887a116a0c5c427092106062b984ee82fb1a84595409b87ae026a032d41b00c905ee2cb874a82eb195c10b41718bb612ea0b3c10f0ffd01560ee805482bf07740fa41598db603c20aac54518bd04e60ee87ac81270d94049405186ca014208fc36505a904460ee815e8033144c00c40d181a20b22059c1dd0165040641284f281bf085434d4037904a288a01ac037069d00760888006801300241f58739003900be9a283090c7100ae28486570b0a0a9200ec02b18a600bc06f802b001219dc00e8a03023a180c08f8b54803b00ac06f867700120fac01a80571406112c235841b02720074080413980562d5208fc425020100ae00491470055037e06f8035180500ae06f802b001200d45688c03291619845cd936906de21dc84894a321c2321a080c64502e6031a06fc0df001200ac30180f39406047206fc02f01be4c7c00440df8012280c0158035023a197c11e8a43123e4244a27934b01bd039e33096af2b890076b2196a501b6028433083eb003a45441048163034606cc0cf8045044221dc43c9091124208dc33980f90e99036e5cd8603173d033e0808cc2818f198437d8670810f0fac104406b8cbe3022017d147001100ae95a8008803b0fac8a880a126e208240ac81da801300ac61d8009005e191c015803517da2b043308571014e19cc639891f21220fb400e8cd1289e207200ec6610c8e2b042b88673124a21044318921114e029c639828505ba4bf468a400980560074004808700ca3424043806b005611ec67b860f1f79021e004802b010e16d4035802f0c8e00ac01a805717da32ac68796971486247c848944f19a20f640638483090a33dc050871b08fd031e52189211206168c02b87d70b820dcc1bb895a812f197c3308be8810f016c684406b801200bc015801d0d2e01ac0328b0d1f6a3424307846519ed01ae004805b003a1a5c015802f161a5a5c7da405b830e0baa017c02b003a3402015c02b00d6198402d801d00ae468c62586470cee00bc08e8097010e19cc2b88a6d14022a4a04bc647087a19841dc8999147a236c47181a3212223ec11d867301f2159cae08a6c805f016c035802b00ae468c00e8c4b0cee00bc323866102b6021c52186730ae22a4c18f8a9a810f015c8d1870700d500be21e866110e2191ca1886730ae22a72015c06b0cc2016c0158087012e031c05087410142015c0178c5d185e0cb4a1840c7810e01ac02d8c430c8e19842b480ce812f015c02d8c248057015c8d1800900d6198402d80970056031c62b402b8142061c8a88203076e00aa063c057234601ac330805b010e19dc0ad80970142191c21e8c2f07b208240d1882705c1025e02d806b010e310c02b91a30c8e15a4251408780b60074625406b806a2edc02dc06b012e10f433080870c8e016c06388db11c6424447d907f047619cc0d180f91cb229aa063c0c7012e021c035805b01e62be44e78999130a543c55040c7812e021c035805715f22aca04bc08700d6016c01a933501cd021e035805b0012015c04b80c70cc2107c04f83ed017225e48eb81a3037e41fc51e82ed21220ee404388db139e31aa063c647083e0b7c3308cc9018e033e339891f21223bbc05c40c78ace15a43698cb2812f025c05cc09f2c19025e02b803500b600245ea81b5037e0bb499b8c03012e11945fa409780d6016c01a81c1012e20dc314862b01722f8421c835126662f1c52583a081730ee45f04097806a24ac4728be108720ee41d0406b8012016c0358035003a2ff44c388db212241fc0d184aa80d70074a88803500b62ff469787f5083e261c46d919f2122183c83f84ad1a3d01960c3889723ba012406789f312f6172a02dc009018e061c00e805700ca025c323805b023a08b48ee806b0816036c66180b9023d016e032809715f2198400480c7083e015c02d80f302570c7c039405b8c8e107c16f805b045a101ca7f8ceb0243018c664407380e62aca079caf90c8e107c16f8ad6812f007469980650012031c00e805701e6025c20f8661190252b4566409780b6025a079c065003a015ca3180979976018c66e4065806a302400e80352c4e107c32f809721c201945478bc70ae213ca032c0350012031c32f801d00b608b420394ff2c4e216403240e7981e189c54740b9866e0c8c84c80b8818f031c02b80f301ce4384661811f9b06083c647846d1179039e3238057023e43840738d83041e3224236934b19c1047e323843d0cc2107c89581018c0632fa079c0c7003a34cc00e95111a5e039e20f80f2818f00d460480351806180c7de4097803a047a035c41f1a660b7c6a14065879e19ca02dc3d904d5007602d80090cb6084c01a80970202002404b80c700d6))))) (q (q (q (ReplayFast.packedGroup 6 0x2265f68b4317fa2edc4258be080e3001c044802b86ca01c2011c1bb016a038c011806b0055047e1a5817506ad008e01181bb016a434c350860b21c2024c32f85db023e1a640d38161104a3424655934b04ea33420b0cd3d199205b468a93d71991047e8e6953d22c63a148be40b58376008c02d844b068a437202dc39f00321a82011c023228e06ec87085db073e191c02d87b9257e0584357941d070e047c1f296710d32110c05a882519d6173c69481ad0ad2484205ac697073e342461d81b119ee2c34242904f028e403a02dc05b037607d44128cc9269602d467580630d3107d60dd82231a12180c11280e1086625940fa85c6844b0e7c34b8c3b161a3ed2111c1bb073e191c87085db236e1a641118825128e5a94694856924224d2c0d68cea844706ec8db869921c232ac9a58cf70446149461d4223873e2c3468487730362083c32385db090a31cc68a885b19a20b1422182db116224244a28e4f276a1f7c40d8755060e1e3c1ca84d1013e0fb430e41f583ea08a20ddc113037508665828063160106f666b8063196506ee87081bb012646dc0af8ae7037a085e3bc8767224e018c58241bd837618fc0af8b1282f702842cd871b0a0244a40bd41bba1c24d2c0bd84c8836724ac47289e308762d8a083c113020b4acc0758111162603ac3d681111602041c330841d01d604140ad8111160a518c08880eb03661eb458041b3836603ac088810715ea2c7c330841d0222056409b8b2c836703ac0018111164e03ac3d68111160203ac08881070cc210740ad83fa835703ac58941378ade0402097c41d02022cb2083d1b701d60d52082c0030375040e0b182ea81d7003c0e78008801f0024979800e80630394029401d9a0e180c686400f803a00c408180eb0142041c004810501a2003c2c280e50c9231ccb4b844326fa03e43b240eb801204140838103006200743c580d10cc219246398d0919ee185c22185310c1e32ac90880eb037a216a083c00900d6041608180310cc200743248009020a04dc28f8465020e19c441494310355041e0048105026e00c4081810708ca04ba083c58b01420f6408341ab9a0e290c68641078676041a09bc105020600c4330801d0c92124c0d5812d025e0434339412f923e4244b1f410d85163402082c1030062198400e864904360024082810d0bb6014428f81b10ce6248443c812f1a1214c4655410d82060024086851f0361043600e80310cc2040c082810d21221924339892110f204dc221823910b6041400480d1020600c4330801d1a1233dc29881bd19550436324891f021a20a433841b1900633fc2b48cf4820b040c018801d0c9206c440181051c86334423e88a4820b007401881030362200c33086490ce6247c848959b1a1e0b341ec8031003a040c6398d0f195633dc2218609084a027c08241b1820606ac68a410d8c92247c3d78672820706cc0814025a4c60092081c00901a200c408181b1021a003c00e80a1043210f410b860300a22754661400f801e0d6210bc0a1087a007421089c308c211940b188db1a72424483f944f03460af4670410d836200c400e810d087a108432480c5233e270c69196a502e605c4659410d83620024081878b01ca00c400e84210c9200246948d3d0c1e043406341b1801201ac081c01d0062040c0d582170362028410c82231a5e180c2328d328447007408181ab0362028410c856f1a7a11943018d42843310f421086610c9226f41db8104842f00c40d58103087a007421081b10926085c10c89c308c2058c46d909120fe068c2d283e519750866699812d07e2337210bc031020606ac0d880090ade085c2388cc8842f15bc249801d1a860fc40968cea83fb0cec390935310220a442d241b194221d3c69b41659a7a05cc664410d82c634f40b985d71991041e13282c121a2098c25241038cc2007432481030ce502ee0bc915080d703942c2865725b205d4912873f02de0514488877105f20e2420b830c8063002419d803080a702842ca848b0f961e042a182f30fa2014a018c1b300120de45f6800906f2007401880bb003a2f1c601806b08760b3c02840bb8cbe0144035cbc718061c245ea4031803a002401880e51ac60de442193cd021a01ac5e38bf5181e15d4083403180120de45f6801d00120de401881ab178e0f3c601843b020e197c4e1805102e62f52018c01d00120de406881dd024e06ac5e38bfd079e273421d81070cbe270c18a8051181200c405d8bd51c8622940b28be1034625ec1dc8b93013209dc32583ed1bf106ae28f800882f7437c32a4107884219240808c0e8037006c08341058c92031c2f682e0801f003c0d5401d801200741a18105013e5382086c74525b205ea083c3e102f22912044c34303fa25a48e6810d020e1d0c0d88293011209c2082c01d001219942c880d10686027c23a86550fe60fb413285271d0618e40828d63004a0aec12991f90ab219743f887b706c107d60bb81f381a2113200ec009003a073e19f92d4836b161474141ab8b5e27e200ec1ab170e00745d1412d87b21fdc893876d0ee20a64927880e803b007420e8009036a10f40e786432c865944072846111b6161414d92d92122489439f8763025a45a413f41cf8cc210740e781f316c604042b78b9683e7073c21e8661083a002407281f30aea11848cf88db2122) (ReplayFast.packedGroup 6 0x197c01580b50af603ec059860b01fa2de45b18351087e06a41dd95e30062230c5cd890b291e099a07dcb0515ea2b7407d8aea8057008c5428a7100562ae206dc5a9011357848708a030112451c06d81d5004604741f4810d17c22b9c0d483bb0c163c62086c089021a280c8a380db0046047432f883107821d543ef811b028231ac3548af48283528c07f84430db1046e61786a915d5036e3b08089abc2438404440b597462cb40158cea8113008c05a8a03023a04340a0857b269607540448add16862de40d383bb07d23bb2044c08901fa2bd44358aea816b438408681430af6008c501811d0cbe4d2c05a8b43176e045c3c19694816b15ec50187832c860f043ef811b16c6036c22180b48237046c644886b18a5050e87081418046280c08e810d00ca31746078ba310d6325200cd089159a0064538410da1c204348a380230243280c5698a8f155229c422181a72812221c9a588bf07822ae43ef95e2821b4384086411b8cbe1114ae2410d804609b45018ad3151e2a1455492a514e24d2c3c18ab927822b42054c20f015103f6305865f12e503ee21f8351084a08349b480bf058a21dc43e92bb115e22a43178815102e464c18382d901f203ec07e824704f208fc12c81a302ad040ea5180ff08862224459955923250196a45806481c3180c0814065a7f60384032934b234e4cd43ef809701ce008c99a811d00ca469c1c687ed27ee4d2c3b380e115ce2f5c0af83f3077602342c187851dd9039e58986a919a10386011806506ca1d9c9a591a727ee4cd43ef87ed023a1c7404280e102be0862070cae70d662f82032d0e100c902162c1848e80cb0fb438e814127f60d94011811d00ca53fc9a591a7021a10dc3ef93e30c1203845e38c63154602140d6857724210386011811d0c122fb404283711581021630f885b105d0196011811d07da0d949a591a727ee1e9c3ef87ed021a0194304808517e90196070811b01ce03841b281bd2bbe15dc1b880651326190c0469470823710745f08bb70772034c1628d951b264aec46d410d8f4e1d9c38e80a50b12565486891910235039e011803d2bbe2a3a070cbc72bbe31aa069c41d2b8501965f0803d0d9e191c66e403d9572008e959803d00460434999806500a2028e66488251955019601e8023021a4e5434c8661064a101c873818b0fea028c412806501a61a848728275110a039c69e40d380ca00f4011810d01462094192840721ce062c39393e71a7a05ec1bd87c107da4fc2032c03d0046043499980a3104a32549ca90e703161a6433093ed0fea016c1cf84651a5215a4032817b0a6234f445292230346153c6b7839c80cb00f405188250046043402d93950d324ccc64a84651a52083c873818b00ca038469e81970c1e35cc23640a3807a008c08693950d321984192840721ce062c3fa80a301a61a848728275110a3424073c879114a0c9c2d890f923e605ea069c0a3007a008c0868325086e101c9ca869927da1fd43938d0927ce05ec07381a313ee17f42d685af05f216140b380d32449028e01e8023021a4ccc639939521ce062c1a886990cc2083c192843727da1fd402d80a302f6155423281b119ee14c468485a7114a488c36381a30a9e156c11c8d6f1ea23a3c44582ff0809028e01e8023021a016c192841107da02e41758979037e060c22e80a281c30c9420887f5255e03844b2854913ed043610f8d0e807b438499a803d00462c9c00c810c807b00f40118051266a330a086c1131a6500f69fd8023021a4cd46048c8f0a3e22f462b820f0079043601181ae8207110438f40a188aa485c96683110da2096a044cae700562f82038cd092d2e40d2018d0d52769008e8708022805719240154023a566008a015c60b0111008e038802302f6192401580930d42182c0298825192a332404492a5006233aa029c60b0c9231cc6558089254a3344018d53d0d3100ae9a5802b00e2008c0bd91b70d32062ca27888510f2014c3048031104a4204694816301420fb40fe403180a618243358071236e1a640c5944f110e20fc44288f7035a00ac011817b0c92197c2ed969719ee0284018839f27ee162c0a182730eda41ec397881b094e1f7c2f7862d0a42120c868405380e246dc34c818b289e221c41f888510f206b4220802b004605ec324921100a62094840967d02c602dc2eb812080a701c4011817b021a185c07280531a1257149da8cab0fbe0f94a64881b101a1f4c17c402ba69601c4011802b03161a640bd939b0c92513c4428879020608820cbcc3b104a31720c5cceb104a33420bdcb87104a2e8a0b0c1a70bc901c6959807082870a64a224071822601c40a1802302c21eb4059821682c3044c0598b128287044c011807101664fec573408983520c72042c5db0c125a9438081bc80e3044c038402b8056001a038d0e100e20c7c2c891a7010a4fac32a40718a3e01c411980230bb6022421e81610b361c6c050850322521d9c3d286c9094a050c0cb4161a696176cb529651234e1f7c05a816119ba4c1469741618bb65a9432f8161035a30bc5458cd682c3176cb5292112b1e15a469140b597364c145bc408980e2008c0bd934b0ee65944a7f91a7086e1f7c0448ccb260a33e2044c5db10b61dcc908958f0ad233ba038d0e10a3e008c038934b004602242a28b4317fa2edc162867b0315)) (q (ReplayFast.packedGroup 6 0x528c4c996512c86424405b8843123e55b45c7402b805657d401180090056001ca458b2d15d62bd456e803121ea29c2018c20d058a108c011842d06de4da407c86290cbe21dc11f8b2725760734582402ba696280c01880230012015c0158b008063008c0048af48057008c0048ae7004600240ea844315d62c9c58282c5084606b46ae80a88047008c01880db005603f434c4023a1c2008c018803d0056034c5ea87ad0dca047432f87012d2a0db41f28a8f0a8a01845fe85710cde248443c88a729f62d0c218818529fe469c9fb840f0fda0e0ca8c825505a62edc061830a80c3008c01880d3151e00ac5ea87ad0dca047432f87012d2a0db4042866f00c224945a188630862061432d8231016e233c0994061807a00ac011803101a62f543d686e5023a197c380969506da0f94547810d0cde1d1449088790b85014e2c1807e807b034c01880db17d900c6011803d0062036c01580a3016a19ac2b3823321c24d2c2a2805102e2062c07f81ad1bee3014779403d814202d401e80610062036c1cf864700a605ec8708825006200ac2a280510d9e264c30180b728da34f2029c03100c2036c1cf80b50056014a050c023016a00f43d680610062036c1cf96250196033c999828f014204740c580e11a11033e01880db005615140288df30d9e065c30181931a11032e018806101b60e7c05a802b02f603ec33081811a29014e0608052816b00c406d80230195018601880db0056008c01e80cb0f5a033c05a803d00461eb41f280db006200ac0bd864900c2065c43280fb104a008c3d680db0062032c33086cf250a180c03d90a31a7902d6011803d0f5a036c01880cb005602d4067c4310cb6061411880b700a502d6011803d0f5a036c01880cb005605ec0e38061032e219405a86cf01f502d606d86030c1234243e48cf680c3008c06d8031019600ac05f8053932603ea01ec03101b600ac0514031a1c200c403085710cd6159c029802b0a8a528c443883f004600f43d686e5023a0f9438096491a5e1c6ca17918d234e168c42a8cdd0fbe129c0d685ea80c300f43d6883d00c2008c01e80310f5a1b9408e802b0a8a1c0402995110d9e180c6978df318a5014e02980858ace01fe3b391a727ee53443f6808c80a700f43d683e500a60dd42838145101a20443e9853680a700ac2a28023007a00c43d686e5023a0f94380866113264a1405b807b00a61b3c30196a518a61c6c2c9918d0a02140c0a0881105d21d5439d94d080a7190ca1e9642807b00c40158023007a0474432898527da15143aa8141184900f6018803d0ae2014c0158cba80a700c401e8577005632cc3b391a727ee1c6c3f68084807b00ac07d803d0bb600c4015805313261de465d8341016e191c5b986cf086602d406740538056264c61280c3197500f62ed8031005600f4143854500a632fc06786a480a700c4015803d050e15143a2865728e2264a01ec02b007a15149ec876900fe1fb4199403d806200ac01e86cf0c0632fc01894a32122247c01e805301fe00ac6128cb3270601945b9403d8062528c44580ff041e036c0158623195630940a084010eaa449c64f403181aa00ac01187ad0e021b9408e81170062180c08d854527b24bf43ef81eb0079046e01180d50f5a1b9408e87010062180c08b84430de5045e0d181ad06fe00f2086c65f176e045c304969507ea2fd206dc6e701b600ac5ea80fd81ee1dd400340dbabc200ac07d80db0206035207dd0e10a89036e0158c2481ab00ac0118ab281a700aca08800681672b0cae240898772034a032c71b0b26121c245847309f201b43f5911d13ba572202dc0812509014e32f85770c1219ba018c02315a100ae8708023005619940328089272a04749ff87df2a7a00c40be8053104a1acc6754053805601942968665006205f40118089272a0474305865f27fe1f7ca9e821500b60d94029817b0cb633444aa81a9087e168494995e28113438401580650a5a00ac0328699041e1994011803102fa016c06594a30886221444588790b6205ec8448197069a108c1628d65080a4d2c1a8818a806301940158365006202249ff84572a7a036c0bd802310ca197c2e480cb016620942bd80d500e3192403840db842a10ccab8896506520d8a06ac0d50c6502ce032802b02f61554044953d19d6008c0658d1508720ee422d88dd10f257144d38d3d01560e7a044d0e10056019434c8023006217240658089104a15ec6398993016e02cc21980b52cda5a5c36740b58cb22f72059c02b00ca1a64011803110ca02244128c7307da032c2bd865f250a01eca51888510f205ec0e39307299d022601580650d32008c01888651a2a018c3584031a1c200ac0448825006254f46688351004601940cb80f70eaa108c1a68c73087e0b144b48d65016502268708065006254f40158ceb01ee1d549ff87df0112065a059cd610e15022668a8c9507723414a5e81d680630194015819708460d94018934b03160d4487086990316110401180cb032e15ec4128661041e0d3463994a301fe4a141628141111601ec20287550efe1dec6aa881b1b1a363c00693eb02623c02018c02b00ca1a649a5818b21c2019401581970046032c018811d27da1d540a08c94806300ac03280631a2900aeaf090e101b6022407b875527fe1f7ca9e95f5042a280c0328023023a) (q (ReplayFast.packedGroup 6 0x2bac3138b1f0cb615ec20e82130bb6197c52186030b46048c44c891f15ea0ff41ff843911a62c14282809b0c820d7c1ae85b28003000c02d8457004e084c0118ad714e204441df846311be238c18788fb006e013c08e87f50e560044193850b0a1a47643788000809f008c088860b280e1e7401cc751044d00de013800315ae008c02d8a71077e118c47188fb02222b4452186ab023a0494563401980064fec02780030046019400c804f10ca197c001805b004e01a4596857b083a05640808039006d01960348110809f000c9fd80030032016c01388650cbe422420e8023022254445968b1f006e04dc01cc43915ea013c58240198006016c00c40038072000c013802300e600240428ae7151e04441df846300ca238c99a8bf511f604a2042c02300121074330809714e252b41f740738072000c013841d0046422414388650146197c0399627151e2ff42b8889880e7197c0118111083a0d940ad8073295a1bfa039c12b14e100e60158027000600e403980230012084c0428c0f15ce2a3c1df89fd0c16185408e8bf50fea1cacadf832713b9025e20e83bf12da28f41ee811c810b1984013841d0426008c9e6811d12da056c5388b05295a518c57a4073804600241d640398b92047432f9089004e107401c8c0f079e589c5478101006e2f1ca3180a88073197c013841d06ca008c21e815b007252b403980372a9e17cca318cdc80e702f46754039887a197c0118ad700e6593ca31808a8007025c99a8023012e17240048003004e107409293330046028c23088e311f602143308c0f00720b8c54740858046028c23088e311f6021444c86710f3a0e5a04bc097004e107408e865f004653fc8d3934b086e039c004838d1dfa014c01180090cbe0444a888893113244ac2b882c281cf53fc21b80232b5211dca8885671131025e08e80270046025c004966901ce2b9c54783bf13fa303a073c0230012197c20e896d087a1e248954097823a4224a88865f004e10741b28023012e518c05480d5006e303c0ad8cea81ab01cc5474097aa22197c01180a30116303c56b94ad1929022e01b8acd026e2aa2013c023004e041404b80d50fea084c2d3872b0bf2142c28683270002022c378964123e503560118027020a044c04b87f50046009c08280eb06ca035406bc65b01c6084c03380b5268647cc8c1964081ab025c0118027020a196c1c24097804e46dc0118027020a038c04b806b8b0a01ac089811e812f00ac013802301d6199428d966d012e04141b28671123e424432d80e30426044c03380b5268652548c1912701ad01de2a99136804f01dc9ca802680ef00ac01393fb1a2a009c06a802b023a016c560857b005603cc419850908ae008c589860b0cea2494491886310820c3c0678cd1077606a4b418751044e33da034c8332842084c74681750a12196422b80ed11ae50a42a3894300d2093c3a3873f13ce01dc0a282f90dd10356015802700b6199428d811d1582084c9fd80f30cb614244aa85a10056197c68a80f32cda008c3388923061e249442088631242240c6848b1302da170424180cf0f2a3342067c65b0af6008ca6987550f221cbc2a380e9019d016e011896f0011009e10980d5004e1fd400185a70e560c9c286808b0eb614bc8754027823a035402d802721c200ac05380531a29029e01181112c4a2c2456f8a69014e2bb2013c6590056008c0048187144a10cc03f8231004e43840704027804611dca7f91a727ee16249f187ed004e182416986a71dc61f54173907506ee3f7a070c023157e2fac6388a151089016e015809701c203cc844805b23e2518c3ef80e717d9016e3bb8097069a2b042bd8f650afe2fb45898c7300b633da079c0230f4503860158023001201fc56090e101a5035606a802b0046038499a8125266617241a68009160e3d9a070c0d5005659b40118665012e2b04079851b0ce2247c84880e121c200ac029849a81c300ac87080e081e7196c109802b00460024a4a95a902ee245468a80e1acda034e01180d281b7002458940d5805659b4001809701aa000c08e8023148619cc55e857119f103560158003123e424456080d528ce035a06ac02b2cda0354a3180d7ac7e2fb206ac0230936034e5f6806f18e5033e05b80d7039204ca065ca7313fa2d0205ad34305de2552001c0230006172400440a9887a215a051c43d0f25028614d8d0e810b19140118c8913c252b41b6407fac4a59b451281c680c3008c5898a7110ea2b9a02acb1314e22bac8438af480574384015403d8046002402b8b00805700ac0ee8093007a018400385450046015486985e91406008c5ea8b591985018603080230056015401e90d300fe280c5cf407f8b6221dc8488a0321ea4d2c3338c0880c3008c0158e7100aa00f48698b6321ea182c32f80231686110c5ac81a72812187cb2188870b0a05d441f816f0bce129c8ce403d81e6008c0158055007a1034003948b0c1639c45b185992a7a0f0433a8b790fbe247c1a883bb087e06a4423403d80560774049948b007a1514501811d0c162acc5ea80232946424448f89ef199100f6af0802b14060474305844b004600f4030857b0cea247c84888bb00fe2f1c9a5881f17c21f7c246407fa946180437f406180560774090403da916317464a8c0f02062b5a015d5e1005500c60118b430a82) (ReplayFast.packedGroup 6 0x9ea007d2cb00023bd2004c0010081001e0008d128007451c001400580023be2001c0012596344a000c0230002015c3d380028003000407e80230006041c87080030002151400380530009001e0008ab2800b2f5401181191975000e87080010046001c00280eb01262f5401180030002151400280eb012600244f28661020a10ec015800f234a118446d9091047603e45b9865b01c616143e1960f00cd003e01189e500022dcc011810501d6196ca4a821301ca161428480b5223a1e1a004c02301d62c02002c001000e001409c8bd50056000400281390a8a000c011866100324694a568ab2800b00040038003000a1514011869d00122194007865f087600dc0c285f7125a103c3194005800215140018007004600144328019003a21d4a5181192122247c5218021211216640184021804621d45cb81931a5d007656b80010a8a000c00280190042422413688650876007413686610876008c2a0879d0d9a270c301816328d22b42010c01910ca00042a2800315ae593c21d863b003b19840118673123e4244a278239141e2ae200cc003000215140118ab310ea04645b990891975003e0038bd4800b1984011805700122ba43948a64800700040158023000603ac0498caa800700040158003027232aa001c001000e00ac01e800500062fb2002c07f1625000e00280030bb600042a2802b0046003c037952b162232a430487990039003e0158ac0800b000400385450056008cb12822f01c1000e000802b00460144432800915ed00060008023001e014c08840018046003c00181110d12000400780230c9200640028003236e028a00cc003236e003c00080231ce2000c088802b0142003c0158169084a19240118bed1a12184406340018042008c007811100061a24000800f0032009c0018023022200e414d8b9e8073590c0118b4303662e6c33086110ce1009e011896d168500868db80038046003c001804f004e090c000802b004e25a422b83650042047443287f500224dac21a80b10ab618f42fc40218046003c088802708ae000401581dd0a1225a48e682150006176c32f80390cae037c4198e8d113611e4a6987d50aa601dcad280470612582c0104039883a590c02d40278006003c011804f001e00e40018001004e207201cc003001e008c01c804f8c9257ca01cc00f00060004015802710ca0d347b38003001e0efc0ee80010046358c013811d083a04441b293cd03362d0c75e81e30cc228f2013c3bf004625b430580ca8007000c1218003042a0004015800f03ba008c08883650a1200647388169023a2194395834d23010066000802b170d000e007802300060064738881c803300040158023001e000c0e38b37170a29ec330857b0ce6247c848860128c62dd2007c01927f6003c1218018801f00648db80390c9200ac0078027004629c45968af500aa15ec027812e8073003c0008adc804f003c0158b12801f00649fd8019004e00e4011800921ee1074015800f10ca197c119800106ca016c0308ad7051220b421d89c31a6e02ac0b240618002008c015800f0012219432f841d21ee00e402d85c900c202ac045843b155232044da94fa80c3008c030857b15521c245684061883a040464496990165016e5d1859903b500e6000964301565942013c019000200ac0118009038e003c432865f0b922e1c68a8ac10af601c433980ab124203bc68040198046009c0838018804f0064000802b00461e9c004803880330004011802701d6041415386890032107456e80a308c2270c46e817310f22c8c29480b700d5013e32f8864804f0064000802b004600e40048865083a00041b280230cbe009ca3180d5015200dc0ad887516f1009e32f80010146009c01b403980c22b7201bcb43151e0e4460740278cbe10740008023004e52b43f140278cbe1074011815b00022b5c5428ab9018a1b345638603025a2b4200cc0230032041c00c9335023a014ca7f90e10056008c053800908ee3ef42c4860927c5006600c802b004606ac015802310ca036a00cc02b004606ac2ed80010056008c00191f10fee071c5608bed1a2a334442d87c48007000401581c71582034c68a40018046000408281130046000408280e300d600048db80030032008c00081050cb6038c075802704260d943448067016a4d0c05194952306278c06b912711b61fd41634019804e000c1df8001083a008c32f896d0c160db44de80a313a202a2001c02300020414071806b0032008c000810501d60d940018b270fea035a00cc02300020414075802706ca46dc00180d715ce1fdc10c400380460004082865b01c603ac1098365016a0662000c00327f6000c22b80270426008c000801902220efc01b872d0046044430589fd08c6237c471830f11f6174401c8d28806f00dc08e80230222118c47188fb0ba204946918d290c2227f201bc0230c1627f428896870a29006600080190006016c013821300462bac5968627163e00dc39680010006016c00c8027165a008c5758627163e197c03280010006016c00c8027165a00dc0118aeb0c4e2c7c2bd841d1306040447086230c4a218c42088330a1211b40678b04806f000c02d8023004e00645758627163e10745918037023a013c032d42115e9013e011898311c623ec09286ab163100de001805b0f122c8c01180270032)))) (q (q (ReplayFast.packedGroup 6 0x3d7a04bc0370eee52843fa832527da16740d093f705f209a44d540378eee002400e8033000a01a47af934b006d00163bb8004811b220c046408b81160ee404b407f81b200e203bc4850071003e3bb800e807301dc3738cb300fe03740578b8f00724a7c327940f1a3d037643b909114060384692944f01b901fe03f8b1881c300e406d8bf481bb4d2c66b407f81c24b541a2833901d202bc03f80f50d2e037472d40e9a81e00e2070c467007102be965803880ef33dc03b80e10eee02ba070d0e118f501de01c8077266a1bd203bd0e1007201dc63c40af80ee00e204ed40f0195024e0d483bd0a99022607080ca80ff02bc61e40218042008a03bc8f52596503c5c7843b25a601fc69b8bf315ae53ec07f88772122531403b407fa81e2e3c5638bf51a3e03fc4d04077846a0f3408e402f81fe013a015d467001d009e0138093084201da013c41d084a01fa007c057001e0214013931f0056008401183ed0152049c00380530162022446e88792b8a0e4c050402b8042008c1f680a9009e083ca458007006e00ac870805a8057359c2368f5f067a011a013c01d001e00bc042400f813a003c0548007009e03a4013802300564ffc3ef86b281d3003c05f409da916015a015c0110135003e02b948b00ae003c03480a9077a027487080e9008e107c291802a81d30f8c38e834927aa50e426591f7103502760078069004602a402b933500c6026a015d3350135003e02b80a9000e007401383bd000e008c20e93350136003c015805a804b027c15f86ed056e09a4b0c9353013a1584085810f004a117a04ec76d05f20514a50969d0139039e86f85090b0a4fdc310855e817f46dc02740af85a202bc53e80bf1711038e37091fe81bb34a468f8737188502e66f5804d2d6102be0618a7c815b194488d40ab81563c7482181e51c3d02ae0558f1503ce383a055c1e903e23732053c3bd077e02aa008d3fb015e1ccc008403f8072008c0508037083a05b430981f8802302e43fa87cf0396071401f85f90c6a00443f5822a802302e4afa80a7024e4ccc073803f00221fd43e789bf0bf218d40568433019b0d3434b80c51ed502be05c95f5014e00443b693330fea00fc09380e70bb612fc25886cb283e1734b0491d90c6a0be438886ad015a10cc34b80c5069a40dc254901e815b073422b8215083208c44e280ac807f115c057803f009a033425889772c121c5c17c80f6819b00e40668009014d0336057804d007e033438e80d8819b02bc01f804d019a1c7401e40cd8aa2425a057d16d01ce02bcafb80cc815f02e40c8817f04221964057935e817302c405c80b301ba03a419c80e7004645b404281690a120854395918081bb45b49b5824301ce038c05b8023010a001c4dd80dc81c745b49b580a7048603a405c80e7001202cc3a28085000e23b401b89bb01c503a605380e9017e011a074c04722da0214053800901ce008c2138169043a21e446e948b26d602a40448006818703040618b548173029c05c916d01d24dac28980cb015202c402b8425134e030443e887910c623740688007248a03e49f940e981ce008a05cc0e7004602e4a458006817345b428980cb014e090c9b580b90162030406e40e78042029e8db801c80e3055403895c5014d039678b8e1103ce4112071c42108b6237443c9587014103860e980e103be07b477940e19bca078c6e340dd884222b206dc9712489034621c95ae80c30694044839d11b618a4b0f401f865e016c0688061068a0ce41a3832f281e4b2c00f88611901034619c832f1829026632992fe80c30d1c1978c94803f2aa45b180bf1829006e00d801f03e207bc6dc401b9b963c640f68eb28033073c04c80190676027c04c83ed01b610bc068826128724e7c52986f900c21afc14680dd0e92006c09e836a80c31644030801b82a2149c00d81f281a3027c1f680db01a219a42c5915102f2062425a86832779037e4e3805a8133027c1f6820907da03444bd809901be00cc0c4820a81bf03441f681bf12f6026406e81c101b6054c0a58591022a082c02582f70fb643ec88c40db813e06d206bc35b07ca4dfa06ac4f50086477a069c1ef0169033e36f80cf0fce1a3c3439111144d033e36f8953122e250449c8685144d00060008bc28067000401940cb800203c2063c0010c31031600090ba817b0004a4640b98002319a05ac0010c3502ce0008d34816300045d040ab8002326a054c00119d1029e0008c848143000469d409b8002350204bc00115f9024e0008ca681170004581408580022caa03fc001170501de0008b6e80e7000463e407180022d7a037c00119150146028909480d71bbc026893080d300049698d1280cf170496885be80cb01b425e4061867a10bc1f095a106fa12cc387835b027d016e0008c9280af00046a24019800e000496991b7198e00646a0402f800235142c882eb005e02e202ac5dd141200a2029d2cb0006047499a800880a351ac57d404f80023032023c00118b5010629a9288807b0524182803d0746135c828403d89c65a0201cc0011a4d00de00095d480630f941ad92c680570004a318ce92bbe1f7c3fe4003a596000c0118027800213c2011c001198d008600081b880074b2c010800327f60022010d2cb003b000456a400f887651dca624003800646a400740038002000c00ccc0d00c6) (q (ReplayFast.packedGroup 6 0x2014403808f0072028c4b180a10016027c53c9014814700e43cf80a30a66405c2c08004814700e43cf80cb03da3d841e280112d62001476d40a18f3e258c08e800b0b0a163c8548005202d027e2ed80c10bc25a7406585331e11023e3768e091c16023c04dc5db0bc25a746e4408f8f3e00142c780818002047202bc057011e02540308dfb01020f143cf8e0b256e0012047c057012a02040308dfb24fe369c7988e0305ee0b5c40288071c12023c7034057810237f44028039200e026c53c8533009a3b5c0f680568137408c01c900724fe39a479882f7203e3f644039021011f1ec435b825d112a253c1f687c701762baa040c0811bfe025480c40818102031c6fe40799c16031c81640699c7a053c00e405787da032a027c5850039011e38e8004806703042f1400f866201e4059805708b2003c07980330676011c07880fa808f015c02d843b008e01e4059800f01e600cc02790bf139e02c446d86af2122026a02bc34500d1003e05f834500f203cc019833b008e0284221800f00ae0314034808f07420cd446d80b7212202cc05187b90137032cb50809a811f00cc0798079068a011c007806900ae0edc05980a9077a021404f80a30f7242b40c2808f070e04ec0a382cb0ac60802051c9b30161011e19d804680f30d1403c80a18662016a03cc06901e60cec023803300f249640588585014219344e788dd10f259f405b80a280f300cc04280f900f201a4042833b008e028407980b12b0e21e446e8331139e016a07cc33b008e028400f90d3016246dc326816b009e5a3443b9091230e026e000809a8147027c0a6810f021605e497c40a1814203f48db8345066203cc019833b257e01a402780a32c6a118414d858511b6026c84896a1289a513ca308085034602a407c83e1031a21ea07ec34900ae0d1407980330676028495f804700d202c44d980b281f701a402d80472afa02c2079c349000903c62278241212e070c09d818e81df10ac1e840ed81da3e6c7d980611f1903b6076808b01c23e1a076cf9900e23e2a075c043093e19446ea40e9a01a4074030902e81cf402c045900681cb1b04823403989b600e2071c4dd0071038626c803881bb15b401c40d98af200e206ac4d70071033626a8038818f138401c40c18c1a00e205ec6050071029e2688038812b133c01c408b899a00e2040c4c7007101ce262803880e3130c01c4061898200e202fc4e50071014e2718038807f137c01c402f80ba038a014c7972495009e0348ac080471b0c06a402180ba038c44f894106061b8400cc7230eb900463618090800f134c01c4001a24202543fa8001237a169c19380110046001c32b80190ba61f543e8817504fa074200cc7b50001001e003802301b2007499a8005019600640588021133e0304059402380220364003801d00024cd43fa91bd0346001404a8a0300a61c9c7218027017a118446d9091009e08d407f80b12a0e4ccc039400180220364003801d012a280c3fa9333266a00040028023004e118446d88dd11c2424443c886300e200a40178057000200fc0d18235009d00fea0f80390af204d403d960c80530014013846111c2218c46d909100ae021402780ff046a24cc0d1941f0071008e99a800501b24ccc0008007003a025402980230032049401f808480330254003801d1406014c06c802300324cd402b9333019603340ce85cd0072167c2bc80811ef23d941578de280470254003801d1406014c99a805701b24ccc01480cd033a173401c859f004615e47b280cb01020efc6f182af1ef100a63fa80290bb60e3c3f4895911e6501499a8057000e00749998a03024a422401c834d0af23d942a9854f1d0e3d8c02f86e3095d0066053808a800f4ccc8db80950066280c063804f000e016c0118019010a0efc0308f5f07ae02a2015c7770055031e5018007008e031c02d8095234646dc00082c5236e025401987f5009e0214011820f00c20efc0ca80a911b62374228940507ae22bc3aa8d8907f220d2063c09f018e1d0405440c7813e0fb40ee809500661fd41c780c70772008a063d001200a37e40638ffd21be0adc9a991910072136c7fd409587c6025206cca03000d00c601880e4812b528404a40d78dee0ada05dc61300710016002805680ab01547fb40af810200e201bc20b03b2032a00dca19006e006a044c2030111025e3df81f103ca3c32018c03103e2228a01ec03d0a0600e2041c56b007100de0f081e903ca3702018ce2503d2373a012d10b250614ac3954005804a1ddc004801d000a0f5c05483ed02fa0f8c8db8069009e008c031806101364ccc02d40258eee002400e80970032025c01b8777008e438402d934b27ee009434b80b3034202bc018818502ba020a057c48101610096004801d0152039c04f80250176455431980af05f102ee2c2850927ee4fb42b0855d021e042c05d84bc815f1fb43e9968b0552202a012c09f0b0a1424012882b233a1574319810f02160be4203817901ad025e01b8777001200748db804f000a01a40be80970136069c06c83310f5202ba06cc77700120074002817d00d246dc027809701365a8484888db00b6036402382f526960ef405440d9800a1ddc004801d236e013c0be8069012e026c0d3833b269602be05481d5077a3c1a04bc0050eee002400e806921ce02a41de80970676) (ReplayFast.packedGroup 6 0x3c0ee8001269603dc40d811d03aa296c4028008801f02cc03d80030d2e1c6449e82b1067201c401381dd00024d2c07b811d03aa296c55c80c1077a3c62001c033016601c400180370f761c6413980d70a9e003a012c0e5004900ce01b80b300e2000c3dd871903ba0ac4139863300024d2c06b814508ae07542a78032806f1c64053402f8106036c6a9402d8336455c214951c804b01dc54240178efe033a001cfb5000637a404a8f9c8023004401b400581620042001c0031bd200e47da40039aea000c00b8025013e0314284807f000a012402086c32cde446c74682f9070100960018d75007e152c7c78035004a02b403e802d101100966ba8035221615442a786f90dd60234012802e807f00fc00b809d209d00fe00b80031aea00fc02880ad00fa41a406380a0807f005c001803f00a30234020402f9fc23abc83b8ff920f23b94017909d116900fe31b8017000635d401f8041812e41a201fc07d0022014200bc0031aea386c71a86c30106127425080d50016258c88d854b0155000e6ba80031c3638bc01f8e29002e38dc06280358e1a152c2e240179c5e00fc71480cd1aea005c7e591ed1ba603148858df10a9600b4375918f023a370c0608058805b03142a591ed015a1bbc04440179c5e00fc71487b1018a38bc01f8e291aea442c6f880170b6a00d46e180258a96463a00bd10b1be238bc3778dc30b7a00d2001cf8f0006014c02f8d7520c2005c2a580c5015a1bbc14e40179aea152c06286eb231e0a72001c05300be033483080170df23fd42a880c50a9e3ab4065910b20de000c7ee9201113a2284884802d10a20e9c97782d101ea39e200bc05f00a641846ba801701aa1a2a00bcd75004a3f740208e790aa203140358ead0e1a3b84977801720e103c6066811c81c7020c91840cd80e202fa04cc099019a402a06bc1451035012e2fd91e125ae539c27e804b01ad029e06e849c81371a5c15682b30d7d016e02d809b00be038c7c5409b9f6600e47c6404d8136017c0538f98804759bc011804d041503be494825e81d700ac8318d368133001c817400581320012022c045000903a60758004815b02b400240e7a0ba0012035c06b00090396965800481bf5ac400240dda56e001206dc75300090366879800481ab194400240c98b0e0012062c581000902fe3408004817319f400240ab8cf2001204fc6530009025e063906c8107503c002407fa7ea0012038c58f000901be2338004806717fc055811d018200cc03980e4805702a40418acc803b13fc03f400f80e2003c03790068013025c783400580560014004400f80e201bc01c8dfc8013002400e800f1ee502364b1800b245d002601580088107020c0548ad680ef007495b80bf1572031404683d301aa027c07786a30f7602e40b1820b0fde01da05cc0d5011a03bc3dd80c5013e1a8c10d80c9249201de10d80f5159a007456880b91cea417403b40d5818a023410d819b07560326964842b01ea1eec34b80b91c81031628b80bf1571023605f808d1571027e1f5801d26064b54409880d0566082c104905d002247b4aa087bb0d2e027a05fc0bf151e036c00e40bf803a02fc95b8ad0817f1104373800115a6112c566864f15665ab406592d507d64c6c981842b15ae2a7c084801e81770f7c39c40b9959a2a140648a9e8167163401540078166001c07090268167402401f900c808f011c70040b18a5601348c7966e8153036406e8d36809f013c6f28f8b00e63e62027c04f007202547c340a39ff63ff4030900080e301c480d408f8352023a050c053013a01f4836409f813e388471780611c35027e04f9053012a412204fc03900e6416a04ec0d5018e414a007c00f0d02163c007409b9bca022c6f0405b9bce016c6f2408f818202bc0fb408d868e213a042c09d010901e62ad968e80e33804039900a80df02540308dfa80d303a4073807101c2406a02dc0e11bbd015e6d58dad00c236ba027cde100c2377a022c045281e45aa001c0030239011e02b86ed00d2154402386f92d3a153c190804f1b6a38146fa8dc9060601e402d806e80f3163c08e805b8bc22014704404f8072153c4b1800b0dda5a7437c8551100a016c38e804e80b7153c2a894270b1e49f41c5811c808f015c0348551011a3cc42a5854f00b600e402382a1100e1c740278deb284e02e4917404f8642001406f40478a9e15442ed8245100a201c023942700fa4044807901520261c8c35b808e808f011c80b927f00fa34fc027405b80b601e46fd927f00fa4fd42c180051c15016e7028db51a9202b415083211bea0c0c02d4079900e381c2dc82a100f1023e36f892e80f338146da83211bea0c0c6444069811a015c04786c3013e031c6a48079013601a203cc09f018e352404786c3011a01e402b409f811e1b0c04680571b16027c03cc9630016477c250940f00f206dc002409f811a015c04f8069811e01e40348753248601f2034c00500d2156c3d5409f9b16023c361809b80923a948ef408f811e031c0038dfa811f37fc01c9008811b3cc402b808f0dda20144038079014637fc7048e07000e37ec04d853b0f621aec6b186ed013e028400280690f2e155c70286df011a4fa43f2807d1b7a25442da83772189028e03c8d63018e00e4804804701431d4ca5985392c6d027e22f8e3d029e2b4a047c6ed07da))) (q (ReplayFast.packedGroup 5 0x3d40038da71a9e39b40648023012a017c7338e691cde001401a807d01be00da011c0cd01ea0d340038e6d0072369a008c00300fa1c3440940038076000c00880b901aa027c01140118076000c008403b800600ec02d800100060f8c03283b30d3e1a5440480dd0fb900ee01d80c500020374375403b8106000c01d803d0002036c375403b819a000400183ed09d601b4032955f23660abc06c898d023a032c3ed80c10a3203aa001c3ed0076000c042403b856a020c06580af0075000e01f8083000602fa01fc2b500770ac41558046805b0194016403781060232019c01d010900b601680ed056a00be159846e805b02149a580cd023a030407682a3055a0ad415981d51e1a033408e80c107e63cc4051901b20163f9c35e83bf007603ba010cf1d1ba201cc78d401fa506427c016401989fa479200bc0bf002e03940388001023a4d2c56685671a022e5c66e8019019646645fe866300c6513c0d68cbb110a221c1f28879120620fc064959b21c234bc640864d017a168c94280750bce0984039806680334d2c66e8071159a2e5c2108001023a0ef406888df061e03240474017906201c400b8bfd0aa6491200bd34b19ba000408e83c10fbe0074065866308821aa49b68cbb017634ba003c0a5002e159c020802f0ace001c04c4017814a005c06283ed008200dc017803e802f0fb402080370002005c8129027007e022c02184a120321a540324017802e00dc07486350171005e02080690a9e1544000804100d2019436a86f9076600dc0ee801f03fe011400c8017004240c200bc03301c2005a010cfe7206600847504019a0723a8c81d8fe9200640dc1ca805d06060a0c44f89410031011603787da802f40347f29011202a0e5400b90168083033404080e31ece3d8405280610bb648747b1403fa04a40248138fff01a63b6201bc1fb003d00ce7fd9003016a3b5200fc0cd003d008e6a980ec803f000408e83ed014a01bc07282050172007c06e87ed013e0ecc6a980ed0e3218cc0a282f9080e0684ab580450135007e05f881b0a9e015200ec0bf01920074041801e803b4b54159801c803f007400083e7003e03b41d98810803f007406e8d52803b039c041801f07d62044409820b041249248f6801c803f007c01184ed017d008e37680012d3a021a00fc0e701ba0fac011804e802301346f38fb3012a3e6a004c0cd002211bc14f80088023144c38c80110196007c23740118a26082410580b9002255ac18480572a82030a00fc339001f144c06680f5018636bc6d4805703de02446d040098a26154419c801f01ea030c6d28d9f060636c2001c07b016601c438c8003127a) (q (ReplayFast.packedGroup 4 0x204401480bf0a9e013c15693b68017039c06e800b0fda43849a580010106000c00880ed0e322004319814505f2103c203850f034215949408021003e0074006819f004e081c00d808480174fdc000808301ce000c00891ed097a0ecc00a800b00b61c644008633081e4a040cf8088804f01bc04d400980de02a40044025815e0022011c0c300110036066800c80430334602401f819a588a00ec0cd2b15006606680f4802701bc066834c8013001c0138009001f25a407b8553017d002607280cd150a033454780cd01062b34327800f0012032c9a5800115722b4ca27888510f20884a1a967d02c62a7c05b8063156601bc1f6842f04c217dc4b38383127a103c4104009819a002406e8ad080130334009934b00022ae40048ad2802703340728a84801f033400940098842024a003c00701ce000a003c0dd01ce033401980e5003a008c0128019033613f400f84291c9203349a5801d21f21c4c2348007023a12f406081610041001e066934b003a43e4037871901ca001c041802b002e003c01880af0a9e0022003d34b003a43e4072804b0672020c0728017000e003a012c023006600bc0ec40238106004407680cd1022039400e8083004600648f6919b0065008e008805a801f03340124007815e003a002c0cd003a01bc870834d01ca) (ReplayFast.packedGroup 2 0x1ba039c00580830002039400480030046020c0728019000e438400280131cd5000e04180168003021400390e10026039c00080f127ee020c00880c1004a000c0168e008007000c04180f727fe1fb417c80790e323a2c00880ec8017003c072808301ba002c40f881b080e104407380030022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35950 : (runProg 6 (evenMask 217) (s35950,get4 s35950 0) p35950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h24 h62 h80 h84 h103 h108 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3080 124),(R (R Z7636 u24 24) u108 108),(R u1 Z3 1)⟩,⟨(R Z612 u80 80),Z4431,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1477 29),Z5294,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2241 u111 111),(R (R Z6822 u24 24) u108 108),(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z159,Z3458,Z159,Z159⟩,⟨(R Z960 u20 20),Z4761,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5557 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),(R (R Z7053 u16 16) u80 80),(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128)⟩⟩,⟨⟨Z314,Z3690,Z314,Z314⟩,⟨Z1165,(R (R Z4989 u62 62) u126 126),Z1165,Z1165⟩,⟨(R Z1869 u108 108),(R (R Z5723 u62 62) u126 126),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7320 u24 24),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z495,Z4054,Z495,Z495⟩,⟨Z1353,Z5142,Z1353,Z1353⟩,⟨(R u103 Z2058 103),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2846,(R (R Z7441 u16 16) u80 80),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z7657 u24 24),(R u65 Z31 65)⟩,⟨(R Z694 u16 16),(R (R Z4507 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),Z5437,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2299 45),Z6851,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z185,Z3505,Z185,Z185⟩,⟨(R u84 Z1024 84),Z4814,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1761,Z5598,Z1761,Z1761⟩,⟨(R u113 Z2514 113),(R (R Z7111 u24 24) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3759,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1197,Z5038,Z1197,Z1197⟩,⟨Z1945,Z5770,Z1945,Z1945⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7372,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z511,Z4138,Z511,Z511⟩,⟨Z1394,(R (R Z5185 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2083,Z6714,Z2083,Z2083⟩,⟨Z2879,(R (R Z7459 u16 16) u80 80),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3335,(R Z7690 u108 108),(R u65 Z64 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z4614 u62 62) u126 126),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1565 29),Z5469,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6912,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z262,Z3577,Z262,Z262⟩,⟨(R u84 Z1041 84),(R (R Z4857 u62 62) u126 126),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1820,Z5639,Z1820,Z1820⟩,⟨(R u113 Z2550 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z389,Z3821,Z389,Z389⟩,⟨Z1242,Z5069,Z1242,Z1242⟩,⟨Z1972,(R (R Z5855 u62 62) u126 126),Z1972,Z1972⟩,⟨Z2772,(R (R Z7407 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z548,Z4220,Z548,Z548⟩,⟨(R (R Z1437 u20 20) u60 60),Z5229,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2158,(R Z6757 u108 108),Z2158,Z2158⟩,⟨Z2946,(R (R Z7476 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3393,(R Z7798 u108 108),(R u1 Z102 1)⟩,⟨(R u84 Z920 84),Z4733,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z5519 u62 62) u126 126),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u45 Z2386 45),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z287,Z3617,Z287,Z287⟩,⟨(R Z1121 u24 24),Z4927,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1836,(R (R Z5691 u62 62) u126 126),Z1836,Z1836⟩,⟨(R u49 Z2588 49),(R Z7273 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z455,Z3868,Z455,Z455⟩,⟨(R u93 Z1299 93),Z5111,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R (R Z6301 u16 16) u24 24) u80 80),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u103 Z2816 103),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z568,Z4370,Z568,Z568⟩,⟨(R u84 Z1453 84),(R (R Z5256 u62 62) u126 126),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2199,(R (R Z6784 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3015,Z7552,Z3015,Z3015⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z7644 u24 24),(R u1 Z18 1)⟩,⟨(R (R Z616 u80 80) u108 108),Z4456,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),(R (R Z5301 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2247,(R Z6827 u24 24),Z2247,Z2247⟩⟩,⟨⟨(R Z165 u20 20),Z3464,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z970 84),Z4773,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1736,(R (R Z5570 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u49 Z2494 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z329,Z3718,Z329,Z329⟩,⟨(R Z1171 u24 24),Z5003,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5736 u62 62) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z7333 u24 24),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z499,Z4072,Z499,Z499⟩,⟨Z1357,Z5148,Z1357,Z1357⟩,⟨(R u103 Z2062 103),(R Z6451 u24 24),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2854,(R (R Z7445 u16 16) u80 80),Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z3286 u60 60) u62 62) u63 63),(R Z7662 u24 24),(R u1 Z36 1)⟩,⟨(R Z718 u80 80),Z4540,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1527 93),Z5447,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2304 45),Z6858,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3531,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1028 84),(R (R Z4824 u62 62) u126 126),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1786 u39 39),Z5604,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2519 113),(R Z7130 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z354,Z3763,Z354,Z354⟩,⟨Z1229,Z5047,Z1229,Z1229⟩,⟨Z1950,(R (R Z5784 u62 62) u126 126),Z1950,Z1950⟩,⟨(R u113 Z2719 113),Z7383,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z522,Z4173,Z522,Z522⟩,⟨Z1406,Z5210,Z1406,Z1406⟩,⟨(R u109 Z2115 109),Z6720,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2889,(R (R Z7463 u16 16) u80 80),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3351,Z7736,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4667 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),Z5477,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2333 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z267,Z3582,Z267,Z267⟩,⟨(R u93 Z1076 93),Z4869,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,(R (R Z5648 u62 62) u126 126),Z1824,Z1824⟩,⟨(R u113 Z2554 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z398,Z3830,Z398,Z398⟩,⟨(R u84 Z1246 84),Z5090,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z1976,(R Z5982 u24 24),Z1976,Z1976⟩,⟨(R Z2781 u126 126),(R (R (R Z7411 u16 16) u24 24) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z555,Z4234,Z555,Z555⟩,⟨(R u84 Z1441 84),Z5236,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2179,(R Z6767 u24 24),Z2179,Z2179⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7480 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3412,Z7803,(R u65 Z116 65)⟩,⟨(R u84 Z924 84),Z4740,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1654 u128 128),Z5528,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2443,(R Z6973 u24 24),Z2443,Z2443⟩⟩,⟨⟨Z291,Z3633,Z291,Z291⟩,⟨Z1134,Z4953,Z1134,Z1134⟩,⟨Z1847,(R (R Z5700 u62 62) u126 126),Z1847,Z1847⟩,⟨(R u113 Z2602 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z471,Z3890,Z471,Z471⟩,⟨Z1315,Z5117,Z1315,Z1315⟩,⟨Z2041,(R (R Z6310 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u127 Z2822 127),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z575,Z4386,Z575,Z575⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5262,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2212,(R (R Z6788 u16 16) u80 80),Z2212,Z2212⟩,⟨(R (R Z3022 u60 60) u63 63),(R Z7572 u24 24),(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z7648 u24 24),(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4471,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1490 93),Z5420,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2255,Z6831,Z2255,Z2255⟩⟩,⟨⟨(R u84 Z173 84),Z3489,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z988,Z4800,Z988,Z988⟩,⟨Z1752,Z5577,Z1752,Z1752⟩,⟨(R u49 Z2501 49),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z334,Z3726,Z334,Z334⟩,⟨Z1180,Z5008,Z1180,Z1180⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5743,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2662 124),(R Z7341 u24 24),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z503,Z4086,Z503,Z503⟩,⟨Z1362,Z5158,Z1362,Z1362⟩,⟨(R u103 Z2066 103),(R (R Z6490 u24 24) u128 128),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2864 u24 24),(R (R Z7450 u16 16) u80 80),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3320,(R (R Z7668 u24 24) u108 108),(R u1 Z40 1)⟩,⟨Z722,(R (R Z4548 u62 62) u126 126),Z722,Z722⟩,⟨(R u93 Z1532 93),Z5454,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2309 45),(R Z6867 u108 108),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3538,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1033 84),Z4834,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u103 Z1796 103),Z5613,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2524 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3773,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u84 Z1233 84),Z5059,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1961,Z5803,Z1961,Z1961⟩,⟨Z2737,(R (R (R Z7399 u16 16) u24 24) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z539,Z4194,Z539,Z539⟩,⟨Z1410,Z5215,Z1410,Z1410⟩,⟨(R u109 Z2128 109),Z6727,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2895 49),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨Z88,Z3357,(R Z7748 u108 108),Z88⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4687 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5490,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2356 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z276,Z3593,Z276,Z276⟩,⟨Z1095,(R (R Z4887 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1828,(R (R Z5661 u62 62) u126 126),Z1828,Z1828⟩,⟨(R u113 Z2558 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3852,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1255 29),Z5096,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2010 103),(R Z6098 u128 128),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2785 u126 126),(R (R Z7415 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z559,(R (R Z4247 u62 62) u126 126),Z559,Z559⟩,⟨Z1445,Z5241,Z1445,Z1445⟩,⟨(R Z2184 u108 108),(R Z6772 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z2975 124),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3434,(R Z7824 u108 108),(R u65 Z126 65)⟩,⟨Z928,(R (R Z4749 u62 62) u126 126),Z928,Z928⟩,⟨(R (R Z1658 u80 80) u128 128),Z5538,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2458 u16 16),(R (R Z6981 u24 24) u128 128),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z295,Z3647,Z295,Z295⟩,⟨Z1140,Z4972,Z1140,Z1140⟩,⟨Z1856,Z5711,Z1856,Z1856⟩,⟨(R u113 Z2613 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z477,Z4027,Z477,Z477⟩,⟨Z1322,Z5123,Z1322,Z1322⟩,⟨Z2045,(R (R (R Z6322 u16 16) u80 80) u108 108),Z2045,Z2045⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z585,Z4402,Z585,Z585⟩,⟨(R u29 Z1469 29),Z5270,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2229,Z6801,Z2229,Z2229⟩,⟨(R u124 Z3029 124),(R Z7604 u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3255 127),(R Z7652 u24 24),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4492,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5432,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2267 u60 60),Z6842,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z178,Z3496,Z178,Z178⟩,⟨(R u84 Z1019 84),Z4804,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1756,Z5592,Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3737,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1190,(R (R Z5019 u62 62) u126 126),Z1190,Z1190⟩,⟨Z1936,Z5755,Z1936,Z1936⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7346 u108 108),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z507,(R (R Z4115 u62 62) u126 126),Z507,Z507⟩,⟨Z1374,Z5174,Z1374,Z1374⟩,⟨Z2073,(R Z6626 u128 128),Z2073,Z2073⟩,⟨Z2869,(R (R (R Z7454 u16 16) u80 80) u108 108),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,(R Z7674 u24 24),(R u1 Z44 1)⟩,⟨(R Z747 u16 16),(R (R Z4583 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1554 29),Z5460,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2317 109),(R Z6882 u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z255,Z3566,Z255,Z255⟩,⟨(R u84 Z1037 84),(R (R Z4847 u62 62) u126 126),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u103 Z1808 103),Z5621,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2530 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z380,Z3797,Z380,Z380⟩,⟨(R u84 Z1238 84),Z5063,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1967,(R (R Z5841 u62 62) u126 126),Z1967,Z1967⟩,⟨Z2753,(R (R Z7403 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z544,Z4208,Z544,Z544⟩,⟨Z1414,Z5223,Z1414,Z1414⟩,⟨Z2150,Z6748,Z2150,Z2150⟩,⟨(R u113 Z2933 113),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3382,(R Z7775 u128 128),(R u1 Z92 1)⟩,⟨Z901,(R (R Z4704 u62 62) u126 126),Z901,Z901⟩,⟨Z1606,Z5499,Z1606,Z1606⟩,⟨(R u109 Z2362 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z283,Z3613,Z283,Z283⟩,⟨(R Z1116 u24 24),Z4911,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1832,Z5673,Z1832,Z1832⟩,⟨(R u49 Z2577 49),(R Z7230 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3856,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1286 93),Z5104,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2019 103),(R Z6230 u128 128),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z7420 u16 16) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z563,Z4353,Z563,Z563⟩,⟨(R u124 Z1449 124),Z5249,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2188 u108 108),(R (R Z6780 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2988 124),(R Z7503 u24 24),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3452,Z7834,(R u65 Z130 65)⟩,⟨Z954,Z4755,Z954,Z954⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5547,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2482 u108 108) u111 111) u128 128),(R Z7017 u108 108),(R (R (R Z2482 u108 108) u111 111) u128 128),(R (R (R Z2482 u108 108) u111 111) u128 128)⟩⟩,⟨⟨Z300,Z3675,Z300,Z300⟩,⟨Z1146,Z4981,Z1146,Z1146⟩,⟨(R Z1865 u108 108),Z5718,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2617 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z488,(R (R Z4042 u62 62) u126 126),Z488,Z488⟩,⟨Z1328,(R (R Z5136 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2049,(R (R Z6341 u16 16) u80 80),Z2049,Z2049⟩,⟨Z2841,(R (R Z7436 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4415 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1473 29),Z5279,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6818 u24 24),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u124 Z3033 124),Z7618,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3082 124),(R Z7637 u24 24),(R u1 Z5 1)⟩,⟨(R (R Z613 u80 80) u108 108),Z4434,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1479 29),(R (R Z5296 u62 62) u126 126),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2243,(R Z6824 u24 24),Z2243,Z2243⟩⟩,⟨⟨(R Z162 u20 20),Z3460,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z962,Z4764,Z962,Z962⟩,⟨Z1712,Z5566,Z1712,Z1712⟩,⟨(R u49 Z2490 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3708,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1167,Z4997,Z1167,Z1167⟩,⟨(R Z1870 u108 108),Z5732,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2651 u20 20),Z7324,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z496,Z4056,Z496,Z496⟩,⟨Z1354,Z5143,Z1354,Z1354⟩,⟨(R u103 Z2059 103),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2848,(R (R Z7442 u16 16) u80 80),Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7658 u24 24),(R u65 Z32 65)⟩,⟨(R Z695 u16 16),(R (R Z4508 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1505 29),Z5439,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2300 45),(R Z6855 u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3506,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1025 84),Z4815,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1762,Z5599,Z1762,Z1762⟩,⟨(R u113 Z2515 113),(R Z7112 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3760,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1198,(R (R Z5040 u62 62) u126 126),Z1198,Z1198⟩,⟨Z1946,(R (R Z5772 u62 62) u126 126),Z1946,Z1946⟩,⟨(R u49 Z2682 49),Z7373,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,Z4144,Z512,Z512⟩,⟨Z1396,(R (R Z5188 u62 62) u126 126),Z1396,Z1396⟩,⟨(R u45 Z2084 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2882,(R (R (R Z7460 u16 16) u80 80) u128 128),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3337,(R Z7698 u108 108),(R u65 Z65 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z4615 u62 62) u126 126),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 Z1567 29),(R (R Z5471 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2329,(R (R Z6917 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z263,Z3578,Z263,Z263⟩,⟨Z1042,Z4859,Z1042,Z1042⟩,⟨Z1821,(R (R Z5641 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2551 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z391,Z3823,Z391,Z391⟩,⟨Z1243,(R (R Z5071 u62 62) u126 126),Z1243,Z1243⟩,⟨Z1973,(R (R Z5858 u62 62) u126 126),Z1973,Z1973⟩,⟨Z2773,(R (R Z7408 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z550,Z4226,Z550,Z550⟩,⟨(R (R Z1438 u20 20) u60 60),Z5230,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2159,Z6759,Z2159,Z2159⟩,⟨Z2956,(R (R Z7477 u16 16) u80 80),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3395,(R Z7799 u108 108),(R u1 Z103 1)⟩,⟨(R u84 Z921 84),Z4734,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1631 u16 16) u24 24),Z5521,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u45 Z2395 45),(R Z6958 u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z288,Z3618,Z288,Z288⟩,⟨Z1124,Z4930,Z1124,Z1124⟩,⟨Z1837,Z5693,Z1837,Z1837⟩,⟨(R u49 Z2589 49),(R (R Z7277 u108 108) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨Z1304,(R (R Z5113 u62 62) u126 126),Z1304,Z1304⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R (R Z6302 u16 16) u24 24) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u127 Z2818 127),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z569,Z4372,Z569,Z569⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5258,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2209,(R (R Z6785 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3019,(R Z7567 u24 24),Z3019,Z3019⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u124 Z3100 124) u128 128),(R (R Z7645 u24 24) u108 108),(R u65 Z19 65)⟩,⟨(R (R Z617 u80 80) u108 108),(R (R Z4462 u62 62) u126 126),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1486 93),Z5303,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2249,(R (R Z6828 u24 24) u128 128),Z2249,Z2249⟩⟩,⟨⟨(R Z166 u20 20),Z3465,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z971 84),Z4774,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1749,Z5572,Z1749,Z1749⟩,⟨(R u49 Z2496 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3719,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1172 u24 24),Z5005,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1905 109),Z5738,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2659 124),(R Z7335 u24 24),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z500,Z4076,Z500,Z500⟩,⟨Z1358,Z5150,Z1358,Z1358⟩,⟨(R u103 Z2063 103),(R Z6462 u24 24),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2857,(R (R (R Z7446 u16 16) u80 80) u108 108),Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3317,(R Z7665 u24 24),(R u1 Z37 1)⟩,⟨(R Z719 u80 80),(R (R Z4545 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1528 93),Z5448,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2305 45),(R Z6862 u128 128),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3533,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1030 84),Z4826,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1788 u39 39),(R (R Z5606 u62 62) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2521 113),Z7135,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z357,Z3764,Z357,Z357⟩,⟨Z1230,(R (R Z5049 u62 62) u126 126),Z1230,Z1230⟩,⟨Z1951,Z5796,Z1951,Z1951⟩,⟨(R u113 Z2720 113),Z7388,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z524,(R (R Z4182 u62 62) u126 126),Z524,Z524⟩,⟨Z1407,Z5211,Z1407,Z1407⟩,⟨(R u109 Z2116 109),Z6721,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2890 u128 128),(R (R Z7464 u16 16) u80 80),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3352,(R Z7741 u108 108),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4668 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5479 u62 62) u126 126),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2334 45),(R (R Z6933 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z268,Z3585,Z268,Z268⟩,⟨(R u93 Z1077 93),Z4872,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,Z5654,Z1825,Z1825⟩,⟨(R u113 Z2555 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3841,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1247,Z5092,Z1247,Z1247⟩,⟨(R u103 Z2004 103),Z6015,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2782 u126 126),(R (R Z7412 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z556,Z4240,Z556,Z556⟩,⟨Z1442,Z5237,Z1442,Z1442⟩,⟨Z2180,Z6768,Z2180,Z2180⟩,⟨(R Z2970 u60 60),(R (R Z7481 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3417,(R Z7816 u128 128),(R u65 Z117 65)⟩,⟨(R u84 Z925 84),Z4741,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5530 u62 62) u126 126),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2452,(R Z6974 u24 24),Z2452,Z2452⟩⟩,⟨⟨Z292,Z3637,Z292,Z292⟩,⟨Z1135,(R (R Z4964 u62 62) u126 126),Z1135,Z1135⟩,⟨Z1848,(R (R Z5703 u62 62) u126 126),Z1848,Z1848⟩,⟨(R u113 Z2603 113),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z472,Z3976,Z472,Z472⟩,⟨Z1316,Z5118,Z1316,Z1316⟩,⟨Z2042,(R (R Z6317 u16 16) u80 80),Z2042,Z2042⟩,⟨(R u103 Z2823 103),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z579,Z4394,Z579,Z579⟩,⟨(R u124 Z1458 124),Z5264,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2213,(R (R Z6790 u16 16) u80 80),Z2213,Z2213⟩,⟨(R (R Z3024 u60 60) u63 63),(R Z7576 u24 24),(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R Z7649 u24 24),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4472,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),Z5424,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2257,Z6834,Z2257,Z2257⟩⟩,⟨⟨Z174,Z3491,Z174,Z174⟩,⟨(R u84 Z1016 84),Z4801,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1753,(R (R Z5579 u62 62) u126 126),Z1753,Z1753⟩,⟨(R u49 Z2505 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3729,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1181,(R (R Z5010 u62 62) u126 126),Z1181,Z1181⟩,⟨Z1924,(R (R Z5745 u62 62) u126 126),Z1924,Z1924⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7342 u24 24) u128 128),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z504,Z4100,Z504,Z504⟩,⟨Z1368,Z5159,Z1368,Z1368⟩,⟨Z2068,(R Z6505 u108 108),Z2068,Z2068⟩,⟨(R Z2865 u24 24),(R (R Z7451 u16 16) u80 80),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3321,(R (R Z7669 u24 24) u108 108),(R u1 Z41 1)⟩,⟨Z724,Z4553,Z724,Z724⟩,⟨(R u93 Z1534 93),Z5455,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2312 45),(R (R Z6868 u108 108) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3540,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1034 84),(R (R Z4836 u62 62) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u103 Z1797 103),(R (R Z5615 u62 62) u126 126),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2525 49),Z7177,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3774,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u84 Z1234 84),Z5060,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1962,(R (R Z5805 u62 62) u126 126),Z1962,Z1962⟩,⟨Z2744,(R (R Z7400 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z541,Z4200,Z541,Z541⟩,⟨Z1411,Z5216,Z1411,Z1411⟩,⟨Z2133,(R (R Z6733 u16 16) u80 80),Z2133,Z2133⟩,⟨Z2916,(R (R (R Z7468 u16 16) u80 80) u108 108),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3359,(R Z7749 u108 108),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4688 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z277,Z3594,Z277,Z277⟩,⟨Z1102,(R (R Z4892 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1829,Z5663,Z1829,Z1829⟩,⟨Z2574,(R (R (R Z7201 u16 16) u80 80) u128 128),Z2574,Z2574⟩⟩,⟨⟨(R Z405 u80 80),Z3853,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1260 29),Z5098,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2013 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2786 u126 126),(R (R (R Z7416 u16 16) u80 80) u108 108),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z560,(R (R Z4248 u62 62) u126 126),Z560,Z560⟩,⟨(R u124 Z1446 124),Z5243,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2185 u108 108),Z6774,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z2976 124),(R (R Z7486 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3437,(R (R Z7826 u108 108) u128 128),(R u65 Z127 65)⟩,⟨Z934,Z4751,Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5540 u62 62) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2459 u16 16),(R Z6994 u108 108),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z296,Z3649,Z296,Z296⟩,⟨Z1142,Z4973,Z1142,Z1142⟩,⟨Z1857,Z5712,Z1857,Z1857⟩,⟨(R u113 Z2614 113),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z478,Z4028,Z478,Z478⟩,⟨Z1323,(R (R Z5125 u62 62) u126 126),Z1323,Z1323⟩,⟨Z2046,(R (R (R Z6323 u16 16) u80 80) u108 108),Z2046,Z2046⟩,⟨(R u127 Z2831 127),(R (R (R (R Z7433 u16 16) u24 24) u80 80) u128 128),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z587 u16 16),Z4406,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1470 29),Z5273,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2230,(R Z6805 u128 128),Z2230,Z2230⟩,⟨(R u127 (R u124 Z3030 124) 127),(R Z7611 u128 128),(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R Z7653 u24 24) u108 108),(R u65 Z28 65)⟩,⟨Z671,Z4499,Z671,Z671⟩,⟨Z1500,Z5433,Z1500,Z1500⟩,⟨(R Z2268 u60 60),Z6843,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨(R u84 Z181 84),Z3498,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1020 84),Z4806,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1757,Z5593,Z1757,Z1757⟩,⟨(R u113 Z2510 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3741,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1193,Z5022,Z1193,Z1193⟩,⟨Z1937,Z5756,Z1937,Z1937⟩,⟨(R u124 Z2671 124),(R Z7355 u108 108),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z508,(R (R Z4116 u62 62) u126 126),Z508,Z508⟩,⟨Z1380,(R (R Z5176 u62 62) u126 126),Z1380,Z1380⟩,⟨Z2075,(R (R Z6650 u108 108) u128 128),Z2075,Z2075⟩,⟨Z2870,(R (R Z7455 u16 16) u80 80),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3327,(R Z7676 u24 24),(R u1 Z45 1)⟩,⟨(R Z748 u16 16),(R (R Z4584 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5462 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2322 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z256,Z3572,Z256,Z256⟩,⟨(R u84 Z1038 84),Z4850,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u103 Z1809 103),(R (R Z5623 u62 62) u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2531 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z382,Z3799,Z382,Z382⟩,⟨(R u84 Z1239 84),Z5064,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1968,(R (R Z5845 u62 62) u126 126),Z1968,Z1968⟩,⟨Z2763,(R (R (R Z7404 u16 16) u80 80) u108 108),Z2763,Z2763⟩⟩,⟨⟨Z545,Z4211,Z545,Z545⟩,⟨Z1416,Z5224,Z1416,Z1416⟩,⟨Z2151,(R (R Z6749 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u113 Z2934 113),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3384,(R Z7777 u108 108),(R u1 Z99 1)⟩,⟨(R Z904 u20 20),(R (R Z4714 u62 62) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5501 u62 62) u126 126),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2364 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z284,Z3614,Z284,Z284⟩,⟨(R Z1117 u24 24),Z4915,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1833,Z5676,Z1833,Z1833⟩,⟨(R u49 Z2578 49),(R (R Z7237 u24 24) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3857,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),Z5106,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2022 103),(R Z6290 u128 128),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2809 u63 63),(R (R Z7421 u16 16) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z564,(R (R Z4362 u62 62) u126 126),Z564,Z564⟩,⟨(R u84 Z1450 84),Z5251,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2189,(R (R (R Z6781 u16 16) u24 24) u80 80),Z2189,Z2189⟩,⟨Z2992,(R (R Z7511 u24 24) u128 128),Z2992,Z2992⟩⟩⟩,⟨⟨⟨Z141,Z3454,Z141,Z141⟩,⟨(R Z957 u20 20),Z4757,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5549 u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u111 111),(R (R Z7021 u108 108) u128 128),(R (R (R Z2483 u80 80) u108 108) u111 111),(R (R (R Z2483 u80 80) u108 108) u111 111)⟩⟩,⟨⟨Z303,Z3677,Z303,Z303⟩,⟨Z1147,Z4984,Z1147,Z1147⟩,⟨(R Z1866 u108 108),Z5719,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2626,(R (R Z7305 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z489,(R (R Z4043 u62 62) u126 126),Z489,Z489⟩,⟨Z1330,Z5138,Z1330,Z1330⟩,⟨Z2050,(R (R Z6342 u16 16) u80 80),Z2050,Z2050⟩,⟨Z2842,(R (R (R Z7437 u16 16) u80 80) u108 108),Z2842,Z2842⟩⟩,⟨⟨Z593,Z4422,Z593,Z593⟩,⟨(R u29 Z1474 29),Z5281,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6819 u24 24),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u124 Z3034 124),(R Z7633 u24 24),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u124 Z3087 124),(R Z7641 u24 24),(R u1 Z10 1)⟩,⟨(R (R Z614 u80 80) u108 108),Z4445,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1483 29),Z5298,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2244,(R Z6825 u24 24),Z2244,Z2244⟩⟩,⟨⟨Z163,Z3462,Z163,Z163⟩,⟨(R u84 Z967 84),(R (R Z4766 u62 62) u126 126),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1723,Z5567,Z1723,Z1723⟩,⟨(R u49 Z2491 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3710,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1169 u24 24),(R (R Z5000 u62 62) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1871,Z5733,Z1871,Z1871⟩,⟨(R (R Z2652 u20 20) u60 60),Z7327,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z497,Z4062,Z497,Z497⟩,⟨Z1355,Z5144,Z1355,Z1355⟩,⟨(R u103 Z2060 103),(R Z6398 u128 128),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2851,(R (R (R Z7443 u16 16) u80 80) u128 128),Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3284,(R (R Z7660 u24 24) u108 108),(R u65 Z34 65)⟩,⟨Z696,Z4518,Z696,Z696⟩,⟨(R u29 Z1506 29),(R (R Z5441 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2301 45),(R Z6856 u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3527,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1026 84),Z4817,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1763,Z5602,Z1763,Z1763⟩,⟨(R u113 Z2516 113),(R (R Z7117 u24 24) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z347,Z3761,Z347,Z347⟩,⟨Z1199,Z5042,Z1199,Z1199⟩,⟨Z1947,(R (R Z5777 u62 62) u126 126),Z1947,Z1947⟩,⟨(R u113 Z2708 113),(R Z7376 u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z518,Z4146,Z518,Z518⟩,⟨Z1402,Z5208,Z1402,Z1402⟩,⟨(R u45 Z2089 45),Z6718,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2887 u128 128),(R (R (R Z7461 u16 16) u80 80) u108 108),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3339,(R Z7705 u108 108),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4616 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z5474,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2330 45),Z6927,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z264,Z3579,Z264,Z264⟩,⟨(R u29 Z1044 29),Z4864,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,Z5643,Z1822,Z1822⟩,⟨(R u113 Z2552 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z392,Z3827,Z392,Z392⟩,⟨(R u84 Z1244 84),Z5088,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1974,(R (R Z5864 u62 62) u126 126),Z1974,Z1974⟩,⟨Z2776,(R (R Z7409 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z551,Z4230,Z551,Z551⟩,⟨(R (R Z1439 u20 20) u60 60),Z5231,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2170,(R Z6763 u128 128),Z2170,Z2170⟩,⟨Z2966,(R (R (R Z7478 u16 16) u80 80) u128 128),Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3399,(R Z7801 u108 108),(R u1 Z104 1)⟩,⟨(R u84 Z922 84),Z4738,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1632 u16 16) u24 24),Z5522,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2435,(R Z6970 u128 128),Z2435,Z2435⟩⟩,⟨⟨Z289,Z3619,Z289,Z289⟩,⟨Z1127,Z4932,Z1127,Z1127⟩,⟨Z1838,(R (R Z5696 u62 62) u126 126),Z1838,Z1838⟩,⟨(R u49 Z2590 49),Z7278,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z465,Z3881,Z465,Z465⟩,⟨Z1307,Z5115,Z1307,Z1307⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R (R Z6303 u16 16) u24 24) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u103 Z2819 103),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z573,Z4376,Z573,Z573⟩,⟨(R u124 Z1455 124),Z5259,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2210,(R (R (R Z6786 u16 16) u80 80) u108 108),Z2210,Z2210⟩,⟨(R (R Z3020 u60 60) u63 63),(R Z7568 u24 24),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z7646 u24 24),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4463 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),(R (R Z5305 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2251,Z6829,Z2251,Z2251⟩⟩,⟨⟨(R Z167 u20 20),Z3467,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z979,Z4777,Z979,Z979⟩,⟨Z1750,Z5573,Z1750,Z1750⟩,⟨(R u49 Z2498 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z331,Z3722,Z331,Z331⟩,⟨(R Z1173 u24 24),Z5006,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1906 109),Z5739,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2660,(R (R Z7336 u24 24) u108 108),Z2660,Z2660⟩⟩,⟨⟨Z501,Z4080,Z501,Z501⟩,⟨Z1359,Z5153,Z1359,Z1359⟩,⟨(R u103 Z2064 103),(R Z6471 u24 24),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2862 u24 24),(R (R Z7447 u16 16) u80 80),(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3318,(R (R Z7666 u24 24) u128 128),(R u1 Z38 1)⟩,⟨(R Z720 u80 80),(R (R Z4546 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1529 93),Z5450,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2306 45),(R Z6863 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3534,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1031 84),Z4827,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1789,Z5608,Z1789,Z1789⟩,⟨Z2522,(R Z7153 u108 108),Z2522,Z2522⟩⟩,⟨⟨Z360,Z3765,Z360,Z360⟩,⟨Z1231,(R (R Z5052 u62 62) u126 126),Z1231,Z1231⟩,⟨Z1956,Z5798,Z1956,Z1956⟩,⟨(R Z2731 u125 125),(R Z7391 u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z531,(R (R Z4183 u62 62) u126 126),Z531,Z531⟩,⟨Z1408,Z5212,Z1408,Z1408⟩,⟨(R u109 Z2121 109),Z6722,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2891 u128 128),(R (R Z7465 u16 16) u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3353,Z7742,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4679,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),Z5488,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2336 45),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z273,Z3589,Z273,Z273⟩,⟨(R u93 Z1083 93),(R (R Z4874 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1826,Z5657,Z1826,Z1826⟩,⟨(R u113 Z2556 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3843,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1251,Z5093,Z1251,Z1251⟩,⟨(R u103 Z2006 103),(R Z6026 u128 128),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2783,(R (R Z7413 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z557,(R (R Z4245 u62 62) u126 126),Z557,Z557⟩,⟨(R u124 Z1443 124),Z5238,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2182,Z6770,Z2182,Z2182⟩,⟨(R Z2971 u62 62),(R (R (R Z7482 u16 16) u80 80) u128 128),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3427,(R Z7818 u108 108),(R u65 Z118 65)⟩,⟨Z926,Z4744,Z926,Z926⟩,⟨(R (R Z1656 u80 80) u128 128),Z5533,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2456,(R (R Z6975 u24 24) u108 108),Z2456,Z2456⟩⟩,⟨⟨Z293,Z3641,Z293,Z293⟩,⟨Z1136,Z4968,Z1136,Z1136⟩,⟨Z1850,Z5708,Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z475,Z4004,Z475,Z475⟩,⟨Z1318,Z5120,Z1318,Z1318⟩,⟨Z2043,(R (R Z6318 u16 16) u80 80),Z2043,Z2043⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z580,Z4398,Z580,Z580⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5266 u62 62) u126 126),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2214,(R (R Z6791 u16 16) u80 80),Z2214,Z2214⟩,⟨(R u127 (R u124 Z3026 124) 127),(R (R Z7577 u24 24) u128 128),(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 (R u29 Z3124 29) 45),(R Z7650 u24 24),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4475,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z5429 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2260,Z6840,Z2260,Z2260⟩⟩,⟨⟨(R u84 Z175 84),Z3493,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1017 84),Z4802,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1754,(R (R Z5582 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3733,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1183,Z5014,Z1183,Z1183⟩,⟨Z1931,(R (R Z5748 u62 62) u126 126),Z1931,Z1931⟩,⟨(R u124 Z2665 124),Z7344,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z505,Z4108,Z505,Z505⟩,⟨Z1369,Z5161,Z1369,Z1369⟩,⟨Z2069,(R Z6507 u108 108),Z2069,Z2069⟩,⟨(R Z2866 u24 24),(R (R (R Z7452 u16 16) u80 80) u128 128),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3323,(R (R (R Z7672 u24 24) u108 108) u128 128),(R u1 Z42 1)⟩,⟨(R Z745 u16 16),Z4568,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1552 u126 126),Z5457,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2314 109),Z6869,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z244,Z3542,Z244,Z244⟩,⟨(R u84 Z1035 84),Z4838,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u103 Z1798 103),Z5618,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2526 49),Z7180,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3793,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1235,Z5061,Z1235,Z1235⟩,⟨Z1963,(R (R Z5809 u62 62) u126 126),Z1963,Z1963⟩,⟨Z2747,(R (R Z7401 u16 16) u80 80),Z2747,Z2747⟩⟩,⟨⟨Z542,Z4202,Z542,Z542⟩,⟨Z1412,Z5218,Z1412,Z1412⟩,⟨Z2136,(R Z6736 u24 24),Z2136,Z2136⟩,⟨(R u113 Z2921 113),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3373,(R Z7752 u108 108),(R u1 Z90 1)⟩,⟨Z883,(R (R Z4702 u62 62) u126 126),Z883,Z883⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5495,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2359 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z281,Z3595,Z281,Z281⟩,⟨Z1113,(R (R Z4896 u62 62) u126 126),Z1113,Z1113⟩,⟨Z1830,Z5668,Z1830,Z1830⟩,⟨Z2575,(R Z7227 u24 24),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z408 1),Z3854,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1261 29),(R (R Z5100 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2015 103),(R Z6123 u24 24),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2787,(R (R Z7417 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z561,Z4314,Z561,Z561⟩,⟨(R u84 Z1447 84),(R (R Z5245 u62 62) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2186 u108 108),(R Z6778 u128 128),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2986 124),(R (R (R Z7487 u16 16) u80 80) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3439,(R (R Z7831 u108 108) u128 128),(R u65 Z128 65)⟩,⟨Z936,Z4753,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5544,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2460 u16 16),Z6996,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z297,Z3651,Z297,Z297⟩,⟨Z1143,(R (R Z4977 u62 62) u126 126),Z1143,Z1143⟩,⟨Z1860,Z5713,Z1860,Z1860⟩,⟨(R u113 Z2615 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z483,Z4030,Z483,Z483⟩,⟨Z1325,Z5127,Z1325,Z1325⟩,⟨Z2047,(R (R Z6330 u16 16) u80 80),Z2047,Z2047⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z7434 u16 16) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4413 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1471 29),(R (R Z5275 u62 62) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2231,(R Z6806 u24 24),Z2231,Z2231⟩,⟨(R u127 (R u124 Z3031 124) 127),(R Z7613 u108 108),(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7654 u24 24),(R u65 Z29 65)⟩,⟨(R Z692 u16 16),Z4500,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1501 29),Z5434,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2297 45),(R Z6847 u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z182,Z3500,Z182,Z182⟩,⟨(R u84 Z1021 84),Z4809,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1759,Z5594,Z1759,Z1759⟩,⟨(R u113 Z2511 113),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z343,Z3756,Z343,Z343⟩,⟨Z1195,Z5023,Z1195,Z1195⟩,⟨Z1940,Z5757,Z1940,Z1940⟩,⟨(R u124 (R u84 Z2672 84) 124),(R Z7363 u108 108),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z509,Z4124,Z509,Z509⟩,⟨Z1381,Z5179,Z1381,Z1381⟩,⟨Z2076,(R Z6706 u128 128),Z2076,Z2076⟩,⟨Z2876,(R (R Z7456 u16 16) u80 80),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3328,(R (R Z7684 u24 24) u128 128),(R u65 Z62 65)⟩,⟨(R Z771 u80 80),Z4595,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1556 29),Z5464,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2324 109),(R Z6889 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z259,Z3574,Z259,Z259⟩,⟨(R u84 Z1039 84),Z4852,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1815,Z5634,Z1815,Z1815⟩,⟨(R u49 Z2532 49),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z383,Z3800,Z383,Z383⟩,⟨(R u84 Z1240 84),Z5066,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1969,(R (R Z5848 u62 62) u126 126),Z1969,Z1969⟩,⟨Z2764,(R (R Z7405 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z546,Z4212,Z546,Z546⟩,⟨Z1419,Z5226,Z1419,Z1419⟩,⟨Z2152,(R Z6752 u24 24),Z2152,Z2152⟩,⟨(R u113 Z2939 113),(R (R (R (R Z7473 u16 16) u80 80) u108 108) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3385,(R (R Z7781 u108 108) u128 128),(R u1 Z100 1)⟩,⟨(R Z906 u20 20),(R (R Z4715 u62 62) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1628 u24 24),(R (R Z5504 u62 62) u126 126),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2381 u126 126),(R (R Z6943 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z285,Z3615,Z285,Z285⟩,⟨(R Z1118 u24 24),(R (R Z4919 u62 62) u126 126),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1834,(R (R Z5678 u62 62) u126 126),Z1834,Z1834⟩,⟨(R u49 Z2579 49),Z7240,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),Z5108,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z6291 u128 128),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R (R Z7422 u16 16) u80 80) u128 128),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z565,(R (R Z4363 u62 62) u126 126),Z565,Z565⟩,⟨Z1451,Z5253,Z1451,Z1451⟩,⟨Z2197,(R (R Z6782 u16 16) u80 80),Z2197,Z2197⟩,⟨(R Z2997 u126 126),(R Z7547 u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨Z146,Z3455,Z146,Z146⟩,⟨(R Z958 u20 20),Z4758,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5554,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),(R Z7035 u128 128),(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128)⟩⟩,⟨⟨Z306,Z3679,Z306,Z306⟩,⟨Z1148,Z4986,Z1148,Z1148⟩,⟨Z1867,Z5720,Z1867,Z1867⟩,⟨Z2628,(R (R (R Z7306 u16 16) u80 80) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z491,(R (R Z4044 u62 62) u126 126),Z491,Z491⟩,⟨Z1342,Z5139,Z1342,Z1342⟩,⟨(R Z2053 u39 39),(R (R Z6343 u16 16) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2843,(R (R Z7438 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z594,Z4428,Z594,Z594⟩,⟨(R u29 Z1475 29),(R (R Z5283 u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6820 u24 24),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u124 Z3035 124),(R Z7634 u24 24),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3093 124),(R Z7643 u24 24),(R u1 Z11 1)⟩,⟨(R Z615 u108 108),Z4448,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1484 93),Z5299,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2246,(R Z6826 u24 24),Z2246,Z2246⟩⟩,⟨⟨(R Z164 u20 20),Z3463,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z969 84),Z4772,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1735,Z5568,Z1735,Z1735⟩,⟨(R u49 Z2492 49),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z328,Z3716,Z328,Z328⟩,⟨(R Z1170 u24 24),Z5002,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z1880 45),Z5734,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z7332 u24 24),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z498,Z4068,Z498,Z498⟩,⟨Z1356,(R (R Z5146 u62 62) u126 126),Z1356,Z1356⟩,⟨(R u103 Z2061 103),(R Z6446 u128 128),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2852,(R (R Z7444 u16 16) u80 80),Z2852,Z2852⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z3285 u60 60) u62 62) u63 63),(R Z7661 u24 24),Z35⟩,⟨Z714,Z4531,Z714,Z714⟩,⟨(R u29 Z1508 29),Z5443,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2303 45),Z6857,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z189,Z3528,Z189,Z189⟩,⟨(R u84 Z1027 84),Z4819,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1765,Z5603,Z1765,Z1765⟩,⟨(R u113 Z2517 113),Z7128,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z353,Z3762,Z353,Z353⟩,⟨(R u84 Z1228 84),(R (R Z5045 u62 62) u126 126),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1948,(R (R Z5781 u62 62) u126 126),Z1948,Z1948⟩,⟨(R u113 Z2713 113),(R (R Z7382 u108 108) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z519,Z4154,Z519,Z519⟩,⟨Z1403,Z5209,Z1403,Z1403⟩,⟨(R u109 Z2110 109),(R Z6719 u24 24),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2888 u128 128),(R (R Z7462 u16 16) u80 80),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3341,(R Z7734 u108 108),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4666 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z5475,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2331 45),(R Z6931 u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z265,Z3581,Z265,Z265⟩,⟨(R u93 Z1070 93),(R (R Z4866 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1823,(R (R Z5645 u62 62) u126 126),Z1823,Z1823⟩,⟨(R u113 Z2553 113),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z395,Z3829,Z395,Z395⟩,⟨(R u84 Z1245 84),Z5089,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1975,(R (R Z5970 u16 16) u80 80),Z1975,Z1975⟩,⟨Z2779,(R (R (R Z7410 u16 16) u80 80) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z554,Z4232,Z554,Z554⟩,⟨Z1440,(R (R Z5233 u62 62) u126 126),Z1440,Z1440⟩,⟨Z2171,(R (R Z6764 u16 16) u80 80),Z2171,Z2171⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7479 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3401,(R (R Z7802 u108 108) u128 128),(R u65 Z115 65)⟩,⟨(R u84 Z923 84),Z4739,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1653 u80 80),Z5527,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2440,(R Z6972 u24 24),Z2440,Z2440⟩⟩,⟨⟨Z290,Z3620,Z290,Z290⟩,⟨Z1133,(R (R Z4935 u62 62) u126 126),Z1133,Z1133⟩,⟨Z1845,Z5698,Z1845,Z1845⟩,⟨(R u49 Z2591 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z466,Z3888,Z466,Z466⟩,⟨Z1309,Z5116,Z1309,Z1309⟩,⟨Z2030,(R (R Z6307 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u127 (R u103 Z2821 103) 127),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨Z574,Z4382,Z574,Z574⟩,⟨(R u84 Z1456 84),Z5261,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2211,(R (R Z6787 u16 16) u80 80),Z2211,Z2211⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R Z7571 u24 24) u108 108),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 (R Z3102 u108 108) 124),(R Z7647 u24 24),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4464 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),(R (R Z5308 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2253,Z6830,Z2253,Z2253⟩⟩,⟨⟨Z172,Z3488,Z172,Z172⟩,⟨Z980,(R (R Z4782 u62 62) u126 126),Z980,Z980⟩,⟨Z1751,(R (R Z5575 u62 62) u126 126),Z1751,Z1751⟩,⟨(R u49 Z2499 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3724,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1179,Z5007,Z1179,Z1179⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5741 u62 62) u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u84 Z2661 84),(R Z7338 u24 24),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z502,Z4083,Z502,Z502⟩,⟨Z1360,(R (R Z5155 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u103 Z2065 103),(R Z6475 u24 24),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2863 u24 24),(R (R Z7448 u16 16) u80 80),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3319,(R (R Z7667 u24 24) u108 108),(R u1 Z39 1)⟩,⟨(R Z721 u80 80),(R (R Z4547 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2307 45),(R Z6864 u108 108),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3536,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1032 84),Z4829,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1791 u39 39),Z5610,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2523 49),Z7158,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z366,Z3767,Z366,Z366⟩,⟨(R u84 Z1232 84),Z5058,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1957,(R (R Z5800 u62 62) u126 126),Z1957,Z1957⟩,⟨Z2734,(R (R Z7398 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z536,(R (R Z4184 u62 62) u126 126),Z536,Z536⟩,⟨Z1409,Z5213,Z1409,Z1409⟩,⟨(R u109 Z2122 109),(R Z6724 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2892 u128 128),(R (R Z7466 u16 16) u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3355,Z7743,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4686 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),Z5489,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2338 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z275,Z3591,Z275,Z275⟩,⟨Z1091,Z4885,Z1091,Z1091⟩,⟨Z1827,Z5658,Z1827,Z1827⟩,⟨(R u113 Z2557 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z402,Z3847,Z402,Z402⟩,⟨Z1254,Z5095,Z1254,Z1254⟩,⟨(R u103 Z2009 103),(R Z6054 u24 24),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2784 u126 126),(R (R Z7414 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z558,(R (R Z4246 u62 62) u126 126),Z558,Z558⟩,⟨(R u84 Z1444 84),Z5240,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2183 u108 108),Z6771,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7484 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3430,(R Z7823 u108 108),(R u65 Z125 65)⟩,⟨Z927,Z4745,Z927,Z927⟩,⟨(R (R Z1657 u80 80) u128 128),Z5535,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2457 u16 16),(R Z6976 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z294,Z3642,Z294,Z294⟩,⟨Z1137,Z4969,Z1137,Z1137⟩,⟨Z1854,Z5710,Z1854,Z1854⟩,⟨(R u113 Z2605 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z476,Z4006,Z476,Z476⟩,⟨Z1321,Z5122,Z1321,Z1321⟩,⟨Z2044,(R (R Z6319 u16 16) u80 80),Z2044,Z2044⟩,⟨(R u103 Z2829 103),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z581,Z4400,Z581,Z581⟩,⟨(R u29 Z1468 29),Z5268,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2215,(R (R (R Z6792 u16 16) u80 80) u128 128),Z2215,Z2215⟩,⟨(R u124 Z3028 124),(R Z7596 u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u45 (R u29 Z3125 29) 45),(R (R Z7651 u24 24) u128 128),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4488,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),Z5431,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2266 u60 60),(R Z6841 u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z176,Z3495,Z176,Z176⟩,⟨(R u84 Z1018 84),Z4803,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1755,Z5589,Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z340,Z3735,Z340,Z340⟩,⟨Z1184,Z5017,Z1184,Z1184⟩,⟨Z1934,Z5754,Z1934,Z1934⟩,⟨(R u124 Z2668 124),Z7345,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z506,(R (R Z4114 u62 62) u126 126),Z506,Z506⟩,⟨Z1370,(R (R Z5163 u62 62) u126 126),Z1370,Z1370⟩,⟨Z2072,Z6563,Z2072,Z2072⟩,⟨Z2867,(R (R Z7453 u16 16) u80 80),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,(R Z7673 u24 24),(R u1 Z43 1)⟩,⟨(R Z746 u16 16),(R (R Z4582 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1553,Z5458,Z1553,Z1553⟩,⟨(R u109 Z2315 109),Z6875,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z247,Z3564,Z247,Z247⟩,⟨(R u84 Z1036 84),Z4842,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1800,Z5619,Z1800,Z1800⟩,⟨(R u49 Z2529 49),(R Z7181 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3794,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1237,Z5062,Z1237,Z1237⟩,⟨Z1965,(R (R Z5812 u62 62) u126 126),Z1965,Z1965⟩,⟨Z2750,(R (R Z7402 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z543,Z4204,Z543,Z543⟩,⟨Z1413,(R (R Z5220 u62 62) u126 126),Z1413,Z1413⟩,⟨Z2140,Z6738,Z2140,Z2140⟩,⟨(R u113 Z2927 113),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3375,(R (R Z7753 u108 108) u128 128),(R u1 Z91 1)⟩,⟨Z900,(R (R Z4703 u62 62) u126 126),Z900,Z900⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5497 u62 62) u126 126),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2360 109),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z282,Z3596,Z282,Z282⟩,⟨Z1114,(R (R Z4899 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1831,(R (R Z5670 u62 62) u126 126),Z1831,Z1831⟩,⟨(R u49 Z2576 49),(R Z7229 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z429,Z3855,Z429,Z429⟩,⟨(R u93 Z1281 93),Z5103,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2016 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2791,(R (R Z7418 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z562,Z4317,Z562,Z562⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5247,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2187,(R (R Z6779 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u124 Z2987 124),(R (R (R Z7488 u16 16) u80 80) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3451,Z7833,(R u65 Z129 65)⟩,⟨Z953,Z4754,Z953,Z953⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5545,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2461 u16 16),(R Z7009 u108 108),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z299,Z3672,Z299,Z299⟩,⟨Z1144,Z4980,Z1144,Z1144⟩,⟨Z1863,(R (R Z5715 u62 62) u126 126),Z1863,Z1863⟩,⟨(R u113 Z2616 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z486,Z4034,Z486,Z486⟩,⟨Z1327,Z5129,Z1327,Z1327⟩,⟨Z2048,(R (R Z6338 u16 16) u80 80),Z2048,Z2048⟩,⟨Z2840,(R (R Z7435 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4414 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1472 29),Z5278,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2235,(R Z6817 u128 128),Z2235,Z2235⟩,⟨(R u127 (R u124 Z3032 124) 127),(R (R Z7617 u108 108) u128 128),(R u127 (R u124 Z3032 124) 127),(R u127 (R u124 Z3032 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z7655 u24 24),(R u65 Z30 65)⟩,⟨(R Z693 u16 16),(R (R Z4506 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1502 29),Z5436,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2298 45),(R Z6849 u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3501,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1022 84),(R (R Z4811 u62 62) u126 126),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1760,(R (R Z5596 u62 62) u126 126),Z1760,Z1760⟩,⟨(R u113 Z2512 113),(R Z7110 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3758,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1196,(R (R Z5027 u62 62) u126 126),Z1196,Z1196⟩,⟨Z1943,(R (R Z5759 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u84 Z2673 84),(R Z7370 u108 108),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z510,Z4134,Z510,Z510⟩,⟨Z1383,(R (R Z5181 u62 62) u126 126),Z1383,Z1383⟩,⟨Z2082,Z6713,Z2082,Z2082⟩,⟨Z2878,(R (R Z7457 u16 16) u80 80),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3333,(R (R Z7686 u24 24) u128 128),(R u65 Z63 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4605,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1564 29),Z5467,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2326 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z261,Z3575,Z261,Z261⟩,⟨(R u84 Z1040 84),Z4855,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1818,(R (R Z5636 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2549 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z385,Z3818,Z385,Z385⟩,⟨Z1241,Z5067,Z1241,Z1241⟩,⟨Z1971,Z5853,Z1971,Z1971⟩,⟨Z2770,(R (R Z7406 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z547,Z4214,Z547,Z547⟩,⟨Z1425,Z5228,Z1425,Z1425⟩,⟨Z2157,Z6756,Z2157,Z2157⟩,⟨(R Z2942 u125 125),(R (R Z7474 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3392,(R Z7797 u108 108),(R u1 Z101 1)⟩,⟨(R Z907 u20 20),(R (R Z4716 u62 62) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1629 u16 16),Z5516,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u45 Z2383 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z286,Z3616,Z286,Z286⟩,⟨(R Z1119 u24 24),Z4926,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1835,Z5689,Z1835,Z1835⟩,⟨(R u49 Z2586 49),(R Z7271 u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),Z5110,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z6294 u16 16) u80 80),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u127 Z2815 127),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z567,(R (R Z4364 u62 62) u126 126),Z567,Z567⟩,⟨(R u124 Z1452 124),Z5254,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2198,(R (R Z6783 u16 16) u80 80),Z2198,Z2198⟩,⟨Z2999,(R (R Z7551 u108 108) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z148,Z3456,Z148,Z148⟩,⟨(R Z959 u20 20),Z4759,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5555,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R Z7038 u16 16) u80 80),(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩⟩,⟨⟨Z308,Z3689,Z308,Z308⟩,⟨Z1160,Z4987,Z1160,Z1160⟩,⟨(R Z1868 u108 108),Z5721,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2649 u60 60),Z7315,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z492,Z4050,Z492,Z492⟩,⟨Z1347,Z5141,Z1347,Z1347⟩,⟨(R u103 Z2057 103),(R (R (R Z6345 u16 16) u80 80) u128 128),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2845,(R (R Z7439 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨Z599,Z4429,Z599,Z599⟩,⟨(R u29 Z1476 29),Z5292,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6821 u24 24),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u127 Z3044 127),(R Z7635 u24 24),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35950 ok35950)
