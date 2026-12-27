import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s33146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 57349) (lf 57349)) (node (lf 1026919682631049378) (lf 109961766567966) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 118210990497927) (lf 1071941932593037320) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 7969669056758351577100) (lf 15638241477) (lf 15638241477))) (node (node (lf 7305658333200028598407) (lf 3195253) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 123158724870216) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 1130533258775068692) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 8781623034677966864398) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938927759) (lf 1008895937332641822) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015777091735) (lf 7527055302971760164908) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470204565) (lf 1130517868027969592) (lf 134704470204565) (lf 134704470204565)) (node (lf 69827109511255) (lf 8707800041680603316260) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10256777044238822162438) (lf 711647911196475408) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980091061) (lf 9150539929242110165056) (lf 16980091061) (lf 16980091061)) (node (lf 1663131) (lf 1130538761970434152) (lf 1663131) (lf 1663131)) (node (lf 1711436585663037500) (lf 9002983999846767853648) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1335431) (lf 3260741) (lf 1335431) (lf 1335431)) (node (lf 3825524773) (lf 123156845821996) (lf 3825524773) (lf 3825524773)) (node (lf 57730333745223) (lf 891797947766325260) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 8560117989505461846028) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 385041) (lf 17046683726) (lf 385041) (lf 385041)) (node (lf 61028197523471) (lf 1071941933532561430) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040960209) (lf 7231862349700968775702) (lf 16040960209) (lf 16040960209))) (node (node (lf 1140957193) (lf 95668451000366) (lf 1140957193) (lf 1140957193)) (node (lf 1515577) (lf 7896125292435443646508) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 1044942876092203076) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310323383) (lf 8560172046994641551398) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1286299) (lf 7822230214356251344912) (lf 1286299) (lf 1286299)) (node (lf 12953575607) (lf 9150539933640156676168) (lf 12953575607) (lf 12953575607)) (node (lf 17114587295) (lf 7674485120582419595272) (lf 17114587295) (lf 17114587295)) (lf 16980385985))) (node (node (node (lf 9463472261) (lf 3342673) (lf 9463472261) (lf 9463472261)) (node (lf 860217) (lf 105565196386356) (lf 860217) (lf 860217)) (node (lf 110514274869385) (lf 738675560569667598) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016103) (lf 6789068429939049660430) (lf 16712016103) (lf 16712016103))) (node (node (lf 95118293049483) (lf 13087637548) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864341) (lf 9297870667660967264284) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396644407632502259728) (lf 1044925283906158628) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16309182643) (lf 7305658340891777351716) (lf 16309182643) (lf 16309182643))) (node (node (lf 1543675923) (lf 116561319460942) (lf 1543675923) (lf 1543675923)) (node (lf 136351858475188) (lf 9298023799943902789678) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332287348809) (lf 1071965573368102982) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528306077785) (lf 7969930289725995352120) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12819095695) (lf 9150485859658302554128) (lf 12819095695) (lf 12819095695)) (node (lf 1581241) (lf 9372081013107238862932) (lf 1581241) (lf 1581241)) (node (lf 942183) (lf 7969741112153366380552) (lf 942183) (lf 942183)) (lf 3547567))) (node (node (node (lf 1543626759) (lf 3342691) (lf 1543626759) (lf 1543626759)) (node (lf 130303739125925) (lf 136351656640566) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 1071941932995690510) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429788191944845590604) (lf 9076536752677232869390) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7527046286980976582794) (lf 16912769148) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134702859460757) (lf 7084324430306089467934) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309182611) (lf 1130517866820010022) (lf 16309182611) (lf 16309182611)) (node (lf 139104933028053) (lf 7305793448880598712356) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117110136283283) (lf 95667175669776) (lf 117110136283283) (lf 117110136283283)) (node (lf 1400987) (lf 7527172400960118521908) (lf 1400987) (lf 1400987)) (node (lf 123709622493385) (lf 1130538760359821392) (lf 123709622493385) (lf 123709622493385)) (node (lf 16712114409) (lf 8560181070686570725444) (lf 16712114409) (lf 16712114409))) (node (node (lf 1008911880251736208) (lf 98966515908636) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 117111478853765) (lf 747682759421771784) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 7969885227341442498568) (lf 1990851) (lf 1990851)) (lf 3162391)))) (node (node (node (node (lf 90119) (lf 3473717) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 117658348077086) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 1107970729612066824) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676901) (lf 7305649320498383061004) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205138888510980100) (lf 3277175) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131404458746023) (lf 13690847308) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871693) (lf 1130494776001740822) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324303) (lf 7231862348601457147924) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 711647915559436422) (lf 878297596391964716) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 100617327796375) (lf 7527082324569524437036) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098995421161226388) (lf 1062950677531951160) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975031351) (lf 8560262117887677497380) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118208171532435) (lf 7084324422609508073488) (lf 118208171532435) (lf 118208171532435)) (node (lf 9298023808193998979228) (lf 9371909865326282195008) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1024097) (lf 1130537662727225452) (lf 1024097) (lf 1024097)) (node (lf 210015244697662) (lf 9003056061838852423768) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 1597579) (lf 3211591) (lf 1597579) (lf 1597579)) (node (lf 319497) (lf 98967723868206) (lf 319497) (lf 319497)) (node (lf 57729796874309) (lf 972862741059141644) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 9076626823570268815372) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 13087408144) (lf 1155085) (lf 1155085)) (node (lf 4362444817) (lf 138552693194836) (lf 4362444817) (lf 4362444817)) (node (lf 53331750412365) (lf 1130538756467507222) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941737) (lf 8560027923010472411158) (lf 1941737) (lf 1941737))) (node (node (lf 10035389073414974177288) (lf 1135002774548742190) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362543159) (lf 9371864818334892130348) (lf 4362543159) (lf 4362543159)) (node (lf 135804653068487) (lf 1071964473856475204) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372063017957968363702) (lf 8560262118987189125158) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1286173) (lf 819734302253563920) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 9298276015816687157320) (lf 12819292319) (lf 12819292319)) (node (lf 193520556769360) (lf 6789140484234552836104) (lf 193520556769360) (lf 193520556769360)) (lf 1144052860462039232))) (node (node (node (lf 10000375941) (lf 3277145) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 117659824472116) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 1130504671069667342) (lf 128107668906183) (lf 128107668906183)) (node (lf 16712016073) (lf 7969669057857863204878) (lf 16712016073) (lf 16712016073))) (node (node (lf 95117487743109) (lf 12886237248) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593222676) (lf 8264916049926136627228) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912724066449) (lf 1071946881670430756) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329415253) (lf 8707610890496253411364) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161191059) (lf 139651063988302) (lf 14161191059) (lf 14161191059)) (node (lf 1564861) (lf 7896107279136445759534) (lf 1564861) (lf 1564861)) (node (lf 66526963769429) (lf 1130538759688732742) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466164312) (lf 9076734934150581715000) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12953313437) (lf 963849490866487312) (lf 12953313437) (lf 12953313437)) (node (lf 1630403) (lf 9298276029010826690656) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 7305739390291907379208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326217))) (node (node (node (lf 4764917767) (lf 3260777) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 112163071557696) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 698140415546802196) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726061) (lf 7305739393590442262542) (lf 15906726061) (lf 15906726061))) (node (node (lf 25840603766799) (lf 783715955829489692) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424759956) (lf 7379481342685233922078) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 1130531060959739942) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461525) (lf 8781532974780047196196) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136283269) (lf 109960827043856) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548349) (lf 9298167918430513791028) (lf 1548349) (lf 1548349)) (node (lf 1117015867454570708) (lf 1130533263338471512) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905641238713) (lf 8560262135479863541828) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 319523) (lf 112160655638556) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 882790748243132424) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 8560226073697495678984) (lf 1876069) (lf 1876069)) (lf 3440927)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338427527) (lf 139648580960286) (lf 127005338427527) (lf 127005338427527)) (node (lf 1646665) (lf 738675560435449868) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 8781388846397831544844) (lf 1892455) (lf 1892455))) (node (node (lf 900799099506311300) (lf 3506553) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1071952929991475342) (lf 136353133035596) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062963875027697860) (lf 891797948437413910) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040943791) (lf 8781388850795878055956) (lf 16040943791) (lf 16040943791))) (node (node (lf 783713206178758790) (lf 918841537910636588) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505322647) (lf 8265006130714777223212) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106488855) (lf 1130537659237564472) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204444672215) (lf 8781695104366632828964) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782210711) (lf 7084333429808762830864) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592287) (lf 9372081002112122585152) (lf 4362592287) (lf 4362592287)) (node (lf 1024077) (lf 1130538762373087342) (lf 1024077) (lf 1024077)) (node (lf 2089213) (lf 9076861061328427384936) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 7046750217) (lf 11677581358) (lf 7046750217) (lf 7046750217)) (node (lf 57729259970569) (lf 1062934733606715404) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 8707836057283482812428) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217707533) (lf 918841536031588368) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282405043) (lf 138552827412566) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412305) (lf 1130504672546062372) (lf 53331750412305) (lf 53331750412305)) (node (lf 130857723298000) (lf 9002839852772854530070) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 114908697059465) (lf 109964249645128) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524816023605) (lf 9150395804158429397038) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798002144061571222) (lf 936857584546742342) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372058511608756486326) (lf 7674728341350577111096) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 103914386137229) (lf 9371765723749927010320) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325151) (lf 9372081008709192351820) (lf 17114325151) (lf 17114325151)) (node (lf 15101272273) (lf 7969732104954111623176) (lf 15101272273) (lf 15101272273)) (lf 3219847))) (node (node (node (lf 13221666949) (lf 3375457) (lf 13221666949) (lf 13221666949)) (node (lf 11745452171) (lf 139650057355316) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035269) (lf 1130512367651176462) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 7231862345302922264590) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552868493) (lf 13423370312) (lf 112711552868493) (lf 112711552868493)) (node (lf 99517816152213) (lf 7896071240443822080028) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027399313) (lf 1130538757407031332) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 7231952429390097743908) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 1144037461594194016) (lf 1220629) (lf 1220629)) (node (lf 2056381) (lf 9298077843139431333934) (lf 2056381) (lf 2056381)) (node (lf 12691792317210438565960) (lf 1130531063778312272) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905775554793) (lf 9076770962947600744504) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15101075615) (lf 9298113855443775946768) (lf 15101075615) (lf 15101075615)) (node (lf 97926681115943860034904130) (lf 698136016694919176) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876163) (lf 8781478916191355863048) (lf 1876163) (lf 1876163)) (lf 3162383))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763674252) (lf 123158187999296) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13758980235) (lf 1130504671472320532) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 8781478919489890746382) (lf 16980484325) (lf 16980484325))) (node (node (lf 43433863667727) (lf 954870333855924252) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 9150449838557864919070) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 1130534359494672422) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298276040563618513108) (lf 7969885242734605287460) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 954862087049461892) (lf 117657408552976) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389140541) (lf 8265105215404137693238) (lf 8389140541) (lf 8389140541)) (node (lf 1827027) (lf 1130538760896692312) (lf 1827027) (lf 1827027)) (node (lf 16711884985) (lf 7969930297422576746566) (lf 16711884985) (lf 16711884985))) (node (node (lf 1466531) (lf 123155772080156) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 936833943771676680) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 9076861008551869251592) (lf 7047258149) (lf 7047258149)) (lf 3162407)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 112161729380396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 828747552983023628) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 7231952416195958210572) (lf 7047274535) (lf 7047274535))) (node (node (lf 109960827576452) (lf 3416479) (lf 109960827576452) (lf 109960827576452)) (node (lf 385069) (lf 14362001486) (lf 385069) (lf 385069)) (node (lf 1062963875027648652) (lf 1044920335768289302) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 140203773452463) (lf 9002839851673342902292) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44531361898509) (lf 864786796906020910) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925142) (lf 7822320301741961707564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415315) (lf 936856485035114564) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310421719) (lf 9076870031144286797860) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870386419851410) (lf 7895990169053459496976) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341879) (lf 954873077803106376) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 7674476113383164837896) (lf 17114603743) (lf 17114603743)) (lf 2089153))) (node (node (node (lf 1409392645) (lf 3211601) (lf 1409392645) (lf 1409392645)) (node (lf 3825508361) (lf 136351119769646) (lf 3825508361) (lf 3825508361)) (node (lf 57730333745161) (lf 1130537656284774412) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 8781713105571002810380) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017446539126980612) (lf 13087506460) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308953267) (lf 139653010145376) (lf 16308953267) (lf 16308953267)) (node (lf 12396644407632502292552) (lf 1130512369127571492) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16443662547) (lf 9076734915458884042774) (lf 16443662547) (lf 16443662547))) (node (node (lf 14026940557) (lf 954875284275494988) (lf 14026940557) (lf 14026940557)) (node (lf 136901614297269) (lf 9150404811357684154414) (lf 136901614297269) (lf 136901614297269)) (node (lf 1777753) (lf 1044943975603830854) (lf 1777753) (lf 1777753)) (node (lf 66528440393785) (lf 8560181064089500958776) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 157234323775502) (lf 7527172381168909221904) (lf 157234323775502) (lf 157234323775502)) (node (lf 12953575609) (lf 9298122900026426048596) (lf 12953575609) (lf 12953575609)) (node (lf 876645) (lf 6789149491433807593480) (lf 876645) (lf 876645)) (lf 3293443))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 3020201997) (lf 12214452278) (lf 3020201997) (lf 3020201997)) (node (lf 128106595131529) (lf 1044920335231418382) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 8560027918612425900046) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552966797) (lf 14362001475) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973625493) (lf 9298077833243826683932) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 1130511269750145062) (lf 16309199059) (lf 16309199059)) (node (lf 136905641320629) (lf 8560118002699601379364) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182981046450943836164) (lf 1144052856904466556) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 2056383) (lf 9150539919346505515054) (lf 2056383) (lf 2056383)) (node (lf 119311441764553) (lf 1130534362313244752) (lf 119311441764553) (lf 119311441764553)) (node (lf 16712130745) (lf 9003083065844430651448) (lf 16712130745) (lf 16712130745))) (node (node (lf 15101075601) (lf 9372062961325334003728) (lf 15101075601) (lf 15101075601)) (node (lf 97926681115943859833552900) (lf 698140414741495816) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 7674728314962298044424) (lf 1892547) (lf 1892547)) (lf 3326223))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 3154436111) (lf 112163608428616) (lf 3154436111) (lf 3154436111)) (node (lf 59928820162629) (lf 1130522263658627092) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484269) (lf 8781541969884674048014) (lf 16980484269) (lf 16980484269))) (node (node (lf 81605370723245044590043146) (lf 1144003926019784732) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 65424633159703) (lf 9298122870339612098590) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319253) (lf 882806692436803640) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298262528114529304756) (lf 9002902910864219226148) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 30238650327059) (lf 139647641436176) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953559221) (lf 7822338327135587500096) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 1130534363923857512) (lf 1728715) (lf 1728715)) (node (lf 2089211) (lf 8781623065464292442182) (lf 2089211) (lf 2089211))) (node (node (lf 99517413499013) (lf 94568603549726) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 1044920334828765192) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 7969633027961332547596) (lf 7852564549) (lf 7852564549)) (lf 3309863))))) (node (node (node (node (node (lf 90117) (lf 3244337) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 112160789856286) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007083520135) (lf 1130534357481406472) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241445) (lf 6125057699778824273932) (lf 15638241445) (lf 15638241445))) (node (node (lf 1122313) (lf 3309941) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 136352864600136) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082829) (lf 1130537656821645332) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127393965) (lf 9076770939857856561166) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911371) (lf 1008913529518686238) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107859607) (lf 783720898397323308) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098997070630109380) (lf 1130522266074546232) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69827109511223) (lf 8781587017975575740452) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10256777044239291965446) (lf 8264852992934283558928) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12684992669) (lf 9298113881832055013440) (lf 12684992669) (lf 12684992669)) (node (lf 1126021966727823514) (lf 1071986464089030764) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 16980549869) (lf 9076770976141740277840) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 2617548809) (lf 136350985551916) (lf 2617548809) (lf 2617548809)) (node (lf 48933166964745) (lf 1130512367516958732) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 8707691942095406694412) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 4362461201) (lf 117661971955796) (lf 4362461201) (lf 4362461201)) (node (lf 1504246261309030414) (lf 1130534358420930582) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 1958121) (lf 7305649325995941199894) (lf 1958121) (lf 1958121))) (node (node (lf 44531361882121) (lf 107214061289518) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558581) (lf 8265060173910305767468) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415255) (lf 1130531062973005892) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310192311) (lf 7969885243834116915238) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302683) (lf 9150395787665754980368) (lf 1302683) (lf 1302683)) (node (lf 12953575599) (lf 9298113886230101524552) (lf 12953575599) (lf 12953575599)) (node (lf 1144037465621446814) (lf 7969633025762309292040) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 2040033))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 860169) (lf 109963242962996) (lf 860169) (lf 860169)) (node (lf 119311039013063) (lf 1130493675953225742) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638257865) (lf 6051207674188580175886) (lf 15638257865) (lf 15638257865))) (node (node (lf 112710479093899) (lf 13087653934) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987297813) (lf 7527046286976412385308) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396644407632368042000) (lf 1130531060825522212) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9224480056519836713138) (lf 7674593222366639472676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422740499) (lf 117660831105102) (lf 3422740499) (lf 3422740499)) (node (lf 136352328261814) (lf 9371810776238875213870) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769431) (lf 1130534361642156102) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077753) (lf 8560226100085774745656) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14966579343) (lf 918813494055895056) (lf 14966579343) (lf 14966579343)) (node (lf 565315) (lf 9150593984532266614870) (lf 565315) (lf 565315)) (node (lf 843811) (lf 8560036922513145774088) (lf 843811) (lf 843811)) (lf 3178761))) (node (node (node (lf 2617368583) (lf 3178857) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125901) (lf 138550679928886) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769540) (lf 1130534357884059662) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429720636300764741676) (lf 6789149494732342476814) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7527046286980775231620) (lf 16913031292) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 7895981169550786134046) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929188018558074372242) (lf 972868789379727398) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641205973) (lf 7674728330355460833316) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 99516339626117) (lf 98965710602256) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056363) (lf 7822320306140008218676) (lf 2056363) (lf 2056363)) (node (lf 136903762026697) (lf 1044953871208480856) (lf 136903762026697) (lf 136903762026697)) (node (lf 16712114393) (lf 7969930296323065118788) (lf 16712114393) (lf 16712114393))) (node (node (lf 123158188507280) (lf 100066027552796) (lf 123158188507280) (lf 123158188507280)) (node (lf 125908377247941) (lf 1130494775062216712) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 8560181037701221892104) (lf 1990819) (lf 1990819)) (lf 3277079)))) (node (node (node (node (lf 548871) (lf 3424567) (lf 548871) (lf 548871)) (node (lf 88859811120685952352403462) (lf 123155906297886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035937878814244998) (lf 1130538755527983112) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 7674584201973245181964) (lf 16443547845) (lf 16443547845))) (node (node (lf 110510650499207) (lf 3309943) (lf 110510650499207) (lf 110510650499207)) (node (lf 131403384938639) (lf 116561923440716) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 1130504671606538262) (lf 130306155323589) (lf 130306155323589)) (node (lf 61030076637231) (lf 7305649324896429572116) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 783705509597364358) (lf 810742501865848876) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135801968418983) (lf 7379562415175108132908) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098997070629994644) (lf 1130533261190987832) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 113038991888536552793096246) (lf 8707836070477622345764) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 118209782145171) (lf 7379472327789397770256) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 9298167925027583557696) (lf 1564735) (lf 1564735)) (node (lf 794653) (lf 1108015261108060268) (lf 794653) (lf 794653)) (node (lf 210015244632126) (lf 9076843038133824847960) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 860199) (lf 105564793733166) (lf 860199) (lf 860199)) (node (lf 44535120437257) (lf 1130522263121756172) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 8707754992490189996044) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957888523) (lf 878296495001272336) (lf 24740957888523) (lf 24740957888523)) (node (lf 532497) (lf 139652204838996) (lf 532497) (lf 532497)) (node (lf 44535523155985) (lf 747687708499165220) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906709713) (lf 9002749780780306956310) (lf 15906709713) (lf 15906709713))) (node (node (lf 79724190736521) (lf 918841538447507508) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023607) (lf 963864884029276204) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116066455) (lf 1130534361507938372) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372063017957968232630) (lf 8781623047872106397734) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1946329101) (lf 7896026197850478526480) (lf 1946329101) (lf 1946329101)) (node (lf 17114325175) (lf 9150539935839179931724) (lf 17114325175) (lf 17114325175)) (node (lf 15101321433) (lf 7231862342004387381256) (lf 15101321433) (lf 15101321433)) (lf 3162371))) (node (node (node (lf 11074117765) (lf 3293529) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 123157382692916) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 882790748645785614) (lf 119310502125705) (lf 119310502125705)) (node (lf 1117020816129425608) (lf 9076473702282449567758) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112709673787525) (lf 13087801408) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973740197) (lf 783712102304301084) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206733) (lf 1130534359360454692) (lf 15101206733) (lf 15101206733)) (node (lf 68727597867093) (lf 8781397866791225835556) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013723795) (lf 1117009268907638868) (lf 12013723795) (lf 12013723795)) (node (lf 1548467) (lf 9371846805035894243374) (lf 1548467) (lf 1548467)) (node (lf 66526426865737) (lf 972891879123910736) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872496543863466033208) (lf 8560262128882793775160) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15100797085) (lf 1116971880478785552) (lf 15100797085) (lf 15100797085)) (node (lf 1663171) (lf 9372063005305799114848) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 7674674271766769500168) (lf 1892581) (lf 1892581)) (lf 3178765))) (node (node (node (lf 4765048839) (lf 3309929) (lf 4765048839) (lf 4765048839)) (node (lf 846771849111306380) (lf 12885540928) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262142083443769480) (lf 1130493676355878932) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104127639757) (lf 7674674275065304383502) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43432789811215) (lf 900827138327379996) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002839869819446395028) (lf 783713201815928862) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610133) (lf 1062940781927301158) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461493) (lf 9002893903664964468772) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 810733704834072708) (lf 112159850332176) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362575925) (lf 7896071254737473241142) (lf 4362575925) (lf 4362575925)) (node (lf 1117012018962530504) (lf 1130534362850115672) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 136905641107641) (lf 9002983993249698086980) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1351843) (lf 10469621788) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 1130511267736879112) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 8560262102494514708488) (lf 7315726437) (lf 7315726437)) (lf 3490079)))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 1106053) (lf 1106053)) (node (lf 127005875298439) (lf 98967589650476) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120453701) (lf 1130493675819008012) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 9076536751577721241612) (lf 7449944167) (lf 7449944167))) (node (node (lf 900799099506311300) (lf 3187075) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1071961176664260750) (lf 138552156323916) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 936861435992506508) (lf 1130512368188047382) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040911023) (lf 7305739396888977145876) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 94568939372588) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 9298023798844391161900) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254295) (lf 1130538758749208632) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775440087) (lf 9076843009546522525732) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 118209782145159) (lf 7379481334988652527632) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523358271) (lf 918844280381472840) (lf 8523358271) (lf 8523358271)) (node (lf 630813) (lf 1130538762775740532) (lf 630813) (lf 630813)) (node (lf 17114833121) (lf 9076897090125446414440) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 872488965) (lf 3359055) (lf 872488965) (lf 872488965)) (node (lf 466981) (lf 116559910174766) (lf 466981) (lf 466981)) (node (lf 57730333810761) (lf 1130533258238197772) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 9076770938758344933388) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217805837) (lf 79170071978000) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 139652339056726) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 882795697320525860) (lf 53331750395977) (lf 53331750395977)) (node (lf 1990771) (lf 9076626829067826954262) (lf 1990771) (lf 1990771))) (node (node (lf 14026940559) (lf 1135017070347386952) (lf 14026940559) (lf 14026940559)) (node (lf 8120639541) (lf 7084369475098456277038) (lf 8120639541) (lf 8120639541)) (node (lf 9076770979996205891734) (lf 1130517868967493702) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 9076680890955053170744) (lf 2039929) (lf 2039929))) (node (node (lf 846763051944411276) (lf 864770298527350800) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9371810785588483047582) (lf 963886874261880910) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1843417) (lf 8560027915313891016712) (lf 1843417) (lf 1843417)) (lf 3227907))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 105565330604086) (lf 15772016811) (lf 15772016811)) (node (lf 114912455598217) (lf 936833944174329870) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 7305649321597894688782) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049477) (lf 13691805772) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322573477) (lf 9298023790048298139676) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101206673) (lf 828753601303609382) (lf 15101206673) (lf 15101206673)) (node (lf 112434676557187077582389332) (lf 7305739405685070168100) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 29139004465171) (lf 1144037463741677664) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564851) (lf 954858784151945262) (lf 1564851) (lf 1564851)) (node (lf 12691900403601495457864) (lf 1062963871671484496) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905775554777) (lf 9003056044246666379320) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12953297041) (lf 9150593946049359642640) (lf 12953297041) (lf 12953297041)) (node (lf 97926090784102505085681668) (lf 1130481580922486792) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876131) (lf 9002839845076273135624) (lf 1876131) (lf 1876131)) (lf 3211535))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 136352327729216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 1130511268542185492) (lf 15772246155) (lf 15772246155)) (node (lf 15906676941) (lf 9002839848374808018958) (lf 15906676941) (lf 15906676941))) (node (node (lf 81604190059559036492267526) (lf 963877533110681628) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339772698647) (lf 1008893184392675358) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530389) (lf 1130537658029604902) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298276040563618513076) (lf 8560181053094384680996) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7822230220957683957892) (lf 123154966773776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389107765) (lf 9150593966940080570422) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 1062977065811017832) (lf 1827019) (lf 1827019)) (node (lf 136904835801273) (lf 8560226107782356140102) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1351717) (lf 136349911810076) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 1130517864806744072) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852630117) (lf 6051171644292049518604) (lf 7852630117) (lf 7852630117)) (lf 3211559)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 11543363628) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852103) (lf 1130504670935449612) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986864231) (lf 7305739392490930634764) (lf 7986864231) (lf 7986864231))) (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 4362461229) (lf 15033172046) (lf 4362461229) (lf 4362461229)) (node (lf 61028331806791) (lf 1130531059885998102) (lf 61028331806791) (lf 61028331806791)) (node (lf 1144045712696983726) (lf 9076861015148939018260) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1140973577) (lf 900815593925050414) (lf 1140973577) (lf 1140973577)) (node (lf 9076626847213796245654) (lf 9150485875051465343020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 1130517868833275972) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310421687) (lf 7674674288259443916838) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870385950048390) (lf 8264925050528321617936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228243487) (lf 963880277192065096) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 7969624018563054534664) (lf 15101321375) (lf 15101321375)) (lf 2072825))) (node (node (node (lf 4630618117) (lf 3244369) (lf 4630618117) (lf 4630618117)) (node (lf 7046897701) (lf 138550143057966) (lf 7046897701) (lf 7046897701)) (node (lf 114912455614661) (lf 1130538755796418572) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 9076861010750892507148) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720907) (lf 10940039198) (lf 86321394720907) (lf 86321394720907)) (node (lf 16308920467) (lf 138555109113976) (lf 16308920467) (lf 16308920467)) (node (lf 101553310987325458780586000) (lf 936838892849070116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16443662515) (lf 9076861016248450646038) (lf 16443662515) (lf 16443662515))) (node (node (lf 14026940553) (lf 963882483530252364) (lf 14026940553) (lf 14026940553)) (node (lf 136902151184565) (lf 9371765740242601426990) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287348821) (lf 1130531063107223622) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440295513) (lf 8781541992974418231352) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10671546511) (lf 900799095546380304) (lf 10671546511) (lf 10671546511)) (node (lf 1581247) (lf 9150593983432754987092) (lf 1581247) (lf 1581247)) (node (lf 942181) (lf 7231871349203642138632) (lf 942181) (lf 942181)) (lf 3318163))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1543577607) (lf 1543577607)) (node (lf 7315234853) (lf 116560447045686) (lf 7315234853) (lf 7315234853)) (node (lf 128107668971721) (lf 1130531059349127182) (lf 128107668971721) (lf 128107668971721)) (node (lf 9224444023324234301610) (lf 8707601871202370748430) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6346382602072256233604) (lf 15033983072) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134702591025317) (lf 1134992876326469660) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 891803996086911014) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576213) (lf 8707691955289546227748) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182981059645083369476) (lf 85771570872336) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466539) (lf 7822284277342989189172) (lf 1466539) (lf 1466539)) (node (lf 136903762043093) (lf 1098992668690514000) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905775456473) (lf 9076897063737167347768) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 105563720745104) (lf 86871887822876) (lf 105563720745104) (lf 105563720745104)) (node (lf 117111747322053) (lf 1130485978969063432) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 7969876220142187741192) (lf 1892515) (lf 1892515)) (lf 3457297))) (node (node (node (lf 11208417415) (lf 3309935) (lf 11208417415) (lf 11208417415)) (node (lf 7449468967) (lf 13422411848) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 1044920335634071572) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 9076689875064563744782) (lf 15906480301) (lf 15906480301))) (node (node (lf 81605370723245044590043142) (lf 1144021518205829148) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 93696104730989123407855654) (lf 9372080983420424912926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771141) (lf 1130511270958104632) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298276040562678857908) (lf 9076689887159191650340) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 47832446984211) (lf 6420169578360718196752) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953559213) (lf 954868679756595264) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 1099005862830047336) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 9076770970644182138950) (lf 2056435) (lf 2056435))) (node (node (lf 125906229502117) (lf 95668115193886) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 1130531058946473992) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 6789068428839538032652) (lf 6778560549) (lf 6778560549)) (lf 3326247))))) (node (node (node (node (node (lf 155653) (lf 3309873) (lf 155653) (lf 155653)) (node (lf 1026919682161262724) (lf 10603839518) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023044231) (lf 1098963530357309448) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443613413) (lf 6789140486433576091660) (lf 16443613413) (lf 16443613413))) (node (node (lf 1140924423) (lf 3162487) (lf 1140924423) (lf 1140924423)) (node (lf 131403384971407) (lf 138551887888456) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871749) (lf 738675561106538518) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298226494919463764140) (lf 9076861011850404134926) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96217938911367) (lf 1135014319085289502) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669479) (lf 7895990184446622285868) (lf 135802102669479) (lf 135802102669479)) (node (lf 972894631594852500) (lf 1044936279022436408) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 66528440148023) (lf 9002947946860493013028) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84023517546408279781031942) (lf 9297870661063897497616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16980091053) (lf 9371900858127027437632) (lf 16980091053) (lf 16980091053)) (node (lf 794709) (lf 1130534364192292972) (lf 794709) (lf 794709)) (node (lf 1139548161054703804) (lf 9003056057440805912656) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 7046750245) (lf 138550008840236) (lf 7046750245) (lf 7046750245)) (node (lf 57729259986953) (lf 936833944040112140) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 8781478918390379118604) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 116561319460899) (lf 13624500363) (lf 13624500363)) (node (lf 532525) (lf 123159530176596) (lf 532525) (lf 532525)) (node (lf 1504262754050629646) (lf 1098963531296833558) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 16040927441) (lf 7674584207470803320854) (lf 16040927441) (lf 16040927441))) (node (node (lf 5435957261) (lf 954858784151855150) (lf 5435957261) (lf 5435957261)) (node (lf 3825655861) (lf 9150503889449974857772) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 1062957274601717828) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805189939383) (lf 7969930279830390702118) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1269907) (lf 9297969740255699828752) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 9150548940839411433544) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 6789077433839769534472) (lf 1843297) (lf 1843297)) (lf 2040001))) (node (node (node (lf 11074084997) (lf 3178841) (lf 11074084997) (lf 11074084997)) (node (lf 7046897673) (lf 112162266251316) (lf 7046897673) (lf 7046897673)) (node (lf 128107132035271) (lf 747682759824424974) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712016101) (lf 6789077437138304417806) (lf 16712016101) (lf 16712016101))) (node (node (lf 112711552835723) (lf 12080930868) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337380) (lf 7822194192156302082076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556937) (lf 1062939682415673380) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 7969741127546529169444) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 136352529055822) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261812) (lf 900815588220796974) (lf 136352328261812) (lf 136352328261812)) (node (lf 66526426882121) (lf 1130537660177088582) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528305946681) (lf 8781587028970692018232) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 8191210140077751713934) (lf 7896125277042280857616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 9371954913417183887446) (lf 581699) (lf 581699)) (node (lf 942187) (lf 9002758780282980319240) (lf 942187) (lf 942187)) (lf 3211529))) (node (node (node (lf 4764852231) (lf 3211625) (lf 4764852231) (lf 4764852231)) (node (lf 103915460010125) (lf 139650191573046) (lf 103915460010125) (lf 103915460010125)) (node (lf 7969930299079227113608) (lf 1130537656418992142) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16980484331) (lf 7969741115451901263886) (lf 16980484331) (lf 16980484331))) (node (node (lf 7527046286980976582788) (lf 17047249022) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 6936804533563976614036) (lf 8264916051025648255006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 1130522264866586662) (lf 1744981) (lf 1744981)) (node (lf 136905641205941) (lf 7969876235535350530084) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 117108525670533) (lf 100065222246416) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056347) (lf 8265096207105371308084) (lf 2056347) (lf 2056347)) (node (lf 136904298930377) (lf 1130531064315183192) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712114361) (lf 8560226106682844512324) (lf 16712114361) (lf 16712114361))) (node (node (lf 123158188490896) (lf 105563585773596) (lf 123158188490896) (lf 123158188490896)) (node (lf 117111747289221) (lf 828747552714588168) (lf 117111747289221) (lf 117111747289221)) (node (lf 1597603) (lf 9076689871766028861448) (lf 1597603) (lf 1597603)) (lf 3326231)))) (node (node (node (node (lf 155659) (lf 3391803) (lf 155659) (lf 155659)) (node (lf 100617059360903) (lf 136350046027806) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 698136016963354636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 7969732107153134878732) (lf 16443547813) (lf 16443547813))) (node (node (lf 110510650499205) (lf 3424633) (lf 110510650499205) (lf 110510650499205)) (node (lf 855780147877691534) (lf 117661435084876) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724033677) (lf 882790749182656534) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438094895) (lf 7674584206371291693076) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 783713206245908618) (lf 918828887084204067) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 105015642742935) (lf 7527136367765052981292) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 1071957876786708536) (lf 1761367) (lf 1761367)) (node (lf 136905775538391) (lf 8781623046772594769956) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100615985488007) (lf 7527046280379342618640) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592311) (lf 9298276011418640646208) (lf 4362592311) (lf 4362592311)) (node (lf 1024085) (lf 1130538762238869612) (lf 1024085) (lf 1024085)) (node (lf 17114783983) (lf 9076861052532334362712) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1597587) (lf 3260743) (lf 1597587) (lf 1597587)) (node (lf 3825524745) (lf 109962840309806) (lf 3825524745) (lf 3825524745)) (node (lf 57730333745221) (lf 1044920335097200652) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 7969930265536739541004) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143932939) (lf 783715955024183312) (lf 42333143932939) (lf 42333143932939)) (node (lf 1369129474180087824) (lf 123159664394326) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 53331750412361) (lf 1130494776941264932) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941713) (lf 7305739397988488773654) (lf 1941713) (lf 1941713))) (node (node (lf 9731956877) (lf 918844280247222307) (lf 9731956877) (lf 9731956877)) (node (lf 8120639543) (lf 9371909854331165917228) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571270) (lf 1130537660042870852) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9150697582724241866934) (lf 9076861025044543668262) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312397) (lf 8264961079325340647440) (lf 10537312397) (lf 10537312397)) (node (lf 12819226783) (lf 9298113888429124780108) (lf 12819226783) (lf 12819226783)) (node (lf 1843423) (lf 7305649318299359805448) (lf 1843423) (lf 1843423)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 3342681) (lf 13221601413) (lf 13221601413)) (node (lf 11611234443) (lf 136351522422836) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 1130511268139532302) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 6125057700878335901710) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293082253) (lf 13422362659) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716973740181) (lf 7895990175650529263644) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432081) (lf 1130537657895387172) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867061) (lf 9002758795676143108132) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161207443) (lf 1135023667417153620) (lf 14161207443) (lf 14161207443)) (node (lf 1548459) (lf 918829986730311726) (lf 1548459) (lf 1548459)) (node (lf 66526963769417) (lf 1130522267685158992) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496542763149099064) (lf 8781623057767711047736) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12953313425) (lf 1134986279256702992) (lf 12953313425) (lf 12953313425)) (node (lf 1728707) (lf 698134917183275016) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 7969822176946659196936) (lf 1925349) (lf 1925349)) (lf 3195149))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674276) (lf 116561118134336) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262142083443753096) (lf 747682760227078164) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104127639725) (lf 7969822180245194080270) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43433863553039) (lf 918841536836894748) (lf 43433863553039) (lf 43433863553039)) (node (lf 9002857884217955877012) (lf 9297978755151535980574) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 1130533259983028262) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664330421) (lf 9076680879959936892964) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954848892909928580) (lf 9664315408) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575917) (lf 9150449851752004452406) (lf 4362575917) (lf 4362575917)) (node (lf 1117015867454570696) (lf 1130537661385048152) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712016089) (lf 9003056050843736145988) (lf 16712016089) (lf 16712016089))) (node (node (lf 1368227) (lf 116558702215196) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 891797947497889800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 8707836055084459556872) (lf 7852597349) (lf 7852597349)) (lf 3178789)))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 105564659515436) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964805) (lf 747682759690207244) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986815079) (lf 6789149493632830849036) (lf 7986815079) (lf 7986815079))) (node (node (lf 109960357789828) (lf 3219847) (lf 109960357789828) (lf 109960357789828)) (node (lf 1071961176664227982) (lf 139651667968076) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062963875027697804) (lf 1130517865746268182) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114718383) (lf 7674674278363839266836) (lf 17114718383) (lf 17114718383))) (node (node (lf 9346855575561) (lf 107213927071788) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 7527172396562072010796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 891820488761327684) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775440055) (lf 8781713118765142343716) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 819742003734659206) (lf 7527055287578597376016) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228309039) (lf 7822338331533634011208) (lf 4228309039) (lf 4228309039)) (node (lf 1024029) (lf 5239505895649074839560) (lf 1024029) (lf 1024029)) (node (lf 2089209) (lf 9076870070726705397868) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 1409359877) (lf 1409359877)) (node (lf 303113) (lf 117659421818926) (lf 303113) (lf 303113)) (node (lf 48933703852041) (lf 1071941932861472780) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781959) (lf 9003056020057410568204) (lf 16577781959) (lf 16577781959))) (node (node (lf 80999653353768227677749252) (lf 1135014318145765392) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16308936883) (lf 136354475212896) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395921) (lf 1130511269615927332) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986913395) (lf 7674737329858134196246) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731940489) (lf 112161125417036) (lf 9731940489) (lf 9731940489)) (node (lf 8120705081) (lf 819750794927980590) (lf 8120705081) (lf 8120705081)) (node (lf 9076798002144061472918) (lf 972886381565771846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393833) (lf 7674737348549831868472) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302559) (lf 8265006115321614434320) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1117010363385823310) (lf 1581121) (lf 1581121)) (node (lf 1843409) (lf 8781388844198808289288) (lf 1843409) (lf 1843409)) (lf 3260675))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 109963377180726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906181) (lf 1130517865209397262) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 7674584203072756809742) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093893) (lf 1597518) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573461) (lf 7527172387765978988572) (lf 134702322573461) (lf 134702322573461)) (node (lf 1008921229187940496) (lf 1130504672680280102) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 112434528969722038816768052) (lf 7674674287159932289060) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46731190509587) (lf 1135043458626453624) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564843) (lf 963865983540903982) (lf 1564843) (lf 1564843)) (node (lf 12691900407449987498056) (lf 1130533262801600592) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16712130793) (lf 9076843020541638803512) (lf 16712130793) (lf 16712130793))) (node (node (lf 15100780689) (lf 9371954874934276915216) (lf 15100780689) (lf 15100780689)) (node (lf 97926681079912863791333380) (lf 698139315229851656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 9076626821371245559816) (lf 1925351) (lf 1925351)) (lf 3244303))) (node (node (node (lf 10134610055) (lf 3162479) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763625100) (lf 138551351017536) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1053954476615417994) (lf 936833944576983060) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676909) (lf 9076626824669780443150) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370651179753903570950) (lf 1116999920441557020) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 65424767508519) (lf 1134993975838097438) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 1107976778201088038) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618382004) (lf 8707755005684329529380) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 954862087519248516) (lf 136349106503696) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094009373) (lf 9371954895824997842998) (lf 4094009373) (lf 4094009373)) (node (lf 2056415) (lf 1130533264412213352) (lf 2056415) (lf 2056415)) (node (lf 9187586568371679461560) (lf 9076734941847163109446) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3557138469) (lf 138548935098396) (lf 3557138469) (lf 3557138469)) (node (lf 98531217821735768226848834) (lf 972862740790706184) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693637) (lf 6789041407241773760524) (lf 7315693637) (lf 7315693637)) (lf 3227943)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 116559775957036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 882790748511567884) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 7674674273965792755724) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 3154485265) (lf 16643981390) (lf 3154485265) (lf 3154485265)) (node (lf 44535523106831) (lf 1062934734277804054) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040960233) (lf 6125057705276382412822) (lf 16040960233) (lf 16040960233))) (node (node (lf 44531361898505) (lf 918829992434565166) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651826838) (lf 918828887218683948) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881943) (lf 972885282054144068) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805995245751) (lf 8560118003799113007142) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 963870386419851398) (lf 9297942718657935556624) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523341871) (lf 1135017065582280776) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 6124958618387998687240) (lf 17114587351) (lf 17114587351)) (lf 2072801))) (node (node (node (lf 4630683653) (lf 3260753) (lf 4630683653) (lf 4630683653)) (node (lf 7046733833) (lf 139649654702126) (lf 7046733833) (lf 7046733833)) (node (lf 119310502125765) (lf 698140415144149006) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 9076897039547911536652) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 13087522846) (lf 95117487743115) (lf 95117487743115)) (node (lf 8929043885775664726162) (lf 139654620758136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396576851988690042896) (lf 1130517866685792292) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577880275) (lf 6789149506826970382372) (lf 16577880275) (lf 16577880275))) (node (node (lf 936828446616682632) (lf 1117004870861127756) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105565532897460) (lf 8265006131814288850990) (lf 105565532897460) (lf 105565532897460)) (node (lf 48934106603593) (lf 1062958374113345606) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528440295481) (lf 9002902921859335503928) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12819095703) (lf 7896107262643771342864) (lf 12819095703) (lf 12819095703)) (node (lf 12953559225) (lf 9298167936022699835476) (lf 12953559225) (lf 12953559225)) (node (lf 827427) (lf 7305658325498614562824) (lf 827427) (lf 827427)) (lf 3326211))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (node (lf 7315234829) (lf 117659958689846) (lf 7315234829) (lf 7315234829)) (node (lf 119311039013001) (lf 1062934733740933134) (lf 119311039013001) (lf 119311039013001)) (node (lf 1941613) (lf 8781388847497343172622) (lf 1941613) (lf 1941613))) (node (node (lf 7526974222789667537028) (lf 16644333688) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702591025301) (lf 9298113862040845713436) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 1130512369261789222) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 8781478931584518651940) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339626131) (lf 86871082516496) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466523) (lf 9150449850652492824628) (lf 1466523) (lf 1466523)) (node (lf 123709622509769) (lf 1130537660848177232) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775456441) (lf 7674737355146901635140) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 123155906789520) (lf 94568469331996) (lf 123155906789520) (lf 123155906789520)) (node (lf 125907840344261) (lf 738675560167014408) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 8560172030501967134728) (lf 1990891) (lf 1990891)) (lf 3195157))) (node (node (node (lf 13355901063) (lf 3342703) (lf 13355901063) (lf 13355901063)) (node (lf 7449468943) (lf 116561655005256) (lf 7449468943) (lf 7449468943)) (node (lf 59928820162573) (lf 1130531059751780372) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 7969930266636251168782) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96216999387275) (lf 774708756708950046) (lf 96216999387275) (lf 96216999387275)) (node (lf 101717107957927) (lf 7084333445201925619756) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307415701) (lf 1130512370469748792) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 7969930278730879074340) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 702640711941718032) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 1116998268757852224) (lf 12685058221) (lf 12685058221)) (node (lf 1728667) (lf 1130537662458789992) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 9076861042636729712710) (lf 2056427) (lf 2056427))) (node (node (lf 125906229436549) (lf 98966650126366) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768159698950) (lf 1062934733338279944) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906709733) (lf 6051207673089068548108) (lf 15906709733) (lf 15906709733)) (lf 3457321))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 116558836432926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 1130537656016338952) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676933) (lf 7231862344203410636812) (lf 15906676933) (lf 15906676933))) (node (node (lf 4899086345) (lf 3252619) (lf 4899086345) (lf 4899086345)) (node (lf 105015105872015) (lf 139651399532616) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 747682760361295894) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 6125057704176870785044) (lf 1957999) (lf 1957999))) (node (node (lf 6420178585566483398790) (lf 783720904101576748) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802102669463) (lf 8264925065921484406828) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098997070630109332) (lf 1130531062167699512) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 69826975260759) (lf 9076734923155465437220) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 100615985488019) (lf 6420241635954756255760) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091037) (lf 9150548936441364922432) (lf 16980091037) (lf 16980091037)) (node (lf 794701) (lf 1099008061853302892) (lf 794701) (lf 794701)) (node (lf 2089087) (lf 9076861048134287851600) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335435) (lf 3162439) (lf 1335435) (lf 1335435)) (node (lf 466983) (lf 139649520484396) (lf 466983) (lf 466983)) (node (lf 48933703852101) (lf 1130517865075179532) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040927463) (lf 9002839847275296391180) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 10939924496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 368657) (lf 136353669906516) (lf 368657) (lf 368657)) (node (lf 1712209) (lf 1130537656955863062) (lf 1712209) (lf 1712209)) (node (lf 1958097) (lf 7969732112650693017622) (lf 1958097) (lf 1958097))) (node (node (lf 5435957257) (lf 954870335063883822) (lf 5435957257) (lf 5435957257)) (node (lf 66524279136309) (lf 9298077842039919706156) (lf 66524279136309) (lf 66524279136309)) (node (lf 118211661586583) (lf 1130533261996294212) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372063017957968363734) (lf 8560226090190170095654) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1269899) (lf 7527091316375616405520) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 9150593976835685220424) (lf 12819292335) (lf 12819292335)) (node (lf 6510288977) (lf 6125057697579801018376) (lf 6510288977) (lf 6510288977)) (lf 1843393))) (node (node (node (lf 13221568645) (lf 3211609) (lf 13221568645) (lf 13221568645)) (node (lf 10920940896786177097736) (lf 12080234548) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 114912455614601) (lf 1130494775464869902) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241481) (lf 7305586271203111387150) (lf 15638241481) (lf 15638241481))) (node (node (lf 86321394720901) (lf 13087719478) (lf 86321394720901) (lf 86321394720901)) (node (lf 93091568007182266614972436) (lf 7895981168451274506268) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14027432137) (lf 1130533259848810532) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867123) (lf 8560036937906308562980) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013707411) (lf 138551552344142) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371881738282) (lf 7822320302841473335342) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 53332287332425) (lf 1107994370387132486) (lf 53332287332425) (lf 53332287332425)) (node (lf 66527500640313) (lf 9002947957855609290808) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10671595665) (lf 9298077826646756917264) (lf 10671595665) (lf 10671595665)) (node (lf 1614019) (lf 9372081014206750490710) (lf 1614019) (lf 1614019)) (node (lf 942115) (lf 7231952413996934955016) (lf 942115) (lf 942115)) (lf 3227913))) (node (node (node (lf 2617434119) (lf 3228009) (lf 2617434119) (lf 2617434119)) (node (lf 130304812884133) (lf 109964048269376) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 1130538755930636302) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726093) (lf 7231952417295469838350) (lf 15906726093) (lf 15906726093))) (node (node (lf 1171471) (lf 878296495806578716) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 7084333437505344225310) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610181) (lf 1044926383417786406) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641074869) (lf 8560172045895129923620) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117110136348821) (lf 105562780467216) (lf 117110136348821) (lf 117110136348821)) (node (lf 9224227824150015983770) (lf 9150593965840568942644) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1008925627905638600) (lf 1062968269717995608) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 136905641238745) (lf 9002947964452679057476) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 303139) (lf 109961632350236) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 1130504670667014152) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 7969930263337716285448) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359007)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 138549069316126) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 1130484879725854732) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 8560027917512914272268) (lf 15369543845) (lf 15369543845))) (node (node (lf 79174032212100) (lf 3449251) (lf 79174032212100) (lf 79174032212100)) (node (lf 1071961176664260774) (lf 123158993305676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886822541) (lf 1130511268676403222) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503516619794991923246) (lf 8560027921910960783380) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 783713206245908614) (lf 918828892922937388) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802505322663) (lf 7896071249239915102252) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254343) (lf 1130534360702631992) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775538359) (lf 9076770951952484466724) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118208171532423) (lf 774698305979777040) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592303) (lf 9372062987713613070400) (lf 4362592303) (lf 4362592303)) (node (lf 696349) (lf 1130537662861443182) (lf 696349) (lf 696349)) (node (lf 9408965512754617893054) (lf 9076897081329353392216) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897703) (lf 112161863598126) (lf 7046897703) (lf 7046897703)) (node (lf 48933166948361) (lf 1130531059214909452) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 8707800028486463782924) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143965709) (lf 878297594512916496) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691421747) (lf 136353804124246) (lf 3691421747) (lf 3691421747)) (node (lf 44535523123217) (lf 828752501791981604) (lf 44535523123217) (lf 44535523123217)) (node (lf 1908945) (lf 7969822184643240591382) (lf 1908945) (lf 1908945))) (node (node (lf 9731956873) (lf 918844288233209928) (lf 9731956873) (lf 9731956873)) (node (lf 4362543157) (lf 9298167914032467279916) (lf 4362543157) (lf 4362543157)) (node (lf 8191327264458147414166) (lf 1130538759554515012) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372063017957162926262) (lf 7305793459875714990136) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12684861589) (lf 9150404794865009737744) (lf 12684861589) (lf 12684861589)) (node (lf 17114325167) (lf 9372062994310682837068) (lf 17114325167) (lf 17114325167)) (node (lf 15101272273) (lf 7674584199774221926408) (lf 15101272273) (lf 15101272273)) (lf 3195139))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 138550545711156) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013061) (lf 891797947900542990) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040960235) (lf 6789140487533087719438) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479126669) (lf 13423108168) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702591025331) (lf 9150368772665060474908) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101206729) (lf 1107975678689460260) (lf 15101206729) (lf 15101206729)) (node (lf 66528305913909) (lf 9076545771971115532324) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7748434236364146507923) (lf 1135024766928781398) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548443) (lf 7822338317239982850094) (lf 1548443) (lf 1548443)) (node (lf 103972048137830297584173128) (lf 1044949473161969744) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16712130805) (lf 9002983986652628320312) (lf 16712130805) (lf 16712130805))) (node (node (lf 15100797073) (lf 9150539902853831098384) (lf 15100797073) (lf 15100797073)) (node (lf 1613893) (lf 1130480481410842632) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 8560117987306438590472) (lf 1990885) (lf 1990885)) (lf 3244301))) (node (node (node (lf 10134560903) (lf 3195245) (lf 10134560903) (lf 10134560903)) (node (lf 1062944631225090188) (lf 117660629778496) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772262603) (lf 1130494775867523092) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 8560117990604973473806) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43432789794827) (lf 107212853329948) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002857885867424645268) (lf 7822284265248361283614) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530437) (lf 1071947981182058534) (lf 119311307530437) (lf 119311307530437)) (node (lf 134705544077493) (lf 7674737337554715590692) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087519248530) (lf 116557896908816) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362575901) (lf 9371810780636921724982) (lf 4362575901) (lf 4362575901)) (node (lf 1117015867454554312) (lf 1108004265991782488) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 16712016057) (lf 9076861041537218084932) (lf 16712016057) (lf 16712016057))) (node (node (lf 1400995) (lf 117658213859356) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 1130512367248523272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 8781623031379431981064) (lf 7047258181) (lf 7047258181)) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652258) (lf 109962706092076) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259987013) (lf 1130494775330652172) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 7969741114352389636108) (lf 7047274567) (lf 7047274567))) (node (node (lf 109960827576454) (lf 3375485) (lf 109960827576454) (lf 109960827576454)) (node (lf 8781505959233624260750) (lf 14227767374) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062962225558880396) (lf 1130522263792844822) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203773485231) (lf 8560117993903508357140) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140973581) (lf 1008913530458210348) (lf 1140973581) (lf 1140973581)) (node (lf 9076653869361651925158) (lf 900814488709169196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1540295949653041174) (lf 1130512371275055172) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 136905775308983) (lf 9076861023945032040484) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963857191810515078) (lf 783705505234534416) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228309023) (lf 9150503904843137646664) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 6789032397843495747592) (lf 15101321431) (lf 15101321431)) (node (lf 2089185) (lf 9076897092324469669996) (lf 2089185) (lf 2089185)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (node (lf 860197) (lf 123156980039726) (lf 860197) (lf 860197)) (node (lf 57729796874249) (lf 1130534357749841932) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 9076842996352382992396) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000833945388945089052676) (lf 10940022812) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 138553498501216) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 891802896575283236) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896691) (lf 7969930271034297679894) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697043081) (lf 112163272900684) (lf 114908697043081) (lf 114908697043081)) (node (lf 106115288719541) (lf 7896026214343152943150) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 1130522267014070342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393817) (lf 7969885253729721565240) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 157234323775510) (lf 9371810759746200797200) (lf 157234323775510) (lf 157234323775510)) (node (lf 1441187619047702584) (lf 9150548947436481200212) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 9002749773083725561864) (lf 843877) (lf 843877)) (lf 3285391))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 112162400469046) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 1130522263255973902) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 7969732108252646506510) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835717) (lf 14362001443) (lf 112711552835717) (lf 112711552835717)) (node (lf 103916265447573) (lf 7822338307344378200092) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 882796796832153638) (lf 14430150867) (lf 14430150867)) (node (lf 136905641320661) (lf 7969822192339821985828) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 46732801187861) (lf 1144052854756982908) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564827) (lf 1116988373153202222) (lf 1564827) (lf 1564827)) (node (lf 123709622509781) (lf 1071971070926241872) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712130777) (lf 9076861034940148318264) (lf 16712130777) (lf 16712130777))) (node (node (lf 15101075613) (lf 9298275985030361579536) (lf 15101075613) (lf 15101075613)) (node (lf 97926681115941660810297348) (lf 1130484879457419272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 7305793433487435923464) (lf 1990887) (lf 1990887)) (lf 3260687))) (node (node (node (lf 11208351879) (lf 3244399) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 139650862661696) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1130517865612050452) (lf 1679437) (lf 1679437)) (node (lf 16980484301) (lf 7969885230639977381902) (lf 16980484301) (lf 16980484301))) (node (node (lf 81605370723237347941498886) (lf 1135014318951071772) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 65424767508503) (lf 9298113863140357341214) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 1130538757541249062) (lf 117112149942421) (lf 117112149942421)) (node (lf 9150688575524852891828) (lf 8781541981979301953572) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1237015) (lf 138548129792016) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 918839882334961728) (lf 8389107741) (lf 8389107741)) (node (lf 1826971) (lf 1071984265065775208) (lf 1826971) (lf 1826971)) (node (lf 2072827) (lf 8560262136579375169606) (lf 2072827) (lf 2072827))) (node (node (lf 88255274414894044026257412) (lf 139648446742556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98530627489893313900199942) (lf 1130522262853320712) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693605) (lf 7674485122781442850828) (lf 7315693605) (lf 7315693605)) (lf 3260711)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 319525) (lf 117659287601196) (lf 319525) (lf 319525)) (node (lf 44535120453641) (lf 1130511268005314572) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 7969822179145682452492) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 532527) (lf 16912449614) (lf 532527) (lf 532527)) (node (lf 61028331806735) (lf 1130533258909286422) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958125) (lf 6789140491931134230550) (lf 1958125) (lf 1958125))) (node (node (lf 5435957263) (lf 918841538044854318) (lf 5435957263) (lf 5435957263)) (node (lf 9076653868811560468630) (lf 7822338316140471222316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 1130522266879852612) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310323415) (lf 9002839861568947552294) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7896026205551422750854) (lf 9371729694952907980816) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341855) (lf 7896161336625625464904) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 6789041405042750504968) (lf 14967038111) (lf 14967038111)) (lf 2072769))) (node (node (node (lf 4630814725) (lf 3293521) (lf 4630814725) (lf 4630814725)) (node (lf 466953) (lf 100067638165556) (lf 466953) (lf 466953)) (node (lf 128106595147973) (lf 1130485979371716622) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196222757368004680) (lf 6051198666989325418510) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112709673787531) (lf 11544059948) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 139654889193596) (lf 1482805) (lf 1482805)) (node (lf 12396644407632502292496) (lf 1130522264732368932) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577880243) (lf 7231871364596804927524) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 1135019269370642508) (lf 1204243) (lf 1204243)) (node (lf 1116998273120780468) (lf 9150449847353957941294) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66526426882133) (lf 1130533262130511942) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440164409) (lf 9076689898154307928120) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14966579351) (lf 8265042144118633463824) (lf 14966579351) (lf 14966579351)) (node (lf 1581245) (lf 9372062998708729348180) (lf 1581245) (lf 1581245)) (node (lf 876647) (lf 7674593206973476683784) (lf 876647) (lf 876647)) (lf 3449251))) (node (node (node (lf 4764803079) (lf 3195235) (lf 4764803079) (lf 4764803079)) (node (lf 95119232770189) (lf 123157516910646) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 1130533258372415502) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792478797) (lf 9002749776382260445198) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7527046280383705464964) (lf 16644595832) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915996881045) (lf 6420241643651337650206) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 936839992360697894) (lf 14430134419) (lf 14430134419)) (node (lf 134706483601589) (lf 9002839860469435924516) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117108525670547) (lf 94567664025616) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056371) (lf 9298023803242437673012) (lf 2056371) (lf 2056371)) (node (lf 136903762043081) (lf 1107999867945271376) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775325369) (lf 7969885260326791331908) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 123158188507292) (lf 95667980976156) (lf 123158188507292) (lf 123158188507292)) (node (lf 112713432342661) (lf 1130493675550572552) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 7674737322161552801800) (lf 1925315) (lf 1925315)) (lf 3277077))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 117661166649416) (lf 61026049777679) (lf 61026049777679)) (node (lf 7315497029) (lf 1062934734143586324) (lf 7315497029) (lf 7315497029)) (node (lf 139104127590573) (lf 8560226076996030562318) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96216999387271) (lf 878296495940796446) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015777091751) (lf 7379481350381815316524) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771093) (lf 936849887965347896) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528440377431) (lf 8560226089090658467876) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 10256777031044682629126) (lf 7084261372214724771856) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12685058205) (lf 7896161332227578953792) (lf 12685058205) (lf 12685058205)) (node (lf 2056395) (lf 1108013062084804712) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 8560262142076933308496) (lf 2072701) (lf 2072701))) (node (node (lf 810742502000967812) (lf 105563719991326) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127008023060679) (lf 1130533257969762312) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 6789077436038792790028) (lf 16443580645) (lf 16443580645)) (lf 3178801))))))
set_option maxRecDepth 524288 in
private def p33146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12416e802f02e6027c0d88366a20b0c148805103a0960222880c23f1da9439687290f8a1ef3b0c11690f6a1ff08fc87b50fd905e1a3c427887aa1f33bbc11f8ed521f243ee1148ec2800b017c1e28511000a0fea87cc05f078a07b4316901f04363a9417883051e0e428428a8005904e20b444988790f861f8c0448005030143de3b78ed4a1eb09ec34750f3860a086a878c3c3006e0f5a877c1cd068543661e390d8a1db1adc3c186f08e5f0f0c01b83d7216613a43978f0505ba3a32875c25306cd43a6771843f0815412e825881ca1cf00dc859472f806e0f5c85984e51e0a17fc39750e58c560f24224840aa1b3014486c50e38c5a407a870c4e509fa0f5c77150db806200dc01a90daa1bf172486ec64d21ad436e7468ee309fa0f1c30090d988aa0fb286bc6a31e0543561e286210a1e0fea869c6b50e15434600980230c1613ec1f650cf835a4336009801f219713f40b650c98b6615b2863cfc9105143164078830a187004c00f84ff05ba05c2860c84f0ff142fe41790b9a17218fa85ec573092142ee2ee869a8a37147428d8582a173213c43550b7a06e218a85ac3071e0d42ce1e185f909ce0f5a81ec1af0df514d61e48441207914ce29985710a692cbe03f8b2ea163135c29850af8d6e182c2f350ad89d20f5a852c3c300d2105c28a90a1214a0602855c60b09f640fa3f8c3c70fe142a602490a7835a419a852d08d1059428e2888a7ea143188428a83faa13f06fc83d509d80de025218ec63500e6103218dc31b06a60c7284dc5ff0ece192a84cc041025641c284bc5ff0ed2192a84ac06101360042849c7f52123221c3ea508f802e004c0ca44078792101a846c8790fc53f1e230809885df01e420542eb85de0d2c175419d80fe3f1a0ccc19d003e0662845c32f210d42260f5804b03fd0c96192832f14a5421e526833514811bee0a2816a8deb1bec2e786f4a10b131424c50838d9a1b3c5c150818c1e081a27bc4f70b0541fe04e80daa0fb1adc37950798d6e182c3795077874e0c5283ad07520f241dc7bf507b828a065a83cd0751e8541de3a28f84a0eb41d47c087431e8141d63a387411e8d41ce0b382e8a0e3027406f506f8ef21ddc3d4472f8d6e1bda395c72b0bae1cba10ec637043941b61d18fdc911f042c126809d04e5202e447880aa0d71c143808a64a0d31ca439383130a5d419e04e80dca0cb069c0d080dca0c713643615061910220a282fc86511032254440505d813a042282dc1ef049a00ba82cc0210bcd415e31283f9878a0fe27c7cf8f0e861d047a84f8f9eb61d1c7c75055878a01ac1fd505385620d9a828c7390e6e3d2a827c05102d941360f686330bcd274631980710431269613c8996934327444d286cb1341274636686cf13a1412e44a87c49007221c401483f909e20fa824d037106d411e41388930f85405600f9014a08b10dc20e8beea087092c146504182ae1b2c641503f878e115c81ec04707d940ee2f3877b0d7a160a446c36f076d1efe3df888c8f030dc43c0503987860f521fac3c507e940de4498826a06b160424950338a6e15aa35cc77b0d7140c61e185ef08520f5235cc6b90b0503960a2816c81c3038400a80e4a05f0f6c249502d873603c40dc502b8dd21b6c2f3484390ae216440b47e98eee1b843c245178a2e210c3f4416f82de005c0ba40b7801a001423d80b6a05307ac022860d05b6081204cc0990026025a3d8c0110f621eba813c65508e9409603e90249f7f002c0008fbea04b0f242958635081d408e1d7878ea04318041f3501f83da0c0c10d501d89fe15a227ac4f50b05406e316821aa03306ec80bc197202b0094084501385720d9a808c6e70ee9403e1e484450c561032806c2b1062d402e0288170909300940cb47b78f6e21242a95009828a066a3c7c7790f1d10261e48408a00f0f1c0f58053005d220e26b858290eb224c43a47bb8f76220a630cc6318c2160a802c60f00a60faa801c84f104540060dd810c9fff1adc39644098a42110c2044ffd888a3fee3158fec9ff313a453e4ff7828e0d9a7fac04f05c605c244fc1bb113d3fce0d380a69f7f154c7df83d69fe321e44244fef879210227f6c3c908153f9e31c828e965f0f247f3489d8b2a162c59747e7913a1f9a7f5c6870525227e0848025032920d644f88349fd31de410e86330c6e1e3a7f3c63908153f9631b821a9fc707b410e4fe1828a065244ec89d10a13f7e0b2815f005d3f7612582929fb718d47ecc3c9081d3f5e1e48639081d3f560f6863904393f4e26284929fa3092c33c827097171e443cc8b8a9f9f207c7e6c8870f9d20ce44e88328fbf21e43ef4871910e21c27e5c6b70de13f2644a881c9f8f18e410d48438f7e210a7e2ca1114ee07244fb4fc386f63eca7e0c5531f7f207444a88469f7b207444a88649f77068c0d381089f73092c1474fb78b961ca227cc4f90b053ed60f781f106cd3ece12582709f6311c42c14faf8eee0e143418784900f204c44c88069f5b0f2c1e685828907120c2c1485d85622066125837d06cd1fc630583ec821f224c3f8410d821a007408747c18f8220623d6c7ad10ba172244fc87f113d3eae0a2802e9f53135c2834fa790223e9644e87e69f4722843f5c8590fd5226e44e889a9f430df41364f9f913622744084f9d872206da7cdc46f09213e6632d83610b05) (ReplayFast.packedGroup 6 0x11640218efd1dc63a3442588099d86189403581e90226005400b80411c16045c72a81bb020e065480b827705e2430441747bd878a044c0348097011e1ef4230845900863bf47718e8d0a222022425c3c503da18b410d82f106263c1c310850f0e7e091a3dec2f105e61ef2404d0f90305003e02e8daf1dfe003c3fec3c90c56113420547e583da06723eac1e9026a04bc7058e55013609e4031820b014f424c07b400f80ba36bc77f800f0ede029a3decec303da406a053c649014d0b1e021808e848f13a401e8553108e212c44a884f103a222c1eb85bb0e15029e0538ed50eda44bc77e8eef03da18b410d80950626011c0218f071dc63a3428784e914fa056453f40a78c92029a0bcc14109d2050e0c085530fca203c42640a79d4a3b5477780a71d860bcc52a831b0eb61c5c8518efc814f3a9477781ed0c5a086c04a804302861d9c77e80a72145050e7468ed51e0a0bac1608a42814f1c5c299400f9dfe01746d780a71dde003c23084591dfa3b8c0bc80ad011e005c0218e8d09d225bc0a1897102b3135c28241438a1a143c85a819a815b3bf402e8daf1dde0f1475280690a22050c0f4862507f620a444a881d0f5e1f740478031008601047468e0b028213a40088159015a0f4a0bcceff00ba36bc77780a7001e116477184611dfa04d4705803b02f2438c761862500d607a41e2812f1caa026c13c90df068607340ca8199027e143400883fb218a1ef20bcceff00ba36bc77780a7001e116477181351c1600ec2308efd078a3a940348511028618941fd882f1056213c44387f90faa18940f48069025e39543dc809b04f203cc0bc820a82873bbc77e8ea50a2201a477f805d06420f1476181ed0c5a086c17883051e0e14cc8508aaf105a091c39b88790ffa3c143f1887f030220240a18141058e3a3416e8a48a1bf18940f482f1060e082c78387fb218a4352007c097001e3b0c86f8ea5012a0104705812f1caa09e451690e106020a3414a824b0d3a285c12e8f00a1c343bc84750df801e3b0c09a8e0b012a00c40218e8d028204bc72a87b98c4a01ac0f483c5013609e484a87bd0f721ebc407884f112a20c43fc87d307f6082c0be80f290bf0f1c1f6400f878a07b4316901f0436192c84b8ea505e20c142f485fd1e0a01a47838f010d6a188428a90a1105220b444a887910be1f8c0c0800f21bd0f56312806b078a1fcc3fd8895101e207441883fb0a1a15ac87084fd00763b8a053c0a70bd20f5422c910ca2670fe4898c0f71383424441543d59daa192c316912e814f3b54777912513823a941ea80a7225d4306860820a814f118477e8eef197607b4316821b04320c4c783873f0a1e25d40468aaf11be062c01780fd04a2029c2bc85730a590f561ea912f844e3b0a1eac3d51c1544b60978e5493832704895cec3044e3b52894c35b051927067778069224a382c76a83c503da18b488e821b04323b8c17883d508c23bf428881831d1a010c047911d074e04bc4e051278bce094c348829293833b8c70586a30d520a4c78084990496201624087cf84ba28621ead11d1dc600ec31681ed043209dc1e2864b0bfa3c0424083d51046207c4278887100a1f3c12e80b9055a026c19a8e55025e2702892c041026a023a891c34d05194476316911388b206c20c1c03d09d205041eb81811036021644987e080bb3bfc02e8183010a440489187691e0a17cc2fc8f011dc6444c88e512383060214883910ca2230f1c02691108f7720bc3dd870aa1ef13f427f90f71dc54486183834283073bbc02f8113047e08a408d81211daa3b0c72a8e0b03da18b480f821b1d4a0c140c18f06a23f0b5c1668366810b021488ec1211c1544563268662810b021487d50ff835a0372853c1410301021631681ed04360bc410c83a7010a044c65e8cbb047e0aac08d8ed51caa407c18282fd013a0a047528f0706ce0ef40c18eef0792445477e90a70a26206c44987e1030204fc0a090ff005d44562248a66830718b40f6821b05e2445428a882d10f21f8c0c181b520b9446e0d681daa1d306ec08450a78c560f2477e90a721d144662ec85db005d405e1e283fb0a1a405a88bd0c1105d44561e290a11d4a06ec82e5113879217f4026843f2223123c1f5510f890e160a884c5250b0544162768f04a1ff012474650a7806e0f0c0908e0b07aa0f5c23b84e91d1a0124089811b214e395202eceff00ba43fc87d85e903da18b410d864b05e24414783823f1daa407c7529109221b3b8c87cc5f521f1442622a843f1dfa001477751058c5a441287cc6a91e0143de2fc8f04861f017c86a430b86160c3c1b3405d80ba3bfa002c62100090176354805ca1cb225442f85c88f77213c445417383da086a02ec05d02e643da397c7bb1045103e449888482e743e402e840f1e0e18ac1e48f0103da086c10c82f1074e1db477e823f1daa407c17e8ea50a2605cc874440f8c560f243ae8ed5045a3b0c0f6821b0e2e103a02ed0fb21f2439402e8f07220e3b8c77e862b07923c040f6821b043208fc17883a71daa407c17e8ea50a2605ca02ed1071dc600dc77e91091d8601741168ed522061cba885c7c501114426315910583da441410d51078c5610fc0d8c6010c9505ce02d8cbd19760f0c01b80890f8a1f0c44a8893103a1f8485983d507ae0604782848109ca13a409f8e0b1d1a)) (q (ReplayFast.packedGroup 6 0x17a42f787e0a213023c87dc0150215430e31790c2a1f3011c22b909c8a3b1474781cec30fc708ac002451da1c23a340028eef1b5e01c42058f070a3a3bf4210850f0e764354413882d112621e442287e30aa6139427584e91e0a3b8c305881d05e20c0c8538ea4903b36bc03881ed0436175c3b286f10f3e0d0a28ecdaf00e23bbc002851d0822105c40e451d9b5e4384038840b1e0e3a340028eef21f61ccc39a8f0521563b8c1678ea50282213485242cf800a36bc038840b1e0e1cd4782873303da3bbc65e8cbb0606085410d8341068618cc1bc82cf07463c0c1b390f90502147472a902309422a843818a58a1f736bc038840b1e0e001430b83c5220a3a9487d90a0a20b36bc03881ed000a185c1e28303042a086c3198f0321f214341fd90fb905e213c43590fb1e0a44062f6863ea1f736bc002861721563b8c2f7863ea1f309dc6d78199033606d400b808f0226040472a80ad094220ac84880faa1ef011c879c071012943be52483f3148d43b61178ec29fcb07b41898fe4a03301bc0979018a1c33b5486fc241000943763d888289fff1d4c7ff50db810a218a0a1c2d7035e05d40b584e5027e050a86cc70b0b7618fa86bc1ed060a18dc10b417585ae06bc0ba440b83da102a864c771219142b61e185ef2159426e1e2909aa18b1ae42c1814d09c50f5e1e183d6a1871e34393421d80f607b4189821ca183001439987430e5a1adc78250b58c0a43b26d7cdaf04860012851c1ad02d5424e0f69092a13714441fd456b89fa15aa84ac1ed060a0672849c30303393c0603c8fd89dff0f04890440b8c6e43ca1f6c3db0ad1017603f8fd6800b3bfc02e862b0792001420883ed081636ba1f6c22907d914a6294910890fb1fec2e4880f10c113ce279858290ef0f2403e852b08190fb677f805d0c560f24002841107da3b0a205c07308150fb603f840a8363151c553405d9dfe3bbc02e805703621ccc1f68daf00de01c40368ea51d8639540f4862510ee3b543b9875d0ed23bf47838f050a220be435a870b111221e43fb8279041521de02e83ed213636ba1f6c1b100ba004c0118eef000a104477f842308323bf477187730eb61d9c30083d507da3b547838f051d1a0bac2ad82c1045a2924761851500f63a920d8c05d00ae3bbc1e28eff036236bc037807100da3a947618e5503d2189443b86270c523c0c783827f0942145417c909490ef06c46d78eff000a3bbc8898ee3082a3bf47e381130822192c2fe8f0100ba01b472a80711d8601bc752805721ae09e431281e9078a1284849887710fa221c407882b0fea1f641fe820b02fa03ea84dc071225d424e2508a438c9a1a3a0d8ceff148606c4777486f912a21ba02eceef00ba424a84ac20b222e0ff2849c0051dfa1054771841108461fcc6d7405d80ba1db477f501b8bf213b436a47b9836a065a02eceef000a10443dc805d1dfa108c20a8daf103b3b8c3f9c04701291f4644987d08fab221c43b405d878a00142088eff103a3f1c40480951d1a00c402380411dc6382c02e86110c5a189c3148ec31e063c1c13d87f30faa3a9280bc25d0bea120488a47d5822604bc8708e5505e212843ea47f383d20f14034814105f2082c3f988950f5e4254896405d800a104477f864b0bd217f4780825d09020174411884f10e64374331481d9b5e3bfc40e8a438c5a43ea40ecdaf03633bfc0028411083206c477147b98f723bba404c04301290f5630083d480bb180477185e900ba00f41ec47b98f7244aa3fcc01521d11f7609780908f731f743dc8efc8fbb001477f8423082a36bc88e8ee28f771a8c14947b99dfe18b476a8005082244046d7911d0c96426c77185fd1e0a3c0404a804300823a341758e0b0582120424c8a4487ab13f486c40ef8b6615ba007c41101290016007800500e636bc03f90fa800b003c02b8eff1dde03bc002806f00e23a9476183d50c4a1ccc3b9875d0ed23bf47838f050a22435435a82f90f750f560388ec300da395413c805700de3a9431281e9078a004c00e83d51dfa14441fd8829105e2254427881d0fba1fe410582f105f20d0478382bf0c52444c77187b91d1a0b7478290b309ce17e401d83d11c1611dc0d6813501b91ee60a084e9007a056a1eac0711d8601b472a827900ae01bc752862503d211847e38113026a382c3dc8e8d21863c1440483d504162136178884b87820d0a404c5e90bf21f8687b903f1dc51ee60a080390f71001677f8005001d1ef635b8726800b36bc00290fa80bb18042ff91051dc500166d780ef0ede01ec75287e11dfa01dc72a80ef0c5a3bbc02b80210236144465e8cbb0f7a01740018e8d000a0d041a18217059a0b5c1d1827706ce0a0c78184a1226202b2002c2f1060a001478347e181de1dcc86d80771caa01ec752862d1dde015c010811b0f7b0f1465e8cbb01121f244078831214202b47838f03060a0d041a1821706f20e8c1418367059a0ad4746872d0a1a017601a814100ba0222077c0ef00e244aa077d1011b5d02b630e84a107f101763e188930fc21f2440788310f8a22543d783c507f605fc1fb85c301de0042007ceff00ba36bc3fe800e812f0f0c123400f801e044c02e8daf1dfe3bbc3de808f012e438c404409780ba36bc77f800f0f7a044c04b84591dc63f1c3b780ac8f7b3bbc0898ed50f7a3a9404b808f08c2) (ReplayFast.packedGroup 6 0x6d40cd913d016e227c0218041008e00c40028e531c123b84745809b08f6073c079862d043209dc89583d31036207c3e88fcd01f202e424f825d1dee44fe34e8ef4a257139427485671de103ce7298e0901360bc4760913900c609e418380f31df64244311912aa27b01bc05b889f213a011c00290691f3144e676082271da544463b38508a1db394c2098e50816f427400b806f000a44440cd809921da02dc18191391cb244ee1208e4ea27312747f440b78226010c02080470062001405b91379cb244d61158e4c816f12747798e091dc23a2c760809b0786415c0f480631036207c3d58fcd035602da876d09d000a011c8768a7a9fd33fa4769512f80ca3bf4415909104f203ea896cef304563b02876c06f21d944ae3fa820aa23b380c23d8ebea22301bc7f74ed19da211ec70250ed9fde41468288ef308523b82871c433084e3b9a870c49d14f5437e2a18a7ea1b711dc25e50c58c2e0fe2860c7cd09811036318840ca1733b6420e8ed2a16b396420e8e52a15f39642148e50a143185c1fc90490981422e72b84331cb12c2e6f9869d0286396c12e8b0aa10307642b650698b661db42b650638d46397282fc49f1dee409e34e9026a0af11ec8185027a04e3822828c41d08263b9a81ec50f14fd409e0a18ef504ba285a810c3eb0a11401682f86d49fd309047794fe59cba394c24f8ef6817702ec0174e5d893a126c72e4f039e063bc420e8f089fab09041138ec69f7f18cc10c4f999f323bc42098ee49f33109c20d8ee0814f029c1054f0785e20662747ce8f083a3a2a3efc7df00213c0e219841b1de52e2e31c840c913f18ac20648999f5a431244ac63720d11f8e03d87e2912701b47f6488b80ea227a444c1ed1fd1221e3be8f98848f0f1c12342cf80f60b3a43fc3c7215d21e61e290a090c30ed484548598e6a414242bc797171507de0f381f687a30f0c1e843d387860f4a1ecc3c307b1082e0f4820a87f70f141fd43f7878a0fda1fec3c507f9213e216888a90771d3c85a480f90b2215a3ecc80f0fb11f2640787c8905f213c41747db90fe1f6a1a3c899068d203643c88888f9b221c41d47b5912a1f323d5c8930f55172643085c8868f20341a340118f6a00423d9c7b300211eae3d580109dfb1894035849d07f13bbe3188406815b01940564ee380de4492187c423061d0bbe1e482ee9d8707ac84049d183da2742752c77b20c53a3603590569cab0f2c813440980fa1022705c3c72041053e0d2814e8d871dec361425583de095210cc1ed0431085e0f6821688eb0f2c23a41b3834206ca103c1eb040d08160f58204840307ac100420383d6080a10ac1ed04290fa61e383e887df0f1c1f7465b8efa196a206c3c908190af60f882bc89c70f3427141ff83d607fa0e2c1a303891e163bb878487d70f1c1f543e7878e0f9a6d7c07b1fc921de31a8876997b01ec8714cbb80fe3f52411c3c720091fe6032806b1c99091e24683ea81df0d6c1aa8316800b091c77780ef00ca39546d7812f00091f8e0f6819902020852002c2471dde03bc6d7800500de019472a87f9011d1c5e26b852c85c30b8481e45c78fa2206a17ec12f200109d624286b084df06d407d42478fc63b0c002909321c106762f78183911605e685c8822800b0014870414384de0d3413a400b8e2e1dd2002cdaf1e0601c40028efd0286002c07741439b5e001477e8f0300e23a940348eef001718e42258fec800b0014752814300c239547818daf03da01c40348eef0c72086465e8cbb033a0bf417f828106ce0bc4005881d1e0e144c39d8fed082211040bc8ee31d1a17bc7df804309ca05d20bcc0050e7618546d784110882091c77141439e0636bc0f6807101de18e410c819d05fe0bf417883c9103a3c1c7528513000a1cec30a8cbb197a060c20884411dc60f0c2f781791d1a010c04790c11caa44940a18e0b06ce026c01d8251005e18fc09f85c6a18303bc1e48daf1e0601c40f68ea5000a03f4017813f0c7e436c0c050ad88823fb2442c42d21590c7631a8fec830703bc18e8daf00e6001440480951d1a011c77183c30bde10b40c1431d87920c746d747af80e602522e3c86510c6225444987af110a00442e3870a863b1434289831d1e0d4296023844101293c160398fec9dab026c07b488b807a42b242ec6311fd9211637687a8904f431c1fc47e1811e011c2314311862206f40ca451d8c0e4442144c3a710b9086e03881ed13a218cc141828904350b3e0a290ec81df36bc00287e101de3bf43a3873b1daa3c1c40e8f0281df1f84399851d1dde00141678411082e3b8c27e80ee903b01c420542cf859e3c0a3fdc80f0ff50b3e6d7851d0fc21ccc0218eef000a01c41678ea521be3b5420588091e0e115c39a8ee31e0a13fc16e834102e20bc409f90a4859f1f8400282cf1daa1cf478386370a460c4c86047e18fc636bc7618071000a3bbc3f08efd0842185c870840b1e0e143c86a882f104e213c449886b111621142a984e50c7e36bc038840b1e0e00142dd85e90bda1c2c78282f1103943b6189819a8fc3147477787e10822001420b8ee309fa03bc87687711da943b600287e1082243b46d7910d808643ca072c14501ca00bc067910588e212523f0cf030fc236bc0028617078a01c486f8ed5081644147838ea5217e428210dc21b05fa0d9a3f0cdaf000a))) (q (q (ReplayFast.packedGroup 6 0x3ec4e58eab82fa2a624e5c0b700ca019c20880051dfa20c43fd862504f2127408f882b212203dc04d800301e61d7422c88291f9245947508dfd216604d4755876913951d760338411016e001477e88310ff620ac848862500ca127408f827901ee03ec10580f30456026c8b18e0f0c4705f409a897081e73c1c07d40b780ce104400280b71d82047c2268073088203cc76391251d7e4474701853f897a0bce7cc87b2816f019c2088005016e047c896846108b23bc477082f30eba453434e8ef508f217d487b8e09026a188c26188391f920f4429f8970a1ef17d404d803b04ba43b605c8fcf20711d7603384591dc2001408f841100c6382409a896c85e7001403382f3016e4534351912c85e7001403380b7225a116477084611de2047c20880631c1204d47718ea305e6272c3ae89c880c709e408f806321d902de208844d00e6110489280b6a1df08ac78440b7823e01cc115827900c602dc7738e0f21db026c23d889ea1c316940ef4f07836a3c1c10550d39d0e42d6272803d07ad3a267e48065078a3a247038141013642d43d850c19d8e4304762503188f240c253fd0d3089629fa869cef108823b92860c7471d793f567ea87691cbd26ae27483d28ebb1d7487142f39d463b4c17989ab0eaa25d24d5c31b21c626aa85cc3ab06cd42d63d980391d1140f686a850f207942be037808ea11717ac85f505f8a222a6216ec2dd0eca0d1282bc5eb0c7d41467cf878aa07b20b47f88554a04f18c47ec47b985ba140a07ac3c30232026c23d80f510360f4a07ac7d10f5603d409f87b89e1f397454c4f038a2225c253fc4571dc1188e2a18970858306b40b740f3893e3f643188eca816f127c7ec86311e21019e00280b701e6019c0388b8b0582390c7298095008e01047288df30c4639647818a7e8c4701a48ab85151cc2102c89d42c180ce01c45c580f3000a188c04a80410582127482f45c781ee171c1e94e8f9d463a846fe849d00ca026c23d88cda25603da311c06700e22e2c07980b7000a188c04a8031008e010402190e100c23bcc7708e091d160f0c3d9809b0282206c46687aa974b05840a747b38076415a311c07117160254023804122a1019e07980b7000a188c8a387b31c86393472982c11cba189c04c8113026a37cc7478f0f212e397c0338e570ee6444c34e8e5b0286126412e8b1480cf1894033851107f620ac41687cd101a3f545d290df09853f56399875d1cc20be48694f0f9c9a089c7274f038a224512747c47708f615ac72847b381e6001487087b28fef17e41eb47b3800a03cc3118099228e1fdc31191471d8209e405b8ea300c200140798099022604d4704809b0f66227e07b87d1106e12f23fbd14d026a409a311c623226d1ebe1158e588c4703cc05b80052292188c24e912c8c47458c04c8113225a45640308a7f0a2a14443d78ec70c463b123d7ca7f00c23c0c77e912f106205f43fd82790415188e76786170ebe0fe42b6882b0b4a4302160ca7b01e7001407982c11c9a01c45c587f321d90b0605b80f31c86188c00280670f5e451c72990ed0c4a18042b584770132044c1608773108215b48898e610b4a189c28a8e5d07fa412425f42c181e6001431187af228e43b41ea8e3f2156397c7298e4f05d60b0487747afa16a1ebc85740f38c4641a40798071171600143f99050814f189413c80a68feb0d2418f47d98fb203da3d9c47708f63b842b5c04702f718041f540f381e641a431140f3a292188c05b800520a203cc030889f03d23c0c04c81131faa42e409a87f7225a026c13c822b078a127407b909110561fd41fe820b0a2a05ec78987b30ebe00e42b58e8e9e0718643128ef2913f3b0420e8ec68fef383c20e8e088c4700143fb86232116395c8a3841b1ca51fde87b889e8c47001444f8047016e44e48a48f03207a18040308099022604d489e809b1082188c20d849d1d8a3c3c31282790a2a03dc4e083fc8c47180442080611de23b0413c86231df6438c17c820b0fea1fdc848908d101a03dc853914d1d16189c8a5864b1df21ccc86948418c521d7432546238c22188c325875d1df51f6625f87d9108144e60029139113e1ebe02387aea2cb3a7c1138e9ca2c73a741158ea8a2c30acc0a7515f96aa05f459a515d80e2024a8adc6290ea21ef28accfd51db208ac75e4b9589da2e528abc03b0c2e415c863d0c707f5455628291538af2124a8a8cdfd1d523a8c7508617093a019401d882720ad438e28885131df53e663e6881e913f3e64039889f21c63b942148f08a29f37f42888e0ca1bb43741fc514d893e127477b514b8a021fc28a4c0731fdd451e039889ea27b382420d8e0ca27344f489c841b044e3b128a1c5a1038944f6769841b1dad40f6753841b1d453bb62388ff2961732dc65c858281e73aa420e8ea28023423400840b7800a01bc84e80170062011c02080b7227a065c0cd81b505e2026408980f3039a3bb46f98e5108f640f43fc8e4d2286189472e8627044e393c84b8e5f0bf240e440d810f04160a7c585503d9b5e398481e9145a0d2395a8a1ce4d1d1a20ac3e684bc9ddb1274032912f228236bc316821904ee03ec3e990911f9220ac1fc85b70c423bb4709847b20714506032849d1c063afc88e809b01ea44ae3e990911f9220ac07cd0390b6e0fe2079c0990226427400b806f032e) (ReplayFast.packedGroup 6 0x396472880111cba098e3198173060644ea008c071224a37cc23d853e801b001408f80b7002201c4892862d043209dc0338459089a1184208800504de127403284c104c60034706809b08f600ec466400d80e218b410c8277224a1274131806502e60bc42d3914f1bfa0fdc415882d2122423407b800d0301169e032849d013600ec07b8e8f2122144441583f684c701941318e0313820fda260c0110d4602dc00880710c5a05cc1848daf197a09bc0328005093a449410c83a704ee019c22c8461082216ec27c85a71e1a130470644f980e207b402182c7028a427c83d81a3038e0a4c37d834d06c60944173802f079613e22d3c0650b7a3814709873f0b4e40f22dec065093a026c01d85c711b213a474845bb80ca3ba470384c1815a026c898426f816e0044038912500ce11642268411000a3b84704847b04de13044e5426f88b211347708071224a3824002847b082209bc260d0f7227d09be03891251c12001423d809b0c5a086413b8ef704de3a8c030889e84df01c48928e09007611ec6d78efb0c3612f441c88371f9221d453f903884c73b942888ea0802302dc038806708220014008849d00ca1f5c40e912504c63c4c70786210232026c1fc882b212203dc13b89d104fa3c42131c005023e0014008849d00ca019c208861707f240dc431882b0faa1f3484888291f921f5c05b8071224a0fc4137826308ae454426085a50b7618fc399856909ca16f44e882771c0603dc00183d68b7b1274032861707f220a47e485bd1c0e38441eb800311b116f624e80650c2e0fe44148fc901361ecc46c8ee88b77185c0389125093a16e42de85ed0bde209c7758cb519663a24774821b008613fc0ba4263800a127403284110c2e0fe441587cd212201c4892881d07e2118c25e847704c6235c04d88d901ee16ec13b89d091af383439d8e128b773c6439d8f0c84c7011c032861707f240dc431882d101a20ac3ea9091103a01c431f85b90b7617a441383ef09ca098c31989d102e609dc17880f70136384c8a7870a84c701941fc882d1fe23c64786850f0aa503ee131865301f5171e04d847b0b8d1f5e0028067082202dc03880110fae115c46b811f1dce019424e8e5b1c1e04d4002849d1c99396e01d847b01f312f441c88371f9240dc07c48d780ca127430b83f910561f3408f88d7097929fe2dc882691af09048928ed08faf001408f801100ca001424e80b700e2019c20887d71e12235c09a8e0f013623647888633043205cc13b80f7212220ac1fb90d50a223c4c1898ea891b30194056827d2261235e0088005109712744b647d780220fc4033846300ca001424e80b700e2104430b83f9105642443eb884b0c66235c09a821904ee03dc04d82411c09235e05b804710d301c4047484b800a127403280670822185c1fc882b0f9a130442585431531212e032861707f240dc431882b0faa18fc2dc8241104e3b723ebc2411dad0bfe15882e481eb18dc10c4011816e01c40338411000a004429c844b14fe03d48928e0902321ecc23d881f0f9a43dc25e8ef50d3e272a008c0b700e2019c20880051cb62074892884b011a1ebc65b8cb91de63bc42318efb1c12185439d809b05fe272c319821b02e60bc41818ea300c2438c0088e8b02ea140477c85ed0d6a1d7631f870b101a21a2008c0390282429c46b88d900210bfe05b8071224a382404d881d1df61cec30a8005023e019c20887d71dee09f43ae84bd08ee11f477a860707820fbc2728a3105fe0cf41a182bf0dce3be42f686b5200a18fa17fc2ff06060a4c75182530496438c342879b17691f5e40e8efb0e761854038863313a205cc13b82f106063a8c03090e301ee1f5c3e8880d10c64362425c0b700e2019c425808e9cb71ebc7f44e4d800a047c4b64e039d42381c0308ed485070a0c1b3489984a6179a27cc4f91131272e7eb914c90cf219431f484b808e3f5c231426f860608540cc827704dd20c685f83f8904f09f434747af816e01c47eb475d8c2620dc3e6887510ce1a3c2dc863e8caf195c07dc09f04a903d607a8ef308c23bc207ac44b089a3c2205bc067016e39343ae80b7000a03ec0928df31dc6390c726806701ea394c31287f9082214441fd882d106220343fd87af1cb2089c7278fd50542213410547af816e44d23aece5708c21eba07dc0b71c9a001403380f51ca610441158e5908b239448318e8d10561f3425e84790d52396a07ac44d0f5d03ce8928df2816f019c2088005016e127403280f3023e03d4762846108ae3b1c75f86170bde0fe4414882b206e3f243e6886301f6130425e863f008204d489285a508ee1ccc00e856921fe434a311c6e70a0503ee08f911d097903d603380b7000a127407980f520be3a7207ac539023e10440378ee31c06026c07a84591d8e03ec39990c10e763bfc76740f59c06019424e8ebf223a00ec8a081b520f63a1c27480f507a6170c41340fb823e019424e861707f220ac81b909110c603dc82b827d1d921a7c76540f3816e0194002849d00ce10443128efd105620c484887fb0eba118408f827901ee03ec10580f30136212c75386231c19212e05b806500ce10440028efd10621fec312827904160bc424e811f1056424407980fb13963aac399884b22c9272e05b806500ce10440028efd10621fec31282790416127408f882b2122)) (q (ReplayFast.packedGroup 6 0x362c1148f2d00fe16ea466c061048637c2426c639043105d60308df102ea3a14426884f84863e42426c0611be236346c58229046a3cb478b80770b7505d6019811500b1048e30e805f0066126c091817507f11f5e0308df10fae1f2e11a8f1680b301643e547d780c237c44268f570fae08a4796484d80c208fc6f847d79f2a01846f88d8d1b16090c3eb8f911f0e16ec03f80771efa3a14250811b027225b23ebc0611be236346c5812704863e4430185bb040a015c03f807705b23df47428e9b083e00d43e5c0ad02eb411c044406182ea1f2c03084611f2208ac796807122491f2e030821b826a0262030c17500c23e1c22e806382760262030ce3b024a05d410d8f5700c2011c22b809500ae01cc038806d1efa3cb4742849d0456026c7c880a70ee62132030ce3b024a1f5c75d8f6f078600ec23d884f113e3a1404d80610f9601cc0388f7d1e5a104c24e80628f971f5c75d8e3b1012025474d804502823c5c0f382590f561f2c05c489f825e0262427c1750822112c2308f7d1f2201a411580f91e5a126c24e80711f2a004474247d79c76086c7ab817500de43e47b787d70822112c22e84611efa3e1c7c8812508f61ecc40f87cd045612f4796849b093a0c0c7ca80b71d091f5e84e8045113e3c5a3d7c12b01210ef628683fc8437086c1138f2c84c71834102421b843608cc78b421b9b1a362c53f82411f2105d64668f910fae213c4e284411ede3e341318f17008a36340ba8d8b0f5e3cb43f280730c72086414482030c1a3e5c27388cd1f221d0416c83390a162a9a0bac7af1e5a23347c8884f138a111c7c384411ede01cc1318f17008a0ef40898d8d1b1607fc12b86b100223a141208f57043609940ba8e3a8f5f23343d749d18b963fb24e2c84f00e6098c78b89c1808a02524d5c37d1f65233616b884e801f0114007484f919a3e444d582631e2e0114879884e919b26ac7be82631e2e0ef47c688cd082a106c7b78f87099a208a466c3bd13820ef446682631e2e01143018205138a26ac7be81eb077a044c09a89d094ff011403885ba93a31274032837d1c7609c404d835b049e23647ca86270c96396c7b783c710be179c3738ea4938b26ac7be82631e2e01141de81131f1a04bc09d81351d0a3e1c71d8065083612744e28f911397180c10149c58c2e0fe472d882b1ede1f3486d882293570ef44668f7d13560ef404582631e2e01146c68d8b094e118c2dd86031e5a08144e282271ead27164d58f6f077a10441318f171f1a40a416c8f971d3617e401e88d7103640dc77e89c1825e3a124d5c3bd0822098c78b8045022636346c5860f08b2114c10282031f223e1c1be89ab1d0a127409a8e3b048208ac04d8f571e5a236410d8f94935704bc1de4263877a04d41314885893a4282131c9ab03e63e3471d814304b2098c4e084591109098e7c38263142d27067b7803f0bf60ef40898f8d025e04ec09a8e851f0e38ec213825908f6026c87649ab82760ef2466c13b1f0d0ef646683bc91af13a41eb48cd913e3c5c02290ae913f08dc10f82331f223cb465e8f56910b08dc7c847d784823d5a1dec7d71efa01cc1de8e3b104f010404747fd895225b23ebc7d71f1a0fc42998099104e3e443fe884f84563cb23fec4111d7614447428061104e3e4430b83fb10523f2403887fd1f0e114c7b7884f058e3a6a3fecebb0a221ff474248279d761444742845f1f0e1ff624e811f13911f5e1de8e3b00821ede036808e8f5f08ac7c845c7808202422dec51108360fea1dec3bd013113e60228142877b13e4742806d077a3df422684471f221ac411580111e590ef67c68ebb09f23a1403683bd08220fc403485110a66171c7c886170b7a42dc1fd45c78152116422f8f6f1f0e126423d89c48b7b090411b8f571e2e40a47cb874122010ef620881251f0e111c1de845f058e3df47b78f911d3601a4288803b0c2e431c44245bb8c5a180c2d3c17304320814144820289f3026408b8ebb1f1a13e47be85331e0514fe307820489f302a422084471ede3e1c24c847b12d513061aa8270877b011c229809285c3183c10142d780e61ff2141c0970a221edc41642638866106c7c88f7d035f01cc7fd4185808a023a0bac03b013611ec3d98fcf017104fe01e89aa81e719ec35840b7851618cc7f1401185163efa006c0110226003405b8071000a023c02081251be5025e034909a80cf18dc1898ffe8023003405b8067082200143d78e530022390c03480971cae1444079881d1cc221e4416908d1fe23c3c6218c4100e218cc10d817305e2429c71f804305ae0ef40ba81af068a13940b587330a9e04fc2d28185036a077a079c00d0f5e394c0088e43012e395c28880051e1e393c12086a31cb1025e0028067016e00343d78e530022390c03480710822118422b8e591ca2025c727881d1cc214548ab80f2812f0034033846104823962008c00d0f5e394c6218c41016e01c40338411000a36bc8928e611be618840088e570a1e098c3168459197a08640b98e511c9e0bc41d3830900761cfc4b8808d04de397c04b8e3f09f20b8414140978e7e025a137c6b521661c2c406882084c7003405b8daf1cc21ebc729800500ce004472b850f0c4201c42088e590e76098c72e83f5176a40dc12088631c9e18fc3b285ed1cbd098e1318e58802301c4208846108ae) (q (ReplayFast.packedGroup 6 0x426c023912f19661204580827b213e32aa897c047046e087c50c84811a42447466b512b999208dc10f912aa25b125c69488ff89022862402c34f06c209c42c081a5034e401c24b88ff1a52201461a512b99de35dc88ec62d043123fe2c081a7034a401c24b88ab008a0d3c1b0827111fe2f341148c15043218b4869c243185923fe0d381a304ba23fc2408b01213e0444880509f960215dc1ab82190c6e1e3c594868d163923fe5f4822919ae086431688fd84863482473c51f063122ae1a7836104e2428447e834f06c209c40d28357034e434c84d891111fe0a4c14781ed005e0f1c88e90e91156427c3578c2c9157068447380af026622aa88ed09b0342239c1e38c31198a3494057847b1156354c0988909846a2ff247fd09b034a069c48488ff1b0609ec67581ed005e176410c48ff9212069c0d18111034a069c88081ed005e0f1c47f509ba226426c61850d391fa0d3c1b082710b0206941ab81a7092e0f1c01781ed051e43e488089092226434c618511384b209746625101a20209f413c8ceea20316042bb857d188a43fe13d8c60a1f3069c0d18110a1a730546068c1104f2096c48450a1834a069c85050b3982a087c1158c11139630b247ed0b3069e0d8413881a5034e23f412d825d1822428610181eb0ba200ba47ec34f06c209c485090b321a6160424b88fd1f76244409990e8a1db0e441db4911834a069c4878911005d43a6874847d08f23072874cc2509023462489c12f1f7523f61b081a506ae069c0d1828d121223fc017891311fa43a448748ff8346245448888ff21d303c462584811819434e1a7836104e242840d281a7200e434c871d0d908b2436e86d821f046a2f8286dccab04522f7286cd0d9046e08ac65550d99982087c67350d3834e06941e3802f0ba616041f586a70929431e0988fbaa17f04cc7dd50b3869e0d8413890a1034a069c67590b3005e07ac85f50b3869e0d8413890a119d642cc85fc21f198942ce2e88202a14316040d281a703da00bc1e385d1092e428461890b304063312859c3c71a4a0964488847b1aa608dc3528d72a14316041e384972142096c48890b3217e430611b8c2ca17f16041e3849704b624448598c1d08f21a9461250b3878e120423e86a71a31429e3528d20a14317441e390a104ba244424082031965427e1a7836104e206940d3909f03da00bc11b85d12143080c608509f84563052484c1a5034e2424483802ea137096c60845a78c7201fc2d3420185b6080240ac6670ce6179a405c80b1029418e3be86550b05417e0b486e70a15411e0c4818f005d40f6263867709ae15641ed8fd50a063e6c815501f8a6614dc26b856ea01f135c2ac8504a00b094414946658ce219942f34fff8dba1bac2f34feb8bae172c37b4fe988da11943158fd88fcf03ac25881b90fce16a27f1c1b31be612627eac64307fe118a7e7c0d503653f062bc85730a613eae7b28de908323dca7cbc41308563722466c8cd0b050a5603c853685230a541aa82909f2b19dc24840ef81de0a3a5d1c6cd0d9e2e8a7c8c637042d3e3626f814e9f0f01dc10a4f7d873e1e2a7b7c6bd09c5397e35f8e5e9eaf039c7f54f2d8c12080278cc60d0c121e1278bc5990f1d3c4e10690769e2319d433485e69e1f0e4c77c40c987261e2205ec0c9017a00ba786c2b105d13c1e2b984949e07181c42f4eff8af2125277ec60b07d53bee03b82929df31c043c44ef784d618241024ef389ae14ba778c077005d3ba633d80d104e13b962a185a89dc30e7c3c48ed59f4606e2768c62f0e4d3b3e346878a9d971e2c41a84a49d930d6c1364ec187460a4a278c4f10b053afe38487889d770e6438187889d5718d47824ea98c1a0802753c4750b053a8e02781fe9d4305dc37e83189d3b180c1004e9b80fa3fba748c4e9007a3f041eb4e8f92da2584078895c9d17180c744c04504053a1e22691469d0b01d47d54e61829200ba72fc147057902de03b80b69cb301e442e47f789da1fda72bc60f089e091a008c0770021395602582029c77183c71d4c43809e310a729c04b02791aee35d82bc8b4f183c02985a69ca301ec80f4e4f809e183417182049c9b183c02983ee919b028472a406180c223343518f909c8717742e686f69c7f051416c81709c77014c42f4e138876091a707c2d902d5381e2d885669c07180422882469bfb014c2dd4df380a2452a123c04d048d37c609990e89b1b06b4096907e830306042868fd89887180c427c2d904091f2e03e8ffa8bf717ec81c44458c5611123e2c46f0cb5116e158831882eb01d482e413f8c5610fc84b40619f2a01846f88175119a3e4422d813f1c76012c3e5445b882201846f88229047e08d47968f571e2e18b402986030c963dbc3b9842f1f1904fe4668f910062004c0308df1045208fc11a81211e5a3d5c78b862d197a014c027860302e63aec7b78e9b05e2016c0a080890f8a1f0c7e480850302143409f8f87201e3df42888f8d0ee6116c325413f80c237c4091813f1ef9111622282ee8faf18ac3b984490c9504fe7fe8ffb1f0e112423d813f1f1905d67ca80611be21f5c71d8175109e310c78b80611be2180c10282031b1a08fc7ab4d8d882201846f889ab04523cb4316864b0672085a621c061046a37c24e2c07b0b7505d60308df102ea3df442780611be21f2c0308df11b1a) (ReplayFast.packedGroup 6 0x1ab409947ed82661ab48018be9179a06840d18bf10f6611ec092881f04821f345f284c30b4a1fb246cc09b022e128446c509f8d3e04ca801c1a5034e401c7ebc23717b937c602f83fa99f306940d0804f02d92c8e327904c962f16d40ee47b9834a06842be816d0f7205aa4c6c5311fb1262e08981da921306940d0816c91ff181c22788ab89160faa3f7c5b30fdb0f040ef43e1834a069c88c43d988aa1dcc32541538c5a192a09fc4e9151504ce455834f06c209c42c081331862054c24b8d25027e2ff4022909b198a0f641f0808d0876354c3e7c45f046e35ca21dc12508f626321f0cd3d07c231748638d5308f6104c58a43e19a7a045c1f0843b082a20146b3443b8276262a1f0cd3d1aa6104c24e8b1687b304cc1a7836104e222ac0a98d25027e2ff4022909b0b02125c61883d907c2317408b885d011a111c4c6847b1aa50f860d381a31cb2023408443d9826622ac09f8bfd008a33141b08357043e08dc6758d730c5a0864226889305250f3e4028d52827f04cc1a7836104e222ac00c801b027e07de1218d72827f08d466286030b020d841ab8229047e33ac684862d043204fc2f3865b0022449a0a9c053008e2424662413391560d3c1b0827102660f640a980470b02125c21d825d11fe011c12e909f07c208dc8534153869e0d8413888ab02660f6421d87ed02a612043d5909e82a70f6409988ab069e0d84138843b02a61fb43e7885d17da2fd412e8031079e427c5f4805117aa07dc3f78fcd10e642fc5e848738136045c05c43cf8b020f3c20a849716291f3e455813307b20d3c1b0827108761fb42c08873079e120424b87ce90e7427c5f4845116451f3e455813307b20d3c1b082710f9e10ea3f6c25d069e0d841388581092a44c45f84153869e0d8413888ab02660f6421d825d006216044398153092a2fc423e8125131a04f43f6909f17d233e458a8e5917da10743518bf899f31154591c23717f11fb612e847d024a068c0d08ac3034e17d43f684112072207c401811104ee163c1568b1f076a15840ef47ed962a39642098bec82a70f641a7836104e222ac099843b04ba16040d08153079e120424b8ac30b622c8a0a9c34f06c209c4455813307b221cc21d825d0062427c5f481f303ce01442278bd503ee113c42e8bed078a1fb485f8bd10136045c0a947ed834e01940348bd11be22f623d5c2370bef1a945fc41f78bee07cc12e81f70466436c11b82c317ca18cc5fc90971809054e5ea834f06ba1fb43f787ab1f9a02d40aa8153143a284c27d82ec90e710ec2c08047092e21cc402c1a103462012439c04704ba0f82402c13b0b62077221dc581179a011c02284972136304411b887318590f868748a1887b30f84099843b048630b43138c2d1156006400d834f06c209c41ab8229046a08fc60a8c1107b2086430185dd224d10ee0d381a302220a2c1148c1487c304cc455834f06c209c440283e1087633e41218c5921f20a2c686c22919cd33e61218c091a42014c667c2351981302609084190d6510ee21d82431a7110ee09085810c623fb4208843b092e302485f825d18961204268898c9813048435988fc87c3201466783e10b021254402812104ba020c09988ab069e0d84138898d027a302412e81a11586020c6868b1519f211b42d98b238b162c8a686c411086e396469c4cf980a6069c0d18111051643621f0c581092a201412e808311560d3c1b0827103420fc46678ac31812107c58a846707c2163c58f4ccf88fa30261218d4e96432c8469884351a692c8620f84231a9521ce50c86a521d1201635181328d67120487b4445869e0d841388581092a04f4002847d131904fe1ae857d0816333a099c8ab0032006c1a7836104e216042bb835706ba15f44438805051e302411a8243047e0f640998cc91aee04fc68643d986ba15f46088c2d183204fe301862d081644aa099c581115615dc2be888706c20d5c402828f181208d4121823f027e125c14980310032006c1a7827104ba0484359813307b2120487484451a290f662bb857d07b232cc67c8d150c06424c2058fd70fae14c21ecc25d03422b0c2fa901707b221ca099cd210902263409986b08d671acc69085f5202e120420c890d90e6400c81c46b38c3a0f1412e864d0c5a2c846578cf90c0617d480b84810bce21b448686b30f592c86316835d0afa32f42058b210c0644ae2f38ccf84021b0a590c57707e215f429b8cb3190a333c2408515164104fe00c801b06ba15f40298c11198232bc31686010816179c3619097027e10442288cb702460012604c36106ae201414785770b0215f444388ab0032006c1a7827106ba44ac8968bcd04ba44bc1e7909f046e08cc5fc8be50c5a180465e840b0bce2f6460486c3212e04fc228845517da14bc5f8851509362caa897d12d179a09741a7836104e222ac89580310b02068424b8be90bea405c240887315860f66801858f07b144b61b08357100a0a4c09781a703460d841ab880502120a4a895c581186a300412e80472259427e84f8053008e2f7284fcbe9008a32ca402c805213e44ac897513188fa2862897cbdd21b6090c10c862d198144ae84f880521b608d411b82190c5a2fe2269c1a10346134c0ef41078266041a84fc805213e304411b821f185a447460a509f8b0222ac0238497069e0d8413888052256))))) (q (q (q (ReplayFast.packedGroup 6 0x272221dc2c307c22f8403d8bd90a2214e42bb857d07e214bc5e68361069e068c21d827d18021a841388bfd04ba2b8c0788b2a88770b0c1f08be100f62f6429c85770afa0fc4297843b0bbe14445e68361069e09c45fe825d143d177e1b080e706ae1a84149443b858601ec5ec85110a7215dc2be83f10a5e10ec60084a116a910ee161807b17b2144429c85770afa0fc429782f313321a945fc842109a22d221f0c53901ce0b0c009836106ae15f41048279051a436c115822717f22f943018c43040a2f5416d8c050a0e13ac51942f38342044c0d181dd0f4e076a161d003010902e616180b9082e10b469a42c39a2a34842108d1c817302e469c413f8c0e011c22988aa817310546b140ab8782076a042d09f1162021405c81ed034a069c0558d4f027e0f24017804502ab08dc002413f916202ac6a78d57010a02e40f687f91a3230940d381a31a62105c46c87ed18a502ae04280b906c20d5c0d381a3015601141f088ae8157021405c88b1027e16040f687f9092604cc1b0834f04d60554055863905e60b0c21d808d1fd902ae2c0849301562c74161847b05e50b0e6908237196502ae05582c308f610ec0468b15082610a469c42c39a2a126c6944155834a069c01789110ba2177c342891509521e7448b413f84ae055409f87c282ab0114850413f83da1fe4161813f085230b412c8cc0827f07b42bb857d027e055431c82f304b233041208caf2126102c7ec8fed089614c209fc7f9058604fc179d0c1182104fe092825908f6330466482f3027d22c604280b906c20d5c0d381a30c5a22be10c82930fdb04bc08447c3984a176e12c800485871fb460e400988f6002205cc0b91f7602e4097808482ab16042bb857d1842096458540b982aa04cc45780b88303316413c8ce6817306041ab8361051a02e41a7815504d602140d082c30bb6241c4748259016632dc48e90ad20690b0e05c8155010a1fe43e1841121b216042bb857d1ff60b0a3fcc1a5034e0f1c023802e8f8706041b080b9069e055413580850b0215dc2be849321b21f0c22682c38586336a3e1d0d90b0215dc2be8ffb1a1a0b0e10f8b0a830305540c040b982aa02e40c0cc15043e304205cc35706c2060414685810f860d3c0aa826b0172021409982c31216124c458847b12261fe412c8b15011a10ea3fcc12519561fe46208625093a026c13c9132922706940d3802f1222244c49a490b86ae0d8414682c3034a069c023802f12161a7c880491384b21274620490ba1c6246a161c1a5034e104c4588047005e0b0c34e9101120e248412c8e5c916332cc6258cd704b2127413c8b0285870d3c1ae8411083a106c7818cc11ac613ec27e82591af631ec17682c312151f0e0c087c28fdb096465947c386c205540998581078e124c05c8357051a1f0c3f688afa2021a7486c415581720214099858106c206941ab81a703d6401c0228493005e05540c0828d0f8604943f691010d3a22bc6738c4519ae107424e80651cb522be13c822b18b11fb648f892308f6127462547c3982a30341e9c49d04f2248a0c0c913010905561e4808518423454092847b116204bc1e48cdb06c20d5c1468c4f04f2247a083c1eb008a00ba05ccc250172044c08b8fbb18a502e666f8085034a15f40d380b9020e08ac10f82271a9e001467f81eb200e01146219029005e346463a8d5b0a1213b44938279025e314a083c36106ae04bc14640b99f76337c612808506c206941a78357034e0a346298279115e22b4017804504d6001412c8986815705546104009882600ec25e8e5b107200243da80b8810b02143f68107169e02aa0aac49b186904fe24d84bc815716040d281a1034e30b45fc8d4f1a7200cc853841f078a017c09f818104b233040f590070926119c6908ad5125a24bc055802f009e31ec8858fc90f6205541e94181985a2fe46a78d39214e04fc02f841f006616040d281a1034e08d466081eb200e124c2338d2115aa2c54497802f009e07e463d8b6102ae022482583d2827f06940d3847b225e3482042c7ed034a069c5a78bf9225e1fb40838b4f1a9e2fe485381a7034a0f2409f81ed005e00c431c8d21085608d4660804f18f63f9c64c805b05e21f9202dc05b028202243e1808503013f9e8499130969f1aa4099498d8342068c0ef413f827e2f840838bf1179a263409985fd0b020d840d283570afa069c11390db17ca401c62187d709262fa45ea850517ea11ec274869d051e300413d8b4e827f04cc4c685fd020e16040d2857d034e08a411f90db182a337c669900718861f5c2498cd70a0a31b4671847b027d343666f8cd7195611ec12c8b14931b1fb46864107820e1fb48968bf921f20d841ab898d1fce0a4c114884d19cd26362bb857d088608a411f90f719ce341431c90931319041e3f6912d21f20d841ab8d39217e041a707c1a50342013c7075131847e3412083c7ed225a2fe487c8d77185a069c0d191311a42106446c810718b144c60d281a7225f401c6674d0d9a1a2fe2896c6ab026542fe85f8292a25718a480f51278342068c0ee511986720ba287cc6a1026543de114823f19ce102c68250c797da105c5f447ed8fda06940d39003218e401c87b8431086e346287bcbf108522fa2863c2431fad3f9e1b08357034e068c0888fe705dd1fb612187eca14f049c0908c24a007) (ReplayFast.packedGroup 6 0x4e47dd8c5d09421a946c1415b88320fe2083c0591aa6041c5fe8ffd1a7a0b0c7018d25083204e47dd89bb02363172083c133026e171a02cc4a707b2056c618805906c20d3c1368135020d0f665fe805907a708d466243bd834a069c0f6807f005d04760d081a30fdd041e2c081a1034e038406d804d092101660ad8c31094e16040d281a7009601646758107200e1244832811d02561f6208ec15b1862069c02581a5020e07ac01783c91a7a0164675836106ae317414683d2820f041c2fb8c9c820f0ef469e810700b233ac1b0835702ee047462e849d051a047c1ec89a4823b01b408e45f780b233ac03787d887b30d841ab80e7093a09e4040828d01162d121dec073023b2ff402c80b4820f056c618804b0822041c08e8bfd083e10dc21584351a7a35cc6928d6707aa4344301834f06ba1f5c1748204823b041c208815b1862012c0398d3d083a104c20d8d731a4a359c4e5856b01a23f1a083c15b1862012c0f581a5034e401c1de802e80b306940d38059023a2ff40388107200e0ef61e48d25082634f208ec059034a069c20f842b1a7a349403f900680b3056c618804b077a01dc038807f00f631745fe8d3d093a17dc30182050c5a016408e823f1a1104763018c9d1a7a15dc2be8c4305b60f6463f8d870a0e359c297851109d62eca02ccc5d17fa047469e8d25006e01643518d82909b00dc62182db18fe361c88187f68bef07dc5fe43bd82b630c402581eb034a069c01783c91a7a0ef462e849d1262069c0d281eb02b630c4025802f0b020f242538d3d18ba1274803849120ca04d45fe823f1a12102c03085f7197a119a2fbc3c91a7a15dc2be8537193a14544a143bd82b630c40d3804b094e16040d29007092204b4832415b81520ef462e85f702b61f661148bfc8bef33ac03b82c282b70ef462e80a902b5041e0d281a7020d0ef605483bd17fa17dc24e8d3d00e604ca2fbc5f719d6039c2538581015212541b0834f03420d5c138828d04f22b2c5a680b3160517de1de8bfd015201c409943bd8232039c2538581015212541b0834f0342020c05a82c304e204f403f85f71a7902d61148cea814f029c05a8361069e0d5c16182f304e2004c02b83bd027a263403880730b4a0a342c084950fb2354c6128c5319be097413c8b01043e43a417080048fb342cc0d0884d18ba33ac69e809b04f212743ec8b0301662b2a426c47d04ba2c3414f8b008bef12742fb40a7816a0d841a7815b04e2029a0adc06d0265029e05a82c30072004c0ad80a72136272c869415b80720b0c00980a72226272c0ad40a78072029c0ad484b9f3240e2401c0770221200631f8fbd0f651fb60368fba816b02d4161807700da00e435481aa89a73e9c1db40b58342068c0ed84d301691f7e24f849d1a811f0e03f884c8f57102c29845f792fa263c05989c2816b1a7c2bb836103420d5c16182f3052602d403890d7027a1e3c2fb87ab132225ec15289870cf6164c4ca47ab8b0215dc2be81a3053e25fc4db80f10d1a31822fbc997053e26ca05ac3610d3e0d5c14982f30bee00e409e80b483c306840d181e0816b08a48808c4519de02d466f45f7858601cc02b83610d3e0d5c14982f3131a169435484450303060466d822b1a71111662c822b188906062228d4f093a0602222c22b0876337a0c0c181146110ee20e888487c306940d090ca877b06840d181da835708a41218ce682b70b0c0098229046a090c6608ce7185a35cc170807700fe23f462c8c091a71029e01c82f30586004c2c083610aee0d5c2be82350356272c6088cc500ee01fc2228c4116161a94664829304fa128458140398586004c1b0834f00722f4403b80a707c21aa4053c2c300722f4403b83bd17c100e616180a717da01fc5f083bd0586029c5f6807f00fa0d5c0738361051a2f8413c815b03d22f645e6809b00ae004c1a7843b0bfa06ac13580390409056e5f0822717c900e615f857d0fae310c16d8bf517aa141c60284eb028200e449287df02b510ee16180a717da01fc1b08013069e0f8613881ab9396436a05ac49f132d029e05a827d1802029c5ee87ab179a2f7412c834f06c209ac07382f317e204f424e898e814f029c05a827d18020b0c03d8bd9078a2f3404d80e705e6015c0d58bf90c2e1f0c5ea814100720f845f8813d093a107445990dc87c302d413e8c0107c22fd41f88bcd05e617dc21d47c39c1e177e1208be483570b0c0098361069e272c34e8270816b06ac1b080e706ae02d414983e117ea177c2fbc2c300260d841a788ff04e20b843d58bdc8bbf0bcc5e680b506c2039c1ab829303560fc421dcbe90d421a945fe8bf9218e1aca0d5c0e705e62fc409e884a816b039c17980b517e204f421d40b594620f845fa85b1034606840ef83b505860fc45e6809b05e6128460081ab17aa177c05a88008357004c0d08909219a13fc2728be9180a00ec2fc81ab103e200c2efc6a1055a09745fe41ab97d20f5c86385f6814f0f845fa83f1179a026c07382f30586015c1b0835703462f84146808104f2177c09e80a709421f0c60040b58f6a00e40d580b504ba1a845fe47c38d4a0ef61158bf8814f09e431280a701ee0bc4848819910560ef22efc1a1034607742d88bf1087712744cb43e18a720fc407382f3058615dc2be83e117c201ec5ec852f0a2210ec5f8813d093a)) (q (ReplayFast.packedGroup 6 0x3ed444c83669657012c4e54b1d809641fa586c2a914412c0e03b840a960301dc0b94aeb856a0d9a571c3c70792118a56ac5cf0b961cb2565c3671f6a093c2f34a4383f6050a4e1c02503351af635e85e6936701b43ad49a588da118c0398fd8933301c410a499581b207924c7c3db0921263607581b892ff16841d8878e92fb059c0d9497b86fa03640d982d90285250e34c85e6926b093c3e2492d8f820eda493c38301b209c2492c3a906cd24862bc8490923f0df40b3871581b206ca387c5e70e1e083c18b46c98d924392387c70f0e2a179a48dc1ad05c9245e1be81fb122b092c13649138d221a4c2f349118826396a485c42f1ff110ee08f843a900b1b9c40249098c26415a359c1170d65048e20f81228b7b01a42de48d7807a235a483c54d21bd23f61cc8ebe8bf700fc2fd42018c1a0802474c42f21cd1fde01e87f680cf148c03348b38c06081243cc06910f122c6250861d04fa290a457cf8f0e6a1cf439d8f4e877b0f241de42e180a60b822b5c4590ad522ae03f8b8a910b014c761484d873e3e9444d87ef036e1bf40bb8530908305940d948058562059c88c47ff912e3e9444d81b904fa3df23f7c39f0f111f7e0b387d98dce141a3ebc0cd03651f4e6158c290b05145e28b81b68f9f0d2413647c7851e0a4c04e8ef08f730df476482e68f6b19ec13847b18a1e39223adc3b122851cbe24285828bef181459145c7825a42a22e1c6290eb6192a2bbc06f201102ae0d281a70155111628f872a81373f2404d43e180263fb21e9c07502210f3e1e78d351a62109c68a43cf879e347420d8d18879f10542098d4a86af19ec06e41f7804641620adc96302ae256a055c1eb009600ba04dc5ef20710216245882280b30164019c6a9010a06ac04d80a7058601fc35480850136029c16182ad035601dc03d83610aee0d5c2be82431a72326462c815b006607dc1498d770a6e35fc13e80aa82b734e4250849d1aee1a846a7409b8486333a042c6a9010a00e45fc80a71fad00ce32786a906ba15f40d58633055a394412182351a72316464c8cc1078a017c08d8609014e0b0c6168023002600cc04d904d040a080c16c82db04ae31ec361814121ae09dc07b87d321221ed43d8882b0f8e21cc2e1815b011211dc690841110450ab61219130814f012c05341f786c20d5c86b8efb0815047608e8bf917c208bc5f2418180a20f82099c18102662fe209fc72f2035047608e813e83030604673822319810606118823d195504fe682823119a504ce5f0822517b90476122822d19cd029e304826904050216354811d010a3414053822719cd047604280a7048208ac66940a780e2029a05cc27f0942457c575408586c20d5c2be8085014e01b4038807300de0a346438c3d192208ac10f82791932321434e8e8b188640a465080b918d2329428484a1191a02d62768b52814f44941614085810a004c02082c2810b029c05a81770aee0d5c1ae857d023a0214036807100e643642fe813308c23f1c3b98841063e14dc8408342826705dc2bb857d0a5e1ee4099821f0019021605a808f026a021208ec0a7016a047404a87f903da438a08ec60702ee0d842bb83570afa01b40388073051a438c86c869d108214dc006821f2202337c6228cdb19ea1f7c055c51516a9029e05a86092052081410182d904d2029c08e81a1034602aa08ec2c30afa022c781811d0a0d02e622c867b0ad5029e13482c300da0d5c1b08071051a0bcc16c90290c1207ac2be850901721a7405391010116258205cc2c300da01cc1ab836100e20a3402b82f30342068c22280b9011604fc0ee40b9858601cc038806d06ae0d8414682c300ae0bcc22280b9027f16940c040b986ae0d84146898d067615bc09980b904f228b2053c0990afa1424161807300e201b402b802305e6095c0bb857706ba1a7442085370d86029c33483b503b2179c2b386110266440415687ff021e40dc10582f91abe351c2de8d6e816b04ec09f81770aee15f404c808f08ba117c22380710a5e1ee428281330456348463d8d39016a358a099c57d0a0a15dc0bb852f19c6336c66b8c6d016b14442748aa280b301646a980b5026633140fb87cf17f907de1e9813383ee004c025813283ef07dc6b980590d5e354a0fbc1f7016a01646a9857d04862ff422e83cf0a0633e402c8d53016a090c5fe845d1ace0f3c6c3874103ee3494273857d0a06111c69e86170bde07ac20881a5069e0d740d381a318fe00f446b881b206e025c64e806f005e17444a5820505d20ce40ca43cf816a01646a9824317fa111c69e845d1ace07dc69285ef082240a46848747079e31fc748822f0a1e14446758d8b1b5e32721e7c1a503420b8c0b541f780b2354c05a845317fa11440fb41078226026205ac0591aa602d40318bfc816b090c6b980b51a4a041c00980591aa6380c1b0834f04e208d44e58cc4816b041c02b8013016a0f3c03b807118ba2ff408d8243046a08fc6b98cc51a12180c4268204879f33ac3ec8ceb016a041c02c8d5306c215dc1ab857d00da01cc037880518ba0a3469e8c9d1ace14bc13c8511169102d61e78bfd083234f4083802300260ef405a43cf820e01cc69e84151ace01641e74107826601646a98139020e35cc12185c717f90f661b0834f0342069c06e80e1009609b2083c13300b2354c0838ffd1a7a) (ReplayFast.packedGroup 6 0x3292869c62b0bcd4346009810a9a3b0ea468e50cd8d6e3fac39450a98c1242a2865c20d0519431e15b8366a18309b485fc04b116542ce36b8ea4a15301141024c7b9f4a226c63d835b18c130962638c24a14f3b542bc902ea14318b4580509f871a0eda630c39f18c1426e2e586f2a123014c29f50818bfe1bca839c017003e023a371c6e30bcd2f2e138826d178b012c1314bc3846e08d46e74b75879a0f1c2814b7180960124172494392862dc45ba494392862f2c3828bc492871c0c3848bc28fdf1fbc40846978d2e250a832c01302d941661c08d530f09412e1c0801b1ffe40d6174804f05cd356e0d68d5aa037007400980dea0070e7c0db4ffd87021bb43c24ff9873e06e27f3c3e502d214127ebc4970af214227e3c04709313ef6372804505c93ede20885fa985330a45384cab995629c27d3c57103893e3e1ff846a9eaf09440618eec9e270edc7cf8eba9df71a1c07382909de3156426b8ed587b61412761c18d1e253afe0fe82ea8f1724b43c54ea183de07b41474e5b86fe25f40b38d5a9c933df41cf8ed48e1f0a4c147807720b91b961728d5704051b6615886e50db21c3a71bc77d21d5383e14090769b17135c2ac83db0a05361e25386b09b0706340c3802e9aff35dc03d828c8e731ce471487431c6d1ce639c87351c412bae3bd8aea9af7012402582ea823b04741538a209aef0a4c146863302e535ce4138041003a036a363c6c70f5926ce4d9809082c70dfc0b14d6f858e209c0d94d678d6e3edc3784c4b876206446254d5f89be160a69ec6e71a79356e6ab8e5505c931ee1cf8fa5113631ea6abc2e50c1a0ba2492c2b1124934f60b38d3c9aa70b9c3048bdc96a72d4c1b34d478cee1e123f7c89b0fdd35061da81e49a7b156c7d44d35809a41fa692c59f038932ee1588cba9a3b167c0c881c49a3318d43944cef8c6e1ca211dcdb91b4e08ec6e14ceb8af6141264ec6790f09254e2d08fac9207189c692411d9206047464e8cee92a3190c358491b80da01c4146490392a604743bb811312a2449c0f2891b12052546677895312a1246e3c1837d19d6246c67ac35b05a609b2675c37d02860b8c0d949038eee0df43c28cf506b633ac48182ea99d70df41688cea99eb0df41b3826105cd32866508a7099df254c59ec2ab05422cf2675c2690365335e1be82cb1a6933161be81f9198932461be81f919dd2dce1638043003e05b24a9c79f023925461d68cce920308fc12182291e391fae3808ee0823b0aac08e8a7087df137438686d917c104761dd8cf50782347408e81ed07de083c48b88db12a10fbe68e81131202077408e8d190f4a0df43f28a0b12a6172c31b8633042218b483680e71116042482e80151f6625f43cc86ad0cf60fbc233856f0a662ae477087eb16e32dcc3808b7092a706840f6824b02e62d840118cd68fd70e5c0dc87eb11423aec55a495199d61dec3be85e68bbf0ab42ef8bf8920706b4135490183922adc2ca89f08fdb105c6ef411d878234744a9824b051a3ee408987ed1202008c010806d0d46047466b490192023eec4a8490184960df43bc81091f764174014826b03f632423f6c24b051a3ee4669890112061a8c66b87ed0239334e1cf8cd29a730ac418a49539a3a068c69c8fb892a3254c4a88cd69a73092c1be869f04da07ac46d8cd6936701bc4d94d3584c20d9a1abc35704d534c65f3824117f534a637882e69a3301c468c4d258c521e3a690c7031dc134761508a369a330df41639125011e07e4172835b04d5345631b80770431343631487289a13138c2c14c7f873e23f40be8c7e9a0b0b441b34cff80da442267cc06f033533d61558a7099df01041354ceb85e60a22669c24b051a3ee4073868719a606e23dcc1fb0f71339e03790af002e066a671c20f051d337e149828d0c66336e038817299af245c348869312261dec5e64cd39f463df2648c3af1921333e08981e299930eb440c49178cea245a662c0d304d533061d6869511122d8265dc191063132de1518a369967004c10a4caf9f2232ec10a807b0a6532ae1948a5e816f16841d880b6994b1c8c3c74ca1866a2ad264ec24b070219e43c282db04d9246e0d0891b06cd326617082ea8d331a648114c918d321a5c5e64c8d8cf6050a643c5790a5d22261d78699051e18dc4bf40b7911202dc4bf4c858d0e1bf44bf492d925a228a63fcfa3036d31ee3f78ea1036d31d671d8c6d8af2125a634c1f117a131867be8f57037131763be824f06cd3166036809298a710947a14c4f834a0acc40c4be9820a2fa2625c7230631058e0b18fce873703a41cd81b8988b01dc0854c41898e03ca61ec6b50e6a04fa521c6751485246e1be825f123530d633a81fb04e5233606c88cc986301ec10c4c2d8de20ba2615c15d02c600ba614cab50656297a612c3db09313086170850a983b0dfc8394c159f4e06e2608c37d06b60b441354c0d82ce0792444c21d111201dc3ad40b7816e222403d81c498130f744d2489986b60d341b0889898032ab40be8a0a97fb0d6c1a682e697d3040c0174be1856a1b0a09fc13f0fed2f7617382e9009e080a5eac497089e12525e8c2b3005d2f361be88191f6a0ad42f34bb387b624842814b8b814e0bb25b0c28f16020a4a5aac37f03420ac45a74b5388de11c412a4b4f875e1de4390871b11312d36026846c9133))) (q (q (ReplayFast.packedGroup 6 0xf048374e578efa0d8c1ac87790c623964146869a91ff395c47f8270a3e710ac3578d32a3e3148c39350d38efa1dec1e490d2a3df183c3bd877709f61d8c37851eda35238ea8f5c48120711cc628f8730967335942128bf685eb0d8c1ac828f0ef233746a182f504f62ce459b8701167547a68f48bf71a6e106468f51e9a3d22fac2118d16a3d310542178beea3cf13fc37851e58e761d1c68951e3a3c610742148d16a3c734cc20b8d1a848f091c13847dd80da1f728f0c49f1669477e67e806b19a94776670806b1a65476e317869aa3b31df43bd81eb078e183c2f351d78be6139c23c83d0a3ab34ec691841917f5474e2f785ed1a59212e23c85f51096130a706c25b1c1942e603890b8a3a3182c7d451cf8a1e188438551cd882611e42fa83f9000240e28a9d1530a11472e195909e978b0d1418c484785b62f122a9c2830a2217042a986d51102211a8e4c0cf0931471e09b8098a38b11bc24a51c381a202628e0c5110aa541563129054921b120401d890d202d24b649680c8a37f15e428151bd8b2e3bca832c01f20c93ea62ab8fa8a377162c4ad51b98c56101a421c5a910864372874c66b0f89436633e86e90f09417e1cf8ef89d9f0dac86c480580ee447221dc06508750dde1b7837686c30e74767434f86fe201202dc36100b219741a78270806b00d402d47c79d421f1a137c73704dd03e620980f896670dfc6158c6905d90e661cc8b329e4f08dc10f8f269cc3069487447b98bfe1ee23ffc38f0ffd188e3738b7520be188c730850a871b0e4c1c7838d16753e1e1e481ed1f0d46de8c6914b236b376c2148dea836315340d851b385ce37cc1724f2b9e56399413d8e80a36300940b651af8b12162c47b51ad86920c621bbc37506ed46563009194a35713f424851a989f60ba2446c3911119366608d8117023e36626cac127024a36528d3c01d0026036a6fcc6390bcd368e28385050dde01341f54d9b9b36368c0908df8a34b36bc2964991932246940938da2a34b264473e51a3a31a463e6ed918f1bd545e68bc8deb045637026cdc1170236366a8d0c5790a0d467e1a9834905cd037e012801701bd46760a4816ca337087c11a8dbea32307ac8c840f580ee03d2589c35b05622d821bbc37716253b2600b82b302c21b924bec37f12f9037606e81f91d922dc28b3d16712d12e9626d8ba4833f136c0cf5151856a45428ccc4311ec524960d18924a32f19e47fe4d319a6208fc1218d06a32b013442f51938e5214da8c6d18d1ed210647bb519183de09b28c7c4171bc1463621284311ebd462e2c3858516f146262c485851299461e3048684a30b38ec24c51839af641c28c0c37f185606ca7c3c639102903d67c380f508b538be12d82591c5d45fe8bf823f048237aa8bfcdcd04863d2a8b7c24122dd45f625a8a79896e29e28bdc5ff0c060b9a8bcc22904863ca28bbc60110bd2e0e2c4858517052e1e3818709170d45d6554853b15612b5e2c585870b0a2b5a67ac37d19e924e62c38585127145ce1e087a8a2e30e047ff8784920324048b7822b048236e28b7c9011b86089c6e7516d86fe31a417482e703d630aa8b5d16b1b82087c6d8516b846a08a47625169834241bc2c1515785b2455a8b3c54d12e945965b880e2a2c7032c01751579046455a5d2c2b31749457e3048e88a2af0b6c2844ad98b12162c2c38ad8a2a31b7c75249c78b12161c4e3514f82d2023a8a6c2e10a0a0b8c2814acb86fa2b2a56ec5890b16161456e514b9ee23dfc2128de6a28f0d4c1a482ec95c3010c1764adf95be2b828a1c073217301140494c1587223052763c54913d908f68a185430a922a8a11dc779056242e211cc1bb029d089611c91471d8e089411e823aa28f08e4122822f04753b1e6d482311d7908e67639147044208e411d51479e3a088c6e74ec79db23b1c1168db2a28b182c3785143955e14ec553514186b60d341764d398b4a07924c4c07500ee34e24c3c98713112f461bf81a115fb3ed45e883669323046c08f8de69313262457e82a713213cae13e82791e55261e15589869aaf175c2e586f095cf07ac0f88ae69a530d6c6ab4ae78bc6174c6944ae195ce0a6457041b989a606e25d6c5890b0e16145d6513f94da15245394adf853e0a9456f4907920e2abc2a08a829aaf0ba435b8c2d9aae30b24c3c29f054a261a4e1c01d1385262615082991311318644d8fa504960e9c63046e38dae1b8a600c2e11e5a422424c4b699802297a5b2c60d0de51b3e5b286cf16d12d963668b64a27b182410350d1802a434289dc0150026042289cc205003e173c15e46bd9f5a1af42c151378d7e0af285dc0ed21751c561c18714a26b246c04748418706034c42051338b3e42c263dc3a718f52d963658b64a2630b1c021801f02e144be1da81e2a25b013c135509b994a1adc84d511989ba160a889c70d0e263c4281dc6352075442e33d8926a1771a34252480b8bae42ea17dc2af071a427c40582faa2130e141b351038c161bda880c0a308e9437e012801f02152ef638890de8d9f1b3c5de46c18d82137c15e50f985720c5a162c2af058943de1d38fb88f170e4c3c550eb8eae1d8c36150e98ef60aec1b350e79f4a226c63050e386d64372255c59f21bd129625584a4a1bf156c85850dd8726436619883b6a1af204444d8ef8994b1adc39443ab8756) (ReplayFast.packedGroup 6 0x340c4408d6511fe11a2440cd03166e188435783c5001e1dac22e8e071be22fec60385ef0e6a18fc43288631f9240dc901887917ae2f6c3da920109ca22026f8cb371a06381c3578df104861ed430485e905b200dc0078d751c06326c43c88291f9243c481c84e5090205bc0d68c2e9c071ed42e58e51241137c659b8d031c0e1dac26786210d5e003c2bd8509048635f463e87f7103640dc6f8850d1c05381e007876b0d5e348c8e9862113a218fc431903710f2323c22e8beb1be21434267857b1c7e1424701c7710ad1340e59b86210d5e003c2bd8d030ed6380c69189d123a618fc431903710f2323c4278beb1be2381c2848e3f8f6a172c728823119b1380e3b5800f1c06213c71f903309ca480482290c98486301a822c4e50bde188439a84ed0c7e218c81b8bd71be2381e2868e06a06738fc701884f0ed618841e2800f0af622043da850914f9220600785cb0c1239443698c07046233ca369c5ef0d6a1cd431f88651f9222048fe83d707a21b4c8728bfe9c7f1abc701884f0ed618841e2800f0af635f45fd85f90d6a38fc40d903314fa14243da85cb0c1239446ba8ce903d21eb432686a71af140ce27284ed240231f271fc5f9001e1fdc8788c7d09ca4802701c5750dfa15ec1f885372191340e3578d65166e23fc64bc24317ed2cde3578b371aca31e61208d02966f2cdc3578b399a0e34c4113877319d12cde59c86af0bde18840078bb70e7a08bc31f8863206e21e459b8d30976f17bc00786ad0d4e342c6988d0f121a08ac22e8c1b19aa04dc85c4b37909e2cda59cccfb0d5e09046914b378ee6322247fc0451a3e17bc310800f0af640a42818d6d0e6a18fc43288631f9240dc901887918f238fc64b483198be349c03285ef1061213e022845d21391ed6027884e8ee7011422e90f28b87139c5db44098d8e206a0ffc77b0eee393c67586f081730d8c1a885c2801f104400780b903fe208c20486af0d571aac20f84191a351aae5f9841317d51026007841103fe208c20480b917de47cc68b41ff817210440ff8e3b0d550bd62bf877283ff15fc0ff82f50ee7124c053849085eb1abc05c41ff83fe02e402786030406003c204841106c60d441ea82f5010a123413842f591fe2fbc69984351a6d07fe05c83510eee1de41af857b0ee607fc85f87b51c060bd428382e90b6645ca17ac0b90822180c32586270c5218b400784090aea0d641af857b05b613ec18b852d11fe352417a8cfc91ff23fc5f9841b17ed23fe20f84231a991ed605c86ab83fe029c2bf86af092107fe2bf81ff05c2124c35584968ee702e400784090af61dcc848911123d11dce1a8835f0af61b9c283877305d107fe1b183510f6902e605c800f081247545fd8d3b0846107c59c88ff1aa102e6204800f017207fc5f78421082e2fdc47f8bea83ff102400780b90862109421c8d1711fe34da05cd04517e61094699400f881210441b18351008a003c45981ff2122081430480b91a76478c04c85c3826e09c205cc00f212201144598409082202e48e38e568173478c906400f801e01b42048b3700de01c401184110efa0d8c3bd835906be07ac14692130e62478c05c8d3318a233746498d3b04f2180c2e185e7063e352431382f923c2350a05cc00f242a102459b921323c61cc4037807100da008c208877d0ef615d42bd81eb241a3a2c30185e7241e40cc8ab80b8a067172c2e18641206502e62e591e30e620d641b1828d0aea0714208835f0af60c5490584131a46323c2e186270a6e02e290ac4110131484e20882e1104648469078098932f127408f8996a41f0d8c1a88ee8966f104403148ff91fe0b8205cc0b9188e089c62440b98172335467b8cf10a2a0bdc13e8b36817302e41138d0ea41b348c2098d50a41734048fbc22719c11cc639891f71a6e104c6a651f7884e105469947319a2e346c20d8d1e8813104420488e70e61395e1b1835103fe081430482708813102445582431a462cee45581eb0c1e1b2490449d18e661cf439a8cfb23ee34b24e0cd910e6a363a43ec6ad1a4d1cc60f5840917d6183c344c6c917c622ac1158bfa88130f243be83630afe1dec1b2857506b21de41af81eb078610242f784310e621b2481d85e70c2218c44e0805700fa01e4039840517b60c7c14b8bd317c6302c60182f904fe07a459b8b351676082c344870710f92706204843103d61cc4364841113821fee1158be28e63102421684310822172630686090b9617bc1e1835906be0bbc4e8805700fa01fc0398bdb17c62fdc5ff8c0717a6186472b8c030c9a09fc2e48c0b0ebe0c5439845c983d21ad417c85c90ff6082a204c8ab08122fec20888e780e62702455c1eb0c06434a204c42f085610446a88d651156102447387e5241308a467448e78ebe0d641af8b2f063d22ae20884091a0e0d641af88ab045a33a2398c77b0ef218d439848ab8fca239c4554df9a09a1ac2364c77d0ef60f246fc466190de1b2433050e58cbe001c87252078c661df43bc849d0d360a2c5e951a99c7613f48d452058ef61de431b8726a403013c71f475f8ef61de43af92009a331dec3bc8d18a407105c3fb51f78ef61ddc8fb52018c6a147c39351ff9a5a1d0468f51fd8bde10c487851fb9a8a1cd46a448ff80a60d8c1a888fe8ed71dec3bb82db0ed62d928fcc079021547de16d8b64a3eb)) (q (ReplayFast.packedGroup 6 0xf6056849b014e019c17a877d0eee1824342825707ae17bc1f8800f1726119c01e90391f9216ba1ebcc2f024a002201ec609014e00f401d8c0f07ae1ed41208c1a8b5f126c30e800f105220e41fc84bd00ae044c0c243f780ce0bd405686b107eb126c30e800f0efa0d8c3bd83590ef207ac30183f70bce07dc4988949126e11e432486a9128a16bc10c8277052616e41fa850d0e02481403045b9928a11e400d8205001e1dec3bb882910563f243ea868f0b72170c6c48e4f0de242d408745c388f211ec6198777128e003c3fb86cb021e43c44a08bff0256453a2d7c36306b233b4147827b12450fde24d862d0c06003c3be83630ef60d640f58643061e11e43548ced051e09ec5a240ad8b5e348c05686a91a4d02b60338d1b0c4234ac24d86211a56187403380ad0b5e348c3018d1b05ea003c3be877b03d60c3c1fb847d10f6307c41783f900ae017c2e14621815a19742d78d230c061df41b1877b06a207ac31385e70036080c13885af1a46180c3bd877d0c4e004466c81f70452170e5f585b7825606121fbc5af1a46180c03382f5001e1df43bd81eb061e0fdc30886270c5a34ac66c864d21e90fde3be877b0eee179c0fb89470cbe1a8c695861d0d1e09dc13d911d19b10c3e5c98937061d02b62d78d230c06019c68d800f189a127405685b7105502b6032877d0ef61de474683f907ee02b466c86110c421434695904d1a5e24c432487268b6f1f5445886a31a5516be0338d1b001e185c2d78c4d07f620bc435800f0482090c1158cfb17d6336481480710816474c69789d10c7d16be2d78617001e0904121822b19f62fac66c804500da40a420591d31a5e274431f8863206e0fd443c850d191e42bc18187e28b5f019c68d849b093a34ac626801105ed0fee032849d21890f5e3be877b03d6029c3048c2f061f190c2f34283807647aa0bcd1251865043e23c847b1902029c60740978c922b8a033c0670a721abc1f8809708d205e46918bfb021e393c675890b18f9043e08786af02f2348c04b8bfb00ce14e41f88469001e15ec2818d7d09ce23a45d0881b104240dc7f8830f2382360464d8daf19d208b43ac8d06821f1abc0bc8d2300ce14e41f8809708d2003c3bb857b0e6607fc2818d7d17461d14273873716c6341c6c082d9021e31f20bcc09700ce14e41f8877b0aea1de42bd81790e661d0439d81ff180e364c118889519e507fe30681fe82f3025c0bc824584862faa0bcc6af00ce14e404b877b0eee34c40bc860d1c9e067616d8ceb0df105e635780970c2e34c42f7800f033a18243da8243180e2f5c0bc87f6833b019c29c857b0a061abc04b83f108d2185c69883c5001e43242738ba104861d643698c0a8263090c5ff409780ce14e4357800f008a025c3068e4f03fe40a40988245033a09046384245801e1abc0338045012e393c306853903fe40a422e8130833b003c3578067008a025c727860d0a7207fc09886170e660672098c7331a4631f4274813b215e326c28882830b6e3a4204bc0670a721abc2bd8503012e348c6be813107ae326a098c4e70a720fc42ba857b02ee14442978aa2812f019c29c857b0a060114007836306b2185c8e982451a5a0fec04b8ca70b5e04c41158cf28b5f091436343fb801e20a47e488d719061b1c3da82d911fe182405c8ea2848b09141fd8067001e185c3a0822b19b2139c14143fb848a0fea2a7c22b048233521fdc3d7045632221ebc045027642ba17bc22b19b1091603387410c2e14e42bd8503001e01c412283d7012e20b440683fb09ce13ac6978c730d6a473c17882f719b633ec2e587b487f714442ba83f10a7215ec2968045001e0fea1ebc57507e2019c29c857b0a0609142968071008a003c1b1835907ae04c46548c8f0a1e139c1fdcb9f09a2023a098c071215e0c0c0988d7713310f5e03385390af6140c12287410d5e1dd4120857507e214e42bd852d1a2633ec28785c2848b185c033800f103a36bc122809707ad09162bd83f10aea019c29c8daf0a5e20743a0800f0eee20b47f883fb08ba139c122445d848233ea1fdcdaf103a0f5e1208c8a848b14442a785891771019e34583d718f2019c22e868b0d5e34c2033c3d70d16220400787770b5e019c1228757174e16245d442459a2609141178c0b0ee633da033c06707ae1a2c3578743176e33ea1ebc6af0d162ce46b240678d162204357800f0ef60d643bb877906be019c6918d651a0e35f46c0860d1c9e1d4c63e86f1007a13943568d750bea0f5c40d903707f633a4116905517f6143442743fb8eee18343bd87530de2003c3be81eb0c6e2cda033c0670bde17ac43e40679102019c6b88d6d0c1a1d3c0ff40678d161b1c727860d0c2e1a2c440800f0ef61ddc1208d1319f631c43a9803d0de213941eb881b206e2efc03392051916143403483fa977f185c1f8800f06b21de41af91df19aa0fec118850d17ce213e395884f06292cde90285e70ab22342363c2411a211a2e59b85af0bf31dc48fa410f9a4617e464b8ce900d618940f483c50eee1de42bd815109da1fdc284881b021e40dc5ed90551d1a18bc2868d790e560bc4105868d0d162efc3638bc0992f1dec3bc8637060a1ca25edc77b0ef21c9c394850d060a41546744b3791021abc6b88d65192e20741158ce491ff011416c907302e1220635783f1166e) (q (ReplayFast.packedGroup 6 0x7ac35886310bce18341158cf301f2339428191d709ce1d0407b881f175616fc43887a50cc60a945bc40f999e601cc2bd844b101231bc2848b9481ef475c3a08fc910ca415a05cc0730127112c04a400780ce0f24004800f0efa1dec0f58bfb18062fac2f58631078611e42f3860d180e024c05c905710ca218c7e4840f2062475c1e8800717ee19842e287fb0c621f9403f82f11fb2143428f870b181502e65fd86190c2a2f8c605807f081634c2049c7350e821d0c6058bf70ebe2f9a044c65d1b0d019e32e86871b0e0026001800901ee19740338089012603e469d409391562fbc22f8e8b0d4a02e40498d428113019c004800301121abc69d412b8c22189c314862d1a86352466e864d0d6a07a43d640898012019c45580831a6208a40988ce880cf02240048243000604ac03386a7180504ae3538d42816b1dec3bb860d1c9e02d2049c0450d0e003c1b1857506b242e462c809319ba314414b806f04fe2d144c981c501d62ba2044c0090256019c0448244826315d42bd86390fca01fc84983051fda3f64221853081130024095861301ee17ac32e800f121a04c41218bcf108e301c09f8fc910ca18fc04487330e6a325c605413f8786184c00787f717ae1ed409f84e70da6302c115909517c504fe5fb84430b9104de22184d4826318f4698412b800603dc00785eb1a2e2434611822b048633745f78071026e209a07bc00301ee1ab469f40f783d622ac07b8d750c121b24674822901f3019c5fd40f783d602243648609165e111c09840898456090c5f18067888e04ec8a14009800607ac69988ab1aa200246aa86090d9208ac6704009800634cc4558d5101f2000c69988ab1aa202246ae800900ce095c68d85ef001e03dc67087e500fe424c1788305192a358435a86150256356431f8863081e1c2c2868513081a3534225824317e504ae2f7890910ca21bc23f911481ef000c69988ab04563542044c0031a6622ac6a8877b0eee07ac3068e4f0d92022405ac76b03390226670822f1a01019e0018d331156354417a800f06a20d7c0f58067184e02b46aa80891aba183472782011d521b247de8ce104622fca044c08901f102b63be8777230d02260048d1b0bde0a0c7e48865090202243ac8d610c2a18fa044c25d1649019e0018d331156354468d800f0096422410182bf0c1a3574004808905b2019c63b4089800634cc45580f91aa1019e2f787f7027e3f242e0886680131cd43a187411ac234043af8d4c8007019c0568003001235440448d5d01ee02d207cc2411a0103de00780a70c12090c120822b17e634046708045103a1ed472b8d610b5e31da05ac06700121ac40018067015a00246a880891aba17bc30b800f048609041158bf31a02338440e86331ac2394439a8c950c7e42dc43c4089848609045f990291a0100263548603000602b403382f507e2003c3be83630ef60d642bd81eb1aaa1a8c6ac861d0c9a00242f386290c5a358467091dd0112309c147827b0452089c5f98d01021e40a46218c551aba31dc28484a1016902260f485f5078a1de42408283103640dc3d6905521aa1ad437f87071a9a35743b38bae8013006c4e5800300ce35543518d590c9a187405685f5078a003c1b183510eee15ec13880091a02310c3b7884718ee14246ae84ed0fee2534452840912950026011836306b208fc1138bf319c2043c149911c80070024351800280cb04ac4134003815a000c23c847b00ca35d40538c2e80cb002434f8009015a000c23d83d70c2e11e4007813107ea0904115849d1a1633b4418881d2052018439a8d888007002434f8089001202b400783f71aea30bc0018c5b002233a4114810f17f5000e2fa8065093a047c25e80f9107220dc001886f1f9240dc3e891cd01ee16fc14c866287ef0024044800f07ae0fd424e83fb10561f3408f84bc87eb185c0078c5f007a18cc121824117a6312440e90291ca2319c6328c3f0e6a422c43c43d7802204641158243021e2f8a08cc22b182d02261eb80ad011202a4004806705ea003c09281190e660fd412187b3048208ac40f87cd097a130c2d2906f07ee004431992071892336c02283371cad0fde1e08cd487eb1ccc054836306a209c43bd87791aea316c2fa828304ba004440d8b2919d240dc82a850d0e02430c6c0411981520d8c1a8827101120fc408c8d7518b609740088b25162a33a423182270ee2341a1ebc69f0011046630b85ef10010226032849d0232244201ecc5b0456311a004c0ad00ce0bd4007877d0eee07ac01e80891b0a029c3048685186e095c23d81250012127463183d718061aa46bc86170bde1ecc120822b1f92343c6788865205220744e0863e87af0fc43bd85750af6090c11f82291af2343c6788cbd0c5a2c0c29b8ca31e22364428a893a811300f4056800f0bea11e41eb8c0300be00dc81c88250f92049c04443d7815a11e432e803d00ce0bd4358800f0efa0d8c3bd835103d6180c745830f093a318c138810f80da16da01ec06705ea02b41f883f50936003c3be877b0eee15ec0f583f7014e1824342825707ae00f47888931126e119c23d824118361ed48148509021e30e42768940807b02b424d80a700ce0bd43be87770c121a1412b83d7001e176401e847b0482090c1158c1b179e305c3da9029008a18dc0878c39040a30ec2d7c2bf1879) (ReplayFast.packedGroup 6 0x1d0431f867b10c634fc6768061206e01ac86a40838d6a435483086d4807b002c00380030c1e0b842bd808308b2115c6ba803d20521ed4283867b1c9900f600580030106116422b8d65007a34ec25391d92122183c17083c70efa1dec2ba857b1a0e089c674904d0c6e35e46c0852d09361cfc2878bb501e6404472640838006208c005921105c100f6001844111cd002e001800b007a024c59d800323b234ec31680828127090c01ec0030016183c0f5868917dd002e1f884a70006476430783c70efa1dec005862d209a00f4235800305c2129c0798822807b000c8ec800b0c5a34c401bc5b30bf1002e007800323b2002c01b803d0c4e482201ec007045233b467880a70246305a01bc36306b22f8c5fd8627051e300c24d827b0c862d12005c2430ff5001e001865d078e183c003803700162fec253877d0ef608ac6fc8be2801700dc00182e10cba0d8c1a8827123b2024c0568633007a002c69d403d815a000c170865d06c60d44138810f23b218cc01b80b5093a00f205ac00323b202b4317863305c219741b1835104e2024c029810f026a42bc1ac8363051a15d41af857b038a14dc18f80b50172265c08f8279130227240be8c888173311c61f82f918cd02d659a82a1135102b632e80371b0d024e00182e10882450c0688822806f000c170865d06c60d44138800723b2184400788ab0c4e18b401b8459238615aa044c49d0936318a01bcbef18062f8c326849b04f643f474640078cba001c253800323b200dc455803b8c621ac201bc00305c20d8c1a8827123b2003c01b86270c5a190c41180d10076049c4dd403b8076126c041c22919b900ee1148cf0806f000c170836306a209c404184a723b2003c23586b1104618bc06882430aea15ec2968083094e11ac6b28d3b1b02049c28789bc80131ed428340078b66000c004865d094e0b841b1857f000e158c7268495124e03443d281e4800f000c004800707da000c848835106be393427d84fd0bf20ba201ac36306a209c2004c5b300060d4471d84fb21220d7c2bf865d094e208c8d582e905c21254068891f000e15b419d81e4800f1974253800323b20b8402983c70afe15d40f58007092a034406280d9001238ec8d584fb0ab63ea401a803b0c5e00da01dc003000e0b842bf865d094e125406280091c7600d427d91ab1f52156c06c80d123b200ec31486b08077000c02983c70aea07ac01bc037203d00d600191d9212210142908ba5200d002600182e1000e15fc32e84a7092a031406891d900a60f1c2ba857b03d6115421e8009011218bc29b904702e9002600180070aba10f422a82e10afe1974253849501b2031406891d900a60f1c2ba857b03d6002401a862f0a6e00de82381dc806b15d41ac863b0a4607140ee40098006476430783c70efa0d8c3bd857506b215ec8268637052614dc03d900703160852003c8230ab23932001c003006e1f94178807f0c7222ac00380830012129c007835906be00ec0938b2f1fb211b4290851f0ab2326c18c803518fa013c16c82c11cad00de00380031156090c9044003800600dc69d803b8486001a01bc0070006345c01b8009001e1aa469f85f508f240e440f88710076095c88a86a31a8500ee0018d1700121aa469f8479000e00dc00785f52072206c30183c30efa1dec0f58e9d1396006c2f3862d025633746a2822d05b633f2003c009094e0bd4001800f0efa0d8c3bd835103d6001c30188ab1a2e2fbc74586a91a7e09c423c86a31a860c3c0878066800f000c0038bef000634ec01d800a80cf127c628403b800634ec01d824119f900ee00480031a2e00ec69f8479094e0bd400780b5103a35146a486150e6a03dc69b8771152100ee0018d170bde002425382f5001e029c0568c2304ae00ec23d87b3103e3f247e6886510e6314400580111a86184c31f824119fa02d440e91fa801708ac66e400783d6001c033800b17fe182436487fa801701cc08c813f02f204640988093027e35a40f5877b0efa0f246c286310bce18346c484e701f202e42f78009094e0bd423d87b31f9221940f5877b0efa0f2431885e70c1a3624039800f0c7e18640058cec827f0f243be877b03d6182436485e70c6208ac678413187921df43bd81eb1a4e34ac30486310bcd04660f581191a4e182436482f68233003c30980090bde024c07c863f10ca3f243d9807303d605e405386090d92046207cc3c90012129c17a877b03d61ccc0ff80f90e821cec6c48d93015a18d478840f987921df42bf83650aea07ac6b48d6d0c121cd481d8d70817315ec6758e4f0a05024e03980450125019e00383c90012129c17a877d06c61dec1ac81eb1aea348c0538609185e1b242f3847b19d218c46bc828f04f628ba003c00f00ce001c02280730172348c047812f18b604d43598c2e817301cc02280b91a56024c17b81eb0ef61df41e486310bce18348ff8d1f1a5a17ac039800f0fca0bc422e90930816323c69786150d6a144c3ae40b9808a02e40f580f90d921834039800f0262363c0088c650d66449461c413183d603e4364860d0af6140c00484790cba129c17a86b100e6003c2bf85750af6004400584e718ae1acc89287d2801707ac364860d0fca18e47ec813118f21d040058baa826315d42bd90930f5503e600484790bd619741e484a705ea003c3be877b0af6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x226c7ce82470191025e04b802d0232236c2b080ad11a1046603385a503be168c18783f50811025e01680670ba2178407b81df0b460f3c5ba830f02ce1bcc04b822e805b11ec46d918908f6236c13f893880531db43d44023838e0a0a00dc5e5005a008c00d83c7079a00a420685630c46141408c816b0a9e1022206c9390a9e103208cc5630231153e26483f0812f134404b40b586de02d217bc2f711b514d611a8c0288b70e8422d4523866e4032290c3a31f7108c6066826a80cf1e7c290806711b6102411891ae8a43019c46d85210b1622e222dc33708b514860e988c1054e22a227dd15909db08cc11b821f1e39139e47288d506c2230a223c2330009103e1ce868d01da3b2a1e5c003197e32d42738ccc8583332c11b8d7883af0d8c2234089883a10dc6eb40678f4203dc2d883cb03a2075c07b8023005216ac0ec810905823eb42078067011235642508c5480cf0f2c1e48d4300ce34ca267d19b000912f611a821f046e370a259c00304d511fe75e82291b510f2e1e588db08f716cc07b445f820234721e5c3cb0b0e234a22ec45d126e12cc498445d895212b4497445582e206ca228d1e705c90f2e1e583c70d4e1a7c248444f81ce39221f8c3cb078e0fc2223c00304d91096001836306a209b2206c58b0b0a23c21fbc4251bb10bde3ca8791088e0684206877908120fd417b83f70b3a16244aa8905128e253c45a83910a861f9a1ebc3af07ad111e3c88282881f23bc2ca8946801708dc005440d8f32232a204c5890b0e24fa1fec58b0b0e23b21fdc4ff03650fde3bc895284ff133413f423187960f1c33d823087eb0f2c1e384cd07e3033c24943ed819e25f21ebc69505250f5633c891487a3033c0d943bd87260ef21e7c3c7079a14121e2c38703650ef61b590d721b90d9676682291b6d0c3e3bb82f783423eb217ac2b1066e0e8418a42c183420a0e45c859511c507fe056856103fd091e0bb86fd0a6508c606c849681ef091c11880f703b2232a07bc0f7045d091e11781d501ed08c63cb8247072608bc1188649050623d419a82c111461f041db83710f3a23da160c231045e192447a839307920f340648ef90dfa08044794283845e0e4c118864907920f342ca836f0f3a255419a83b71022226c0648ef90dfa08044a7427f87960f1c7ca424791f616543ce89588127068404942458006331c11b8d7484630f1c1e4822f0b6a118a117c08511a108062cb852c83ff24cc2ca88ea83d308dc10f8f28833b165c29741958746410a0c1ce330a2a3802042c0850822008c00d8094825709647184085878e0f24095813f0d5e02120bcc1c9032904fe8c68423087210bc7b0412b810a1abc09f83c9078e04ac0bac4150842377208cc6e116e902160428118827f0f241e3918e8263445c1fe412b9bae10b46f1411987920f1c08c8ddb1bc2104c6f3411987920f1c08c841f08563d7a08cc3c9078e3d8c20c8f70815b16cc1e483c7023202b42da83ce82330f241e385b50e61021604283c9078e0462091c4310fd904660878dd708363762087c427082a377a042c42f010903e60758ff881ef0f24011801b078e133c04784648173131c24c40b587260eda056c5ad1f59024e3bc85991f5902161e483c7086a108c7ae408380822d3201ec5db1c5900d630a842d0bde1cec0c1400f8a0a3bf4283400b84663d0a003c05300060ef42d34003800e00d40058d01000609046a84003806a001c001800b1a02476431691f6801700f40058007006a35340019091057e476430782e1001e15ec16d87b51aba141c63b8e4d09d602146a885ed01e618c4319862f1a6647740418d60810b002c001909105b6183c3da857b0a0e38ec32191d8807b002c00380351a9a000c8ec9091010a340416d8d5d0e821cdc01e40858e7e1d1c01ecd610c52354201ac0030c1e0b841b18351007a000c2288453212200d416d8d30806b000c170800b010a183c3da857b0a0e3934246848b00690216001808508a2114c698408580060d4430782e106c600f604282468017000c848835106be00dc005844f2351002e01e80070016354201ec037000642441a8835f08aa0f548f6400b800e00f40058d5c807b47bc001400b806e001c680800323b24244170835106be1b1417484fd1c7639340058d590c6608bc670400b8c7a1a1c6204007800642441a8835f0016024c00390ab09fa00dc1744007807a000c8ec80b9000e18dc2a74007800e024c0019091007a18f405c901123b215d42bd8c7923ca153c31c852d155d001e05c803d0006476407c8007017200f4001860f03d602b2003c0f70a1a02d400340ad815a1b242a740f98c66153a07bc03d18f202e6049800b0006183c2bd8009a052002205ac00b000611048a440078d0e1434049803d0c7a002c003800323b24244007863b016a02e405380f71a921cec2898c9320321a1c1b18359052631444cc827d060640445ab40f78a1a14442878ca91876236480c8c66817334fc2878060816b1434005849b093e352462885132032324a049c03d0c7a000c170860f078e1df43bd8e3b1c9a024c8268c40815b350c6c8850f1ad5024e0018e4d1c7600f431e82e11882000c726860f001640fc00382e1012619ec6b440938006183c005853523b218bc726803d000e1844170800f012640a42a74093812619ec6c440938bda) (ReplayFast.packedGroup 6 0x3a0424e8f788583126c24f8e7684fb01cc856424589fa402a0d7c0491b1900d602383e8805300a401a8003048208dc6584179828a428a01fc323213d00a60148035006f000c01b8be704662f7a01bc003046a08fc6584029806e0d8c1ac81af005218b46188099025e1eea014c01b035e00d4014803f06be0d6418b88770c52086c3be83630afe1dec35186a90d5e0a3c24a82fd0ad61cc446785e70bfe018c1e5403f80de15d42bd803f02f2091483787cb0a5a06640cd81cd002e0242122d09d211e073c04c4179807e01bc2ba857b213a005c00c819b0a5a1914869402980de086c001857f06a21ddc3bc835f0af61abc3b685b3061e00a42b786a905ce12542b58509008644340a286fb078e05e20d7c035043615fc2ba835906be15ec12286af0eda41a42d9830f0ade1aa424a856b0a12443418a803f035e14da122c0350aea0d641af857b048a1d5401f83c9062a2cbc2974245806a0d641af8319048a09e63168cda848b227c2bd85750a6200d4001809902760034031c233043e335201fc75505ed00de01a8003198608cc6834035807e00d401b806317f604ec031809917f5018e0018235198500de01a8063060d00d601f8035048a011c01b90f3000605540028cc308660f0a01bc3f10efa00d401b86070d3e14741228047007e0d8c3bd857506b21de4879828f05820ff4039806f00da07dc31d81c5079e09e437e8ae915fe2d2c5a28ee104b2127c613427984fa09e462343cf80060f3c66142c180060b021f8c035048a0fd41f88047006e024409a826f142d0fc601f8035048a0fc40388155846e05521fac03f006a09141fe83f100e601c410f83f487fb00d43f9824487eb33a466e841d19c109e62bf85750af609e487f43f1808e000c6618003045643cc6564245807e09121e7c22b195909161838003048a330a137c00304de0fc4663426f84b6096461941e785e2000c25e8cc2806f000c1b1835104d614740eb4035807e000c01a8cc3006e079c122c23517f5079e1b18351000609ac661826f02ab087c6744037807e00d46918d5103ce00fc01a8155006e000c661823517f6087c674910d18fa01c4691836306b215ec6b2850509d22c6412c8299185e2d1c34f83cf052500d61228035060d0f3e02087ae806b000c11b822b195a443440e8c6b19a200d41e1c037197d0c1e1218003046e2f7a178c003045608dc656426f803601041af857b03da4434038915d213a053c05e4245800608dc65a4155807e000c0aa8cb5046e348a0aac03f048a15fc248815500060d8c1a8826d007e330c6a8825b08f22c540f3c427006e35920aac57f0922000c1b1835104da079c214815483cf000c11b800508f22c5412e8c1304860a9c5ef8135137100fe00d80030efa0d8c2bf877b06a21dbc18381ed0c5a32f464b85e70d52425c30086a30d5e09b4248826f16020bc40f383c3079e36146638d8900c2327c30d80371ad2144c01f43cf80060f3c0028ccd19a211e401b8b970e6e32fa1e7c25b162a08d423c848117e6426461343c3800634bc65a8d271a5a096c01b8b1b0e6e347a0f3c0770afe12440f38d1b1a4e0f0c84c83cf08fa307a1e1c6ab165e345a0f3c01b0afe12443bd877d03da179c2f48c9707ea35546ae8d610d6a3564001800503ce0f0c326861b0f5a21b480b8c27046a42645f943f5882610ac21383f517fe224c69f43f580ee11e41e7803717ed0f3e00183510af6202484c850903660f3c12d83f184ba304a1e7c00306be0d44176877715862c7c5938b2520822c22137c01b060e18b43b783630d460d64149821705e2447403886af165e1dec3be81ed0bce180484b8c97006e1cc41f883cf079608d45f78c07181618742878beb007f00fc13743cb8e6215ec28180030afe15d45858005079639745cc43cf800632fc11a8bf6860f0c1c35186af0c561dbc01b9097220e06bc1b18359051e0f3c1f883f507fa35342158bf687fb10bc2138bf287eb0f342bd8503000632b41e5827b168d0fc6001853519950f3e66c822917d50c1e01b8306879b087c11a8be2860f0c1c1e6857b0aea14b4001836306a20d6435186a90d5e0a3c13683cf19c2339467b8cf10836126c2878b9a879f0f3c001821f053232fc0028cd10a1e106c5a443cf8006087c65f8ccb19a2143c13d8b04879b000c65c821f19b90c1e3b785750af60bdc1e48307006e14ba1e4c77b0ef218a439343c78ef60d643bc835f062e0c5431491f0861f000c3bd83510eee0d7c2ff845121010bde3bd87791a190a0e26b85570a0509fe1c38df3090a1e12123c01b074e092c1588289189e069c02d8b71005e2624865422f86b60d3417241ff80a60b844d5853e818f006c05f91628177006c06380ba823337246e7841d1b9503de00d8609164502b600d80ab0585025e35b90f881270d847d1902c810b0dac42140678ec63eba011c36f2395006e03388cb00360aac454401b8036073c46d81c7004609fc1fe40238046006a016c101075a3f7200dc01b005a024c17b402d803600b403381df01ee1e4c0ff401b805a019c04b801b0a72156c2ac855711b6077c47280850b52214444d84e7119622f446f8ebb118e318415288c0810b129c1f8845c8037239445e806701ee077c01683cf02ce236c04280970792232c46880ad1022153c2c3801b1256438c49e40ad9f4a)) (q (ReplayFast.packedGroup 6 0x22fc11888c8848f1ddc8844231848e19e40f581ef04620d92123c29f055622b2010c26f117e07b40f781eb004223241bd835d0329008645f81ed03de00840f582f106f60654135905d0392091a178c8c904df22fc13782ab114d09be0f781eb046222dc1b7826f05e222ea1aec12d04d50bc60f581ef04620bc422781eb11f20f541ae4231870608c2227c1ed03d6113c1ab83490642464435484fa86af0d5c876444f83da07bc147828d0d0e113a23fc47f043e08d46dc40338066009a178c1ed03de0bc21eac38507a911e61d3831e85e30ebc17843fd913603221b2c365116d0efe0c8913286cb1654470435d8b2a255a1abc8111f4a226c1a8cff91df63df2178c695051d09be0f681ef075a0d5a0c0c39320a24372055c6a30521009e1dd802680c713bc887402b898e263a013c35d0f4a009c3bb8181004e174c2f1835d0eee1e9437981ed03d6333410f8cf2804f0d741a881f103d60bc4013833b0ec20b9a013c2f106ba15fc1a8877703da00ac0f881eb004e0f0417382e515ce1aa4357850102ce02ac248806304de304c4878cc7090232d2178c35d02ab07b40f582f102aa330a1aec35d077e07bc01081f106ce06841618019004e04d406d435d83de07c41df836703d607b486d426984d20d921abc10105190b4e8778ec4855b3b6c12c8e22806707bc0f8837b232200cc1b34269846a087c6e2424786f600640f781eb004e0d5c8c841d78b3a2ef20c0c8dd118a1b3447041758d2a1e3a09fc62b1e0103766cc8d951b4204846fb40ab8092038c0b684910a020b84173407f83ae0e8c1bc824b189e01fc06e835d00b62dc4172840901561a8c48d85de81bb075c1d18c4f04960de47da8aeb01ba04fc7d081fb00960f3c204413f81ba0e8c0eb824b189e09a434f840919221aa41fa410f85260ff414640dd83ae0a241d1881904960de47da807f189e26ac13581f901ba16bc6bb80e701fa11ec09f810f0b661e943cc879f0cf605d408e898313aa26b469089d282eb06cc56c413f83f218241d185bb0a42193c3138478821f0e8c1bc824b04d607e40eb881901ba16bc1448d7701fa06140874139935212a44d3410f83ae0e8c1bc824b04d607e414480dd1aee20642d780fd05a626ac304807f12021f94356846b0f3e1e9c33d83eb021e142c5d6811d137d03764d5869f20da01dc290407f8496075c1bc83a300fe304402d836680ff075c1d18c4f0496012420486a30746092c09f8fa106f2075c1688367015601fc06e80d1034606b458b813880ff01e403f828c8273092c09f8fa106f20e8c0eb82d106ce02ac06e85810922433c48d82e303f6012415f846b10be04e45908bf117ea10cc5fc413989ca0e8c125891b00b224048bf82ad00f630145ec8be517da1d140ba40dd8746092c09f8fa106f2075c16883670156246c171857d034e464412381fb0092313c20481ad01ba171c0ec8139051a05b431981810a0613442ac855b0c96177a268c7e50f4a15b4351846683031f940c088230d4611aa0bac5f30aa504fe1d181d704960124627861a821f04fc8db810f02ea375a1fac3f509a2090411f8db289a30fd476c82431b510fd61198bc283af0de41af87770ef6000c17383f503ae181430b837906be000c17283a306c60fd41358b7102c218821fac7a709a20de41af800305ca0b9c3be83630afe1dec1d184d3035a06bc0708293051a0c3c1fa860b0d4e1242269c37906be000c17282e70ef61ddc3d284d3008605a4378917b1a61134e1bc87a509a20d7c00182e505ce1dec3bb84d3003e0584378917b011e34c2269c3a306f21e94268835f00060b9c1b1877b0eee134c378897d03ba194430cc2931d4211ea269c3a306f213441af836322f644d469844d186f20d7c00182e505ce0e8c014877d0ef607640e984d30c3205a4280816109a2188431186511d421ac432182fc8ca3000c3be877b061e1a8c27d46238efa0d8c2bf87770d0a1a7c20484928c43000c1b181d704d6186e34f84088c330de40ec81d309a60d7c00182e70ef61ddc30bc7a50de1134e1af800305ca0b9c014857f0eee182c377860503ae134424884d304de227456285851591134e8b28b71236106de26981b68c2b0f6c7e985610af21412309c3f30a8a3dea2fcc683124d17de12990e88beb06d466745ef8bfe3f2a2f6c4df031214c22dfc025003e16fa2f5c71f0e320bf22f4c38702ca3f3a07bc24b01ed179e1258fdd01ef0a347d980f704d5099e181899884c3098413383668bcb11c408545e1883a12e482490c48bb70b848af84988bb3092c3e78fb88ba301e47f745c98c9e18c417e45c58932221400245c38b2e1c5a2e0c6b70e9e1cb2050c651014211d200dc01b1d0916fe00d916c8b73006c59945b780362b2a2d8c01b22e116be00d8c688b57006c8c045a780362bf22d1c01b17a1153e00d8c2a8a7f006c37145358036360a273c01b222512f600d86d888fb006c34b447b80362fa223cc01b1799117600d889888a3006c5a7440d80362d52204c01b0f8d02ae00d80aa87fb006c59143f5803617da1f8c01b1e210f3e00d89128797006c82343c9803619921e3c01b20790f0e00d881486b3006c7ff431780363f7a05ec01b0179039600d80e4862b006c82d430f80364132183c01b20550bf600d85e6805f006c01742f79fda175423a42c18582) (ReplayFast.packedGroup 6 0x12c440c460d84960eb42cf81a10eee203430682470d760aec01284df0dee1b3c2c1403f86d600fa3eac0c10fa918361c181a104960e9c3e3867907aa188430686f6903b2af42a48aaa90372a742a48a96903312d454448159472103c54e480d8cf21882400c2a314791fee25884b516ed1fe63dd879f0f5d1fde00f801302e11fbe0d0824b0476051c12347ed9c5a045c73e42218442370470b81151cc911e610784788fc713141ed856108c9052e0a5828c8faf3ebc1ea83850cee3ecc025861904c51f56069802e8ebf136c3af40238fde008a3e9cb89170e2daa3e8c24b0d4e1ab45b0826d0b9608123e7c09904491eee4b882ab0f751f26262856117651f1e3bd90128ee71dcc42f47bb94de1e863d387a08c330eb40d1867b06fa092c48b89ab15d6109406b83b9189e18623dcc67b01b23c1a109c643042618ea3d9c4630c6a2692195c3db0ac60caa3d7c971055629ba396c2b7078d0c2e12583ad03461de42d0879502ea1a5444483671f721afc185872c8473092c1c183ad0346245c5758cc507720a4c30c815d189e0acc2bd82388f5b058c1bf82b106723c34761858108fa0f1c7ab47ab81b232321b0d0bb106a0d82207c4b1081d1e86556858915611e4e1e1868a8ee7005c271414b82961dca3c2c34506351dce03d819a86770cec03f476d86e21dae75d8f9f23951d9e12583a70512334c5758425041e0f0a2fcc24b0bf11d7e0af8ed48ebb0f7c7f447538c6a3f6481280790eb51c36389870d00a51d1e19b807e8dff25fc26b85a10eb61bfc29847438e4605d239dc3830fad1cde2cf831703891cd606180d5005d17fe2ff85fd0c411cc68df84928e4f1d6c1a7807901460f1c085471788020d3a37cc4d70df11c2e3cf81e28bd713342f546fb89ae1bec3768ffd02ce25f428e85088e0f167426b83b1062e25fc0e291330dff14dc2ac8e588df7135c37681670df3156428346f387621c8c65d46e389be06240ae91608dc30f440f146d988de014a328c5970ca11b562038fef0b96004c1f546d38c6a0bba367c5cd08e91b1e02380730121145e7cd805287930dc4876417d8e0a0e5c0be8516869f167c77942d386f2414a13ec63504f908ee0d6912d02e107a60f482d2813f0ea4158837f03420d3c0b3897d039607240e383c90476261c5d28c5d01a6030401786c700ee084c0e28575013d1b1e1d482b1130e317418f86c720de027e492809f0dde1b3636f80528d8f0ac435586c687930d3c0e581c906fe0ac40b3897d0d560ea40d08e3720de2494144809f0dde1b7c02986c707921ea2364c3c703891b1e39087a88d7b25f40b3837f1cb6097c172409f813e0ea415882ed0096097c17083f10d4a14245d285cd0ae200bc12a810503891ad60d48fc4879325fc1e486568d6712c454f423b92fa08ec1f880d3038e07244c3423b92fa0dfc15881670d5607240e5834f0342027c11d87a88d573ff43768b8a8d4b0ac472a82ec8d2f1c5423a468b84960d2c15b826d1f66012c017466b8cd6014a195c649098e11b2193c32b064e2902344ca4d064629ca342c6cf16ce2eec3688bc88cc30a2c04e8c448bd7033c1c386771a8e17b478384951fc615e47e085e7887a14da204c2b7081117661e0807e8b93144c2878eac845b0ca45334221844237341118ed6844308841168db08b73040414845b19d5a3acc2878eae804300842f340bd804202f22d5c0210b91153e01085ea8177008405d40c78042031a00dc021003514fe01085b88a6b00842d844e7804216aa25ec0210d7911f6010854e88f7008429f43f1804214d21e7c02109cd0f2e01084bc8793008423e43c7804211ea1e1c02107e10ee601083ce86b300843fc431780420f2a183c02107910bf601083c685b700841e1429980420d620f6c021062d039601080e483d7008443f415580420c1a029c02105f900be010802e80670984101402780a60b6a010c02100661984464402183da07ac27d80210d521a8c75085d9074622fc15288c8804300840aa8257004d055633082988067009c1bd803323221aa40aa4033877200ca332c02b0af23b52331c2270466369a330c2a500410a6648c82990041197e1c181e48ca3135c2ab85308c9f1f948d2430d83f216ba184c30d06120d9a319c2b71f19188e30787b48c430e1c3c242db85b6098a132c26504be0c2a30dc0170026066a05ec1a5017a016a30bc1430be7424424c400b801600122f3c3a704960a341068777070a179c05e81a5218d179e1c28777074e092c02d90130bcd17b633b84cd23910bee1b582fa897b0ce425e4261800609822f1c1a31991048e21481228bbf01c441345d3800637f22e3c003138916ee00185ba8b87155c2e145bf8b3e17b20bac3af02e9160600b85be8a470e842914179809205e21aec35506b915f60018a7e81431224050455383da1b22285c66f126913be0018cac89cb000c5ef44d38342233217dc32305f513461bf8d5a897b0e9c25e448186a62c4a00cc019209511760018cd6889f0c848b743658bfa1ee21aec36308b90bc615c86c284df3ebc34180d90e2a393c0a1423189b614120f8c24b221507be0688c8c804322fc0f781f1004208c41bd91910cba016413783bb048d09be1bd81ef03d609ac1b280cd01b209bc4948591123909be15088a6846322fc1189191070a0e0c1b242318042))) (q (q (ReplayFast.packedGroup 6 0x6842b784f3048f11c40f641f791664244234415d8376078a09bc7150b4a078c48f815d0382091c0fb8136848f1c540ae8454826f16940f1859f037607043d582d1073102062d281e3026e1b8c123891f0e2a02040fbcfaf1fea1eaa040c5a50f5216940f1859f048e036409b86e302c60ff448f871507060fbc20481c506aa0e74776847d01021004202885f03ee19bc23784968103091c38a813701b210242d281e30b3e1b8c0b183fd038a0d54776847d070608841ce8d1d123e09ac1c5855f0a6614bc657870d0af20204337849508a6125a1c5c0991c7602047c8838b0a6d102609b82470b4a078c37181c1081211560b1871501b20e0c0d08079062a0fdc33d8272881316940f181370dc6091c0b181c10b3e03641fe840905a3247c38a80d9070606840fd82d104c2317438685330a6e157c63a44098f56091e12382ab23150fee4008a7687ef000c68243cf8d5a09c21cec35518690e662d287a885ef3eac09183f71eb90ade1c9839d0731098e0608830848f169409b8d3d0df61ea20dec5890b0e2a4a0b8c4d70e2e368a09bc1a90b4a078c0da8137048e05c47e2871501b220041d68815028e06f2123c1710e2a036409b85a503c6167c42083fb02be0ff411088010b122e4211dc4df08a906f61258383034220820b8c5a502e21ea40de81710ab62eb20dec5a502e206f43d44221875a1b220dec171175a16940f184d70b3e0e0c0de822122660d3c3a78507035a3ecc42184c10389088642083830312063c18b8315018209c210cd09104c6140a0dec8410b3e0e0c1e790b10b7e063c18b831501823bda0b8c21904421e6c2d281e30342167c3bb880d1c86207c1a28feb0c1a06f41c1878302e206cc06080d308ea098c2c186b90a32014c2ff8bcb06b60d5418c81c5160213ea0b8c383035a05c402787d704e60d540e242218b4a078c10c81bd0a721ddc2cf83830342135c420855b0ab2160c40684d509fe1b6c0d980c10142134c23a85d522fa088401782f7029e0adc8c942218b52214c3df86c5026e16940f1859f044214dc37e86b10c7a1d2455e422180f23474110863d0d6108862d48853157a29dc5328a510f7e0c8c3a641bd8eee0e0c0d081910312063c0de851b0d76208c00a84750bba0af462e42198eee04dc2d281e30b3e0e0c0d082190366030406983170f3620341108e43068a098c23a85830d72137c37b88230bfe08ec29990cd1a3a01dc0368224847720742d2840100e601e426a89908443030406983170eee167c1c181a109ae44cc1a786e90db611cc269863500a61ca41d6824b0812317210cc1370b4a078c1c181a1035a091c11d880d1fa211cc3fb8feb103a1f5c1a282c71c9e086411044738eee167c26b9133069e1b6c2c186350e52055468e847323f108ee12385a503c60e0c33f866d04760eb43f7466d8eee167c0d0802509be16fc2c1874f08ea19b4310423b8b4a078c2cf8247070619fc3eb81c506aa08ea33fd1330cfe1fa2123c1ad026e16940f1859f032206240c781bd0376211c4118015104a013c123824b0f360cfc40e82150441091e3bb83830342091c13982bd0cda1374753484f85ee160a423c5a503c606f40c7818903221aee0d08841062a1aec123482189660d9a2f3c24b03821c5406c859f0706068440a84df028e39842df85e70a5e0d9c31a800300a61a04139481584961c541c1823a8d87137c805838b8cf631b209bc6c3026e1c541c585a503c61f040f887d78fee437c41047c18b3e07141aa910a8d870e2c2d281370e2a078c0c4817108f7013c3d5438b8b4a04dc033871501b2078c2cf81a109ae21040af83fd08f614e42ac84ff0052160c23881ed0d861bf43e0838b07260e740e283c70b122d023e0c7890b12228440785a9096e12c45ce46c38342167c2f38537080a01e40e2835306aa1b0c0298681124d11ee0d085a503c6167c26b85e701b2210438a815f07fa019c899834f0c6a11ec3d445e7a0c6142a23dc4d708f61c342f2c3e30a050ff60c781bb062e0c5477640678e2a03640f1859f0d063ebc1fd87f707fa019c3eb85e50f8215bc5ea84c70af2179c24c45e59fd6390c86681eb1a3a179424b47c18b3e1f02033cfaf0d06167c033874f0f8316fc298900b18d90ff638a81e307f63ebc34180d903123fd40a143fb9f5e1ddc38a859f0342135c42084ff0b0611c4237831703da0554202834e826f161c2c48a930b4a078c42785870b122a4c41a84d70b4a078c2cf8383108e16940f1859f026e071468e81a1106a135c3bb85830b0e0e0c40683fd194a175431a8475069e03041fd43fd875a0e2c89985390ab229e42d4885b0f8229a440a8ecf148904de0d088350b4a078c2cf84d70eee160c2c388410706070405184750baa19b41278c5d20c618843f48137021601e41a785370a72156437e8a790b5221441fe8a68909f06240c881a1106a21040c78315037a0e0c0dd831701823fcc2bf83670d771aec40648478ab61fa4298867f8cfe19b4386484389ae0e0c0d080790216028c2c1877b000600a444783ff078504de26b859f020a0f1c1ea82b7051e16ec65286b1226604dc29b48358b0a161c545483181a60c5a417c18907060c5c0b880c1036520a65978e591f71209606980430789208e0b8802f01820f12410d0fb02e11b0e26e86c2903f009426f8ea68d9f) (ReplayFast.packedGroup 6 0x185e30b84b1096e29ea30bc4a90022093408680990b4a167c800844709ab0f0403344a58f320042223c7c31a2a407a1cdc2710d62093c8ed424d81320932132c7c3195e0994299424d80221694223879f0f32135433d84a707760f041bd82f1094a09c40a184d7049a0a5430b81dd0e2a247c72790910a0614e42d4839b10a1185e68e8cb30e6d111e06e8011078212a42d282f122fa046c03382410c1a18b43258603088d046e735811b1b9518366f4811b1cfd17fe392831a8bcf1374394439b9f4a0e6a2f2c635194917761268ff28b77011c02185048af701bc0398ef2873715bc1cd858915ea103c57d456f8b1228ea239c19309f903a637e84730a8e03a42c485871dc22ec22a3ca110a3f103c50244a5895200442d282f10ade366c252881b081e207218cc35b049e0c6428cc71d00a5089e26e8226843b087429744ff93f603ac51842f181ae0bc227ecd1d03ba1f540d684ab831618ca178c0c501b212aa113c71d05e107ee7e181fb04d9019e033823f044d13ce3e5852c89a7092c1bd8ef71f8506960d28ff6895707741dd873689531e9400840ed81d203b450244a59466151c5164227844e36fa251c57b0d820d9a239c5890b0e2d42184c18b062a0c221fecb3116b2055c56743b1887210b46ec43ab88c6011c235439d852216ec358438b853e267a193c96101262572168c6ef0bc9098e25484a2848716743a1423b8b12162c56941fb8096419a0b8c9a102e1075e06b861682e30e744e7415b834a357a008c0111a7104e60ad896e816f2cbc79240a987223b3a033cdcb04523c6a008c5a503c61694033801103421de42ce84d70b0621041c183b108e602a448f8c0d12fa05c4060855903f611d2054c067002216940eb80a90e4616741d884730f2206843bc84d70b0621041fe8243067e15644d9813901b21c540f884fd016e0a5424c413990820e0c0d083ab048a13541258105051e1ac42dd826c815316740d0877909ae160c420870701460ff2008c5a503c6004411c80a9026f259c14f8960802302a41c5813700ce1e4413186f512ea268411d80110dfa1c8c28f8129067e3cf43a5878d11223d6440785890b52126c4e640118f221bd43ad859d02ea25fc3eb86a70e2a04e41a28011063504e6094833f016e3d1c78f8eb11eb60be409c423b8f221bd4193872304760b42193c129067e3d3a11dc75b0b3a0e0c0ba85330a6216fc86884010faa08ea131c0670b4a078c1c1818904c6063c239832704e2050c027831483af075c2ad87110b3a135c296807d03421de42c18841064e07b405183fd03c50c9e1c1832703650b461688532815302a41c5c79500cd0b464bf8e590eb502a603387910151091632a91008153169405481e2825304a416842438b3a06843bc84d70b0621041fe80a303761c1c1a7871f00f20e2c7f640a98706019c2ce80a90762090c0d0877909ae160c420824507fa028c38384750e46173462e907d1cbe1be481043fd88e60ec41c1875b0e6e098c126827087570e0c26b81a11086437c05181bb0a6e44dc62e8474848b019c23983b10152090c0d087790b3a135c2c1884101b21c542388c2502be07b418b87070e6e26cc393824500ee1c8c24c833f05290b461688a52852b1abc48042438342019c3bc859d09ae160c42083830b4a247c606897d03c603041d881710d2e156405081fb8b9a31741f58cf50a1102a605482ab227d04a6168812883f3064c0c5802e8153169405481e2825329841988a3e822b09c40a1824d03f607e40298317062a1cdc26e829481530aac03383fd0b3a0e0c054832105a2294c1d587231a3a312c0c8831b06b61984239827081530ff453984970dea019c1d881150152030406c80d30ff61cdc2d480e710aa214c3ed87bf0252090c3a6411580ce11cc1c18fb3022a1c543fd85a910a61efc3a586fd12fe1a9c1a28f46822b1f5c3ad8d1d105e0cfc0218e271ce604546e94497892e2d745c686d11701125e8418b5f0d962d6a1fec06707fa0c843798a73065b0cb452943fd87fa1fec2d488530f7e214441980670472125c53a8a6b14d229b451580ed0d961294642874a892f08e423dc2a1167d11ce33486750a9e1a7c4bf43fd8dc6019c2ce80d902c60ff41108081854228aa033c0670102161c4b54469857a175c0b9445580ee0c52221c04f036510264c2899d012627321f7c7fd12d505c63718c0d12fa098c0b887d4873b275c36889a28717167c03c81bb1082156442190b1020608840f686e3201e41e437c432784c6078a09bc13712dd0b46193868884e70ac418f40678b4a019c0f1415d8d0219bc029406781b2019c38a87c1028a11ec1fe41378a9225d2033c5a5026e019c2d281e305a209cc03c85a50e2a057409b838b03e23fb43eb871309550e2e38a80d903e219ec61287d685a309cc2d2813703c601e42d2871502ba167c1ce802905a20e2c7f6863522650e762cf80790e2a0e0c1ce838b1082057c6c59133044241f435b868116ca223a1c5c38b0e290e760e0871501b20e0c0d08559088610f43eb8493049620542bf8ff684e716940f185a50e2a057409b80d90706167c139804f07de0e641ce823b0eae14da1f7c59f069e08ec29742738b4a1c540ae813701b20e0c1cc839d0fae0e742cf824b04e61b0c340866f0e1a14da1cec55b069d0e2e2f387d685a3)) (q (ReplayFast.packedGroup 6 0x2cc4af467f83aa279233ac98d153d19be0e789fe8cdb2afc63f8a628cd31bb482c45e384a200ba01bc3a90706068c12580368b7316840ba8695020216e4189875a88130df449243c38562059c204897c81830df412584b30bc500de01b87c70cea0f0c1dc8ce2806f092c1d4838303423ecc1368425018200dc1b3828d020a1a2a32ccb870e022db222fcaeb07710a7614e83158f2206f214ec587053a004450c896b0caa0aa4534429d8b0e2a540de879b053a06f42c3865514d22a4422f835114320db432c8587053a071c5018a91037a19545348393062a20442c28ecf15161bec522445f8b0e2a4432a8a6913d20dbc22f86598ed6295a22fc29d08be19621e7c2a514d107b6128834d03660f3c07f81ec8cc30c544084659a1c219563cf81bc8c2f164453a460d8556257a2ffc2a7142917be1488daf0eb50bd6169828105e9134e34f8534848b091426984748bcf1e440b2c589141d057e0b2815f079d177e05d82068b9f164c4f945b78b122a7a2a9c589157d153e2ca89f68a9327ac296c595153d14861d3905289fb0b1c7de44f984220a42269c253051d057e0af84b581fa03fc01744ab860e14d2254c77703420e1c1d382b106ce094471b820f041a14d414c820708fa19c435244a5860e18821e7c3a70522401410681ec86a303341e7431591363df43438fa51ff2039c1a883a718f608348739005068a0d3423e831503650c262a7817485e7056c017429d8b0e28bc17980110b0e25ac14e8a1885e7161c517830905e6161c3cc8a9486130bcc0e685870612280a251ca230a922872239ca0d0a9a2802221c44308e9115637781691d7d087610e852c88a70a645f044438cb20d9a0d8c1b11506152453e42138806084a204c3810d5500ce304803287ef0f041fa42df85be0fda1ecc35b0d790b4e1d082d2879f0e147e843bb80221fe21d2c4410d8d0196036806487471d442f741b7872206da1cdc38519390dee14f8a2e8633161c5174315895602ea184c09315110bce2c38a2f053e0852178c587057b162c4f442b98536289a14ac29b143509c62c48a74842b161c534420788fa0f12056c207009e012c1e24037849602b2008c037042a00440f891ba84cb16244bb4011802200dc3cf89c6849b44e46bb42418ab242c207ac1910e461bfa02dc05901ea016a10ac215006e00443cf879912f216242044215802200dc0e491ba83f70a5403341f7915e3e220eecf27000905b62bd85bb011d04561ef846681ef179c29940dd94b22a7475d8aa0815b083406e80ad06cd00de00880370496169407b867b1f861094493811501ae0e8c125837b224e0bc40ee872d06cd045607b8011006e169433d8fc301ae092c1bd826d07460f04178807f022a0a2c45987d101e5045607b8011006e092c2d2867b124e0dec1368fc307820bc40ee81050a421a8c0c2890081ef004401b82f304960dec1d181150f8e16941e0807f02da03dc89d81f705161c3c26941f78b4a004401b811505e6092c1bd83a30f8e03dc0b683c10a421a7c3518fc320ba246c48040f787460dec836819501ee083427e416d8782072468e819103f60f0c10785fe822b004401b83a304960f0403f816d022a41b4387913b09a504560b6803700220f0403f82f304960dec08a81f72276405415e85cf0d3e081413641f7802200dc36783c1032a1a7c35386a31f86177c08d82410c1905b6008837b006e0bcc12583a3078201fc25184a50952167c0e4816d20da148408281bb03ee093410a9066849b04142698215802e11a20fdc24b06f607ea0fbc3a304960dec1b3877b084a19d467785530a6d05b600881c906f600dc125816d0d3e07ea0b6c0110b3e00dc12583a3038a063c6bb41158746092c1bd83670d3e109207ac65d07b1037615c820f0f2500de00883bb078200dc126837b0b4a449c35784c702da03d408a81dd09ae156406e84531ade403c28180711c9e13ea06ec8410ab21ab421286af07820dec14a83f50f8632bc06e81f704ca25f20b6c3c106f6043486f90d119fe0724833829508aa0f3a08ac0110f3e093401b84c7175903d6356859f1a3a07140c784f9042a0a5206ec4730326110c184403781ba00440868cff074a167c86890df049a12a41bd83c12002072407a8901006e1e643cf86a30c8e190c3548115013a419c085850b00f2014c26e852f0ab22b7208ac59f034609c40a1835b049e0c6418a82050b6e0454652807909ba0ba4297855902d903d61e087c3100a03d430b421787fe18a429940e992021f0c23540dd80221e64126837b0b4a03a406e86cf0cf60bc427c849908ae110422c839b0a65037607484b5096200442d280dd05e22a22074c5a5224e00441dd83c1049a0dec32a81dd042e19a407487b90e2a036433d8d6f0cc212540398c8681d30044126879f01d215645d640e980220f0412683bb0b4a449c10b86690caa07743cf879906f635bc03980e90a6519a627c90af0d520114005421786f6037408d80670482183432386430d5230c410b842506320b4c86046558b3e34740e28655031e085403346618ab2115c23091310932002c60882608cab167c0e28ee3215e011400282330c7b39ac08b8e1c8c670b1c0c282ea89f33b8c27c90ae8c2f0f04233909107e9111e26e872e849b185c2d28011049a04342cf809909520f0480084470529) (q (ReplayFast.packedGroup 6 0xa8407d83a08a471e7c0e9855e81f714342d2879f073206f407d855e81db03b474743a18542062c37083a10f3e05942c4866c87431e6437042ff8d6625da12acee50343162455d40fb923e1e6419b82b107420de40d0897d02ce058c60e857f01860bfc00182d30cae03ec12a802b0baa15b43de845b0a46171c03d86b1032e12340a685048dc30c6414f872704e1151e1bf86e0849f161c546418b8316093a1d9c54d14f50ae60788a9e8317062c18c87990f3e162435d42958c820b6a127c18b0542093c0e9879f0ecd093e18c82a10f32151c4ae418b8b0e093c0c58a8c849f062c14e423b8536287a0c5c319053e062c11d858b15a108ee3d783ed0b0a2dfa0c5c2e30316093c11d83b306321e5414a809305711aee54f8093157d093e69e824f077508ee0c5831907661e5435d418b85420c6411d818b0b4a0e64330c74b0abf16242c589f4873316242c28aa88317169437683990316162c2c289ec87330044330423b87660c6411d83990dda16142af470d81262e3a2afcb7b01262e1211dc2a10b4a1e442af874b0475157e3c88b8287670a841d9831885c70a84870424f819e0dfc1e884cd0cf63ba452187170286093c4bd855f0c920b8c386877487671d5c1d947678b12162c56047578b4a1d4229bc4c71b160f6c36f8fd50df10ece3ab87670b4a09bc14d89f8831706841c08d470f2219dc26685ed04de033c1e88df31e0e125416a857908e211bc2bf82070a6a0ecc2008725031614da3b3c6771ffa161457747578b12161457b47518e96077a3a7c585152d0c6618c8a288e970fb40f14319863215bc33b8ffd0b0a28ca37cc2db0a2d0a8615086f90f3e15ba37dc1c90e251be615086f914550a8637d81cd05421be452046fb85421be437d879914811bee15086fb12c50a8637c874b05411d362d786e48e9707340e387498b1627923a1c64718111c8e09d8fc685431c8c3cc82a08ddf1bbc6bd80da85431be415089668e7719643e947298e0a26c2391c6f90b161c8c0e681c713c91c8e2c586f90e521e7c391472d8e0225d2394c7230e4f0854376858514d91c8e3918a7712ce103c5354723839216244fa47098e021c244d7457f8afe2d4a390c8fd14a51c6e2c38a448e2f034433d918503dd1bb61c086ec8df31be40e3829f0e27162c4ef4711974a05840a6850686530a6c194470f8b1627ca0c3c18717491c1e14d89dc8ddb1bb46a346f985561be44b046fb948e103c52846f98df20a8c37d8661232e1c0e2c2896e8dff010483f46fb8546099237cc2a312c51bde26680d10cf617cc0f746f38e421c6c374c2db0da11b662668c008b8b001479685c48da3126424a83e30db11b3e6e58dcf0852371a360c3b10d811b261a587f487631b241d886968d93109c21984351bb91b1e03a884907a51b0e6f4914b0842377a360d1b51bcd19be02883ea8c1b01f40cb40b1802a02c22efc08d011600ba2c8c145209d09be13781de879318bc02942c9802605aa0c9c3c9070a19e401180d10f3e3ecc164418b8326062c2ef44ff8d123fb21e7c0fd20090f263cf86c086f7221424c43618cfa14d218fd129063d02b61c38f1901590cc61ad82b5021d0c8e3c18d52858b0c8c16241b9866206e2076c0ed09fd0cbe3848a60819b1c0c52e402380461e9c066432994461c0450f40bd94721c0451a4023819a0f3c1b080230c1a29a2011c023017a0aac4b540bd8f2e008c54a879d1526073c50187a315221db405e8a5680471e8c011405b86520cbc51f40238046016c1bd859107920aac4ae81cb0b2716544ad43c9879219bc3b685928cdf0aac4b243c984960e9c87388110cde0f222c8c797055625e21bdc79d06f508362ca89da80471e743cb81cf03aa164401140bd874e31846698811041a0f2405e866f90c20df43b34023957e2aec50789f500460e4c1b78c6110220cd41db4593855625d21bdc2ab12ed008e55f8abb13ea008c531436186c20dec5344361819a164c3378967145629ac3cb836114ed1aee35d8a768cdf19bc3cb86bd8d7a29da33fc32914c1164e2c980cc8c2f024c4f545938f3a164414f8a3a879f03342c98a6914320f3c154896a8b27164c306c79d0c2d164e1e782a50c190f3e2c983cf1431164e36185930cfd1b0e15281d513ba1e742ca8a248d171a2c203466185360a8c4af41518536288a066ca8f02a21e7c0668a8f0b221982360ca71054a2882330c79b156d0b2651b829f14e103365478151059229c455a8a8f019a25cc08e8a4b0cc21e4455c90e30b2620444f8889b0d82297c38180c88d8300dc5864661951e03340f142c994e22a3c0668cb712e503360a882c9019a0d4433042c982a20b240e386618b2627c2164ca7114420db455a8a0b07220b2452f8c290f223c4c55c42c9941603340ef8a7114420db43c88ab90592292c2548ca106ad0b265388ab5077a438c3308aac819b054453880cd0f222ae40e389f106de28dc54d868d19421e2a066c6c3144203340a8c591156d033655a86c10cf229c40ef873b019a18840a881430d8a07cc1718a4b06d60cc4871880705911b0e538829b146d1b063c88ab88d7b28ac35dc09314d51aae2da8f4280471c0c01146a594ee0a8c4bc46979eca3dfc2178de88d171744344c631165e0a42059c861210e0ccc53940b180260442057c0b3016202bc4ee40b392b6) (ReplayFast.packedGroup 6 0x92c48b837d08be00b2010d06b065e2af200cc01905620154021850d057e03ec1d681a30b4a008411c81c706fe027c0e48e370ad208f4837852104a201fc08281c303760a0423e847504e602bc3d4840d018607f40a540c385da0e8c0f440af840e45a406f8f6e80ff0dfc0d183ad056238dc11c807f03661ea203fc4a901c1008615f80fb003201fc0e685a50086143416787a90702068c837852104a2040401080c306060fc4148869f1ffa15a411e80ae8187068c1d682b1070238dc08081c50ae2030c18280e185221a4c26940c384e6083c22984aa815f0a4435386a303d201147294021857e03ec00c807f039a1694021850d059e1ea40808021056201543348ad680ff006415880430a1a068c15f80fb0b4a07941e0807f03760bd483b920508b501fe00c82b1057e03ec2d281e507823b0c0d183ad06f238dc3a380550086143427e80c3057a07ec10785cf0a8601fc0c385c1005e1b94128900505be1a8c1fb407f8b4a07941e0879f06f215a410885b88033006402a82bf01f60eb42d2807f047207244be81c70686406c1ec8d77198221148c1407f80320154021850d057e03ec2d282d301ce040408181c3037607940618ba506f21e643cf83c104aa0f1c395807f10a205a422a9151113620cc1dc80dd061e0384021850d057e03ec2d282bd015e173c1318183034615b4172835f09021754321847509e21ce471e8e350e7a389a172c3ad034638dc17482e508ea000c27842d38032010c28682bf01f60eb42d283230686079416787a90e563ff48cb91510ce21ab435482d3021d0c8e02a8654861f150c2e78a9085ab178c6bb419b8c3642bc0cd825380f624020a5d07109cd030e1f780c31031038e75b85151ee100660a580430a1a08f42d2856900aa0afc07d8343003208e41bf81c701c6040c08281c308fa094c3c881751a523302129c37f068616943d482071ade41c4025917f214245aa071c2bf01f6038c0d9c5a10d2a17bc0ba40e3838e0dfc15f80fb04720d0c2d283ad0f52038c80d81b3049e094c15a82d50949094e1d681a31c6e0c8c29a424f8d2613e2071cd7706b6094426884e68033052c021850d047a16942b48055057e03ec1d681a303ca040416787a9070200641258917005a0a345758691061d00661c0810106860eb400c824f01c6337c1ad825305a6195c191853520ca190c40442d387020d6c12983230a6a1a4c35840e3827a45fc07186a3079d093e357824e80330e040098d7706b6094c19180190d260a4431686b1049f04ec8bf42118d5e1a9c8bf863309fa355c240414b8f3e0e62061c4b107dd028635786a722fe21a414840558296028404f80430a1a0afc07d85a50816052c0508187013e0ac415f80fb0c32010c28683ad034616941bc81cd078238dc76184fd018615b412783db03760f1c17a816916e2000c02a40c386f20ac415f80fb018600a41698251005e05a41f2821116e24552127c2b10ada131c12786e5005e11c4802869f2355093e1588455206a1b7c029820f0739030e26383db1fd235cc8a791548143052c021850d057e03ec1d685a5049e07244be80a120de0d0c061810507b21aca127c0430a1a0afc07d85a5049e102e0f281010815093e0a582bf01f61864021850d075a0de40e6879907821cac76491510a2e04141e3816907ca1154108824f22aa141402085791fd2124448386a922fd093e28685a50ada093c3548482849f14342d2856d0f3e093c2c58589237612c456d42ff8b120bfa28bc72b22a20f0415f80fb0b4a084428b856d0132168c483917e8b470de43518ec105220d6c129862d22f6014a28bc3db073a0174228846709ab1aa432384838c86145a228c071030a35dc163822e873b0a44146869f077209443778c248423169426386af120e15b4366414b857e03ec0a5810502060404021850d047a16942b483ad034606ec108837f02c611f40e483c70b5e053c8378e370af2168c3708281073a09cc6b7848309aa1ea422886730d62180424844d58f2219dc6a3915b0d61120e3579178873b0afc07d814b020a040c108816303920dfc2d7847d0c32195a108c2bf01f6052c08084d48297010c28685a5057e03ec0a584d50cda0b3c0e687a882970afc07d80430a1a1694050cf5702c60dfc30c83ad039202843ad87a91a8e1bac36e83b905260a441ad835d095208441a1847d0dc902860e4906f1eae058c1bf83ad034606fc1f8814b1c6e120c370829100f611f401781b3029a160c05086b1073a32f417246e18d2a1a4c34f85350f51120e7ab816306fe1a9c148807b08fa120c01744d58b4a13540f246cd813245fa359c1630b45120e0d9814d0905170681a84550d9916e607085a50ad208f43f68e2d015e25aa2bfc16303c9052e1ad814a8087010c3cf81c90abd13563cf8adc849f0f04005818505c213543f2846681ef03dc297404380860a741274043857e03ec2bf81010b4a1334021840b8cda1ea4167c1010b4216e41eb869502ea1d6c1ad834d05220b3c31b807b0b82102c174466d899a0e0433b8d470dd61b741dc85f705221ac43168298808704041d68d251a3a063c0c480c70b8e04f439b804500860d0c1178d768caf0d0c37245c784a23bb22bfc2bf01f616943d7829d031607921d0c4d71fcd062e1d686e302c60f1c7ab873681f71b843d286e10316))))) (q (q (q (ReplayFast.packedGroup 6 0x3f2129c589141e1aec51d41ed8f36037e131879104e202bc1318791051a15bc2c486950336157c067836b1576283c06f81b904a6039c1cc81ed07ad0a3605782630f221624137c36b1576283c15c81b884c716943d480af003214340cd85a50cee09bc11c81df019e17b431080ad078a4074280823d0255077e2d280af03bd094e2c48a62815f071c05787910abd02be12981c7015d094e0e3874904a609562c589f684a70ef438742398472285210acab10b2a27ba0cdc19b0f3e066c3c88251042a066c2c38019148a0a7454683bd0f362a42128c587152909362f38a108473287c51383bd1445084607d82a113f9082615b8b43072a2dba0f7c70d16f906e61c881b8834319ec0f781a101a226aa0fdc7870e7503be1d380ee83eb143432c41bf86d60b120dec0410e4506c629c83b083431bdc36c419b837a008a07dc2bf01f5062e1ad824c830f38bc002412b82560974706412b82563c2a0c1c077005905f6149820f06b905ce256808482970ebc81182970dfa082417d410f83ea1712080ceb91f0614447ba40ff8b961d0a070c35d0cb5037e2a1817c819b2bb457d88fd15f1010e2ce81750d2a1ac43238042805b1f940b9862d08d5006605d802d06fa0afc07d824b00323ba40de407f955e0334559401980fe00b415f80fb017600641a890e0817700642d281e300ff00b415f85d901f500b60168315005a01fc01681bd017603841e180de817700b414e801901c20afc07d85a505e21cac0cc9151174a06f44be879f1ffa078c18380bb025a093a07ec2a514490386016883481bf00b417840af8f36157a016c02d0b4a00643d28751005a1e6c1cc4033957616544f9402d805a169437680190cc200b437681a1005a1bb401985430f4200cc2a6802d0dda14e405785891509030e2ca89e6815f135c1688536805b00cc1cc81b1098e0afc07d83811a8e19dc01686dd077217dc4a882988067169405780190ea21e642d280af00321d4406180af0dda00cc15883371cb6157a019c6ed006616242af81d312ee1f9c54f40c3815e1bb400c8164815f0e6415f80fb0f3e00642d280af0a8e030c00c80c78b4a1c2a057c79f015d030e050866d01fe11f2019c39f006502be00c90e08143094407e8471017e3fca04fc7e519b618dc2994043875e1e3438c826280670e5c532402d8b9617341b04019803200cc15f80fb005a0cec2d280a0806700643cd81bd057e03ec02180190dce0eb40d1809f067202bc08080df029600cc5d281c505aa15c42ba824f0ee2141c16882cd223e0d743ac90b28067068c1d686e70672040406f814b099a00cc6bf8363228240242bb824f027a06fc3b880c3090e13da061c503237e060c24840af8032027c02182bf01f61e9437385a5015e15fc1e387710e2102be00c809f00860afc07d87a5075a169405781c503ca15c43b887de815f006415f80fb0f4a010c373809f06720eb46bf80af1a72059c6109140815f00643b8809f857e03ec02180190f4a1e5437383ad0346169404f810101be133405780c701c207142b8810f05a2140c8a683db17fa0a4c66f868707720ad48598aeb06d2061c3aa917f018612b42a08a988187030c533878b150d061e3aa800a821f0afc07d85a50032010c04f8101075a1b9c05780c701c22e9416a824f038a15c4266810f0ce60b6c19890ea821f15cc85e91ab1931038615f80fb0086169400c809f075a1b9c08080af018e037c6bf834d01c23b2416a8cf904a5027e3d2810f013e07920c1c4d905b5043e37383ad03ca059c0b183d903060bac6bf82e1021d05a61ed84c908c500ce16582d900660b84490850882970f940b4861b021f3e9c28440c782020ac40c38ec3018e00ba057c3e502d211540a580af0a12136408740df8ab60e840fd40af87ca05a46bd8fd6814308e40f240438086006403fc79b0379015620f8f768087010c0e380190f362b72021c28d06fe0afc07d86190032010c32286410ede1a8c3b0848117b9010e15f80fb00320a34108818b02c61e6c05087710eca1d6406f8055008616248ba4043857e03ec00c82110316186403f80290d16010c4c88969229612b44b6404382c60dfc30c804304aa19cc358407f88d611b43f282e122d5015615f80fb03161fe4263807f057e03ec0c584c70d16129c00c82110ff2058c30c87a50f2a16a4428889b015e25a48d182e1091a217c0f480550b962c02057c2ab015d037e1d6809919ce023c3db84c7038a093c03882910ae21d0c5f083b881430afc07d8019051a08440c587f902c618640c182cf0142037c2d282bc81bf084448087e502c6060c0c5837f075a037c2358467035a1d8c17083dd03360b9c1988f0681431694263856700fe0282167c1630c32060c0c583ad0132339c66f8451098e07141ad82910ae6134434f8494857b159c03f917e851b00643d28d38850b01947e3426386ba2d8212ac3ad0346040c08282850b4d066e2c0819b044108b609a85da84230ac41d681a306fe1eb471b83ca840f011457041fd8b2a27920fdc101075a34940c781890e6e031e06385c683670a44146862706b9060e1bf8103020a11f43a640e186b60d34070414b86b60d3481a40e1a2f62f7206fc46b08ce1dc43b18c98818708b452a40af8e4229da03fc53b0a8229f202acd9b0e05010e0818105040614fa016c3ad0346) (ReplayFast.packedGroup 6 0xafa02fc61d00be0fe2008c01103250b2e0088684858b00442f042bf8022212a15ec01116d10ae60088caa856f004459e42b580223282157c01108750ab6008885685430044505429d8022288214dc01113350a660088b06852f004451b428d802212ea13fc011136909c6008855084df00442aa42658022130a131c011154909460088a70849b0044525424980222ab2123c01114bd090e0088ab8847b00444f8423980222ada109c011156908460088a8083ef004457241b1802212fa0d4c0110971066e008897282e7004454d416580222bca0aac9a50802118a08ec52f063a14c208dc71f0d31043e7f985de81f70ee407cc35d052503963bd877d00a5008e008802281bf0d2426040dd855a096c12e8e04819303240fb88af1ea61cfc7c940c98d8a21644578f8b0e8a3d52063c6c10362031c34b842b1ed1031e21b91988183004458882a7136902ee08d811f024e367a057c011023902b638482108033250c008c01900210216125837d01820c3413540118b16021400889e0810b02ec3cf858b010a02b4057879b018e066c00889ef13e6153417e89e6818f004413140858b16021405dc0110abd021605d8085002216144f680af13de031c008819b13d61e6c17e89f302e6279a063c79f13c902162c580848177162c2c480bb002227d205dc79f015b004469c408584e200462c480e5002202b41538a24802302ec00c80ad022603ec00880c701be17e4042879b021e204440b8fa51136203c06486fd00421fe40aa85e905fa037407c84b10b5214e423991330b7e0f1c7ab831682ab05942c2836d14b61dac553408581f602b408980df0bf2031c05d80190f36043c4088085113612c425b8155153a06a478787f883530bf453d4155815a006405d80c701f6037c2fc879b021e0214258874e821f0aa451190e3142502161c380df1a8e021407d90d90db60ee42fb81550f3619dc06380bb015a204440b8fa51136203c06485a90dfa14e408789070a1a0a3407c83bf08e5043e61282130ebe1cd2042c0fb015a037c2fc80c70032090c06f879b01f602b42fc80c701760aa451184a30109037e05d80c7015a044c14e87f901be0e1c3cd801901f60aa40d48a2281bf00641de871a818f1e7c0568019070e03ec0d485fe817702b407d801104a202ec0f882a9144d02ee00886b504de06d40568113018d02b605d80df0032066c06780ad01f608e426681f1048e16245278a25150a2a7c256810e847302ec1cc41658b0a2872072c0fb03e2066a06fc26501771e6c056c0ad0176074c2d280110f5102ee13280ad815a02ec0cd8019015e292413f80e4817702ec056c165033609fc15f80fb0336037c05680cf03a600442d280e50cee08e411e8569025505963cf8703049205944b8896712ea25b414e82fd12d2459c0b9416582ca09220d4c6790736092c5e54165849a259a07dc16501f61bec0b281a90e2509562ca8a3a835303ec0e3816512c20aac51541819ff61ac20b2c1650352060412a840f13d61e7c2964255830206a407d81cd237506060b2825503521d240cd81810b260a5c2ca8706852f03ec15082bf0ded060607d82a102ca06a43a4858b03010a363cd8a99153a0bf41d9418186d627d44f5879b0d1a06044f942639d8e1e6c4f941a981f607240b281a904ab103c1518a6a8353162407d81c901f609540e383bb035109560b280fb054202bc4bb89670f3609361de89748353257c14d896682cb0594008825482cb03ec00881650546071c4bc4165835206d40088fc481f7098c12680fb051a059414b858b13b50a5e13f819a851b281c146858d141d0a36503828d0b1e276a146c19b015e039450442638b12098c1268a3b0e26066c2c2827f1465098e2c4858b051a098c30b428d84c609c600889f684c709340cd827104fe098a138c28d04e1039626680cf0cee17b41c3879b078a351c3fb80511fd6390c07281eb0bd50a36049874e84e309340cd8011015e0a34138427f899a033c33b85ed078a309413f428d899a033c55f8ab30cee17b41e282fd04ff09fc24a427180221614555424d84e227ec138828d0a3e09c4126428d92ba09c6063856f018e09bc04985b684df00442a9426380221aea128c01104a109264bc801180320042121c2a9142500462c487910022293a0a5c3830faa3eca054cacd05362b1a008c7950f221624054814b147600440d0819a802302a40a58a3b04962aec3cc8a7506d6169400883d701ce06e4507865f0615052e054879914ea09bc0a581c70abd052e55d838f1d9e205c40783bb05fe3b92054c5890abe02a40e3879914ea2894154897681531e6453a8abb06d6283c1c880a90372204440980e71f4a098c4bb826f147602bc558859d0486298c157834704921a540a5426f8f3209bc53a42638f3229d41c8867482a3054451c425385b6131c24a40bb8176258a123c649098e0cac1ed85630ebe118c0398735205e091c85342118e5227620fac06f032d0036097800c807b0b0401e41ed869646b20efc1f5171e1c145b740df81a21a0c1c28fb2815f148c00c80af01be29443c88589149d037e00c80af1482066c06f81ed03e2077a0f6c01904220c640498a4681bf02bc00c819b1482037c0d081df854a284a06fc2e3015f037c3ca81ed015e09c207ec6bd13fd02be0f680af03be16240cd825303e2)) (q (ReplayFast.packedGroup 6 0x16cc37f875c815b073c1d680db00fa222c8138fdc8107072c030c019008600b402440438096030c00c8401098e073c3f2882700860184041819b015e0d04480408387fe167c0d1855d0b7e020c236822107ba121c29382e480c3010c02580c300321f942cf84c7089210fc4908531039e222c0554043839e012c06180190802209c3f2804307fe167c26383ad0346346429284450a5632948878d25048211b403081d103961e741a1832d0d463ee414781af163a45040b780ad0556125a056cf1f0452374a030c19b007e02bc3bf82cb217e09a2021c3ff098e010a024c2110f5100c681389511fb100b62d0875302e90066024802d0096030c26381cf075a00643cb859b03a2072c39587af06860cb46b980db038a41fc69a8031022a02b40308f491baa064c79941158e560d8c15581fa80330124016804b0186131c0e7819b015e0c641a080190f32030200cc03f0efe073c0cd872b0f5200640e48f491ae60d82016c1f103e6092c06a804b0186131c1d6859b038a041403285b300aa00b43518fb881ab073c1d6888b1afd012608a804b01860adc26381cf02320f7c06a804908ca3bc42ae819b007e02bc3bf83410dea0b2c18c81571d31046606186470c86073c1d681191116063c0c482d48233030c15b859f039e0eb40e282211602137c297855d0ab2066c01f80af0efe0d0437a82cb0632081408c8ede822b012c06182b70b3e131c0e781a300aa022408a855d0ab2121c0cd803f0efe02bc1a086f505960c64688851b02b6088215bc59f039e0eb402090af00ca0712111c0e52231036e4e1861b01b5070e0e18e0904b638aa0e1c25904ba3bd2028c44705b5012e028804b03a20d0a028c04b00a2073c173833e8097012c0e181d10659070e02882b48097073c90a804a812338a40928f488097088c02581cf03860bdc3cb81d1039602443ce897712ea25e44b3876d12c9024608284110696049c0908d0101220adc7988ffb08621aaa1a5c10508222f9c6e581251b2e024415b8ffb0d9d024608181050822073c1d681a3009a443c69a802f1052137c26d84e1012218043b942f78096070c111810508220eb41a582f7012218041af89030c950da60908dcb024a365a090c127024238721afc223039e066c1af872b00320d8e7a48361824e37521afc04b020a088c0e1834b08220bdc04881bb0c0244ac32542f7820a0bda1a5c411056e0bde7fd8b2f1201088e265803f039e088c3cc819b053707940f880c084471dfc02887a884231dfc01f41199e3e088c6e9409182320bdc1088f348097012c20881cf012207443cf87990f761a2c00c872b02e610442b6861304250246196804b0822073c3d783ad0536066c2cd81c50c360d7c048834a86bf012c1d681cf0536066c2cd81c50f5e01bc1a5c34306950a6e02584110d16073c2088099068602ec265856d05360304246848b06a307fc0a1434b809610440e783ad03361e5c2cd84cb0e5602b40e28f491baa3a6c20f8f3e865b0cb433f8a72865b0cd419642b7856e3e5c6e3841f1e5d0d1e31e8129823e04946fa411783a201460e481f28097073c025834306820744173404b875a34946bf824b0822073c04c8189031e0b5402884cb0336021c05783191b3e030408b8d970d5e012c1fb4051875a34946bf824b069a0d6c20881cf013206240c782d509fe0d1c3cb81d103961e741a58129017601421a5cb71069602241a7c6a909310d2e17091b280a304e42e1909b00a10d1e2088099033602bc18c80ba80ab11ac02a430b8b2a0c2a02ac055018507360e680110f51073e0e7833b8022071c169408988ce022406143378336008c1288337052e17e419cc2a905390cde12882a30335084621b841f1e71030e0618a670f4e0842061c2ab018625a218bc3e5062d030e061879d0421030e1088a8503aa030a199c39f1f4a226c801878920be05dc37e86510f5d0cc61a583491789055e11e824d02ae098a197c3eb23a20fa2195c3af1e2d0c96047809900e6118a191c7f10c1607ac27a846f07d5091e26680228483167c2ac82411b1617941a741f3847a165401f41bf80f2409a01fc323047202bc011879f04a2091c12682a905460a7414b8faf07aa1b140f981bf100e00fa191c239063f00440cd431d80220792052c0a506cd030615580c0860f0d6c70743039b7a17446ce42ff8d123c1202ac2ff060601541838de0863309341998212862b13bc11484e4837b04ec09a81bd09320f6c04a430f8b2a08e2141c2351b9107660ec81d305a207641744171874e0c7a01bc03703c905be19f813880a30a0c0288fa882731bd40b7813902e23a6215bcf311e6a10646e5429b810e0ae46e48dcd082a371a13fc2b704fe0a7c14d430d8cfa19aa185c1c7047907be57881ef167d0c163408304860f0c0c20e8dea860b0f74842430385fe0154219841b1bc5015621b843500a90bfe361914b0872108c7b942fb84e61e12176c2ed05620d0a17bc41f18a5016e02d83251481048e2e48f3e81130bec17b812301110bf6883807d1fd10bee17b82fb0856104c6f142fb9bba107c7b042f58e020bc61c9892c85d3004411c41fb83f6077c5c442e7815e066a172c0e50b050b8e262802285bf163413142d986862402169c23905a3165411e42cf8f4a084a166c0d10cf6133424c42bf88b2011c42f41938856) (ReplayFast.packedGroup 6 0x28f40f8854e80cf019c352406b80ce0a9453b40678f4e090a02bc349224500de24d849d1ce1000608980c1010200dc0004041855609440e58041055607f2020c2ab0f3a29d200cc35109310006000801905c6044c1738041022609fc060824b0002078466781e5038204141c18057002e034c0a5826b04c211a43508fb880af030408981e50706010413f8ccf020604140e0824b005e015c0d684b30349015e060811303ca1c540114041822609fc060824b00020b9c0f08ccf03ca0eb408383831aee0a4c2ba83670026056c350826c8003044c000827f0182092c02080d5199d010602b80010081015e00082b90182044c13f80570f6e01ac1b4405784960ae40898015002644ec04281850cbe09aa000c7970002015c0898067104e1e8c048406780ae044c839800119f21ebc00c806d00e6019c1a185650eb2027408f810101c6144c2878eb4813b042404e85130a2a39da04ec7b11c8d019e02b806d0f46044c00087af0f2e0cb404e400180ae1e5c00c81130aba165c093879d00ce33fc3d1832d06660d1c413806f0af601cc299800101ee359c10b907480cf049c2cb80190aba015c3cb81130f460cb4033808f030a0b1c0238fd519b602ec0ac80008177001410f8f1a80cf01b4037824f00e603da02bc019017604942ae81830f460d0c02b8066824b0494093c7a3068504963cb80570f46044c3d7832d02490276395809d1cea047c7a441258e5602747a44091865a0d0c08987af0e5602740484001865a0d0c00080568217037c7dc41099cf63a0c2888e4a813b0aac0ef406b82260422020c0410045015e02b84a706820da202bc0230082015c1a587a30046129c040810b01760274089806a81030aac040410b824e373425380bb0032044c03a80791b4a01546e485110f5e1e5c3d18597042e03da02bc0230b6601060898995018100060118477024a129c00c81130082118422b844b0216386c094800100da06147128e0519fe0a2c27640418046047c00c81130456019402088271cda21a402b807300de0bdc7318e691c8a39043128511028216f43d7882d0a6642347f8817f064a09bc13481b51cce13ac3998ccf07ba39cc3ce8fca8457049408981291c3e1edc03682c7008e37ec70c84e9055629b2085c461023e044c03280411cde21a41158e6280330064011410985ce0cf200cc11300320a6c13f4107875a35fc0e2408586d2021419e406b805a042200cc01900c70aac2ff40198682041c2658019067a0da406c867b03ae109405d806b1316166c0438dcb00c63722035c0790061018e5f281af037e063c6e68dcf1b8e018c8bb4019820e132c05d801901e639642d9805480330d0408384cb0f460d0c1b480d90176027433d81130d4642841b2864b0c5618a44c58019021601d40438dcb1b7237246e88dd51b4a091413d82f90a2a01aa1a5c7a306590d0619687a3057102ee05d87a3068102ee08980ba81ab044c1d680d5038a337c2cd80bb85ce0ae419e80ba865f123c197434186860cb405d4333855611ea197c6a900bd067e7d4819f0a0d0c96274826e863301cc89243098b2e220a162c49b05890bde0d6906482470ccc408407f8b6201fc79b85151ea101fe28881228043008403f42e5864a017a16ac79f04710b2e10582488533012414c42c98d6e0f2215fc047065d0ade7b681191f1104ae0c3812b035e070a14cc2c11ee108de14682371dd50a36790821f1dcd09c6208863e84df10441384269882209ba132c41104c9030e21780c284af10b40614087810e030a122c4af018509062a580c2844710ac06142218852030a108c4350185082e2a280c2841314f406142058846030a0fdc421018507ce20f80c2837f107406141af8836030a0d4c4190185065620b80c283271054061418f8826030a0c5c4390185062621b80c2827710cc06140ff898e03fa035c62500d5030608980c0801b04ec0064181871a08220b7c601057d046e2ce811a82b70d4c0c5415781460912098c0e5097901ae0358131041504e68a491b900bd048600f82c88233109c0614117854a0a7c14c4115a162135c279411184ae0dec06e40db8886160a063c5b500a902b6113871d0d723f0423881f881373bfc78384950a6211bc28c4089800a08d46e54083804a007c08840618f3a004202fc0c708da030a025c57909be1774017404987e6030a000ce191c3a104c24d80011b2e017c41587cd02420a32000c49b082630640d48001107220dc7108fc9206e17ec7468e050afa3852000c1a9058a20e4000809a806321740c0402d822e00b42cd85a1009100b60308031091e19ec02580c3098e073c1d6802d0106072c8d380db1fd21bfc0e240838096030c2638031091e01840168083022e0122041c1750d521eca016c061022e00c424784890cf619cc33b86670096030c26381a3005a0b6c07284bd0b0613642b48175039e0eb40e591a701b63f640e281af0dfe2c74044869d06860cb45b0822f022a04e2016c5b30c861a4c0d187a920de05d401685830c6e02241488041078e136c2b44061822e00c424784890ce619dc333804b0186131c0d1859f0612010c7ea855d0f51010e339822305b500c602580c3098e073c00c804300ba01840e4803100f206548d340618032010c02e804b0186131c0e783ad00c2166c04180ad038a04140df8fb920fe))) (q (q (ReplayFast.packedGroup 6 0x1a8c0518075015e051c6f98ea50dd103be3168281050e0394368815d061a041a057c4db048e01540a7835306b60aec147862d0dd101d6019860100ea066483d81970d8e136c28380af0c5a006a057c0eb01de43dc190876900c205dc0578a6f041629ca057c0e306ae02ba05bcee1015f276c2ca8a0e814700cc12380550c5201de300801b818e192a00bc033048e0154300812d039e069403b81b70396135c314807501ca0b0c2c180a307a6006c00b83e5211e0c4418981568037069426b8583014601d40fc83230036067a03bc033048e0154300812d039e382c42f86a91dfe1254069819d08de18a484781eb044e014a036c023048e02bc02a8077025a073c351824700aa1aa423b8247220a01b2057c079165e3fec8bc4077848e01dc0578229016d02be03b85d1025a01dc0c4810100f200cc0578e3b1ff608d4784410180f20b0c72c85d1034a149c7fd8033048e1ac46b2872f004502be36981c080ef00cc1238055015e07cc6a582350452001479280770ba502be12380550066180411480c702a63c8a036c2470226379c6f68def1bc2193430e849b036220dc43a81010d1e370413b8802806700cc12380af00da04d401182cd16562cbc00a40af8066091c0618135006901b61238033006b0d3c0114033848e01b402f8073025e04d4067802302ee124c5978f0502723aac42e82ff0af215cc23880c70a6200d46ab803303063cac5198a390d9628ea01ac5050b7605140174033803a0904019401d955216544f6400f801e02bc7fd400f806a1b5401484d7034a03d42c1801d07d619bc009800e806b382c1f3803507d2172c1f0805480db0464036409d81da0272061c0c3024a030c09d8ddb031e378209dc0c303e6088c7af40e180a60ee40704119823204ec0e94119832606bc08c8f6083273d940c98f7283a701b40fd82571eb9052e1328f991f6d0056267814b22d5003e00780f5002a213a0d3c1a71f6106fe3028fca8307060c15b813b04423daa0cac1cb04fa0702036c06d1ec63d7c0df8f6880db01b47b881951efd01b60c782211eed0046036801083a31f240084109821200420e6c2bf0021072e8de8010833b067400841c9861200420cfc19f0021071e18280108383194400841b98c2a00420dbc5c3002106d67d4801083533f4c00841a58b2e00420cdc5570021062e2b0801082ef1e7400841758f2e00420b9c599002105962cd801082bf1e9c008411f83a2004208bc4c5002104462da801081d70cac00840db8b5a004206cc0110b2e1d5408a40d384020042067c1d50021031e3d1801080c7018c4af82a512cd03062d980108177047c0084085818e0042033c7e30021013e0978900807f11fc11f8662807b13ec8548900802300f41da801101b6030201ec0110f4a0942008c03d002207640cd403d84a2004418f823900460ed4069803f01d600440cd8247076a036412180bb056a019c18f80cf07da07c408b803d0de6066419f8ad51bfe41f414e811104b23a7c89e8885009e454a01ec3b501b2090c075803f022e00440cd8247017607c41f680cf0d2a0dc415a806702ea15cc7838493205e06dc35488850ada0214345816503ee0154097803c822f00440cd824701760fb4067869500ce05dc15e86f302be0cc41e8403f81b2090c0118595007e08f2075c0d9048603ac0b9802301b2090c01fc0110336091c05d83ed007e045a0b9c59d0022066c12380bb023605d438c8023019e1ba2075c3b501a503661da878700220c7c3d440c181a6090c0b980670542008c049829703e20a9414e40af802605ea042c2cb0425019e008833b033500fe33d87ab01b217ca008c06705420694128833900ce0a84008803f0226008c06082d080cf02143c380670f22084c11c80af049a0dcc0b980eb031606e4128418b8f3202162fa8243031608e40118595047a05cc049829703e202120c5c1b502261c2a0c1cf851ece095c7c0414b842204646d5821f1b75049610881af0232375a091c6b102e21a6a07ac0f50246353c0c58bf08247084409d8bf881eb04945fa406d8246438a008c14b030603d403680110307060c0d2c1c9047a1e7c187418384a206940c18337034a35020c1c1830f5106960e681838f360004169414b829608f42c78262829707240e3814a82b305644f6417f8fd600ca0adca0f0b1a281a0acc58d13e9052e128826303c6066c2c78023047a0aa4060829c81770b7c05d40db8f0e019a05dc2e9055a44bc06d8011802202ec19b80d28023004405d40db8f3e02ea052c0a501b500060e380008183066c0e4825103e20302000c1c9039600020a0c38b136d0406326827b0c3e1a3a061c0c31ec637641028f5c8187040406181a91ee104066ef81931bcd00762e58101003a3fb2094c34f00bd049e1768344824b352c0c48d62823f16d402f41098b2e1f94327819c814b02942c1410787120692081cf491baa07cc79f41018b9a0f8c23a40e386de0db44ee40d5982a2232069c2d1063a08e205dc0bb0616034a000c0010335034e0cd879900010306151829681771e5c11c406d8f4e01b2048c58f1551021614e81d9054e066a036c2d500da074c168406d84921e64121817300da0724168406d83360a8407587eb059d01ae1e6831480cf1e54030c24300ce01840ea854f157d019e0358a270486008c3ce8abf00ce) (ReplayFast.packedGroup 6 0x19ec170401b802600e400381170036172c1ff84030f6a013c32e80a700b206a42bc84710182017c022808f1d12177c85481cf0566053c22e83010331013e08b80b90182030a00dc013022e006c01c80530c1202e40608155018500e608b862b087e180c029801b88de3e6c0538492800f004c08b80c1000e00e400d80e908820b3201cc2e1045a017a00dc0070026045c0688019038e05742d58639009e0a42003c01b0182001c009401b80e60612003c11700be001c480401580a6142c10140138182002404c8013017618ac00d86030d5e004c16b8b2f01820052009c0d90026007e06080088027004c24580df02be03cc0314013802604443584013965e0354480806b0c62004c2e6860f0266031c0af817506860d1434d828900c5004e42e8013003e3bbc0d28b2f01aa01ac42f80751106066c0d580f51c2600e206fc6070b550366063910681ab01cc85240cd81ca0f7401440c3a24a017a05ec465018502de0728fd900a6007c2378d088023031c54e801102be05dc0ba8549019e1fe45358a9f15420dc40134011818205d40af80b7017a033406a800903b625b40118a051542004452382a9123e286a06ac0cd017a135c05b80db018205d40bb8023140a2a7c55085951daa21344f581671022438c52340cd800205dc2a440bd82ee2a7c2c68a96816f057c53540699d5e3d047a58f371e9a01a416240b189ba0382007c05f001e0152057c135025e043a054ce931d2a3a5c1578e408147127c734408789361284735408585b60382041c1a5023901f60b281c480eb11bc2388053080a00ba037c161046100ce396806080630184043895b12ce25d41b78027866a0bd200ec40903b5005e0a181c312bd002601180db002e00cc02387dd019e07640e7801d229200c41238029001205d435880f30cba121478180590b06136416d8027064243cc03082910c7603f437e80e305e1009e0198017008e1f740ba81cf0012031c123802900621ac432e8059090a007478184f501e607648a490f3052203f40a8802720ea3cac1608a30801300cc00b87f30d0e005c09a80cf03b2073c00e91490066091c037807102ea1a7c063817700120d0c395832d00fe27bc03e81a103fe0ddc095807480fb1a1c0c080fd06de0edc408889b0b2a03347be8bc68013091c00b81350d3e12542378eff018e05d401980470fba07640e7801d006201f409181710636172c036885f01be002401381e880fb031c34f81750d0e005c09a80cf03b200748a48033048e430c35f880b034207fc83b812b064227741bb8a150f16018203acb0f0f162cb2036c34504e60d0a018c6a30066005c0e7804721e600740ba812f052201840188a351532016e0498a088063005c019812f02ea018402390f30522031c0e7801d1d0e00c41058a39141a2a7434680f1009239e2018c0170066011c879812f0522007474382471e560a645184021825e0a4200ec0170066069400e856b02de073c2bd84d706b200a40e4806d022a46842378020803b00cc00b8047048e016c0e681350062217c78185cb1dfe427400e4031834a00cc00b805b039a00a4123857b09ae06d41f183590b061cbc23780750062034a03ac24705921ac202dc1a50066005c023805b0af60252036c1a50af6011c0d3819503f23f8202dc0170066011c067804d10be16442e5801c809b135c8ce401d9e0a067200bc033048e005c09e851d009a016c243801d10be45dc2e585cd00aa03d47f68b2f080e01f40148529048e0764063817502460b6200ec0c70039016e007817b00a9007600e8033048e005c09e851d00b6015477786b080b700cc00b86010d46016c0a9829080b700cc00b86a3003a1804067815300b63cac0bb825513bd016e1238017027a00cc026817b01a2073c0ec802782ea03f40a8820b047628d200ec033048e005c09e81a509ae0074300811501b218a4325401d8052021407a910f001d005e0198247025a005c72c80790586003c7fd85d1034a00a400e82751105007612380170ba200cc00782ef0b9601e47fd8b2f1cb201b406781cf03b2217c058811b02ee03cc0638061003a09045118a7313e628341ba844f06ad008631481ea802f01b40678017004205dc10a82090039008601180210cf6008432e8059039e016c04181d9019e005c019802301460f9407380270ef613648a8872f02d605cc28386db0dae018407e80b7065202f2013c2470066073c00b802303b2033c02a8021004e01d402d860101ce014c316803f064205dc0ba829500c22b7c07e817f01aa02a203ac0210cce008a013c03307ca009a010c1cf00b604b40368247002e00cc01183e501ce44144018021004e091c2678211035e0c0c10f8dac804f091c4e580548043073c02d8247006601b400b8023025a44144018f071dfe076406780550d46028c03a83e50286037c3c7821922a209cc36880271886190401040278a0e1f640138021865a008202dc1d9039e033c096806d048e015400b803300461a8c051807507ca180425a8ba5015e37cc0a38ea501de040423c805b01d6042c44240eb867a00fa02dc0a303b2073c067812d00da091c02a80170066008c351807507ca12d40578147020211e45d28df31d4a03ac123802300aa076414a833d00b6008601081028203091c0ec80cf025a015401981cf00da005c01183e5096a)) (q (ReplayFast.packedGroup 6 0x5600a811f01020072010c00509ae05b200fc165034e0c5a003c0c702221a8c8838006803b001409b4015800a00440af8175003a0c9c00a401d82be05d415580fc802b00141fd8140801303741b4895e800b008c00a800503b200242ca8a74801319dc0044015800a076406789e4800b002400a8677000a033c0ac4005801219dc00f80c702ea005432e81d9019e073c00280210d8a01844fa89f30eda1e0400e89e3112e1ffc0dc89df05ba31ea010c01f07b6062c123801d0e610056004867702ea002432e805903b2073c00f824700c2031c06d86a90182001400e80150042023401281a91faa15e416d884d015a204419680b4804b002432e8059090a010c000c5d700010086004865d00b2007c123805f1f1e0334028401d818200241238135065d005606080090d521a7c00f8247002a0f6c01d805f00ba00840e7800500c2004404982548037441424a81f901361c947e0400982ee006c00f8247003a1ac406080db019e3094004802b03a20f6c332857909aa1b7c35b8179024214c47f4401d803e091c00e818b00120f6c351805e803b05dc00dc0cf02b200562ca8090801b467c5fe828e80173a2c17080bc8013007c04581bc800f00440038f35010e3d12003c03701463cea002c177141e033c106400387ea1a8c0088003011200141418ed2800b126c76e82351ba1000e119823f000a001c6d6400182be03040008003022202f402a800b0012003431686290c821aa400d8015003a0f94012891f00c500961a288b3007d007600180c10222000405e80550016057c00686290d52006c00a800922ee058c0eb8062803706dc06991951dfd00560af80c10222002c00481db0006000402a800d0c8218a40ba80110ff2012402080150066379200ac15f0182044400580090006000402a800d0c821fe40ba8030801b044402a80770179002e00080c10006044402a8643017a180400d8487010a0f7c06380670022057c0bb86a3228a00540058345016600fc04488051fca00dc141400b80a60b6c35180db0cb600544439141035a4672003c49b1b69000606080070016003467f8165004e07141d4899906920d4c08f90730132000400e8003018e05dc012834308c60f6c8278c2d212213ea013c01d001a026485783df0006030426a8462801b073c005c007000600340638175004a00bc01d817700160764067801100c203f40ac815b01260dbc0138a388017002c0ba8007007100ee0c5816880730044030805b146900be060800b0ff241cc0fa800719fe05d40638003005e3b4404e402f800e057c4c38177001600340128003003a0eac434846307b603fc00381750a16014c31d86fd01da0184770815a804b007400984d480170074005801301821354012400b818200940af800a804b002404c400b818e000c00e846307560f740058025034a04bc045802f05c2033c1ed8007007615e426f804d1dfe02bc1aa865300a600e4299803d04ce3efc117878f220602cc06480a903de0a7c1fe403d8d3e18ea01cc6371076450401c403b834a0674069821d224213ea017c04f0096034c31780f2804b002c001801d075642bc0ce8eff0cf6001c4c3400b800e04d488d81db0e2a261a003c0250076001c22b801e800f001c012803b02be00241ee80c707720d0c097803c800f009401d81a105c202840e7811302be011c0018007003a11dc27d800b00e20254017845707b60f740638265077205dc41e86b10de23fc416d8637041e03241968045033201a403f8268808b137c084403d85220e9c0be403b804a011c04c88690f6e0f741dc829080730d1401e402580060074003800d0182118a003c01d0026001a00ec247022e0262009c459001b007c04c4007800e0ee4006829104f218b41d380f8801b0194249846f00a6190c44f40078bfa1264323821a8007001c0098117000610fc1a74003800e004c00683dd00360ffc31c80028037014c23782528007004c00680d5000604cc1ed83dd000e045c00d8f07007602da00dc013018e057c00680d5000608941a183450562079c09983db07ba001c0bb86f107be121416d86350806006c01284e30e5e0594306806d08f20d548a38ff3209e033c086401b844a079c099802f0036036c397401b868605340a486c9024d0036009815f000e000c08b80b905b63e1c00e840307fe18d405c86770cf606a423880c7022e11dc22584fb03ba0d0c1a282b109ce003416382e503b645541d48d5700da081c80c8057130d00360f48611018e044c2ef800d04ca01bc0a5883f1aae0a3443582370be21d0413840078632030400380450072006c009811700be0f7424786b10772261a003c0390006004c08b80bf0196030402f83db07ba121c24780070d62017406d8631026602da022c3190072000c1fb4039802610fc31581170c8e1be200dc013022e006c01c862b02ba3e6c32380528073034401c8073104d00e600d8013022e0076060805e803703540018013087e045c06b80c5087a0f74243800700ba04cc1ed801b0806036c05b401b81aa123c009843f022e035c062843d07ba121c00390270d61001e0d28f8f08020394179400380360b84022825f01a2004c01c80072122188c001815f0e2a031c00e8342808b006c170801307ba045c02783ff08060112027c05302ba4712022c01b002600e481381170d62) (q (ReplayFast.packedGroup 5 0x40114007802a0eb4063800a8003001c0608015075a031c0008009001701f4082800b00ba3f6c17d4009818200540dd818d00160174004400b800a000c00781110fc20152004c18d204e0a42000c005001e03fc00180c702220d0c0008ce70c36015410187e5044900060028015018e05d4395832d06861ebc1d6807d00fe00047804007800a030400180c7004a04440038d7300120d0c01185db0016027c27d400b800a0304001800f002a04440dd90af0756011c3f280b90d3e0a42004c005000e00940b280c1004235cc0bb8003001e031c0888d1d03221edc1d58023000a1edc023811109260a140158fc1037e089a003c02300060444060805f05c2003c7c781650346031c00a83dd019a0f7c0288027221e006c1a1832d000a0022001c005001e031c00a81110c86191c0728003089210fc226800700f204fc7dd81a50d461aa4013802f075a002c5b0835b069a02940168128801700540018007027e003c32386430d52009c0d2843f089204440c885310e3a13540114007801e000c2248015005e031c2268111075a01f417e8d1d0fca02aa001c005004a076c0888011001e031c35186a900060d1400a81a30c8e190c0728343051203040058025000e0034020800512be005c0c3849b002638e412d8e108027097412c8f14801b001408880651a6a02f2001c0c100460054003800d0502428435486a3075a05940d1800f0c8e190c08887c50376014c3e381ed0262000c00c8065090e02f2001c005001e191c32186a90d460054003800d05021f1402990a10376068c1d687c703da044435b8bb302ee0094005838905d62dcc001400d800a1a8c0038015075a059400786470c86031c0ba81111f720a3c005835d001a06ec18380f70e5601fc3d7400d818e0054059832d012e0032003c0c1000e004c0888015075a01f47718034800f044400a83ad00fa068c05e801d00f632f42e98daf002a0eb403e800f0c8e190c06380fb003e45440598006803f005406380250b221a8c0038293045e02ca00ec6a305220052007c005004a005408880990182076c1d6800f003e02f430080770bae18b40d98005002a0304007802503b60eb400f8099022202f40dd810500521ebc32086290c5a007417d832d00fd00a630086a9010614cc3148026803f1f2c7fd807900f9003e00280c10222026402a800f003e0004177401f800a00940ed8015075a044404c80c100aa00c40078029018e2cbc02f807d1a3a149c00f83431c761f3a018ce9b0ba201f2017c00503b6009601280228057001404c83a500e60ffc41382db0171009e2bc80b0804b001400a81f100c500761a183a900d9) (ReplayFast.packedGroup 1 0xaf8005004a076c00281650346000c00780c7002a044406080010046310433d80190c32075c3498425005a031417283f107ba443c01380068003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33146 : (runProg 6 (evenMask 217) (s33146,get4 s33146 0) p33146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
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
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h46 h64 h76 h80 h88 h103 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s33146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z931 u84 84),(R (R Z4927 u12 12) u76 76),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1800,Z6014,Z1800,Z1800⟩,⟨(R u113 Z2551 113),Z6925,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z139,Z3843,Z139,Z139⟩,⟨Z1186,(R (R Z5016 u12 12) u76 76),Z1186,Z1186⟩,⟨Z1943,Z6216,Z1943,Z1943⟩,⟨Z2779,Z7154,Z2779,Z2779⟩⟩,⟨⟨Z334,Z4234,Z334,Z334⟩,⟨Z1392,Z5422,Z1392,Z1392⟩,⟨Z2182,Z6504,Z2182,Z2182⟩,⟨Z3005,Z7541,Z3005,Z3005⟩⟩,⟨⟨(R Z536 u12 12),(R Z4776 u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1533 93),Z5735,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2326 109),Z6668,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7800,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3637,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z991 20),(R (R Z4961 u12 12) u76 76),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1826,Z6066,Z1826,Z1826⟩,⟨(R u49 Z2589 49),Z6986,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u20 Z1207 20) 24),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z1996,Z6278,Z1996,Z1996⟩,⟨(R u120 Z2869 120),Z7310,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4390 u103 103),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1413,Z5475,Z1413,Z1413⟩,⟨Z2224,Z6546,Z2224,Z2224⟩,⟨Z3043,Z7591,Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4831,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1580 93),Z5771,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2424 109),Z6740,(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),(R (R Z4980 u12 12) u76 76),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1848,Z6114,Z1848,Z1848⟩,⟨(R u120 Z2659 120),Z7042,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z281,(R (R Z4064 u12 12) u76 76),Z281,Z281⟩,⟨Z1323,Z5071,Z1323,Z1323⟩,⟨(R Z2055 u56 56),Z6378,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u113 Z2939 113),Z7492,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4624 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5540,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2247,Z6586,Z2247,Z2247⟩,⟨Z3066,Z7705,Z3066,Z3066⟩⟩,⟨⟨(R u80 Z758 80),Z4865,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5852,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2496 49),Z6811,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3774,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1128,(R (R Z4999 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1864,Z6154,Z1864,Z1864⟩,⟨(R Z2755 u56 56),Z7093,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z297,(R (R Z4114 u12 12) u76 76),Z297,Z297⟩,⟨Z1352,Z5211,Z1352,Z1352⟩,⟨(R u109 Z2128 109),Z6420,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2984,Z7522,Z2984,Z2984⟩⟩,⟨⟨Z495,(R (R Z4737 u12 12) u76 76),Z495,Z495⟩,⟨(R u93 Z1496 93),Z5608,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2279,Z6624,Z2279,Z2279⟩,⟨(R u128 Z3089 128),Z7735,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u80 Z827 80),(R (R Z4908 u12 12) u76 76),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1753,Z5978,Z1753,Z1753⟩,⟨(R u113 Z2518 113),Z6849,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3568,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z936,(R (R Z4931 u12 12) u76 76),Z936,Z936⟩,⟨(R Z1813 u103 103),Z6022,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2555 113),Z6950,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3855,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1192,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1192,Z1192⟩,⟨Z1960,Z6244,Z1960,Z1960⟩,⟨Z2801,Z7205,Z2801,Z2801⟩⟩,⟨⟨(R Z348 u103 103),Z4316,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1400,Z5434,Z1400,Z1400⟩,⟨(R Z2187 u110 110),Z6514,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3018,Z7546,Z3018,Z3018⟩⟩,⟨⟨Z551,Z4802,Z551,Z551⟩,⟨Z1552,Z5742,Z1552,Z1552⟩,⟨(R u46 (R u45 Z2332 45) 46),Z6680,(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7820,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R u20 Z995 20) 24),(R (R Z4966 u12 12) u76 76),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1830,Z6074,Z1830,Z1830⟩,⟨(R u113 Z2603 113),Z6990,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,(R (R Z3976 u12 12) u76 76),Z247,Z247⟩,⟨(R u24 Z1215 24),(R (R Z5040 u12 12) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2032,Z6288,Z2032,Z2032⟩,⟨(R u128 (R u120 Z2877 120) 128),Z7314,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R Z375 u16 16),Z4414,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u20 Z1418 20),Z5480,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2232,Z6554,Z2232,Z2232⟩,⟨Z3047,Z7612,Z3047,Z3047⟩⟩,⟨⟨Z671,(R Z4841 u103 103),Z671,Z671⟩,⟨(R u93 Z1591 93),Z5786,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6795,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,(R u128 Z3313 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,(R (R Z4985 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1852,Z6128,Z1852,Z1852⟩,⟨(R u120 Z2671 120),Z7061,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z285,(R (R Z4078 u12 12) u76 76),Z285,Z285⟩,⟨Z1333,Z5097,Z1333,Z1333⟩,⟨Z2069,Z6386,Z2069,Z2069⟩,⟨Z2952,Z7496,Z2952,Z2952⟩⟩,⟨⟨(R u65 Z441 65),(R Z4648 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1484 93),Z5545,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2254,Z6596,Z2254,Z2254⟩,⟨(R Z3073 u64 64),Z7710,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4877 u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5866,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z6830,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3797,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,(R (R Z5003 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1868,Z6170,Z1868,Z1868⟩,⟨(R u120 Z2764 120),Z7119,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z308,Z4134,Z308,Z308⟩,⟨Z1356,Z5225,Z1356,Z1356⟩,⟨Z2151,Z6428,Z2151,Z2151⟩,⟨Z2989,Z7527,Z2989,Z2989⟩⟩,⟨⟨Z505,(R (R Z4741 u12 12) u76 76),Z505,Z505⟩,⟨Z1500,Z5645,Z1500,Z1500⟩,⟨(R Z2291 u76 76),Z6636,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3093,Z7748,Z3093,Z3093⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4912 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1760,Z5990,Z1760,Z1760⟩,⟨Z2522,Z6857,Z2522,Z2522⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z981,(R (R Z4936 u12 12) u76 76),Z981,Z981⟩,⟨Z1818,Z6046,Z1818,Z1818⟩,⟨Z2575,Z6955,Z2575,Z2575⟩⟩,⟨⟨(R Z189 u76 76),Z3863,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1197 u88 88),(R (R Z5026 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1971 u110 110),Z6258,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 Z2817 120),Z7211,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4336,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1405,Z5459,Z1405,Z1405⟩,⟨Z2198,Z6524,Z2198,Z2198⟩,⟨Z3031,Z7553,Z3031,Z3031⟩⟩,⟨⟨Z557,Z4815,Z557,Z557⟩,⟨(R u29 Z1556 29),Z5752,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u46 (R u45 Z2337 45) 46),Z6696,(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨(R u128 (R u120 Z3292 120) 128),Z7835,(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨(R u20 Z999 20),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1834,Z6082,Z1834,Z1834⟩,⟨(R u113 Z2613 113),Z7017,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z263,Z4016,Z263,Z263⟩,⟨(R u93 Z1281 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2039,Z6360,Z2039,Z2039⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7350,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z386,(R Z4560 u103 103),Z386,Z386⟩,⟨Z1426,Z5518,Z1426,Z1426⟩,⟨Z2238,Z6570,Z2238,Z2238⟩,⟨Z3051,Z7689,Z3051,Z3051⟩⟩,⟨⟨Z714,Z4848,Z714,Z714⟩,⟨(R u93 Z1595 93),Z5816,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u80 Z2479 80),Z6799,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1856,Z6136,Z1856,Z1856⟩,⟨(R u113 Z2713 113),Z7085,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z289,(R (R Z4084 u12 12) u76 76),Z289,Z289⟩,⟨Z1341,Z5142,Z1341,Z1341⟩,⟨(R u120 Z2075 120),Z6396,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2965,Z7512,Z2965,Z2965⟩⟩,⟨⟨Z459,Z4706,Z459,Z459⟩,⟨(R u93 Z1488 93),Z5557,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2264 u12 12),Z6608,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3080,Z7716,Z3080,Z3080⟩⟩,⟨⟨(R u80 Z813 80),Z4887,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1733,Z5958,Z1733,Z1733⟩,⟨(R u113 Z2509 113),Z6835,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1145 u88 88),(R (R Z5007 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1906 109),Z6192,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2771 120),Z7124,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z320,Z4164,Z320,Z320⟩,⟨Z1360,Z5265,Z1360,Z1360⟩,⟨Z2165,Z6436,Z2165,Z2165⟩,⟨Z2993,Z7532,Z2993,Z2993⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4745 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1504 29),Z5693,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2318 109),Z6648,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 Z3097 128),Z7769,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4916 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,Z5998,Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6876,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z985 u84 84),(R (R Z4957 u12 12) u76 76),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1822,Z6058,Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z6982,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3875,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R Z1976 u110 110),Z6270,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2831,Z7245,Z2831,Z2831⟩⟩,⟨⟨Z357,Z4378,Z357,Z357⟩,⟨Z1409,Z5466,Z1409,Z1409⟩,⟨Z2218,Z6538,Z2218,Z2218⟩,⟨Z3037,Z7562,Z3037,Z3037⟩⟩,⟨⟨(R Z561 u76 76),Z4820,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1566 29),(R Z5761 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2411 109),Z6723,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1003 20),(R (R Z4976 u12 12) u76 76),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1838,Z6092,Z1838,Z1838⟩,⟨(R u113 Z2617 113),Z7027,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z270,(R (R Z4052 u12 12) u76 76),Z270,Z270⟩,⟨(R u93 Z1293 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2051 u56 56),Z6368,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u113 Z2927 113),Z7375,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z394 80),Z4596,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1443,Z5529,Z1443,Z1443⟩,⟨Z2242,Z6578,Z2242,Z2242⟩,⟨Z3056,Z7699,Z3056,Z3056⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z4859,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u128 Z1639 128),Z5841,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u49 Z2491 49),Z6807,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1107 24),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1860,Z6146,Z1860,Z1860⟩,⟨(R u113 Z2726 113),Z7089,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z293,(R (R Z4099 u12 12) u76 76),Z293,Z293⟩,⟨Z1347,Z5163,Z1347,Z1347⟩,⟨(R u109 Z2115 109),Z6412,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2976,Z7516,Z2976,Z2976⟩⟩,⟨⟨(R Z481 u12 12),Z4732,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1492 93),Z5569,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2270,Z6616,Z2270,Z2270⟩,⟨(R u128 Z3085 128),Z7727,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u80 Z823 80),Z4902,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1737,Z5966,Z1737,Z1737⟩,⟨(R u113 Z2513 113),Z6840,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1154 24),(R (R Z5012 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1936,Z6208,Z1936,Z1936⟩,⟨(R u120 Z2775 120),Z7141,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z324,Z4186,Z324,Z324⟩,⟨Z1380,Z5301,Z1380,Z1380⟩,⟨Z2172,Z6494,Z2172,Z2172⟩,⟨Z2997,Z7536,Z2997,Z2997⟩⟩,⟨⟨Z524,(R (R Z4750 u12 12) u76 76),Z524,Z524⟩,⟨(R u93 Z1527 93),Z5718,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),Z6660,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7778,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z926,(R (R Z4922 u12 12) u76 76),Z926,Z926⟩,⟨Z1788,Z6006,Z1788,Z1788⟩,⟨(R u49 Z2530 49),Z6894,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z932 u84 84),(R (R Z4928 u12 12) u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1801,Z6016,Z1801,Z1801⟩,⟨(R u113 Z2552 113),Z6946,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z141,Z3848,Z141,Z141⟩,⟨Z1187,(R (R Z5018 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1954,Z6224,Z1954,Z1954⟩,⟨Z2780,Z7156,Z2780,Z2780⟩⟩,⟨⟨Z340,Z4236,Z340,Z340⟩,⟨Z1394,(R Z5423 u103 103),Z1394,Z1394⟩,⟨(R Z2183 u110 110),Z6508,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3006,Z7542,Z3006,Z3006⟩⟩,⟨⟨(R Z537 u12 12),Z4779,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1534 93),Z5736,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6674,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u128 Z3195 128),Z7801,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z992 20),(R (R Z4963 u12 12) u76 76),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1827,Z6068,Z1827,Z1827⟩,⟨(R u49 Z2590 49),Z6987,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1209 24),(R (R Z5036 u12 12) u76 76),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R (R Z1999 u37 37) u47 47),Z6280,(R (R Z1999 u37 37) u47 47),(R (R Z1999 u37 37) u47 47)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7311,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z366,(R Z4392 u103 103),Z366,Z366⟩,⟨Z1414,Z5476,Z1414,Z1414⟩,⟨Z2225,Z6548,Z2225,Z2225⟩,⟨Z3044,Z7598,Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4835,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),Z5772,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2433 u103 103),Z6741,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R (R Z4981 u12 12) u76 76),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1849,Z6116,Z1849,Z1849⟩,⟨(R u120 Z2660 120),Z7054,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z282,(R (R Z4068 u12 12) u76 76),Z282,Z282⟩,⟨Z1327,Z5093,Z1327,Z1327⟩,⟨(R Z2056 u56 56),Z6380,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2942,Z7493,Z2942,Z2942⟩⟩,⟨⟨(R u1 Z420 1),(R Z4628 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5541,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2248,Z6588,Z2248,Z2248⟩,⟨Z3067,Z7706,Z3067,Z3067⟩⟩,⟨⟨(R u80 Z759 80),(R Z4868 u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5854,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2498 49),Z6812,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1131,(R (R Z5000 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1865,Z6156,Z1865,Z1865⟩,⟨(R Z2757 u56 56),Z7096,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z298,(R (R Z4116 u12 12) u76 76),Z298,Z298⟩,⟨Z1353,Z5216,Z1353,Z1353⟩,⟨Z2133,Z6422,Z2133,Z2133⟩,⟨Z2986,Z7523,Z2986,Z2986⟩⟩,⟨⟨Z502,(R (R Z4738 u12 12) u76 76),Z502,Z502⟩,⟨(R u93 Z1497 93),Z5610,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2282,Z6630,Z2282,Z2282⟩,⟨(R u128 Z3090 128),Z7741,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4909 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1755,Z5980,Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6850,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z962,(R (R Z4932 u12 12) u76 76),Z962,Z962⟩,⟨(R Z1814 u103 103),Z6024,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),Z6951,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z174,Z3856,Z174,Z174⟩,⟨Z1193,(R (R Z5022 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1962,Z6252,Z1962,Z1962⟩,⟨Z2803,Z7206,Z2803,Z2803⟩⟩,⟨⟨(R Z349 u103 103),Z4318,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1401,Z5454,Z1401,Z1401⟩,⟨(R Z2188 u110 110),Z6516,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3023,Z7547,Z3023,Z3023⟩⟩,⟨⟨Z554,Z4803,Z554,Z554⟩,⟨Z1553,Z5745,Z1553,Z1553⟩,⟨(R u46 (R u45 Z2333 45) 46),Z6682,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7821,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R u20 Z996 20) 24),(R (R Z4968 u12 12) u76 76),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1831,Z6076,Z1831,Z1831⟩,⟨(R u113 Z2604 113),Z7004,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z255,Z3992,Z255,Z255⟩,⟨(R u24 (R u20 Z1218 20) 24),(R (R Z5041 u12 12) u76 76),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z2034,Z6350,Z2034,Z2034⟩,⟨(R u120 Z2878 120),Z7317,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z380,Z4436,Z380,Z380⟩,⟨Z1420,(R Z5482 u103 103),Z1420,Z1420⟩,⟨Z2235,Z6556,Z2235,Z2235⟩,⟨Z3048,Z7614,Z3048,Z3048⟩⟩,⟨⟨(R u46 Z689 46),Z4843,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u93 Z1592 93),Z5799,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2468 80),Z6796,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3730,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1853,Z6130,Z1853,Z1853⟩,⟨(R Z2678 u84 84),Z7066,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z286,(R (R Z4080 u12 12) u76 76),Z286,Z286⟩,⟨Z1335,(R Z5107 u103 103),Z1335,Z1335⟩,⟨(R u120 Z2070 120),Z6388,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2958,Z7497,Z2958,Z2958⟩⟩,⟨⟨(R u65 Z446 65),Z4664,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1485 93),Z5550,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2256,Z6602,Z2256,Z2256⟩,⟨(R Z3075 u64 64),Z7712,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4880 u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5867,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z6831,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z5004 u12 12) u76 76) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1869,Z6180,Z1869,Z1869⟩,⟨Z2768,Z7120,Z2768,Z2768⟩⟩,⟨⟨Z309,Z4152,Z309,Z309⟩,⟨Z1357,(R Z5227 u103 103),Z1357,Z1357⟩,⟨Z2152,Z6430,Z2152,Z2152⟩,⟨Z2990,Z7528,Z2990,Z2990⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4742 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1501 29),Z5657,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2292 u76 76),Z6640,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3094,Z7751,Z3094,Z3094⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1761,Z5992,Z1761,Z1761⟩,⟨(R u49 Z2523 49),Z6863,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z982,(R (R Z4953 u12 12) u76 76),Z982,Z982⟩,⟨Z1819,Z6048,Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z6957,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3866,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1198 u88 88),(R (R Z5027 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1972 u110 110),Z6260,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u120 Z2820 120),Z7239,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z353,(R Z4338 u103 103),Z353,Z353⟩,⟨Z1406,Z5462,Z1406,Z1406⟩,⟨Z2199,Z6528,Z2199,Z2199⟩,⟨Z3033,Z7555,Z3033,Z3033⟩⟩,⟨⟨Z558,Z4816,Z558,Z558⟩,⟨(R u29 Z1557 29),(R Z5753 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u46 (R u45 Z2338 45) 46),Z6704,(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨(R u128 Z3293 128),Z7840,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 (R u20 Z1000 20) 24),(R (R Z4972 u12 12) u76 76),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1835,Z6084,Z1835,Z1835⟩,⟨(R u113 Z2614 113),Z7020,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z267,(R Z4017 u103 103),Z267,Z267⟩,⟨(R u93 Z1286 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,Z6362,Z2041,Z2041⟩,⟨Z2893,Z7351,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z388 80),Z4584,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u20 Z1428 20),Z5521,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2239,Z6572,Z2239,Z2239⟩,⟨Z3052,Z7695,Z3052,Z3052⟩⟩,⟨⟨(R Z722 u110 110),(R Z4851 u103 103),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1604,(R Z5817 u103 103),Z1604,Z1604⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6800,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1857,Z6138,Z1857,Z1857⟩,⟨(R u113 Z2714 113),Z7086,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z290,(R (R Z4088 u12 12) u76 76),Z290,Z290⟩,⟨Z1342,Z5146,Z1342,Z1342⟩,⟨(R u120 Z2076 120),Z6406,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2967,Z7513,Z2967,Z2967⟩⟩,⟨⟨Z465,Z4708,Z465,Z465⟩,⟨(R u93 Z1489 93),(R Z5559 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2266 u12 12),Z6610,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3081,Z7720,Z3081,Z3081⟩⟩,⟨⟨(R u80 Z817 80),Z4895,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1734,Z5960,Z1734,Z1734⟩,⟨(R u113 Z2510 113),Z6836,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,(R (R Z5009 u12 12) u76 76),Z1146,Z1146⟩,⟨(R u109 Z1917 109),Z6196,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2772 120),Z7125,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z321,Z4168,Z321,Z321⟩,⟨Z1368,(R Z5287 u103 103),Z1368,Z1368⟩,⟨Z2166,Z6440,Z2166,Z2166⟩,⟨Z2994,Z7533,Z2994,Z2994⟩⟩,⟨⟨Z510,(R (R Z4746 u12 12) u76 76),Z510,Z510⟩,⟨(R u29 Z1507 29),Z5699,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),Z6654,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3098,Z7770,Z3098,Z3098⟩⟩,⟨⟨Z883,(R (R Z4918 u12 12) u76 76),Z883,Z883⟩,⟨Z1770,Z6000,Z1770,Z1770⟩,⟨(R u49 Z2527 49),Z6887,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z986 u84 84),(R (R (R Z4958 u12 12) u76 76) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1823,Z6060,Z1823,Z1823⟩,⟨(R u49 Z2586 49),Z6983,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1203 24),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1983,Z6272,Z1983,Z1983⟩,⟨(R Z2839 u103 103),Z7285,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u24 Z359 24),Z4382,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1410,Z5470,Z1410,Z1410⟩,⟨Z2219,Z6540,Z2219,Z2219⟩,⟨Z3038,Z7580,Z3038,Z3038⟩⟩,⟨⟨(R Z562 u76 76),Z4821,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1567 29),(R Z5762 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),Z6724,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1004 20),(R (R Z4977 u12 12) u76 76),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1845,Z6096,Z1845,Z1845⟩,⟨Z2626,Z7029,Z2626,Z2626⟩⟩,⟨⟨Z275,(R (R Z4054 u12 12) u76 76),Z275,Z275⟩,⟨(R u93 Z1299 93),(R (R Z5054 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2052,Z6370,Z2052,Z2052⟩,⟨(R u113 Z2928 113),Z7390,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z397 80),Z4600,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1452,Z5531,Z1452,Z1452⟩,⟨Z2243,Z6580,Z2243,Z2243⟩,⟨Z3060,Z7701,Z3060,Z3060⟩⟩,⟨⟨(R u80 Z755 80),(R Z4860 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5844,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2492 49),Z6808,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1108 24),(R (R Z4995 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1861,Z6148,Z1861,Z1861⟩,⟨Z2731,Z7090,Z2731,Z2731⟩⟩,⟨⟨Z294,(R (R Z4104 u12 12) u76 76),Z294,Z294⟩,⟨Z1348,(R Z5170 u103 103),Z1348,Z1348⟩,⟨(R u109 Z2116 109),Z6414,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2978,Z7517,Z2978,Z2978⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4733 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1493 93),Z5601,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2271,Z6618,Z2271,Z2271⟩,⟨Z3086,Z7730,Z3086,Z3086⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R Z4904 u12 12) u76 76),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨Z1749,Z5968,Z1749,Z1749⟩,⟨(R u113 Z2514 113),Z6841,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3824,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1155 24),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1937,Z6210,Z1937,Z1937⟩,⟨(R u120 Z2776 120),Z7143,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z325,Z4188,Z325,Z325⟩,⟨Z1382,Z5312,Z1382,Z1382⟩,⟨Z2176,Z6496,Z2176,Z2176⟩,⟨Z2998,Z7537,Z2998,Z2998⟩⟩,⟨⟨Z528,Z4754,Z528,Z528⟩,⟨(R u93 Z1528 93),(R Z5725 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2323 109),Z6662,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7780,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z927,(R (R Z4923 u12 12) u76 76),Z927,Z927⟩,⟨Z1789,Z6008,Z1789,Z1789⟩,⟨(R u49 Z2532 49),Z6906,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z933 u84 84),(R (R (R Z4929 u12 12) u76 76) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1811,Z6018,Z1811,Z1811⟩,⟨(R u113 Z2553 113),Z6948,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u20 Z147 20),Z3850,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1190,(R (R Z5019 u12 12) u76 76),Z1190,Z1190⟩,⟨Z1956,Z6238,Z1956,Z1956⟩,⟨Z2785,Z7165,Z2785,Z2785⟩⟩,⟨⟨Z343,Z4248,Z343,Z343⟩,⟨Z1395,Z5425,Z1395,Z1395⟩,⟨(R Z2184 u110 110),Z6510,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3009,Z7543,Z3009,Z3009⟩⟩,⟨⟨Z538,Z4782,Z538,Z538⟩,⟨(R u93 Z1535 93),Z5737,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u46 (R u45 Z2330 45) 46),Z6676,(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨(R Z3209 u110 110),Z7805,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z993 20),(R (R Z4964 u12 12) u76 76),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1828,Z6070,Z1828,Z1828⟩,⟨(R u49 Z2591 49),Z6988,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3946,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R (R Z5037 u12 12) u76 76),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R (R Z2001 u37 37) u47 47),Z6282,(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,⟨(R u120 Z2872 120),Z7312,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u24 Z369 24),Z4395,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u20 Z1415 20),Z5478,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2229,Z6550,Z2229,Z2229⟩,⟨Z3045,Z7605,Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4836,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),Z5776,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,Z6768,Z2435,Z2435⟩,(R u128 (R u120 Z3308 120) 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3725,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1009 20),(R (R Z4982 u12 12) u76 76),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1850,Z6118,Z1850,Z1850⟩,⟨(R u120 Z2665 120),Z7057,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z283,(R (R Z4070 u12 12) u76 76),Z283,Z283⟩,⟨Z1329,Z5095,Z1329,Z1329⟩,⟨Z2067,Z6382,Z2067,Z2067⟩,⟨Z2946,Z7494,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),(R Z4640 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5543 u103 103),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2250,Z6592,Z2250,Z2250⟩,⟨Z3068,Z7708,Z3068,Z3068⟩⟩,⟨⟨Z776,Z4870,Z776,Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5856,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2499 49),Z6815,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1138,(R (R Z5001 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1866,Z6160,Z1866,Z1866⟩,⟨(R u120 Z2762 120),Z7100,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z299,(R (R Z4120 u12 12) u76 76),Z299,Z299⟩,⟨Z1354,Z5217,Z1354,Z1354⟩,⟨Z2136,Z6424,Z2136,Z2136⟩,⟨Z2987,Z7524,Z2987,Z2987⟩⟩,⟨⟨Z503,(R (R Z4739 u12 12) u76 76),Z503,Z503⟩,⟨(R u93 Z1498 93),Z5633,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2285,Z6632,Z2285,Z2285⟩,⟨(R u128 Z3091 128),Z7742,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R (R Z4910 u12 12) u76 76),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨Z1756,Z5986,Z1756,Z1756⟩,⟨(R u113 Z2520 113),Z6854,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z979,(R (R Z4934 u12 12) u76 76),Z979,Z979⟩,⟨Z1815,Z6030,Z1815,Z1815⟩,⟨(R u113 Z2557 113),Z6952,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z180,Z3860,Z180,Z180⟩,⟨(R Z1195 u88 88),(R (R Z5023 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1963,Z6254,Z1963,Z1963⟩,⟨Z2807,Z7207,Z2807,Z2807⟩⟩,⟨⟨(R Z350 u103 103),Z4333,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1403,Z5455,Z1403,Z1403⟩,⟨Z2189,Z6518,Z2189,Z2189⟩,⟨Z3028,Z7548,Z3028,Z3028⟩⟩,⟨⟨Z555,Z4804,Z555,Z555⟩,⟨(R u29 Z1554 29),Z5750,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u46 (R u45 Z2335 45) 46),Z6684,(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,⟨(R u128 Z3242 128),Z7825,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z997 20),(R (R Z4969 u12 12) u76 76),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1832,Z6078,Z1832,Z1832⟩,⟨(R u113 Z2605 113),Z7009,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z256,Z3994,Z256,Z256⟩,⟨(R (R u24 Z1225 24) u56 56),(R (R Z5042 u12 12) u76 76),(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,⟨Z2035,Z6352,Z2035,Z2035⟩,⟨(R u128 (R u120 Z2880 120) 128),Z7344,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R u80 Z381 80),Z4553,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u20 Z1422 20),Z5498,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2236,Z6560,Z2236,Z2236⟩,⟨Z3049,Z7625,Z3049,Z3049⟩⟩,⟨⟨(R u80 Z708 80),Z4844,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1593 93),Z5800,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6797,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3732,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R (R Z4988 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z6132,Z1854,Z1854⟩,⟨(R u49 Z2682 49),Z7082,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z287,(R (R Z4081 u12 12) u76 76),Z287,Z287⟩,⟨Z1336,Z5109,Z1336,Z1336⟩,⟨(R u120 Z2072 120),Z6392,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2959,Z7498,Z2959,Z2959⟩⟩,⟨⟨(R u65 Z447 65),Z4668,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1486 93),(R Z5551 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2259,Z6604,Z2259,Z2259⟩,⟨(R Z3078 u64 64),Z7714,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u80 Z811 80),(R Z4881 u103 103),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5954,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6832,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1143 u88 88),(R (R Z5005 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1870,Z6182,Z1870,Z1870⟩,⟨Z2769,Z7121,Z2769,Z2769⟩⟩,⟨⟨Z310,Z4156,Z310,Z310⟩,⟨Z1358,Z5256,Z1358,Z1358⟩,⟨Z2156,Z6432,Z2156,Z2156⟩,⟨Z2991,Z7529,Z2991,Z2991⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4743 u12 12) u76 76) u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1502 29),Z5660,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2293 u76 76),Z6644,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u128 Z3095 128),Z7756,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4914 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1762,Z5994,Z1762,Z1762⟩,⟨(R u49 Z2524 49),Z6864,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z983 u84 84),(R (R Z4955 u12 12) u76 76),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1820,Z6050,Z1820,Z1820⟩,⟨(R u49 Z2577 49),Z6960,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3868,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1199 u88 88),(R (R Z5028 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1974 u110 110),Z6264,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u120 Z2822 120),Z7240,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z354,(R Z4340 u103 103),Z354,Z354⟩,⟨Z1407,Z5464,Z1407,Z1407⟩,⟨Z2209,Z6534,Z2209,Z2209⟩,⟨Z3034,Z7557,Z3034,Z3034⟩⟩,⟨⟨(R Z559 u76 76),Z4817,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1564 29),Z5754,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u46 (R u45 Z2339 45) 46),Z6713,(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨(R u128 (R u120 Z3295 120) 128),Z7844,(R u128 (R u120 Z3295 120) 128),(R u128 (R u120 Z3295 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R (R Z4973 u12 12) u76 76),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1836,Z6086,Z1836,Z1836⟩,⟨(R u113 Z2615 113),Z7024,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z268,Z4044,Z268,Z268⟩,⟨(R u93 Z1287 93),(R (R Z5048 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2045,Z6364,Z2045,Z2045⟩,⟨(R u49 Z2895 49),Z7362,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z390 80),(R Z4590 u103 103),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u20 Z1431 20),(R Z5524 u103 103),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨Z2240,Z6574,Z2240,Z2240⟩,⟨Z3054,Z7697,Z3054,Z3054⟩⟩,⟨⟨Z724,Z4854,Z724,Z724⟩,⟨Z1606,(R Z5825 u103 103),Z1606,Z1606⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6802,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3323⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,⟨Z1091,(R (R Z4992 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1858,Z6140,Z1858,Z1858⟩,⟨(R u113 Z2719 113),Z7087,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z291,(R (R (R Z4092 u12 12) u76 76) u103 103),Z291,Z291⟩,⟨Z1343,Z5148,Z1343,Z1343⟩,⟨(R Z2078 u103 103),Z6408,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2970,Z7514,Z2970,Z2970⟩⟩,⟨⟨Z466,Z4724,Z466,Z466⟩,⟨(R u93 Z1490 93),(R Z5560 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2267 u12 12),Z6612,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u128 Z3083 128),Z7721,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u80 Z818 80),Z4897,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1735,Z5962,Z1735,Z1735⟩,⟨(R u113 Z2511 113),Z6837,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3818,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1147 u88 88),(R (R Z5010 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1920 u103 103),Z6202,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2773 120),Z7126,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z322,Z4180,Z322,Z322⟩,⟨Z1369,(R Z5290 u103 103),Z1369,Z1369⟩,⟨Z2170,Z6442,Z2170,Z2170⟩,⟨Z2995,Z7534,Z2995,Z2995⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4748 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1508 29),Z5701,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2320 109),Z6656,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3102,Z7774,Z3102,Z3102⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4919 u12 12) u76 76),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1786,Z6002,Z1786,Z1786⟩,⟨(R u49 Z2528 49),Z6890,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,(R (R Z4959 u12 12) u76 76),Z988,Z988⟩,⟨Z1824,Z6062,Z1824,Z1824⟩,⟨(R u49 Z2587 49),Z6984,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1204 24),(R (R (R Z5033 u12 12) u76 76) u103 103),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1984,Z6274,Z1984,Z1984⟩,⟨(R u120 Z2867 120),Z7307,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z360,Z4386,Z360,Z360⟩,⟨Z1411,(R Z5473 u103 103),Z1411,Z1411⟩,⟨Z2222,Z6542,Z2222,Z2222⟩,⟨Z3041,Z7582,Z3041,Z3041⟩⟩,⟨⟨(R Z563 u76 76),Z4824,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1568 29),(R Z5766 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2420 109),Z6735,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3692,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1005 20),(R (R Z4978 u12 12) u76 76),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1846,Z6106,Z1846,Z1846⟩,⟨Z2628,Z7034,Z2628,Z2628⟩⟩,⟨⟨Z276,(R (R Z4056 u12 12) u76 76),Z276,Z276⟩,⟨Z1304,(R (R Z5055 u12 12) u76 76),Z1304,Z1304⟩,⟨(R Z2053 u56 56),Z6372,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u113 Z2933 113),Z7490,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4612,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5537,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2244,Z6582,Z2244,Z2244⟩,⟨Z3061,Z7702,Z3061,Z3061⟩⟩,⟨⟨(R u80 Z756 80),Z4862,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u80 Z1644 80),Z5845,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2494 49),Z6809,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1111 24),(R (R Z4996 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1862,Z6150,Z1862,Z1862⟩,⟨Z2734,Z7091,Z2734,Z2734⟩⟩,⟨⟨Z295,(R (R Z4110 u12 12) u76 76),Z295,Z295⟩,⟨Z1349,Z5176,Z1349,Z1349⟩,⟨(R u109 Z2121 109),Z6416,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,Z7518,Z2979,Z2979⟩⟩,⟨⟨Z491,(R (R Z4734 u12 12) u76 76),Z491,Z491⟩,⟨(R u93 Z1494 93),Z5605,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2273,Z6620,Z2273,Z2273⟩,⟨Z3087,Z7733,Z3087,Z3087⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z4906 u12 12) u76 76),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨Z1750,Z5974,Z1750,Z1750⟩,⟨(R u113 Z2515 113),Z6842,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3825,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1158 24),(R (R Z5014 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1940,Z6212,Z1940,Z1940⟩,⟨Z2777,Z7145,Z2777,Z2777⟩⟩,⟨⟨Z329,Z4194,Z329,Z329⟩,⟨Z1388,Z5420,Z1388,Z1388⟩,⟨Z2177,Z6500,Z2177,Z2177⟩,⟨Z2999,Z7539,Z2999,Z2999⟩⟩,⟨⟨Z531,(R Z4760 u103 103),Z531,Z531⟩,⟨(R u93 Z1531 93),(R Z5729 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2324 109),Z6664,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7789,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z929,(R (R Z4924 u12 12) u76 76),Z929,Z929⟩,⟨Z1791,Z6010,Z1791,Z1791⟩,⟨(R u113 Z2549 113),Z6918,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z934,(R (R Z4930 u12 12) u76 76),Z934,Z934⟩,⟨(R Z1812 u103 103),Z6020,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2554 113),Z6949,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u20 Z160 20),Z3854,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1191,(R (R Z5020 u12 12) u76 76),Z1191,Z1191⟩,⟨Z1957,Z6242,Z1957,Z1957⟩,⟨Z2787,Z7202,Z2787,Z2787⟩⟩,⟨⟨Z347,Z4314,Z347,Z347⟩,⟨Z1396,Z5426,Z1396,Z1396⟩,⟨(R Z2185 u110 110),Z6512,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3011,Z7544,Z3011,Z3011⟩⟩,⟨⟨Z550,Z4799,Z550,Z550⟩,⟨(R u93 Z1536 93),Z5740,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u46 (R u45 Z2331 45) 46),Z6678,(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨Z3211,Z7810,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 (R u20 Z994 20) 24),(R (R Z4965 u12 12) u76 76),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1829,Z6072,Z1829,Z1829⟩,⟨(R u113 Z2602 113),Z6989,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,(R (R Z3974 u12 12) u76 76),Z244,Z244⟩,⟨(R u24 (R u20 Z1213 20) 24),(R (R Z5039 u12 12) u76 76),(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z2030,Z6284,Z2030,Z2030⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7313,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R u24 Z372 24),Z4396,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1417,Z5479,Z1417,Z1417⟩,⟨Z2230,Z6552,Z2230,Z2230⟩,⟨Z3046,Z7606,Z3046,Z3046⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4840,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z5780,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u46 Z2446 46),Z6793,(R u46 Z2446 46),(R u46 Z2446 46)⟩,(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3726,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1013 20),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1851,Z6120,Z1851,Z1851⟩,⟨(R u120 Z2666 120),Z7059,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z284,(R (R Z4076 u12 12) u76 76),Z284,Z284⟩,⟨Z1331,Z5096,Z1331,Z1331⟩,⟨(R u120 Z2068 120),Z6384,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2947,Z7495,Z2947,Z2947⟩⟩,⟨⟨(R u65 Z440 65),(R Z4644 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5544,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2253,Z6594,Z2253,Z2253⟩,⟨Z3072,Z7709,Z3072,Z3072⟩⟩,⟨⟨(R u80 Z805 80),Z4874,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5862,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2503 49),Z6829,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3795,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1139,(R (R Z5002 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1867,Z6164,Z1867,Z1867⟩,⟨(R u120 Z2763 120),Z7118,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z300,Z4132,Z300,Z300⟩,⟨Z1355,Z5224,Z1355,Z1355⟩,⟨Z2150,Z6426,Z2150,Z2150⟩,⟨Z2988,Z7525,Z2988,Z2988⟩⟩,⟨⟨Z504,(R (R Z4740 u12 12) u76 76),Z504,Z504⟩,⟨(R u93 Z1499 93),Z5644,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2290 u76 76),Z6634,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3092,Z7745,Z3092,Z3092⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4911 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1759,Z5988,Z1759,Z1759⟩,⟨(R u113 Z2521 113),Z6856,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z980,(R (R Z4935 u12 12) u76 76),Z980,Z980⟩,⟨(R Z1817 u103 103),Z6036,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),Z6953,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3861,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1196 u88 88),(R (R Z5024 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1969,Z6256,Z1969,Z1969⟩,⟨(R Z2810 u56 56),Z7209,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z351 u103 103),Z4334,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1404,Z5458,Z1404,Z1404⟩,⟨Z2197,Z6520,Z2197,Z2197⟩,⟨Z3029,Z7550,Z3029,Z3029⟩⟩,⟨⟨Z556,(R Z4805 u103 103),Z556,Z556⟩,⟨(R u29 Z1555 29),Z5751,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u46 (R u45 Z2336 45) 46),Z6692,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨Z3263,Z7830,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z998 20),(R (R Z4970 u12 12) u76 76),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1833,Z6080,Z1833,Z1833⟩,⟨(R u113 Z2612 113),Z7011,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z262,Z3996,Z262,Z262⟩,⟨(R u29 Z1255 29),(R (R Z5044 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2037,Z6358,Z2037,Z2037⟩,⟨(R u128 (R u120 Z2883 120) 128),Z7346,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u80 Z384 80),Z4556,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u20 Z1424 20),Z5501,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2237,Z6564,Z2237,Z2237⟩,⟨Z3050,Z7688,Z3050,Z3050⟩⟩,⟨⟨(R u80 Z709 80),Z4846,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1594 93),Z5815,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u128 Z2478 128),Z6798,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R (R Z4989 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1855,Z6134,Z1855,Z1855⟩,⟨(R u113 Z2708 113),Z7084,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z288,(R (R Z4082 u12 12) u76 76),Z288,Z288⟩,⟨Z1337,Z5112,Z1337,Z1337⟩,⟨(R u120 Z2073 120),Z6394,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2962,Z7499,Z2962,Z2962⟩⟩,⟨⟨Z455,Z4688,Z455,Z455⟩,⟨(R u93 Z1487 93),Z5552,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2263,Z6606,Z2263,Z2263⟩,⟨(R u128 Z3079 128),Z7715,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u80 Z812 80),Z4886,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1712,Z5956,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z6833,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1144 u88 88),(R (R Z5006 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1905 109),Z6184,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,Z7122,Z2770,Z2770⟩⟩,⟨⟨Z315,(R Z4160 u103 103),Z315,Z315⟩,⟨Z1359,Z5261,Z1359,Z1359⟩,⟨Z2164,Z6434,Z2164,Z2164⟩,⟨Z2992,Z7531,Z2992,Z2992⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4744 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1503 29),Z5662,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2294 u76 76),Z6646,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u128 Z3096 128),Z7761,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4915 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1763,Z5996,Z1763,Z1763⟩,⟨(R u49 Z2525 49),Z6865,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z984 u84 84),(R (R Z4956 u12 12) u76 76),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1821,Z6052,Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z6964,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3873,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1200,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1200,Z1200⟩,⟨(R Z1975 u110 110),Z6268,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2828,Z7242,Z2828,Z2828⟩⟩,⟨⟨(R u24 Z356 24),Z4352,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1408,(R Z5465 u103 103),Z1408,Z1408⟩,⟨(R (R Z2212 u41 41) u47 47),Z6536,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨Z3035,Z7559,Z3035,Z3035⟩⟩,⟨⟨(R Z560 u76 76),(R Z4818 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1565 29),Z5758,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),Z6720,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 (R u120 Z3298 120) 128),Z7846,(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R (R Z4974 u12 12) u76 76),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1837,Z6088,Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z7025,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z269,(R (R Z4050 u12 12) u76 76),Z269,Z269⟩,⟨(R u93 Z1292 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2048,Z6366,Z2048,Z2048⟩,⟨(R u113 Z2921 113),Z7370,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z392,(R Z4592 u103 103),Z392,Z392⟩,⟨Z1440,Z5526,Z1440,Z1440⟩,⟨Z2241,Z6576,Z2241,Z2241⟩,⟨Z3055,Z7698,Z3055,Z3055⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z4858,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5840,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z6803,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3324⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨Z1095,(R (R Z4993 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1859,Z6144,Z1859,Z1859⟩,⟨(R u113 Z2720 113),Z7088,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z292,(R (R Z4097 u12 12) u76 76),Z292,Z292⟩,⟨Z1345,Z5158,Z1345,Z1345⟩,⟨(R u109 Z2110 109),Z6410,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2975,Z7515,Z2975,Z2975⟩⟩,⟨⟨Z478,Z4730,Z478,Z478⟩,⟨(R u93 Z1491 93),(R Z5563 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2269,Z6614,Z2269,Z2269⟩,⟨(R u128 Z3084 128),Z7725,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u80 Z819 80),Z4901,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1736,Z5964,Z1736,Z1736⟩,⟨(R u113 Z2512 113),Z6839,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3821,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R (R Z5011 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1924,Z6204,Z1924,Z1924⟩,⟨(R u120 Z2774 120),Z7138,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z323,Z4184,Z323,Z323⟩,⟨Z1370,Z5296,Z1370,Z1370⟩,⟨Z2171,Z6444,Z2171,Z2171⟩,⟨Z2996,Z7535,Z2996,Z2996⟩⟩,⟨⟨Z512,(R (R Z4749 u12 12) u76 76),Z512,Z512⟩,⟨(R u29 Z1510 29),(R Z5717 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2321 109),Z6658,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7776,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z908,(R (R Z4920 u12 12) u76 76),Z908,Z908⟩,⟨Z1787,Z6004,Z1787,Z1787⟩,⟨(R u49 Z2529 49),Z6893,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u20 Z990 20) 24),(R (R Z4960 u12 12) u76 76),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1825,Z6064,Z1825,Z1825⟩,⟨(R u49 Z2588 49),Z6985,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1987,Z6276,Z1987,Z1987⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7309,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R u24 Z363 24),Z4388,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1412,Z5474,Z1412,Z1412⟩,⟨Z2223,Z6544,Z2223,Z2223⟩,⟨Z3042,Z7585,Z3042,Z3042⟩⟩,⟨⟨Z564,Z4825,Z564,Z564⟩,⟨(R u29 Z1569 29),Z5768,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2421 109),Z6737,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3694,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R (R Z4979 u12 12) u76 76),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1847,Z6108,Z1847,Z1847⟩,⟨(R Z2649 u56 56),Z7039,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z277,(R (R Z4062 u12 12) u76 76),Z277,Z277⟩,⟨Z1307,(R (R Z5056 u12 12) u76 76),Z1307,Z1307⟩,⟨(R Z2054 u56 56),Z6376,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u113 Z2934 113),Z7491,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z406,Z4616,Z406,Z406⟩,⟨(R Z1462 u76 76),Z5539,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2245,Z6584,Z2245,Z2245⟩,⟨Z3062,Z7703,Z3062,Z3062⟩⟩,⟨⟨(R u80 Z757 80),Z4863,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5851,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2495 49),Z6810,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1127,(R (R Z4997 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1863,Z6152,Z1863,Z1863⟩,⟨Z2742,Z7092,Z2742,Z2742⟩⟩,⟨⟨Z296,(R (R Z4112 u12 12) u76 76),Z296,Z296⟩,⟨Z1350,Z5208,Z1350,Z1350⟩,⟨(R u109 Z2122 109),Z6418,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2982,Z7519,Z2982,Z2982⟩⟩,⟨⟨Z492,(R (R Z4736 u12 12) u76 76),Z492,Z492⟩,⟨(R u93 Z1495 93),Z5606,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2276,Z6622,Z2276,Z2276⟩,⟨Z3088,Z7734,Z3088,Z3088⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4907 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1751,Z5976,Z1751,Z1751⟩,⟨(R u113 Z2516 113),Z6848,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R (R Z5015 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u46 Z1941 46),Z6214,(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨Z2778,Z7146,Z2778,Z2778⟩⟩,⟨⟨Z332,Z4196,Z332,Z332⟩,⟨Z1391,Z5421,Z1391,Z1391⟩,⟨Z2178,Z6502,Z2178,Z2178⟩,⟨Z3002,Z7540,Z3002,Z3002⟩⟩,⟨⟨(R Z534 u12 12),Z4773,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1532 93),Z5732,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2325 109),Z6666,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,Z7797,Z3158,Z3158⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4926 u12 12) u76 76),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1799,Z6012,Z1799,Z1799⟩,⟨(R u113 Z2550 113),Z6921,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3545⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33146 ok33146)
