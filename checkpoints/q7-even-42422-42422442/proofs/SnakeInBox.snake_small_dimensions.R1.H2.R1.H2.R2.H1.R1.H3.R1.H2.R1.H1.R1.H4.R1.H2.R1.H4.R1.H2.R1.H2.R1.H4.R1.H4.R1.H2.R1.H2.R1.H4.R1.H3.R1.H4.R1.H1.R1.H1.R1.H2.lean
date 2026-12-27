import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s31076 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 675621313334919188) (lf 57349)) (node (lf 6936768500368374268044) (lf 1008906378532118582) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679563) (lf 13690830920) (lf 1679563) (lf 1679563)) (node (lf 15638257863) (lf 1130531058946473992) (lf 15638257863) (lf 15638257863))) (node (node (lf 9740205138888510980100) (lf 3391821) (lf 792723699739787300) (lf 9740205138888510980100)) (node (lf 7717953587) (lf 1144037461594194016) (lf 7717953587) (lf 7717953587)) (node (lf 1744981) (lf 9371909854331165917228) (lf 1744981) (lf 1744981)) (node (lf 13503584177088541573222) (lf 1130538758212337712) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12147925139) (lf 3473789) (lf 1107993268392165444) (lf 12147925139)) (node (lf 35737953558581) (lf 1080969471201902608) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564384981) (lf 9298113875234985246772) (lf 14564384981) (lf 14564384981)) (node (lf 13724936101522781798452) (lf 7969633025762309292040) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1843393) (lf 13087703092) (lf 1843393) (lf 1843393)) (node (lf 9371810785588483047582) (lf 7896125284738862252062) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12986944728738600517712) (lf 1144026463994478664) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389566573) (lf 972852292208951304) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1204363) (lf 3260711) (lf 8560181044298291658772) (lf 1204363)) (node (lf 91277957943850287122169894) (lf 1080969471201927232) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827885064449117683724) (lf 123159664394326) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175145191) (lf 1130537656284774412) (lf 16175145191) (lf 16175145191))) (node (node (lf 42334217707533) (lf 3539287) (lf 882796791798988838) (lf 42334217707533)) (node (lf 93091568025198314593337364) (lf 1008893184392282128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 9371765740242601426990) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114718439) (lf 1130538759554515012) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782145171) (lf 13086818320) (lf 8560262136579375169606) (lf 118209782145171)) (node (lf 1564861) (lf 1144037459110920208) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 9298023804341949300790) (lf 1827037) (lf 1827037)) (node (lf 134705544077493) (lf 7231799291609604079624) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 125906229502117) (lf 16912769148) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 9371954882630858309662) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 8855392030659290234956) (lf 1925349) (lf 1925349)) (node (lf 69826975227999) (lf 9003074032256896827400) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 7969786155846221561878) (lf 9463472261)) (node (lf 131404458745999) (lf 138551552344136) (lf 131404458745999) (lf 131404458745999)) (node (lf 13624729743) (lf 7084360466799689891884) (lf 13624729743) (lf 13624729743)) (node (lf 68726792478765) (lf 1130534358286712852) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961448981879765196806) (lf 3309923) (lf 1044931877553176624) (lf 9961448981879765196806)) (node (lf 9002857885867424759956) (lf 17046683664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 8855392014166615818286) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722695729) (lf 138005219033168) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5973155863) (lf 13087522846) (lf 8707908156658962727000) (lf 5973155863)) (node (lf 8389107757) (lf 9297933719155262193694) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 9371954895824997842998) (lf 8389369941) (lf 8389369941)) (node (lf 17114783927) (lf 7969741112153366380552) (lf 17114783927) (lf 17114783927))) (node (node (lf 1035923583015338118) (lf 819750800632234030) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 112161863598126) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 9372026969911710318676) (lf 7047258181) (lf 7047258181)) (node (lf 8389402689) (lf 7969822179145682452492) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 9076680872263355498518) (lf 4764852231)) (node (lf 62125695672337) (lf 1135023662652096579) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418129) (lf 7896071249239915102252) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057823949) (lf 1130531060959739942) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44531361882121) (lf 3228021) (lf 1062950674377605176) (lf 44531361882121)) (node (lf 101717107957927) (lf 918833285130780688) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 7527136372163099492404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507124990128) (lf 6493884492663606050824) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 120958896734348) (lf 1008895937332641822) (lf 120958896734348) (lf 120958896734348)) (node (lf 4228309039) (lf 7896026205547059920926) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 9371864829330008408128) (lf 8523604055) (lf 8523604055)) (node (lf 16443449529) (lf 8707691939896383438856) (lf 16443449529) (lf 16443449529))) (node (node (lf 26941055082509) (lf 819754099167117364) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166964745) (lf 12214403126) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 1130485978969063432) (lf 16443547813) (lf 16443547813)) (node (lf 3293449) (lf 6789194530728616263694) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 90119) (lf 3473695) (lf 738671708118220820) (lf 90119)) (node (lf 8707709974640019669132) (lf 1144014371850010678) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 16107044936) (lf 1663115) (lf 1663115)) (node (lf 16040911015) (lf 1130538755527983112) (lf 16040911015) (lf 16040911015))) (node (node (lf 9195012228) (lf 3539277) (lf 972867685371740196) (lf 9195012228)) (node (lf 12282388627) (lf 1135039060579942512) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 9372026947921477763116) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735787) (lf 1130531062167699512) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295408773) (lf 3506559) (lf 9002983993249698086980) (lf 14295408773)) (node (lf 106115288719541) (lf 123151745351696) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 9371909858729212428340) (lf 778333) (lf 778333)) (node (lf 16980549875) (lf 5534689829625983565832) (lf 16980549875) (lf 16980549875))) (node (node (lf 352291) (lf 589859) (lf 352291) (lf 352291)) (node (lf 12953575609) (lf 9371864810638310735902) (lf 12953575609) (lf 12953575609)) (node (lf 843877) (lf 1144030862041055304) (lf 843877) (lf 843877)) (node (lf 68727329366077) (lf 1098953083654373384) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597587) (lf 3391789) (lf 8707908119275567382548) (lf 1597587)) (node (lf 97318524510351) (lf 1144019866924638272) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871749) (lf 131956428636256) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 1130512367651176462) (lf 7449976939) (lf 7449976939))) (node (node (lf 11610988683) (lf 3440987) (lf 8707908129171172032550) (lf 11610988683)) (node (lf 101716973740181) (lf 11543085072) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 8855301942174068244526) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372026984762366017710) (lf 1130531063107223622) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118209782145159) (lf 116553870237712) (lf 9076843028238220197958) (lf 118209782145159)) (node (lf 1564851) (lf 95668115193886) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 7822338321638029361206) (lf 1827027) (lf 1827027)) (node (lf 65428660084791) (lf 8559964864919107715080) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1026919682161262724) (lf 17047249022) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943860034904130) (lf 95669054717996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 8855401037858544992332) (lf 1925351) (lf 1925351)) (node (lf 1148555360443678910) (lf 639588118269378572) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 7231952421693516349462) (lf 10000375941)) (node (lf 8781505959783715651726) (lf 963882476215304259) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845455) (lf 8855247897879028072492) (lf 16040845455) (lf 16040845455)) (node (lf 68726792429645) (lf 1130512368188047382) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 96217938911367) (lf 3260777) (lf 7305793459875714990136) (lf 96217938911367)) (node (lf 1499191) (lf 1008900880973791248) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 8855401021365870575662) (lf 122610110881991) (lf 122610110881991)) (node (lf 7584161873) (lf 1098997064119549979) (lf 7584161873) (lf 7584161873))) (node (node (lf 5973155849) (lf 810734798842003486) (lf 9003074085033454960744) (lf 5973155849)) (node (lf 16980123837) (lf 8855220868584682405918) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 918839882200711232) (lf 16980386013) (lf 16980386013)) (node (lf 140204310421687) (lf 7231916385199915925512) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3154485291) (lf 954858789453594670) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504384708614) (lf 138550143057966) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693605) (lf 9371954913417183887446) (lf 7315693605) (lf 7315693605)) (node (lf 1729450434148171840) (lf 9076861010750892507148) (lf 1729450434148171840) (lf 1729450434148171840)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 1044917583902015510) (lf 9597689991)) (node (lf 11216124835161333661712) (lf 1080981565829988419) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62128917192721) (lf 9371810775139363586092) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057627309) (lf 1130538757541249062) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10035389090457605750796) (lf 3211639) (lf 9076861034940148318264) (lf 10035389090457605750796)) (node (lf 135802102669479) (lf 1135006070465789968) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 9298023803242437673012) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577896691) (lf 7969624018563054534664) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777399830) (lf 1134996726899245086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341871) (lf 9371765731446508404766) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 9371900858127027437632) (lf 1843423) (lf 1843423)) (node (lf 135256306548920) (lf 7969876220142187741192) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 90671650296583557193433100) (lf 1008905283517022260) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120437257) (lf 123157516910646) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 1130504670667014152) (lf 7449944167) (lf 7449944167)) (node (lf 3162383) (lf 828740402130911246) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 828743700665794580) (lf 1138821)) (node (lf 26941189316623) (lf 918839882200670272) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710789) (lf 123158993305676) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870068535266164902) (lf 1130504670935449612) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 3424597) (lf 1098968476817162276) (lf 1006739467)) (node (lf 1482805) (lf 1144052854756982908) (lf 1482805) (lf 1482805)) (node (lf 102762974708232082422267924) (lf 8264952088618760306734) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175194343) (lf 1130512371275055172) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 1335312) (lf 9076843027138708570180) (lf 1237015)) (node (lf 105565532897460) (lf 954875276826345488) (lf 105565532897460) (lf 105565532897460)) (node (lf 761883) (lf 9372026952319524274228) (lf 761883) (lf 761883)) (node (lf 16980549861) (lf 7305577260705321746440) (lf 16980549861) (lf 16980549861))) (node (node (lf 1400995) (lf 13691805772) (lf 1400995) (lf 1400995)) (node (lf 869299194305118384) (lf 9298113863140357341214) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 827427) (lf 1080987063388209224) (lf 827427) (lf 827427)) (node (lf 1139548161054703836) (lf 8781623031379431981064) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 7969732112650693017622) (lf 1409359877)) (node (lf 131403519221927) (lf 116559171977288) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886822541) (lf 139654083887216) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 675621316220600340) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 3375457) (lf 8707691961886615994416) (lf 112711552835717)) (node (lf 103916265447573) (lf 12885426192) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 1008901980485648430) (lf 1761367) (lf 1761367)) (node (lf 62129856946225) (lf 1130538759688732742) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 963870385950048390) (lf 131952334995472) (lf 1098997064119550032) (lf 963870385950048390)) (node (lf 2056371) (lf 10603790366) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 9298077847537477845046) (lf 2056403) (lf 2056403)) (node (lf 13798732086116386258998) (lf 738665111048454152) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10847144907794593103878) (lf 918841537910636588) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377247941) (lf 123156845821996) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 9371954907919625748556) (lf 1990891) (lf 1990891)) (node (lf 8523849841) (lf 7231799293808627335180) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 8560117995003019984918) (lf 13221666949)) (node (lf 35737416622125) (lf 1080976073842098252) (lf 35737416622125) (lf 35737416622125)) (node (lf 130856783528078) (lf 7527091331768779194412) (lf 130856783528078) (lf 130856783528078)) (node (lf 110016382146554406048989228) (lf 1130538756467507222) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 783713206178758790) (lf 3244397) (lf 9002893914660080746552) (lf 783713206178758790)) (node (lf 31339772698647) (lf 864786790262095888) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 9298239972726016966702) (lf 135804116164807) (lf 135804116164807)) (node (lf 111225344864161882050265136) (lf 1130538761970434152) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1261056277933637640) (lf 878307491057238046) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1548461) (lf 7527082316872943042590) (lf 1548461) (lf 1548461)) (node (lf 1810645) (lf 1080969471201968192) (lf 1810645) (lf 1810645)) (node (lf 9372058511608756486326) (lf 8560081958509419560968) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15772000427) (lf 1008901980485607470) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453701) (lf 12080185396) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 9298240000213807661152) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 6124994650483552600078) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3260743) (lf 8707836062781040951318) (lf 10134610055)) (node (lf 132504104607917) (lf 1144031961552699459) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 7822338316140471222316) (lf 5839167571) (lf 5839167571)) (node (lf 139104127393965) (lf 1130511270421233712) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 3309943) (lf 8707755023276515573828) (lf 12013707411)) (node (lf 135801968320663) (lf 954863182198259728) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 1135006070465953844) (lf 6510288983) (lf 6510288983)) (node (lf 16577880243) (lf 5534662808028219293704) (lf 16577880243) (lf 16577880243))) (node (node (lf 14966579351) (lf 1144001175226966046) (lf 14966579351) (lf 14966579351)) (node (lf 12953575583) (lf 8855301933377975222302) (lf 12953575583) (lf 12953575583)) (node (lf 17114587351) (lf 9371909865326282195008) (lf 17114587351) (lf 17114587351)) (node (lf 2056315) (lf 9002893888271801679880) (lf 2056315) (lf 2056315))) (node (node (lf 130303739125901) (lf 1135006073083625524) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333810761) (lf 12885491776) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986864231) (lf 1130512367248523272) (lf 7986864231) (lf 7986864231)) (node (lf 3440913) (lf 972855590743834638) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 882786896194338836) (lf 1138823)) (node (lf 61026049810471) (lf 963877535526600768) (lf 61026049810471) (lf 61026049810471)) (node (lf 59929625468997) (lf 123159530176596) (lf 59929625468997) (lf 59929625468997)) (node (lf 13282160193960349040712) (lf 1130522263121756172) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624270987) (lf 3359063) (lf 8707908128071660404772) (lf 13624270987)) (node (lf 64325255864357) (lf 819741997224149008) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 7084369475098456277038) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194287) (lf 1130531062973005892) (lf 16175194287) (lf 16175194287))) (node (node (lf 5838921751) (lf 100066497314832) (lf 1062958370958999622) (lf 5838921751)) (node (lf 516139) (lf 1008922871206674448) (lf 516139) (lf 516139)) (node (lf 680011) (lf 7822284278442500816950) (lf 680011) (lf 680011)) (node (lf 16443547829) (lf 8707529810309797806088) (lf 16443547829) (lf 16443547829))) (node (node (lf 10773348923200854310916) (lf 15033983072) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 680003) (lf 9298122870339612098590) (lf 680003) (lf 680003)) (node (lf 876611) (lf 1144046255204073544) (lf 876611) (lf 876611)) (node (lf 9335178535360133824700) (lf 8781695088973470040072) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630618117) (lf 3178801) (lf 8560036930209727168534) (lf 4630618117)) (node (lf 131403384971431) (lf 131948912115779) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472097464460) (lf 7895990184446622285868) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224444023324234301610) (lf 1130512368053829652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 25840603766799) (lf 3514795) (lf 8560172052492199690288) (lf 25840603766799)) (node (lf 103915996881045) (lf 14362001424) (lf 103915996881045) (lf 103915996881045)) (node (lf 65427317907479) (lf 7896125293534955274286) (lf 65427317907479) (lf 65427317907479)) (node (lf 7584210993) (lf 138004279394384) (lf 7584210993) (lf 7584210993))) (node (node (lf 3825393685) (lf 138551552344080) (lf 1108013059601662032) (lf 3825393685)) (node (lf 4362575917) (lf 131951999451166) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 8265105215404137693238) (lf 6510321749) (lf 6510321749)) (node (lf 16577880279) (lf 6494001586253917896712) (lf 16577880279) (lf 16577880279))) (node (node (lf 127005875364007) (lf 1135001675037114412) (lf 127005875364007) (lf 127005875364007)) (node (lf 954875284410613892) (lf 98967723868206) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8929278100447367282850) (lf 8855401042256591503444) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8523751489) (lf 792710505600253964) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 8560172038198548529174) (lf 1543577607)) (node (lf 62126769446959) (lf 963886879429279828) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843418185) (lf 9371765739143089799212) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127639757) (lf 1130511269750145062) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 26939175854089) (lf 3457393) (lf 8707755016679445807160) (lf 26939175854089)) (node (lf 65424633159703) (lf 1135002771930857488) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 8264961099116549947444) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507057856689) (lf 1130538762373087342) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1548437) (lf 954852741804097566) (lf 1548437) (lf 1548437)) (node (lf 4362592311) (lf 9371756724247253647390) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 7896125303430559924288) (lf 1826911) (lf 1826911)) (node (lf 16577798329) (lf 7305739390291907379208) (lf 16577798329) (lf 16577798329))) (node (node (lf 1417261) (lf 1135002771931029550) (lf 1417261) (lf 1417261)) (node (lf 48933703852103) (lf 131953475846196) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 16844980251) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 8781325797102559870990) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3424585) (lf 9076843001849941131286) (lf 13355901063)) (node (lf 131954281685166) (lf 1080987068958376032) (lf 131954281685166) (lf 131954281685166)) (node (lf 16309215443) (lf 8265096202707324796972) (lf 16309215443) (lf 16309215443)) (node (lf 9298226494919463764140) (lf 1130531061630828592) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161436819) (lf 3219847) (lf 1044942872669454404) (lf 14161436819)) (node (lf 9076626847213796245654) (lf 105557948629008) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 8855355988668131672116) (lf 5973385289) (lf 5973385289)) (node (lf 68727329415253) (lf 6789041405042750504968) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 999903581552427150) (lf 13087637548) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325175) (lf 1080950779504295966) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 9298239982621621616704) (lf 17114587295) (lf 17114587295)) (node (lf 2089211) (lf 8560181037701221892104) (lf 2089211) (lf 2089211))) (node (node (lf 130304812916909) (lf 918834384642531382) (lf 130304812916909) (lf 130304812916909)) (node (lf 99135164195684672269221896) (lf 123158187999296) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986798631) (lf 972852292208517128) (lf 7986798631) (lf 7986798631)) (node (lf 3375385) (lf 9076861011850404134926) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 7969669061156398088212) (lf 90117)) (node (lf 8707709976289488486564) (lf 1080963973643788342) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772262603) (lf 14227767368) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 1130533257969762312) (lf 15638257831) (lf 15638257831))) (node (node (lf 9195012228) (lf 3440973) (lf 828752496758816804) (lf 9195012228)) (node (lf 12282405043) (lf 1144037459110920259) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 8855446056262632734764) (lf 64327403610181) (lf 64327403610181)) (node (lf 13503521126143666995246) (lf 1130511270958104632) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14295408787) (lf 3359103) (lf 8560262135479863541828) (lf 14295408787)) (node (lf 3825655861) (lf 1135012667535654928) (lf 3825655861) (lf 3825655861)) (node (lf 15101272279) (lf 8265105214304626065460) (lf 15101272279) (lf 15101272279)) (node (lf 13724936101522781667380) (lf 8559928836122088685576) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 15033958558) (lf 12215148598) (lf 15033958558) (lf 15033958558)) (node (lf 1581121) (lf 8265060166213724373022) (lf 1581121) (lf 1581121)) (node (lf 15101321433) (lf 1008922871206674504) (lf 15101321433) (lf 15101321433)) (node (lf 8389566557) (lf 1044909887320621064) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1335435) (lf 3309863) (lf 972858889278717972) (lf 1335435)) (node (lf 91277957943850287122169870) (lf 1080971125838446656) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 131955757547606) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145189) (lf 1130538755796418572) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887652990688889487364) (lf 3211609) (lf 8560172046994641551398) (lf 9887652990688889487364)) (node (lf 93091568025196665124454420) (lf 1080950779503951888) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470204565) (lf 7527136368864564609070) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203773452463) (lf 138001997496390) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985488007) (lf 112155286855696) (lf 8707836089169320017990) (lf 100615985488007)) (node (lf 1548467) (lf 1135039055815114768) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 963870381587365942) (lf 1810643) (lf 1810643)) (node (lf 9298262528114529304756) (lf 7305586267904576503816) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 125905692565637) (lf 16912449603) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 9298239963929923944478) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 9298113888429124780108) (lf 1990885) (lf 1990885)) (node (lf 69826975227967) (lf 9076861008551869251592) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 10000343173) (lf 3506485) (lf 8560081966206000955414) (lf 10000343173)) (node (lf 7010555477762724118670) (lf 139646433034307) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040681615) (lf 7527082324569524437036) (lf 16040681615) (lf 16040681615)) (node (lf 68727060930637) (lf 1130494776001740822) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96217938911371) (lf 3178857) (lf 1107982273275887664) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 783720896249823248) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038389123694614) (lf 9298113871936450363438) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7584194641) (lf 1130531064315183192) (lf 7584194641) (lf 7584194641))) (node (node (lf 3825377289) (lf 774706001822973982) (lf 9003074076237361938520) (lf 3825377289)) (node (lf 12953559221) (lf 9371720695450234617886) (lf 12953559221) (lf 12953559221)) (node (lf 8389369933) (lf 9298239977124063477814) (lf 8389369933) (lf 8389369933)) (node (lf 16577781975) (lf 8560036922513145774088) (lf 16577781975) (lf 16577781975))) (node (node (lf 1035927981061849222) (lf 864786790463569966) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027664485213765386246) (lf 116559910174766) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047258149) (lf 9372081013107238862932) (lf 7047258149) (lf 7047258149)) (node (lf 7584096321) (lf 8707691942095406694412) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 2617434119) (lf 3178821) (lf 891795194960723990) (lf 2617434119)) (node (lf 62126769446929) (lf 1144030862041055299) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192777) (lf 8265006130714777223212) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823917) (lf 1130533259983028262) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44533509398541) (lf 3277173) (lf 1098979471933440056) (lf 44533509398541)) (node (lf 105015777091751) (lf 954862082686615568) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 7822284277342989189172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507124957360) (lf 6789032397843495747592) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1302559) (lf 1008893184392585246) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 8264961087021922041886) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 7896161332227578953792) (lf 6376054815) (lf 6376054815)) (node (lf 15638143161) (lf 9002839845076273135624) (lf 15638143161) (lf 15638143161))) (node (node (lf 59926672416805) (lf 864790095440904244) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259986953) (lf 112162400469046) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 1130493675550572552) (lf 15369543845) (lf 15369543845)) (node (lf 3326217) (lf 792711605111881742) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548871) (lf 3490079) (lf 9002758786880050085908) (lf 548871)) (node (lf 8707709976289488437388) (lf 1144014369366499382) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 16912449608) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 1130484879725854732) (lf 16577781959) (lf 16577781959))) (node (node (lf 1122438) (lf 3244369) (lf 1044925280483409956) (lf 1122438)) (node (lf 16308953267) (lf 1144046257687216240) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 9372080991117006307372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194347) (lf 1130533261190987832) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295670933) (lf 3244417) (lf 8707908145663846449220) (lf 14295670933)) (node (lf 12416639157) (lf 131948912115728) (lf 12416639157) (lf 12416639157)) (node (lf 761939) (lf 8855446060660679245876) (lf 761939) (lf 761939)) (node (lf 16443662549) (lf 6493920521460625080328) (lf 16443662549) (lf 16443662549))) (node (node (lf 417827) (lf 1335368) (lf 417827) (lf 417827)) (node (lf 12953575601) (lf 7896161313535881281566) (lf 12953575601) (lf 12953575601)) (node (lf 876645) (lf 1008923970718318664) (lf 876645) (lf 876645)) (node (lf 114852565098911132447113276) (lf 1107960283043332104) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7158066364012550996100) (lf 3440941) (lf 9076861015148939018260) (lf 7158066364012550996100)) (node (lf 131403519221931) (lf 1144021520621748288) (lf 131403519221931) (lf 131403519221931)) (node (lf 112713566560397) (lf 138553498501216) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742795) (lf 137998239399950) (lf 7315742795) (lf 7315742795))) (node (node (lf 13758472331) (lf 3490139) (lf 9076861025044543668262) (lf 13758472331)) (node (lf 134702591025331) (lf 11677319184) (lf 134702591025331) (lf 134702591025331)) (node (lf 9002984002601856041108) (lf 9298023799943902789678) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1974385) (lf 1130533262130511942) (lf 1974385) (lf 1974385))) (node (node (lf 819742003734659206) (lf 117658683621392) (lf 9076861042636729712710) (lf 819742003734659206)) (node (lf 1564843) (lf 98966650126366) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 7896125297933001785398) (lf 1827019) (lf 1827019)) (node (lf 69826975031351) (lf 8707538817509052563464) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412526040113556504708) (lf 783720904101576748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 105564659515436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 9298122895628379537484) (lf 1990887) (lf 1990887)) (node (lf 1148555360443547838) (lf 7969633027961332547596) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074117765) (lf 3522871) (lf 7305739397988488773654) (lf 11074117765)) (node (lf 8781505959783715618958) (lf 1008918473160097859) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130856783528134) (lf 9297969755648862617644) (lf 130856783528134) (lf 130856783528134)) (node (lf 68726792233005) (lf 137998776270870) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671480967) (lf 3309929) (lf 882806687403638840) (lf 10671480967)) (node (lf 31339772796967) (lf 1080958476085461008) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415303) (lf 9298122879135705120814) (lf 135804250415303) (lf 135804250415303)) (node (lf 7584161841) (lf 1130533264412213352) (lf 7584161841) (lf 7584161841))) (node (node (lf 1261038683465875464) (lf 819744752982736926) (lf 9076861061328427384936) (lf 1261038683465875464)) (node (lf 12685058221) (lf 9297942726354516951070) (lf 12685058221) (lf 12685058221)) (node (lf 1843421) (lf 954868679756546112) (lf 1843421) (lf 1843421)) (node (lf 140204310323383) (lf 7305703361494888349704) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7181033515) (lf 963865988708352046) (lf 7181033515) (lf 7181033515)) (node (lf 15503909063) (lf 139649654702126) (lf 15503909063) (lf 15503909063)) (node (lf 7852564549) (lf 9298239994716249522262) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 6493920524759159963662) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 1062931982679932950) (lf 10134560903)) (node (lf 106114751783085) (lf 1135024764781297750) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396716465226405969936) (lf 963864884029227052) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 139104127590605) (lf 828759092217905179) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10035389090457605750792) (lf 3228023) (lf 891820483728162884) (lf 10035389090457605750792)) (node (lf 135802102669463) (lf 1144013269854748688) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 9371810779537410097204) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443662547) (lf 8559919828922833928200) (lf 16443662547) (lf 16443662547))) (node (node (lf 10551960982613777399822) (lf 1134993975838007326) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341855) (lf 7527136360068471586846) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 8265105220901695832128) (lf 17114603743) (lf 17114603743)) (node (lf 1108019664322756792) (lf 8560172030501967134728) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 90673421238059478307651596) (lf 1008905279020490804) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333745221) (lf 131953610063926) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 882780298318929928) (lf 7986815079) (lf 7986815079)) (node (lf 3244303) (lf 7969822180245194080270) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 7969822183543728963604) (lf 1204357)) (node (lf 61026184060967) (lf 954868685058244672) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162629) (lf 131955086458956) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 1130511268005314572) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3473749) (lf 1107975676206120996) (lf 9597722763)) (node (lf 31339638579237) (lf 1144052852273938499) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726246480931749908) (lf 8855247898978539700270) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192058031) (lf 138001863278660) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2080563219) (lf 1597456) (lf 9076861041537218084932) (lf 2080563219)) (node (lf 499763) (lf 1080976068271767568) (lf 499763) (lf 499763)) (node (lf 778323) (lf 9372080995515052818484) (lf 778323) (lf 778323)) (node (lf 16980549845) (lf 666607517010395144) (lf 16980549845) (lf 16980549845))) (node (node (lf 1466531) (lf 14228676692) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 9371900839435329765406) (lf 565315) (lf 565315)) (node (lf 876647) (lf 1135030259721961544) (lf 876647) (lf 876647)) (node (lf 1139548161054703804) (lf 9002983960264349253640) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2483101701) (lf 3408175) (lf 6494001593950499291158) (lf 2483101701)) (node (lf 131404458762415) (lf 116553870278723) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062970472097464516) (lf 139654889193596) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726059) (lf 1130494775867523092) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758734477) (lf 3408225) (lf 9076626843361478115376) (lf 13758734477)) (node (lf 101716973625493) (lf 589840) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 1080959575597318190) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584211049) (lf 138003205521488) (lf 7584211049) (lf 7584211049))) (node (node (lf 963870386419851398) (lf 131954482479120) (lf 1062977062656868432) (lf 963870386419851398)) (node (lf 2056363) (lf 112160789856286) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 9371864823832450269238) (lf 2056395) (lf 2056395)) (node (lf 13798700558169410289718) (lf 7969732104954111623176) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10847144912192639614982) (lf 1008900885470511148) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747289221) (lf 131952938975276) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 9298239989218691383372) (lf 1925315) (lf 1925315)) (node (lf 8523849825) (lf 675616915288408076) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 8707691947592964833302) (lf 13221798021)) (node (lf 26941189365777) (lf 1135019264605519939) (lf 26941189365777) (lf 26941189365777)) (node (lf 130856783495310) (lf 7896026213243641315372) (lf 130856783495310) (lf 130856783495310)) (node (lf 139104396091627) (lf 137999715794980) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9346855575561) (lf 3162479) (lf 9076680890955053170744) (lf 9346855575561)) (node (lf 65424767508519) (lf 918829986595848208) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 9372026949020989390894) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192107241) (lf 1130534364192292972) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1261056277933621256) (lf 86866250981406) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 16980091053) (lf 7896017198347805163550) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 1135012667535720512) (lf 16980353229) (lf 16980353229)) (node (lf 16577896681) (lf 8781442887394336833544) (lf 16577896681) (lf 16577896681))) (node (node (lf 11745452171) (lf 1080959579020197934) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964805) (lf 116560312827956) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 9372026976508780085344) (lf 16443580645) (lf 16443580645)) (node (lf 3449251) (lf 6493929531958414721038) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 9002983967960930648086) (lf 11208351879)) (node (lf 105564995961004) (lf 1144031966183538774) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150867) (lf 7896125292435443646508) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167116) (lf 1130512369932877872) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161191059) (lf 3342711) (lf 9002902928456405270596) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1008906378532012048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 1144013269854912564) (lf 5973401673) (lf 5973401673)) (node (lf 16309182643) (lf 6051171642093026263048) (lf 16309182643) (lf 16309182643))) (node (node (lf 12819095695) (lf 1144021518340046878) (lf 12819095695) (lf 12819095695)) (node (lf 17114341567) (lf 9298023791147809767454) (lf 17114341567) (lf 17114341567)) (node (lf 14967038111) (lf 8855446067257749012544) (lf 14967038111) (lf 14967038111)) (node (lf 1024123) (lf 9076680864566774104072) (lf 1024123) (lf 1024123))) (node (node (lf 97318390243469) (lf 1144013272338382900) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933703852041) (lf 112163071557696) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 74772159619080) (lf 7449927751) (lf 7449927751)) (node (lf 3457297) (lf 1044913185855504398) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 8560172037099036901396) (lf 1204359)) (node (lf 61027123585063) (lf 1008911880586788928) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928551661581) (lf 131955623329876) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621353597059760200) (lf 1130531059214909452) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 909820592747806859) (lf 3408215) (lf 9076861023945032040484) (lf 909820592747806859)) (node (lf 64325255864341) (lf 864777994168942608) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 819750794525327406) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114718443) (lf 1130533261996294212) (lf 17114718443) (lf 17114718443))) (node (node (lf 47832447049751) (lf 105557613084688) (lf 1071965570347958342) (lf 47832447049751)) (node (lf 1007679) (lf 1080980466318344208) (lf 1007679) (lf 1007679)) (node (lf 679963) (lf 7896071254737473241142) (lf 679963) (lf 679963)) (node (lf 16443416757) (lf 6124994647185017716744) (lf 16443416757) (lf 16443416757))) (node (node (lf 10773348927598900822020) (lf 16107044899) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1614019) (lf 9371909846634584522782) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 1144052852273938504) (lf 942147) (lf 942147)) (node (lf 2089087) (lf 9003056017858387312648) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 6789194535126662774806) (lf 2483200005)) (node (lf 131403384971407) (lf 131954482479176) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 8264925065921484406828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 137998642053140) (lf 1941613) (lf 1941613))) (node (node (lf 81604190059559036492267526) (lf 3539297) (lf 891809488611885104) (lf 81604190059559036492267526)) (node (lf 134702322458773) (lf 15033171984) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 9371864819434403758126) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856716849) (lf 138004547862608) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5972877333) (lf 139648916504592) (lf 1071986461069115472) (lf 5972877333)) (node (lf 8389140541) (lf 138549069316126) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 8855401025763917086774) (lf 6510321741) (lf 6510321741)) (node (lf 16577880247) (lf 7231871349203642138632) (lf 16577880247) (lf 16577880247))) (node (node (lf 127005875298439) (lf 1135014320024813612) (lf 127005875298439) (lf 127005875298439)) (node (lf 1026932878448541828) (lf 100067235512366) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 9371909876321398472788) (lf 1876069) (lf 1876069)) (node (lf 8523620417) (lf 7969786150348663422988) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 8707745990788493377558) (lf 2617319431)) (node (lf 62125695688721) (lf 963886874261880899) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535388905489) (lf 864785691287486508) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127639725) (lf 1130512369261789222) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361898505) (lf 3482023) (lf 9002902921859335503928) (lf 44531361898505)) (node (lf 93694038668630720082395158) (lf 1144009971319816208) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571270) (lf 9297978767246163886132) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507124990184) (lf 1130538762775740532) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1810581) (lf 954849988058832926) (lf 1810581) (lf 1810581)) (node (lf 4362592303) (lf 7084369466302363254814) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 8265060184905422045248) (lf 6510338135) (lf 6510338135)) (node (lf 16577667257) (lf 828737103596027912) (lf 16577667257) (lf 16577667257))) (node (node (lf 26941055131685) (lf 1135014320159031342) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874311) (lf 138550545711156) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 1130480481410842632) (lf 15906676933) (lf 15906676933)) (node (lf 3178761) (lf 9076473702282449567758) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3457353) (lf 9076861016248450646038) (lf 13356032135)) (node (lf 131954281685164) (lf 1135030262339436640) (lf 131954281685164) (lf 131954281685164)) (node (lf 14430134419) (lf 9371900847131911159852) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 1130533260654116912) (lf 1957999) (lf 1957999))) (node (node (lf 945853788350218387) (lf 3391869) (lf 1062957271447371844) (lf 945853788350218387)) (node (lf 9076653869361651826838) (lf 918839882200645648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288969) (lf 9298077846437966217268) (lf 6510288969) (lf 6510288969)) (node (lf 68727329415221) (lf 7231763262812585050120) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1581215) (lf 11678277678) (lf 1581215) (lf 1581215)) (node (lf 12819226783) (lf 1134993975838048286) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 9372026958916594040896) (lf 1843297) (lf 1843297)) (node (lf 2056435) (lf 8707754990291166740488) (lf 2056435) (lf 2056435))) (node (node (lf 130304007577741) (lf 963870386754863158) (lf 130304007577741) (lf 130304007577741)) (node (lf 99135754527523827993837576) (lf 131954281152576) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 6912794663) (lf 1130522262853320712) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 6493929535256949604372) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 286725) (lf 3408159) (lf 8707538824106122330132) (lf 286725)) (node (lf 8707655931444491223180) (lf 1135007172595253302) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 14362001480) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 1130534357481406472) (lf 16577847527) (lf 16577847527))) (node (node (lf 9195012228) (lf 3457357) (lf 882795692287361060) (lf 9195012228)) (node (lf 12148170899) (lf 1144037463741677664) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 9298167914032467279916) (lf 48933972254741) (lf 48933972254741)) (node (lf 13503584177088541573166) (lf 1130512370469748792) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 117110136283283) (lf 3383707) (lf 8707836088069808390212) (lf 117110136283283)) (node (lf 4362543159) (lf 1144019866924613648) (lf 4362543159) (lf 4362543159)) (node (lf 15101272277) (lf 8855401024664405458996) (lf 15101272277) (lf 15101272277)) (node (lf 13724904574675183108148) (lf 8707502788712033533960) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 303139) (lf 13087719478) (lf 303139) (lf 303139)) (node (lf 4362543153) (lf 8855355976573503766558) (lf 4362543153) (lf 4362543153)) (node (lf 15101305049) (lf 1080980466318344264) (lf 15101305049) (lf 15101305049)) (node (lf 8389566525) (lf 1062924286098538504) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1597579) (lf 3326247) (lf 1044916484390387732) (lf 1597579)) (node (lf 91277957943850287122137102) (lf 1135012667535679552) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939107644646129676) (lf 138552827412566) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131957033582820) (lf 1130500273023090702) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9887797105876965343236) (lf 3359067) (lf 1044926379995037734) (lf 9887797105876965343236)) (node (lf 93091568025198314593222676) (lf 1134993975837704208) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406084) (lf 7896071250339426730030) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16040911023) (lf 972886377069330459) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171532423) (lf 112163272884240) (lf 8707908146763358076998) (lf 118208171532423)) (node (lf 1548459) (lf 1144046255204073488) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 1008906378532159542) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 675614716265152520) (lf 2023543) (lf 2023543))) (node (node (lf 810742502000967812) (lf 16913031292) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412161093) (lf 9372026940224896368670) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 9371900864724097204300) (lf 1876163) (lf 1876163)) (node (lf 115457101795695841518534718) (lf 6493893502061884063756) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 9002803823975835500566) (lf 11074084997)) (node (lf 8781505959783715651750) (lf 139651063988296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966907023) (lf 7896017206044386557996) (lf 14966907023) (lf 14966907023)) (node (lf 68727060930605) (lf 1130500273559961622) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671480971) (lf 3211625) (lf 9002983982254581809200) (lf 10671480971)) (node (lf 9002857884217955877012) (lf 864785690750451728) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748167) (lf 9371900848231422787630) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584194609) (lf 1130533263338471512) (lf 7584194609) (lf 7584194609))) (node (node (lf 5972860937) (lf 783713201077731358) (lf 9076861052532334362712) (lf 5972860937)) (node (lf 12953559213) (lf 7895990176750040891422) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 9372026953419035902006) (lf 15101305045) (lf 15101305045)) (node (lf 16577781943) (lf 8707610875103090622472) (lf 16577781943) (lf 16577781943))) (node (node (lf 8486322024707295297670) (lf 95662344003630) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736542807803314182) (lf 123156980039726) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852630117) (lf 8855446079352376918102) (lf 7852630117) (lf 7852630117)) (node (lf 1729451534465237088) (lf 972854491232206860) (lf 1729451534465237088) (lf 1729451534465237088)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 8560181045397803286550) (lf 4764917767)) (node (lf 11216124826914795126800) (lf 1008923970718318659) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53331750363153) (lf 8855301941074556616748) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104396091597) (lf 1130534359494672422) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44533509398537) (lf 3309941) (lf 8707836081472738623544) (lf 44533509398537)) (node (lf 105015777091735) (lf 1008905279020367888) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 7896071253637961613364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132506990739632) (lf 7231754255613330292744) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10551816850382935736334) (lf 1080953531370700830) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341879) (lf 8855256897381701435422) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 8855392024062220468288) (lf 8523603999) (lf 8523603999)) (node (lf 135256306680024) (lf 7305793433487435923464) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 59926672416781) (lf 98960878886964) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933703852101) (lf 116560447045686) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003074085041038983332) (lf 1130494775062216712) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178765) (lf 7969786151448175050766) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 6789194534027151147028) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 105557948653632) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 17046683720) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781927) (lf 1130494775330652172) (lf 16577781927) (lf 16577781927))) (node (node (lf 1122436) (lf 3375445) (lf 1062939679261327396) (lf 1122436)) (node (lf 16308920467) (lf 1144046255204073539) (lf 16308920467) (lf 16308920467)) (node (lf 102762089264516544363790356) (lf 7084360467899201519662) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192090799) (lf 1130534360702631992) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283269) (lf 89620801110032) (lf 8781695121958818873412) (lf 117110136283269)) (node (lf 12953526455) (lf 138546787188752) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 9371954894725486215220) (lf 761931) (lf 761931)) (node (lf 16443662517) (lf 6789068426640514777096) (lf 16443662517) (lf 16443662517))) (node (node (lf 1351843) (lf 1597512) (lf 1351843) (lf 1351843)) (node (lf 12953559217) (lf 8265096195010743402526) (lf 12953559217) (lf 12953559217)) (node (lf 942181) (lf 1080981565829988424) (lf 942181) (lf 942181)) (node (lf 139104664527069) (lf 8560262102494514708488) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1089541) (lf 3457325) (lf 9076897043945958047764) (lf 1089541)) (node (lf 105015240155303) (lf 112155286896707) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629957) (lf 139653010145376) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960523) (lf 1130531059349127182) (lf 7449960523) (lf 7449960523))) (node (node (lf 11610988677) (lf 3539291) (lf 828759093828583472) (lf 11610988677)) (node (lf 134702322573461) (lf 12080021520) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 9371810776238875213870) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856946281) (lf 1130534361642156102) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963857191810515078) (lf 117653516083216) (lf 1044953867785797712) (lf 963857191810515078)) (node (lf 2056383) (lf 100066161770526) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 8265060179407863906358) (lf 2056415) (lf 2056415)) (node (lf 13798732086116386390102) (lf 9002686722688942260232) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1368103) (lf 819749701120606252) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 11543314476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 9371909871923351961676) (lf 1892547) (lf 1892547)) (node (lf 1148555359906676926) (lf 666609716033650700) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 828744800177422358) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 1080976071694614604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122059348295822) (lf 9371756731943835041836) (lf 122059348295822) (lf 122059348295822)) (node (lf 110016824881924623630630988) (lf 1130531059885998102) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11745222791) (lf 3342697) (lf 8560172056890246201400) (lf 11745222791)) (node (lf 31339772796951) (lf 1135001672419213328) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441649815) (lf 9371909855430677545006) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129454063665) (lf 1130534363923857512) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1261056275651919880) (lf 819741998096760862) (lf 9076870070726705397868) (lf 1261056275651919880)) (node (lf 1548469) (lf 9371729702649489375262) (lf 1548469) (lf 1548469)) (node (lf 14832804045) (lf 963875879145504832) (lf 14832804045) (lf 14832804045)) (node (lf 140204310192311) (lf 792708306576998408) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11745468587) (lf 963865983540813870) (lf 11745468587) (lf 11745468587)) (node (lf 14430036103) (lf 100067638165556) (lf 14430036103) (lf 14430036103)) (node (lf 7852564517) (lf 9372026971011221946454) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 6789068429939049660430) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 1071939182068891670) (lf 11208302727)) (node (lf 132503030849709) (lf 1135024762163740739) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716473473078755344) (lf 1135001672419442732) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 139104127590573) (lf 828759096714264624) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10035389090457605734408) (lf 3252619) (lf 7969885260326791331908) (lf 10035389090457605734408)) (node (lf 100617327796375) (lf 864791188308672528) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401685) (lf 1008905279020531764) (lf 5973401685) (lf 5973401685)) (node (lf 16443662515) (lf 8707493781512778776584) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546511) (lf 1135014319085289502) (lf 10671546511) (lf 10671546511)) (node (lf 12953575607) (lf 7822284265248361283614) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 8855401031261475225664) (lf 15101321375) (lf 15101321375)) (node (lf 135255501242552) (lf 8707745983091911983112) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 97318390292621) (lf 1080962877555081268) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933166948361) (lf 138550679928886) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 882780302010253320) (lf 7047274567) (lf 7047274567)) (node (lf 3375377) (lf 882783597659455502) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 8707691946493453205524) (lf 1335429)) (node (lf 61026184060943) (lf 954868679756505152) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388872717) (lf 138552156323916) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960349040712) (lf 1130512367516958732) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476770955) (lf 3490133) (lf 8707836070477622345764) (lf 11476770955)) (node (lf 29140480991253) (lf 1144052856904466556) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 9297969756748374245422) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114734831) (lf 972885277557686299) (lf 17114734831) (lf 17114734831))) (node (node (lf 3691241495) (lf 95668450738192) (lf 972886377069412422) (lf 3691241495)) (node (lf 499755) (lf 1135019264605519888) (lf 499755) (lf 499755)) (node (lf 778315) (lf 864791188845625398) (lf 778315) (lf 778315)) (node (lf 16980549813) (lf 7969660047360073564168) (lf 16980549813) (lf 16980549813))) (node (node (lf 1351717) (lf 15033720928) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 8265105202209998159902) (lf 581699) (lf 581699)) (node (lf 942183) (lf 1144037459110920264) (lf 942183) (lf 942183)) (node (lf 1139548161054572732) (lf 9076770936559321677832) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 7231871356900223533078) (lf 4630585349)) (node (lf 131403519221903) (lf 117653516124227) (lf 131403519221903) (lf 131403519221903)) (node (lf 990904631520952460) (lf 7084333445201925619756) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943819) (lf 1130500273425743892) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 3440993) (lf 7305793455477668479024) (lf 918828891447050372)) (node (lf 134702591025317) (lf 13690830864) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 1135002771931070510) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913489) (lf 127550328799259) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7896026205551422750854) (lf 138549404860432) (lf 1071984262045827152) (lf 7896026205551422750854)) (node (lf 1126004373065187498) (lf 116558836432926) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1126021967398977738) (lf 9298113876334496874550) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 13798732086115580952630) (lf 8560027915313891016712) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 88859811120685952352403462) (lf 1008900880973979692) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182341) (lf 138550008840236) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990851) (lf 9372026965513663807564) (lf 1990851) (lf 1990851)) (node (lf 8523849793) (lf 738667310071709708) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1105927) (lf 3375425) (lf 7305793441184017317910) (lf 1105927)) (node (lf 62125695688749) (lf 1135019269370642508) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071978770662473870) (lf 8264961094718503436332) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057873101) (lf 1130500274633703462) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 26939175854093) (lf 3244399) (lf 891813886658396216) (lf 26939175854093)) (node (lf 65424767508503) (lf 1008901980485435408) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068487) (lf 9372080992216517935150) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507192107185) (lf 1130537662727225452) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 253979) (lf 107212987498526) (lf 253979) (lf 253979)) (node (lf 2072765) (lf 8855247890182446678046) (lf 2072765) (lf 2072765)) (node (lf 1810637) (lf 1144019866924679232) (lf 1810637) (lf 1810637)) (node (lf 16577896665) (lf 9076590792574226530312) (lf 16577896665) (lf 16577896665))) (node (node (lf 15772016811) (lf 1080959575597277230) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 117659824472116) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 9372081019704308629600) (lf 15638241477) (lf 15638241477)) (node (lf 3482023) (lf 6789077437138304417806) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 8707908120375079010326) (lf 13355835527)) (node (lf 131953275027628) (lf 1080987066810892384) (lf 131953275027628) (lf 131953275027628)) (node (lf 16309199059) (lf 9371864818334892130348) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007368016167084) (lf 138000521101360) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013723795) (lf 3449251) (lf 9076689904751377694788) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1135007169977434128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 7822338320538517733428) (lf 53332287332425) (lf 53332287332425)) (node (lf 9224480056519836713138) (lf 6124958618387998687240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14966579343) (lf 11543085091) (lf 14966579343) (lf 14966579343)) (node (lf 12819292335) (lf 9371810767442782191646) (lf 12819292335) (lf 12819292335)) (node (lf 2089183) (lf 9298167925027583557696) (lf 2089183) (lf 2089183)) (node (lf 1040507) (lf 891787498379329544) (lf 1040507) (lf 1040507))) (node (node (lf 130304007577765) (lf 864791188510081078) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874249) (lf 116561118134336) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 74775045734408) (lf 7449927719) (lf 7449927719)) (node (lf 3490065) (lf 1062927584633421838) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 9076680871163843870740) (lf 1335431)) (node (lf 61026049777679) (lf 1008911876090257472) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 138552693194836) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1621357445551800392) (lf 1130533258238197772) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1155085) (lf 3424599) (lf 6789194543922755797030) (lf 1155085)) (node (lf 64324987297813) (lf 86866250678288) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307415701) (lf 8264961095818015064110) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773485231) (lf 1130534361507938372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985488019) (lf 107215269134352) (lf 1098987168514834502) (lf 100615985488019)) (node (lf 417835) (lf 1135023662652096528) (lf 417835) (lf 417835)) (node (lf 614427) (lf 8265006136212335362102) (lf 614427) (lf 614427)) (node (lf 139104664461525) (lf 6493929528659879837704) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88255274414894044026257412) (lf 16107462768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 8855446048566051340318) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 7896161338824648720460) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8523800687) (lf 9076842994153359736840) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 7231916392896497319958) (lf 4630683653)) (node (lf 131404458746023) (lf 138549404860488) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062970472097415308) (lf 8855220876281263800364) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727060930667) (lf 1130531059751780372) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9961448974183116652550) (lf 3162467) (lf 8560181059691454447664) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 16107044880) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 7896161322331974303790) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584194665) (lf 138004682096720) (lf 7584194665) (lf 7584194665))) (node (node (lf 3825393673) (lf 139646432993296) (lf 1099008059235991632) (lf 3825393673)) (node (lf 4094074925) (lf 139648580960286) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 8855446061760190873654) (lf 8389402717) (lf 8389402717)) (node (lf 17114783975) (lf 7305658325498614562824) (lf 17114783975) (lf 17114783975))) (node (node (lf 819750800901554310) (lf 1144008874291871788) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1026937276495052932) (lf 105564793733166) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315726437) (lf 9371954912317672259668) (lf 7315726437) (lf 7315726437)) (node (lf 8389533793) (lf 7231952416195958210572) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 8781532967083465801750) (lf 4764803079)) (node (lf 35737416605713) (lf 1008922871206674499) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192781) (lf 7527136367765052981292) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307900154029) (lf 137999850012710) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44533509398543) (lf 3178869) (lf 972878680488017976) (lf 44533509398543)) (node (lf 93696104730989123407855654) (lf 819754091852234768) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191327264458147414166) (lf 9371765743541136310324) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367919587504) (lf 5239505895649074839560) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1548429) (lf 963859941058854942) (lf 1548429) (lf 1548429)) (node (lf 4362592287) (lf 819741998432305182) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 8855355995265201438784) (lf 8523620447) (lf 8523620447)) (node (lf 16443580633) (lf 7969822176946659196936) (lf 16443580633) (lf 16443580633))) (node (node (lf 24741897609229) (lf 1144009973803499566) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453641) (lf 139650057355316) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 1130481580922486792) (lf 15906676901) (lf 15906676901)) (node (lf 3211529) (lf 6493992582353198022670) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1140924423) (lf 3539273) (lf 747687703466000420) (lf 1140924423)) (node (lf 1466419) (lf 1135030259721961539) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 8265105209906579554348) (lf 16309182611) (lf 16309182611)) (node (lf 62129856929839) (lf 1130534360165761072) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1220629) (lf 3416479) (lf 1071964470836330564) (lf 1220629)) (node (lf 9076653868811560468630) (lf 954868679756480528) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438565960) (lf 9371864822732938641460) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 68727329169461) (lf 7305550239107557474312) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1843359) (lf 13087653934) (lf 1843359) (lf 1843359)) (node (lf 17114325167) (lf 1144001175227007006) (lf 17114325167) (lf 17114325167)) (node (lf 6510321753) (lf 9372081002112122585152) (lf 6510321753) (lf 6510321753)) (node (lf 2056427) (lf 9002902895471056437256) (lf 2056427) (lf 2056427))) (node (node (lf 103915460010125) (lf 963870381587324982) (lf 103915460010125) (lf 103915460010125)) (node (lf 99135754527527676485861384) (lf 138551351017536) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 1044909887320186888) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 6789077440436839301140) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 548869) (lf 3440927) (lf 9002686729286012026900) (lf 548869)) (node (lf 8707709976289488486540) (lf 1135007169977540662) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1925323) (lf 15033172040) (lf 1925323) (lf 1925323)) (node (lf 16040911047) (lf 1130537656016338952) (lf 16040911047) (lf 16040911047))) (node (node (lf 9195012228) (lf 3490125) (lf 891802891542118436) (lf 9195012228)) (node (lf 16308936883) (lf 1135039055815114819) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 9298239971626505338924) (lf 64327403610133) (lf 64327403610133)) (node (lf 13503584177088541540398) (lf 138001057972280) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 12147925125) (lf 3408255) (lf 8781623064364780814404) (lf 12147925125)) (node (lf 4362543157) (lf 112155286896656) (lf 4362543157) (lf 4362543157)) (node (lf 123159866687700) (lf 9298122882434240004148) (lf 123159866687700) (lf 123159866687700)) (node (lf 13724936101521842143284) (lf 9002650693891923230728) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 319523) (lf 12886237248) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 9298077834343338311710) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709958095064) (lf 1135023662652096584) (lf 123709958095064) (lf 123709958095064)) (node (lf 8389500989) (lf 1071931485487497224) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1335443) (lf 3375405) (lf 1062930883168305172) (lf 1335443)) (node (lf 97318524510375) (lf 1135014321366990912) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114897932) (lf 139652339056726) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925227) (lf 1130511268139532302) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 3391835) (lf 1062940778772955174) (lf 81000834017446539126980612)) (node (lf 101716973740197) (lf 1144001175226662928) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 8265006131814288850990) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114718383) (lf 1130522267014070342) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782210711) (lf 116559171977232) (lf 9003056051943247773766) (lf 118209782210711)) (node (lf 2056381) (lf 1144052852273938448) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 1144014369366540342) (lf 2056413) (lf 2056413)) (node (lf 69826975260727) (lf 7969669054559328321544) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1026915284114751620) (lf 17046986878) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734143692805) (lf 9372080983420424912926) (lf 46734143692805) (lf 46734143692805)) (node (lf 1876131) (lf 8265105227498765598796) (lf 1876131) (lf 1876131)) (node (lf 1148555360443678942) (lf 6789041407241773760524) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 9076590800270807924758) (lf 13221568645)) (node (lf 8781442908838841073806) (lf 954875276826345539) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040648847) (lf 8264952087519248678956) (lf 16040648847) (lf 16040648847)) (node (lf 62129722466349) (lf 1130511268676403222) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745222795) (lf 3228009) (lf 9076861030542101807152) (lf 11745222795)) (node (lf 9002857885867424645268) (lf 918828887084204048) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 8265105211006091182126) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129722499121) (lf 1130534362850115672) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5973155861) (lf 810737553727979550) (lf 8781713156148537688168) (lf 5973155861)) (node (lf 1581245) (lf 8264925058224903012382) (lf 1581245) (lf 1581245)) (node (lf 15101305037) (lf 9372080996614564446262) (lf 15101305037) (lf 15101305037)) (node (lf 16577650871) (lf 6789194527430081380360) (lf 16577650871) (lf 16577650871))) (node (node (lf 1400875) (lf 107214061240366) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 131953073193006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 9298167937122211463254) (lf 7315693637) (lf 7315693637)) (node (lf 1729451533659799616) (lf 1062926485121794060) (lf 1729451533659799616) (lf 1729451533659799616)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 972859988790345750) (lf 4765048839)) (node (lf 11216124835161333678096) (lf 1080981569252753494) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843385361) (lf 9298023798844391161900) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104396091565) (lf 1130537658029604902) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10035244958226898321416) (lf 3162487) (lf 9002983986652628320312) (lf 10035244958226898321416)) (node (lf 101717107859607) (lf 1080962874132037648) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 8855301945472603127860) (lf 1777753) (lf 1777753)) (node (lf 7986913395) (lf 630578719991365640) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960965571011592206) (lf 1080950779504255006) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 9297978755151535980574) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 9298113881832055013440) (lf 15101321431) (lf 15101321431)) (node (lf 135256306679992) (lf 882780299124572168) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 59926403915789) (lf 918833285130903604) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 117659958689846) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 1130500272620437512) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 9076590795872761413646) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 7969786154746709934100) (lf 1106053)) (node (lf 26941189349415) (lf 107215269199936) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388921869) (lf 116561923440716) (lf 44535388921869) (lf 44535388921869)) (node (lf 15503777959) (lf 1130500272888872972) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3391829) (lf 1071946878650286116) (lf 1138699)) (node (lf 8929043885775664726162) (lf 1144046259834699888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 7527082325669036064814) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735783) (lf 1130537659237564472) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954862087049461892) (lf 86865915133968) (lf 9003056050843736145988) (lf 954862087049461892)) (node (lf 12953526453) (lf 139646433034256) (lf 12953526453) (lf 12953526453)) (node (lf 1007709) (lf 9298239976024551850036) (lf 1007709) (lf 1007709)) (node (lf 139104664576213) (lf 7231790284410349322248) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1368227) (lf 13690830883) (lf 1368227) (lf 1368227)) (node (lf 12953526449) (lf 8855392005370522796062) (lf 12953526449) (lf 12953526449)) (node (lf 827459) (lf 1144031961552699464) (lf 827459) (lf 827459)) (node (lf 139104664527037) (lf 8707836055084459556872) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 872488965) (lf 3506477) (lf 738672807629848598) (lf 872488965)) (node (lf 97318524477583) (lf 112163272884296) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793800333) (lf 138554572243056) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960235) (lf 1130533258372415502) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758472325) (lf 3318163) (lf 7969822198936891752496) (lf 13758472325)) (node (lf 103916265447589) (lf 12214255632) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834291348) (lf 963865983540854830) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856946257) (lf 1130537660177088582) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963870386419851410) (lf 123151745310736) (lf 1062968266563715152) (lf 963870386419851410)) (node (lf 1466539) (lf 105563719991326) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 8855355989767643299894) (lf 1728715) (lf 1728715)) (node (lf 13798732086116386390070) (lf 7305649318299359805448) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10846928735012479320070) (lf 107213927022636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115943859833552900) (lf 112161729380396) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 9298167931624653324364) (lf 1892515) (lf 1892515)) (node (lf 9408965512754617893054) (lf 6789077436038792790028) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 7969822184643240591382) (lf 11074183301)) (node (lf 1450033) (lf 1080976068271767619) (lf 1450033) (lf 1450033)) (node (lf 130855441318030) (lf 7084369473998944649260) (lf 130855441318030) (lf 130855441318030)) (node (lf 110016824881924623630630956) (lf 1130533258909286422) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11745353871) (lf 3195245) (lf 8707746009480191049784) (lf 11745353871)) (node (lf 34638441930775) (lf 1144008871808172048) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415255) (lf 9371954891426951331886) (lf 135804250415255) (lf 135804250415255)) (node (lf 7583965233) (lf 1130537662458789992) (lf 7583965233) (lf 7583965233))) (node (node (lf 1261056277933637652) (lf 864777994370547742) (lf 9076897092324469669996) (lf 1261056277933637652)) (node (lf 16980091061) (lf 7084360459103108497438) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 1008911876090298432) (lf 16980353237) (lf 16980353237)) (node (lf 135805189939383) (lf 7969786148149640167432) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11611234443) (lf 1008901984982138926) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575395639430) (lf 105565196386356) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 9372081014206750490710) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 9002677718788222386190) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 1107967979624726550) (lf 13355786375)) (node (lf 132504104607919) (lf 1135024766928781398) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728595) (lf 1144008871808401452) (lf 1728595) (lf 1728595)) (node (lf 130307497500845) (lf 1130504673351368752) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659219) (lf 3277175) (lf 8560181070686570725444) (lf 10134659219)) (node (lf 105015642742935) (lf 918834384642424848) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348809) (lf 1080962874132201524) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880275) (lf 5460875831733246869512) (lf 16577880275) (lf 16577880275))) (node (node (lf 12819095703) (lf 1144003926154002462) (lf 12819095703) (lf 12819095703)) (node (lf 12953575599) (lf 7896071241543333707806) (lf 12953575599) (lf 12953575599)) (node (lf 1827031) (lf 9298122889031309770816) (lf 1827031) (lf 1827031)) (node (lf 134155989614776) (lf 8781532959386884407304) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 130304007577771) (lf 1080962874132160564) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259970569) (lf 139650191573046) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 1130511267736879112) (lf 7047274535) (lf 7047274535)) (node (lf 3408145) (lf 8560172033800502018062) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 7305793440084505690132) (lf 1597573)) (node (lf 25841409253391) (lf 963875879145463872) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 139651667968076) (lf 59928820162573) (lf 59928820162573)) (node (lf 1621357445551800420) (lf 137998105182220) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11476787339) (lf 3539285) (lf 9002983975657512042532) (lf 11476787339)) (node (lf 31339638464533) (lf 10603446288) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530437) (lf 9371756733043346669614) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203907735727) (lf 1130522266879852612) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5838725143) (lf 98966985670672) (lf 1044943972181082182) (lf 5838725143)) (node (lf 516147) (lf 1144026463994478608) (lf 516147) (lf 516147)) (node (lf 1007711) (lf 7527136373262611120182) (lf 1007711) (lf 1007711)) (node (lf 16443547861) (lf 8559955857719852957704) (lf 16443547861) (lf 16443547861))) (node (node (lf 10773348927599370608674) (lf 15033172035) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 614467) (lf 8855401012569777553438) (lf 614467) (lf 614467)) (node (lf 942187) (lf 1135039055815114824) (lf 942187) (lf 942187)) (node (lf 1139548160517701820) (lf 8707908112678497615880) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2483134469) (lf 3506479) (lf 747680006884605974) (lf 2483134469)) (node (lf 96218744414351) (lf 123151745351747) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062962225558880396) (lf 7527055302971760164908) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943787) (lf 1130511268542185492) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3473761) (lf 882802289357127728) (lf 1171471)) (node (lf 134702591025301) (lf 14227767312) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003799) (lf 1144009971320029230) (lf 65426781003799) (lf 65426781003799)) (node (lf 62129856913457) (lf 127551604064336) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1543675913) (lf 138546787147792) (lf 1099005860212703312) (lf 1543675913)) (node (lf 4362575925) (lf 123155906297886) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 9371900852629469298742) (lf 1810525) (lf 1810525)) (node (lf 17114783987) (lf 8707601867903835865096) (lf 17114783987) (lf 17114783987))) (node (node (lf 100617059360903) (lf 1080971124496269356) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276964839618) (lf 139649520484396) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1990819) (lf 9372081008709192351820) (lf 1990819) (lf 1990819)) (node (lf 8523751521) (lf 6789194529629104635916) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 882787995705966614) (lf 1006706695)) (node (lf 35737416622097) (lf 1144026463994478659) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395977) (lf 9297978762848117375020) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873069) (lf 1130504672680280102) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361898509) (lf 3285391) (lf 8560181064089500958776) (lf 44531361898509)) (node (lf 30239992635415) (lf 1080959575597105168) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976533143) (lf 7527091336166825705524) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192074417) (lf 1130538762238869612) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220749) (lf 918821190502998046) (lf 1220749) (lf 1220749)) (node (lf 1564735) (lf 9297969747952281223198) (lf 1564735) (lf 1564735)) (node (lf 2072797) (lf 7822338327135587500096) (lf 2072797) (lf 2072797)) (node (lf 16577798361) (lf 7231952413996934955016) (lf 16577798361) (lf 16577798361))) (node (node (lf 8633859947400709554314) (lf 1135002774548742190) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 123157382692916) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 9372081028500401651824) (lf 15638241445) (lf 15638241445)) (node (lf 3514795) (lf 675618014800035854) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 3375433) (lf 8781695096670051434518) (lf 11208417415)) (node (lf 1080969475564880044) (lf 1080987063388209219) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916691) (lf 7896161321232462676012) (lf 14295916691) (lf 14295916691)) (node (lf 8855504637150434525356) (lf 1130522265537675312) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161207443) (lf 3187075) (lf 972885277557784644) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1144014369366392848) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 8265060178308352278580) (lf 6510288981) (lf 6510288981)) (node (lf 2007157) (lf 6493893499862860808200) (lf 2007157) (lf 2007157))) (node (node (lf 105014031999119) (lf 11544059948) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292319) (lf 963857187447832606) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 9371954901322555981888) (lf 1826975) (lf 1826975)) (node (lf 2072827) (lf 7969885227341442498568) (lf 2072827) (lf 2072827))) (node (node (lf 103915728511117) (lf 100060390514742) (lf 103915728511117) (lf 103915728511117)) (node (lf 57730333745161) (lf 117660629778496) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 137997836746760) (lf 7986798663) (lf 7986798663)) (node (lf 3522833) (lf 8707908115977032499214) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 891794095449096212) (lf 1597575)) (node (lf 91276186993368266130636814) (lf 1008913531800387648) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344237589254090412032012) (lf 139652204838996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621357445551784008) (lf 1130534357749841932) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 42332338626571) (lf 3490135) (lf 9076590809066900946982) (lf 42332338626571)) (node (lf 93091568025198314593337380) (lf 918821190502694928) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771093) (lf 9297978763947629002798) (lf 134704738771093) (lf 134704738771093)) (node (lf 16040943791) (lf 1130537660042870852) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532435) (lf 4832387088) (lf 1107994367903793222) (lf 118208171532435)) (node (lf 94905178124558540946620442) (lf 1144030862041055248) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 8855301946572114755638) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664330421) (lf 6789077433839769534472) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99517413499013) (lf 16107724912) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 9298167906335885885470) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 8265096220299510841420) (lf 1892581) (lf 1892581)) (node (lf 8523800639) (lf 8781713103371979554824) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 792716003158392854) (lf 4630814725)) (node (lf 131403384938639) (lf 138546787188803) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681671) (lf 9371729710346070769708) (lf 16040681671) (lf 16040681671)) (node (lf 68726792478797) (lf 1130533258775068692) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9961448981879765196810) (lf 3195235) (lf 972874282441506864) (lf 9961448981879765196810)) (node (lf 9002857885867424759972) (lf 16912449552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 8265096203806836424750) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129722695761) (lf 138005084799056) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5972877321) (lf 10940039198) (lf 1108015258624950352) (lf 5972877321)) (node (lf 8389107765) (lf 7895981169550786134046) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 9298167919530025418806) (lf 6241820749) (lf 6241820749)) (node (lf 17114783959) (lf 747672310303211528) (lf 17114783959) (lf 17114783959))) (node (node (lf 1035927981531652258) (lf 810743601377476654) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670172895966150788) (lf 11677532206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 9298239993616737894484) (lf 7852597349) (lf 7852597349)) (node (lf 8389533761) (lf 828739302619283468) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 9002893895968383074326) (lf 2617368583)) (node (lf 62126769446957) (lf 1080980466318344259) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395921) (lf 7822284272944942678060) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091621) (lf 1130522264866586662) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 26939175837705) (lf 3195253) (lf 1044936275599687736) (lf 26939175837705)) (node (lf 93696104730989123407855638) (lf 864790088797028368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 864790089333997620) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085498367919587504) (lf 5460866824533992112136) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1810573) (lf 963857187447791646) (lf 1810573) (lf 1810573)) (node (lf 8523358271) (lf 7527091324072197799966) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 9298077853035035983936) (lf 6510338079) (lf 6510338079)) (node (lf 16443580601) (lf 8560117987306438590472) (lf 16443580601) (lf 16443580601))) (node (node (lf 59926403964965) (lf 1144009971319988270) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745223) (lf 105565330604086) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 1130484879457419272) (lf 16443547845) (lf 16443547845)) (node (lf 3227913) (lf 738668409583337486) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4899086345) (lf 3375437) (lf 6789194542823244169252) (lf 4899086345)) (node (lf 3691421747) (lf 1135030264486920288) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 8855401020266358947884) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826572574767) (lf 1130537658700693552) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5704687637) (lf 3441021) (lf 1098986069003206724) (lf 5704687637)) (node (lf 1515577) (lf 1008911876090232848) (lf 1515577) (lf 1515577)) (node (lf 123709622509781) (lf 8265096207105371308084) (lf 123709622509781) (lf 123709622509781)) (node (lf 13724936101522781798484) (lf 639585919246123016) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15101075615) (lf 12080930868) (lf 15101075615) (lf 15101075615)) (node (lf 17114325151) (lf 7822338308443889827870) (lf 17114325151) (lf 17114325151)) (node (lf 6510321745) (lf 1080976068271767624) (lf 6510321745) (lf 6510321745)) (node (lf 2072701) (lf 9076689871766028861448) (lf 2072701) (lf 2072701))) (node (node (lf 130303739076749) (lf 1008906383028650038) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 139650862661696) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 1044909888595886088) (lf 16577798375) (lf 16577798375)) (node (lf 3490073) (lf 7231799298206673846292) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p31076 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b0e0c781c2a583180c0c782f103851b1636292bf870a099a955c05d257a4aac04052bd805a00d40189009210a127495dc39b0baa0ef295cc16d1fbd4ade30192a8a56b08440d852b3a54a1d64958d0872112017484992a110da23dc3ed92af8102051493992ad82ae4022955c7e310a621d491152a9a3a64a9e09f902ea54b4224951c14921054a861ca85f709660f1a94fc23123994a7611881c0a5374a2430a5275a4ea209294cc00f003e177c24d83bc83ef07dc0f68334a52f22bc411528d90e64a3430a52958a5610ca949c5b10d514a46947861b211a17040fd9085086202d2947c5bd0c354a3645788caa517186c944d221250f47ec461400780ee41f403c90870bf601c47ef8003000200140038211017606c40b1882510a621d41e384b1096604bc1759092a50b084c0d852838726172c24183aca5031f8c900c85310ea48821e1c3950785138e1ce920089c3138429484e2a4ff11cc26f527d8dd2177c2dc527b890a0eb293cc06d010945861cd9160a4ef0b6492d527590a6233430b5273806600bc7da52718bee12ec1e3526f915e1f8217dc60b00de0f3a17cc2f906520bea936c041245d47ce0c291f2a4b7061c92d526b808a49a60378088a4cf061c16981b3241a187205dc187042206c405d9265903e1fae47687eaa4c716d42d59261899a0f3a92fc013001e04aa92ec00f0259496e2f7806303650b1e39f8741025d0b0e16383230585227e03d889ea4b315d434a87a6a31b0df48c65255a4aa495e3e087bb1865495661587b51859494e293852106f21eaa099c0410106006405a412f8266006c09751d18e824742928c5eb0b7e1b9c30a88c311ee239c397524f831a012c0d2524d88021132925c901105b236c416409988a6112c04c80d0a49317b430d524790da488a922c1c90445490e2f181aaa483126429a523f8c5e1aa27e3c0a11f8d48f61ba82f2a47703bc09652398b3e168435448898fee10844308888a46f214c466523581de043a919c10b058148c604980d0a45f024c05a442786de109a423c8f5108d48b623a86f4a45721bc914c8f911bd073e0c881cf0055482e02e920aa44f0b4c0d95225803a16e2911c5fb24430e541e2521f872a019c1e3521d902a238e46b88e2a4370a0c19a5219831e18242dc521790be1f6a263c0f7098e11fa90ac8f90fb9484e463883b91da20ea908c619241f06c4906c85f118520e647b8838a4170e541e2808110da23dc3ed520987ea0f6c6f85207839a090a448c8f511214816068844ca4070e6c900c047077947fe2dc877b0dde14d28fec05107790eae1c983aaa3f723dc4364199830a06628fcc06b01091bae3bd86eaa3ef0e4c2e083e7075547d60f783348dd71bac29a51f3852e170c01d819aa3e317041f5861aa3df073404b80d08e3f1c7c3ca47ad8af20dfc3d651ed88be03a23a6c7790ae21d343d551eb82aa0d8c08a81688e1f1c7438785b88f2f1de41b9856b0f5618141a485490f2e18bc8f0450d8ad647a2213c1cd04d60922210c4210a1a109a8f4c77906e61eb28f3c56302aa045c0b38dd58982374e3e988069aef374c6bb8d730f6235d26e9cdd51ba61ed46e84dd58f721efc6ea51e58aa61e5a8f1c4070efa15d434d87ad065618e28f0c7770f2a1e5c37485d90b710236046800f0115477e035808aa3bb01441dc51db8ef21cdc3d585290de91ff647a87fca3b30df48de51d78baa0eda8eac6b70bd218728e9c18f05ce070a8e8c3790f51473e26583cea39b063c30181c0846f025c11b80d0a3971ccc2c6861a871b05b48e18133025a0dd411480f501ee0cd42208445071a14d48d5c54b0305002e0058001235547261458334a38f0a0c17a51c382da470c06851c580a2128c08751c3804204b28e0c8f7118546fe0778130a37b1de43d751bb87360634029802aa373176c21683b6a36f176c21683bea36b153429a51b39186234e47b88d28f9f1f3c47251b18bc6014c1dd51af82da04ac01080d0902323e440851ad81e20cd240cc04f0576043a3e8c7d1103108b61168227066946ae2e0861b22fe0eb28d4c535064e05828d3c547234b100421a51938f6e1ecc6434803a326200a8d1c7790f59468630681c2a33f1a9c8cb519d81ea04aa8cdc0ef025546663de8caaa32f10042285195819e09228c9c9051161464608481030055463e06781cd049146363bc85750d4e1eb20e2c18f0c1e0712468c8ed11a1462e2a38434921723b448551898eee1e5a8c3c8f910c9227e30781c29133241444c482991fa20a244ec8b9113d1f4e3e9889c9093227c45c8848a30b21a44578816a3070d148ba47a98ef21ea28c0c00b000217041d5861b22ff219447c88c4a2fb18bc33a517b908223d447f48d9839a09123eac7d511b145e618982dea2ef06440c98334a2eb07341035173816e09328b8c3250489458e1ac91628feb1f543f980e88faf1f5c3fa516f8542215c41fc8fd107d45b61cf83a10a6945ae23884c0a2d30a0c8b3c1cd06960cd28b2c47f0a69326e1ad83591935458e13f82dea2c3177c1de48bd901e217e47b881a8fb31f6442f47cb8f9622f42ce483591b620d2418c9051061457e077802aa2bb11cc25448fb91fa23ea8adc85522b32414401480b9172202a481c9051205455e1a58202a2ab167446188f71179454e0aa855f06ba05a28a8c4070895) (ReplayFast.packedGroup 6 0x40bc83e85fb0ec61d643af90892126424425a92a10dce0b649544007a116022427e90871ca63cc437f907d0bf61d8c3ac875f2112424c84892ff09661b9c43988af11e21ccc39682c905b21e74817908f000e420436b814520120e3c18882a9056209e4119822b0669001e0388fdf00aa0364472881b11ee1f6c04092bd000e4222472c1872569228e08c83c690d346ac0c188658ad2161a37fcf3100ee40bc968876309fb023484190871e624b5c84192a500ee01c483e8fdf2556034c8af44af8ba218bc369867682eb0b44966408982ea3cc484584af073a18041e784b125c21d8c3ac875f2112424c84886e725e64b2c044907d008e010c96285f9210a40244348865090a172c45788f911ca23c445186ff09fa1cb2979d089205e0224021813b20114b8684192f3261e4b8297bc18f113d4bce84187cf205d4b9e39992f7104921be3a382f88f9f02240218139201112be0ba8f312116421c3e787630eb21d7c8449093212212cc37384af205e4b2c83e8067254221bc47c8865258a022227ec7b309f94b16016804725064212257c5f7072a01949388873115e23c439982c905b24b1483e44ab8956148c25747cfa10e420c3e792e1a5c24222972c0430109189e0338626a5c3022402192db828e40223e7c3950eae1d7484990910dce022401680470086421480485cb053612241d687cf0e0948063a384e090730e6c1de47af90ca23e403392da84cf06c413385c59072206a2c8c5fb00ce480224cc041010905d68458e530b2205d42dd87af073a180496c90830ec61d7c8449091028a172c2e29009210a3ed402883bd01a60f3c25084991fbe15bc22085348b8b17142e5908d25ca421296ec2d103651ebe0ba858d0b12421c02e87af21061d8c3ac90892126051409f92a109664024817887301de22bc47887330592466c098857302da113429784da8f5f1ebc84352b388620efa958c39b25c14ab62c7858d0b1212ec93882d5255321cc9798732917f0ac415483348c4f4a8494b922682eb394c0ba92ad2552420c3b187590ebe422484990910dce189c8438145027e4024817838f02ae3ed40698fdf02da0e340c191ab09ae161a0b8c54502e2161a313c395254212cc2fb886f10e623e445788bf104623c4396879b0f3a423c2fe929f0dae41f40c381b10b3a083431386a8a55b016c02b930b20f94aa63d792f8a44f061c91347afa626424c95487af20f94aa6986915fa5663ed240ec2d305a24b7484947af80b60b4c98892cc82eb420406c80df1fbe3ed404992e70ec61d648449093255a421c1ce92a920fa061c02d85f902ea08340d8881d11f221949589085028a04fc0269009205e262c8af4175a126394c918817502e6111c3d7908f0f3a084c5e552a98ec64aa484452ada5ce1d64849908101b23f7c02e92ad260a41f2973d08325ce4be696c9086a5cf4c54849908300ba4ab497c907d25ce21ca98ad08326271d5c96b5311904a214c43a93068d031e74340530f8c020e74930530d81be034c840930ba39a3f7a984c6690dc1473611791cca60f01749115297a52e21ca982c1870bee4be443988af10464b340d882c905b208348d7902ea55b420406f8fb50c064acc84191d3205e04dc95652f98bee4882972c39d0ba24b860268431077510be217842b0a694b262688534a56f15bc29a52b382864ab2958c0350726037c7da83ad090a4ab28e7c39d0bfe473a952d2cf210548fe2f992208b23422c2c892b2a40348044124229845207bc04b81d68b2316442c68589254a423497c9093256e41f402d92c921061d8c84492b1073a180497087e30fc2214c45788f310460f3c0d884b1041a1cb43cd879d211e1b4c91f52c980b60b4c0d9881b11ee1f6c9728080a56f4b2495b9082a593180c952908d2592421c96b839d1ca61d741e790910ade131428085cb210a475c8dc9303885214d2980c7370b714a962e290910eba1d7c95252ff80ba4a8297ec6ed06694bee0a1900902da48ea964d2d70b124b2295bc763256e422297cc7570eb24a9297bc85311e54bd647c88bf0b3947d609b902e8f1f19cc33b878f23e94bce45788f08f9f1f3c43452f191ee239a977c05124694b6e4379222a5a304fc84452b3a116394c96d92b30c024b4484492d921061d6484992a920fa061c02d85f925c21f844578823036606c409f8145059208348179009233605bc0b8816d0f563f7c108821d2102423c36c923ea553180495452eda11e111c7ef52278bf2489a975c2e903854ba61c9803507594b9e16988af10464b32972d2bd25ad4b8e25882c9026147f61cd91fca5bf17ec90552dba1164234959839d25a2422496d907d00b64b6484192e10fba23e446f87590ebe424c84886e70f021bfc2408483090e421496f9008a5c318041ce8e53010204fc0a2802d006a49cc8179009210a17541de83bb079e11cc250842b09ae14d296fc5d523f94b7626c902ea5b74b44844860125b24aa484152d9a5a24b5e0a49088a42b075419a4735a42a2192398c7350b2a1cc296ac03525054b4e0c385f905b206ca968d2d10ec6420a968c601073a0f3c960c4cd259d4ace845908725664b0484552cf827a40ba966c1870bf606ca965c60323a54b0695e92c1212617dc90552c1a55641f4960902f258a0ba409e9082a5934af490552c791fa22cc2c052c58c06)) (q (ReplayFast.packedGroup 6 0x181c83e908f259f061c10e81b0a52312241d6c3930759208e1158007252241f42f792b3212649dc4128853119a208c30d52b38eb608aa956c43f0a694a460ba9247873a01ec92348718d661862115cf31210608ac02a805900ae40bc97d8fde8457001c8418871212617ac0ba822b2522183c303907d211e1acc933529182ea4a0603c9271873a0f3a438c1750c163cc409e8871205d491e30783ce9f6b182c43848e7830e06ca133c1870bde4b720bacf31000e421c1ca85ed00ba05d413384b125020f1a411c5bf248d08a6319822884cf421c798805d04ce40bc938907d10464a44798805d025e4ab443988af1196239c7da92b8a55b4c1c79848e7800e4b4492490910b82421424d804d11cd4a4600385ed078b0e5416483c52599208e4119086a4e3421c0ba8267205e02ec840818f05ce01dc8e981bd0c1208bc227426784ce424c84381751e6201741ca800724e24a0643988af11964b44923c7612121099e843875b02eb3cc402e80072106099c83e8175205e491c26784b121260b4c8e552479e620174396908304ce41f40ba902f1e62017400385ed017642040a190092502006400780711fbe491c7da91c125214a0602e92b28fc717b494041759e62017400385ed072a05d41e2c82510a60f12133d0831e62017400385ed072a02ec840818f04ce12c41e3887310da22bc47b88cb11e21f6c3f19093249216349568733205e0b2403b81bd045e050c7ef927320111f8e79882672106133c9674267a1063cc402e8089205e01dc13388530fc6050c80492b3a4764abe0b68fdf24e7055c7dacfb524e64a9e0698080878b21d41e248e78736001c2f69249251e16ec959908c90473cc402e872d8fc6214c133c875000e05c62f6922081773cc4003826707ee05c4258872d210e239c970908b20fa17bc09f902f00f213648498823028a40248e582c92336058c0b68fdf01b202ec0018080a39717bc0c381b3104a214c479c8cd11e6472a845d2c9254d1cb600383f7072a17b402e83c710da23dc0a287db2012422c9574171800e3cc413383f702e2239c970813f205e4b2483e85ef0e5a209442988cd028a402407792dba3e2186c84285bf21220adc8e252c9831e4b6a396c0070bde061c0d892d90e594a16063802a9047001c3f187e110a622bc466882323aa4b6497641719e62099c84388e7000e0fdc60284b3212612d481782eb09ce04bc27884ed180e05c460148e79e624a8c133cf31000e4224964839d04ce1d6c3b092e12126424436585eb0b7e1b9c30b88c311ee206c47392eb250a0f3c25884cd0e6640bc960c2c905b24bdc83e52858c1e181c83e908f1773061c9424267a592422479890832582420c964839d1e6204f40a1902f201201e4077923b02620ddc0b68fdf00ae03641e78fdf2106093c00385e70c16183c30382f520fa423c125828304221adc5dc830704cd4bce03c83cea2cb151c1e7801b080215a48b252eb800e01ec03a907d25b23f7a970c05b25c2063c83e52e180b6016483e902f25b70b9c44f52d98bde2392964d0891e62001c84383e325b21d8484892c925a14b66798908302863cc4843805d000e0f8c2f6900902ae3ed493980df01021f8c42988cd0d96187296bc0df01014b1e963888ea5a316fc92452c980ba001c1f192898bda4a22962c60d25d548de3188534a39f07c419a508b81be055c7da44fda2fe4922229d2370fc508ce35391d881171b0430c400788a608cc81780790116422c27e87632112394c0038453073a1804119902f00f20fb484283cf09a615bc8e7423389fa422c3b1908908a604ec80482331e624af603792e4846713f4119908aa39f17548e744d589aa4b22954c079261d473e8fe88df828a4022222c4450a6921c61ce807909b20f3a27ec87109fa4024021845324d221c227ec4fd2112051c841481d8a9a12a2396c21325d913f684184fd20fa114c8458601073a21c403783cf103a12c48e790930bf21d7484886e70e6623a447c88df0e5a4b94842900905364a92438d08308a63cc443892a8a56b128c1de52a99e62420c84592d908a547f602883bd0776128437f487180f24b3a27ed08308a613f4844887125b601ec97244fd88a6422c03d9083261e40bc27e908b23fa114a438c8711e6147f603d92d890e3422c229807b25b2420a229d08b210e0e54229805525523cc4035806d205e41f42fd91fd21061d8c3ac875f2112424c84884b505b221c2955c6d70c4947f69548f31255647f484452ab88a64aa4798806d20fa01ac81782d1210e17ec02a839521161d5c3ae9093212212ec438c6e70e6621c447752a9a10e001c84583e107ae4224842876322be21328fec45300d6050481748cf91f2233a229d087000e422c229876323f9114e843845323fa001a37fc4010a69114e84386ff0117022c798444f889e14ac22952a58b96122438251fda1120f841e98f310e5a4212438c8d710e20f223f4c8f70fd1235647688d48b8b171413251f5a3ea4022133c18704cd1bfe841800721160f5c84286ff22bf1754158484d8dfe420a3e7c16d02591cb602380848dff050c80444fd8f9e3cc2158c49d23f90aa6482884d063d08ae8178089a10604f47984007a1160224003807900de40bc798822b04671d8c968422b80de3cc403c92a4800f022402a908b210e13f4003806b00da) (ReplayFast.packedGroup 6 0x18c13351f1a3ba1b348f8528d82ae026a910d2210d6a4a32957c8c3254747ec8b2529d8d92475a94bc54708654a3e08280faa4fb16fc30d51c18072470293dc6cd0b1149e62e583ac96bb046408b8b5ca4e7239c94b83c6a4d31b2430c52678d921622932c57706ee05e2931c5d50775470e8e180c0a4c30844482525b808e49a28e5c2d12395496614280faa487222c433461f901a147a2c4c61f0b121872920c5db119948fe2519160a45b01bc47652238af205e2908c56b0b0d483e20a83aaa3fb1d7425651f588ba30228f8d20d23ad47968eb85c1007a23148c383aca3bb017c96c51d98bde06c28ebc5c10c31474e3039270a39b017c10881b124ca03028e5d165252e46c28e1d265035d470620a91f690eb21d48b251af8b7e187a8b1c5290a5e1132482c0bd24ca06c243ac875104a06c247ec23111f318240e048e58a42239247ac569249923be307927091db180493848e58a4a11323c7c5d90f1d236e1cd91fc91af17bc933488f8bde223a045c5bd011523062f788de89a717bc26948b980e246ba457c071238522b63be85349153016c4724797873649f238fc7770e3d14363cb850c82cb05540b2416b82aa05aa3c5c7730f15065e0c28196833b06140ce419b830a066a1d4c39307510ebe1c983ae90c30c048b1416982aa05a20b3c15502cd06d60c381b4835f061c0d743c7872a0f1a0d8c18703611e963ba87a487930e541e4484b90c2212a406c8611019200643088008fef21843fb489591722252443c8b9110d1ffe45c87fe801b22bc0064873915e21ca442c8db110921ee46d887a8fe7236c3f9487991ea21e2420c8f51081213e47e884e8f9b23f43e6488191fa2202428c90510a121164828844914f235c477488b91da222a3f3c8f90fcd1676460859c8a3f22b428f48a59152147a428c8a50a3d213e453851e863f214418f47cd909e0c7a006c7cd001946e62d8867480c3018491f51b780f2498a8d8c06725990bee1ce82faa343063492144c78ef648b21d0c3a1098d45a63bc9258a2cb019c91150938eee4792848c39b23b9423e1cd91b8a11b0e6c8eb508b80ee474a11bc073046d1bd63bd86f483af06440eb47a78ef21e9a3d5c7790f5507060c781c0837f063c0df41ab831a06aa0d4c18d0351069e0c681a6837b063c0de43b987360ee21dfc39b077d18e63be86388f2b1ddc3ca47938eee1e4a3c8c7770f210a3e0c9828e88ff0e8423f41a5831a06923ccc7770f310eee1cd83ba876f0e6c1db43cf80ee0f3a119c5750465422603b92ca84530644114508780e647323a6c3790e991eb63bc87ac838b01ec0e25085873646c226bc32f06560bd2105c3eb09ad081610283250415420e2928450a1031eec68850098d5a1852455c51f063e4024455507d8d321b8a729c39d09960bea47bc62f0ce5228e0b1818290db17b472991c12491206e2ed92b08367061c2f683952492230c47b881b10da228c0d9502f86ea45a2804c8b910a13f7e021927890a70a440874007811a001a412c85310493cc61bd81829ca7061c1ca881b10da06cc97183c691e70b8419a48df830e4754109920e919b100421c489f80d20212447c18704261adc908484da41a1862411c04723f11f862b891d889af00f48f8917f11e5134e913920d0c350f3e0c782f123410ef629784e48387063c174860d037d05d6200844a8177063c0e181c105c208b2044c18f2589001e798800702ea0fbc1f183f7210a421c844839b0112015402d805920fa40bc307926081133cc4003817507de42141cd83f721120f8c84380bb2102394c044849d00a247741de85bb0b46169c2cf85db0bbe423484883cf0962132c2669093205e17ac96086e70e6623bc46b88211192496c30b907d0d5a01ec94e908e879f4594283408981123cc4003817507de42141cd83f721120f8c84384d3099a01e496483cf20fa179c303908f09ae209442988cd0ec242442df872d8d66185a26bc39b00f20f3c303908f030e179c0d981b10592087495c812e89a747d479840899e62001c0ba83ef210a0e6c1fb908907c6421c269849d00a20ef42cf8089205e133497944d3909a3cc2175c8fd111d05d6798882320fa016c003882320fa17bc46f839d05d612c40ba90891e62420c804889f205e134c26c84d700f2424c8e582c923363f7c84287e10e593f7e00391f10fc3232c45787e1255d208e46f882302ea42248458f3091e70e4c2e0927a91bf0bac258817521123cc40039087072a17b402e83c710e622bc46592d1028a4244804924923e216ec842839b00a24ad2396c051000e394c30d928f0b7616fc846909109460efc8db930285d705d48448f31000e208c47982eb212617ac39680ef11be01e496491bf20fa0b240c3805b0366209442988cd25b5237e175909302ea422484384b318091cb6798817511be4222175c8f310463cc41759083201246fc02a807900e2421c7ef872d24e5420e0ba9089028a3cc2479d02f113f05d4844813f1e61208e0ba908925463cc2115c4a1248105d605d90811e62001c7298175045612c426584cd212640bc02c813d21064b048e5907d031e01ec307889f03820b8409b822d02b240221c6c5eb11e508ae0ba8f3104564b841158175017642040038e53104640bc03c92b3212617ac1c68fdf0ec242442df861b118623dc40d92810c1e))) (q (q (ReplayFast.packedGroup 6 0x1f47e4802f00b2000c30ec08101c244fa001c4c9229a000c8a585e924de232c89f86b50c3921c615a81a88d07014c41c44c98006452c222c08d01263e8a053c4c9098a14d203ec003229602347d1807d01270fd489f407d8006452c049909b0b8645342f4807d014e49bc465887080fb02347d1805500b2016c02b807d20f642ac7fc8003229645340b69231045e40ba053c445011a3e8c04080032296024c84d85c3014e44ac8a685e9011a3e8c89f86b501b618647fc88c300ea217c0ab902b026e050c907907b21d248c496488a8812711140468fa301263fe402b868311a702043f4c0db227d1a0e0498ff9229a000c8a585e90fb649bc3f488d31196431c35b86830c31483e0468fa3026e4d5a049c04b014e44ac1ce818d00ea024c0158157205602347d18ed7241e431c0f9922f0aaa078407b9336a41f4534001914b227e1ad40468fa3049e2ee60728bb88fd3012c93788cb0fd147c610e91d8888b02342228fa2a05f44fc35a8bb98dbe2af2053c08d1f4601748a68003229617a4053804d2226170494d800323e2452a454c20d23b242aa3f4d14d0006452c2f481f3034e16ec30d47df893a4242053c08d1f46029c222c031269d029e89f808d1f4601748a68003229617a4053920b0b76170c072909b25f6431a053c5e92441000e0468fa30006431c05380e5227d029e222912b0b424534222912b0006431c05392eb2155029e3ef9113229a111489585f3011a3e8c0538ed700e61fa484d803324151fa6029902e8fcb014491f47dfa29a111489585f3011a3e8c01a920a888b02347d1844500b2016c83d933b215511169a580a7227e01d40468fa31dae1f7c222802d006600d4017909b22263f242eb8839210a23b4250842b256d1f7e0468fa307e60fa497c9144888b000c863914d227e1aec0468fa301021f743ef918711161114343c1571f911116222804f00a2426c9079112888b11ac205841524c6444a0f0c441088902f62fa8bb8814f000c863914d011a3e8c7fc8057042a036405387e9017a02447e481571ff21a1c874808d1f46453400190c7014e217c45490ab21124d02053c68721d24d640468fa30006431c06c8057229a1f6c3f2808126b63f2404880a720564cfc09b912b20f617cc84492612155029e9ad8fc9011a3e8c9a293590baa01449a883bb2136102c0f080a6a6b71684895933f269d4d660468fa3005a00cc018909b20564d462eb9339856606a2343c08d1f461a1c01a8031222640ac8af9338915317d445452bf85324d42343c003218e453410a808d1f46036402b933d0fbe20ec35c92be8d0b1a142c98686a67b02347d1808102924cf29aac14321d14d462e6819aa41f173c9075333805e482a001d33300063f240468fa3227e038455953358be600bc070920aa66702347d19335266643a499ed14500c24d548895329880618e2979c28305ed421e2e5848925e501860468fa307d244fa001d13f011a3e8c99490e9000642ac8438ff901b64d4499c808d1f46421c7fc8057229a4d64889803501021f6c8fd806126794d660468fa326ab457c9a9c14320554d460468fa307d20f741f991132256451402685d5107201ec9a84003a1d245340468fa300b617d49a98ff901b608740d8881f0fd602f4001934907d20fcc0a19113228a457c8155353a29a17d49a99354a6af05b483d5355812602347d1805b21d24d540b6935700e20344895820d10e94d5e0468fa325524ce29aac1ad21d241ec17c82d117c14d4e0468fa307d20f741f991132256451402685d5107201d49a8c50111d94ca6994808d1f4605149a7c15720554d362ea9112a6974cfc81553498bea016c06d821d268f020490b81b0a68b444c9a1c76307da45129a0d32720f54cbe046932f1f454cfe0468fa3026e051483d92a922894cf6895808d1f464cec83d813d027e4ca4874533b811a3e8c84492a921d24ce60a49144a66f04dc83d5291a522453a99ad329266702347d183f3227d4cc603b902ea65f0514994532d811a3e8c09e813721d20acc815532b8c1e0702994c763228916860468fa303fb0f7489f40bb83fa07cc0d3924f0b3e168415380bb045a00640df81d705c60cd2993c137205507f615781fca64b222c2355323882a3002951d2a321554c860368498806f00dc0f08198a63f00f414b819aa63b01148fc531b9122229298cc5e103514c5e1329213a426162298ac52109bd4c4e1a59174a623175c0d3530f9196162295bc473256d4c362a688cca60f0784983530ba55e1862983c3eb260d07f60fe81a4a60f173c0cc9185075940be30185d7258607040d4902f034d4c162f181a8a6070cac10352ff8bc6069a97dc1f3034d4be68af9112a5e71ebc1d652ed80d24b928f8c6b32299214e01f83ad03361204429443d8bde47c221bc4370a4a10f2975c5fb00ce084c43a48f98cd21b7a27ec5c109fa470211fc23f11f14b2e2e092cb238107c638485b8812b07c43198094a5c70db41c846838b161a0a970c1d50b714b76294852f08a103061c188a2817f45fc2c440098182002405f4683842a1a0a96dc4a3077d4a2e2f685c125154b662d48672a59b15dc0bc4095812a075a965d17f0c294b16252810ea58307ec36d51f7882647da921d24308d515b62b692b98a8e161a95ac40108654ace361846aa56316f435f861484cf) (ReplayFast.packedGroup 6 0x1292157c32b04050a8e28a842283bb077415142398bfa189211ac89d121107f62d886728367013c0d24135814202e4129816b23da02ee3f98808814b11c4455402d81e20a3a001c02d0006111c89580bb000602347d18135229644fc05286d7218e039455940a5826a452c89f80030bfa00b403e90ab0bf602ec0468fa3014a426c0198625181216ec2ea91132416118422241778ad61eaa09ac0a52136170c05d808d1f4600cc0168003026a30240d98177101e06640ec8261218e08d413a41b381762aca0bbc0bb047104d6052909b0b86000c016807d215617ec05d86ab261502ee0168003088e168489540a5805a000c0468fa3014a111c0fe912a814b000c01680a5088e44aa052c0a5000600b403e90ab011a3e8c76b81b32296175c05d902b00620f14250859120f618dc15382b5055e453c34381a7026a08fc889839b039e0cd40bb82e5025504d60468fa30bf6016c016886310be47ec8d883c7059212c490781348d0f02347d1803100a6421c8894637878a02347d180bb205600c40d9914b0bae000c016807d215606a402991130ebe421c8a74591811a3e8c05d932689430f140468fa3017640ac0d9914b0bae000c2fe802d014a063476b801303520a9c15a82af266e00a401080f70dea16e431b8335048205dc06843c5811a3e8c05d9355205508fe2449278817706cc8a58003014a00b403e90ab009e4d4405d80ef0bf602347d1805b005a05b43e7919b09620b249394239800600b403e92a28367000c016807d215617ec0468fa300b606cc996907b047246c40d882c9041a22e211cc003005a01f42c890aa836700b40d9907b047e40ac907907b000600b403e90ab0bf602347d1805b047206a41e2925e847302347d180310f5e08e211fc0a5011a3e8c001802d00fa42ac02d804f01de06a42dd886c836702347d18003005a01f4855805b026e40ac02781b2814b02347d18003005a01f4855805b001e01d4038912b20f602948a583e3265a06ce0d485bb036502ee001802d00fa42ac83d91cb21d10296016807120f6003c2eb932d035101f6039823e80c3170430d402d80c202347d18ff900ae00b4889803500fa02043ee87e70176055c7e48091014a105489f407d80fa3fe2030c02d00c2444a03ec08d0fd23e8a01bc2a9104e07aa016c02d1f92055c05d402d8176014401690ab1ff202347d184a1229617bc91f914f0b7e00dc8a283f700fa114c30d40378942452c05d8051011a3e8c7fc80d3012200bc02b849d0772102c34387dd006d1a1e0468fa3005e1f9c05244a18baa02ec02883bb080202ec2ea8051107212841dd809d087102ee0468fa3205602ec9aa46838096069a05dd02b011a3e8c7fc87e9017511163d783aa81774cbc8a5802d215617bc0468fa300623fe402b8445010249bc465913f253a444c93485bb0b8616fc84d914f00a621c2049c5e30d0500de0498080805b02347d1802d22961bb4874908920f64c9c016914b0dda43a484483c3213600dc05d91128787013c9a840bba0f602347d1915f078500de016914b0dda43a49ac808d1f463fe405d90c701b2015c01b881724de4d0c0404037805a452c37690e90ebe453c2e680bb218e00dc34346ed811a3e8c05d90c70dda426c019802d22963fe402b80d9267a1f74408814902864514815915f2226055c2e780371f911bb60468fa3005a452c76b86ed2662013c9a946ed811a22a47d142b98dda0a3a11ec5750f5508e62dd85e30bc24a44889402d811a3e8c0018609005a40ac11c908b26a908e60468fa3268200b6222808d1f4602ec8638ff901b2000c30480571dae00b403b80ef03824b0c11e823905ce0bb419a90e90572426c01985c3254e02043ee91871022214c95f819b2226453c14891c48573013c15c8351034900b6222808d1f463fe405d90c701b2015c83d902f24ce45340168033006a426c9829112a29b02347d18ff900ae02ec86380d9088a02043ee8811253e426c8a68686a53f11140468fa31ff2015c05d90c701b202043ee918720f640bc933914f0b7e000c304804f034a06a42f19113075a12040878351003607040ab9174a4cf453c2df829125f21f74408929f0336499a94fc08d253e3e8a97cc08d1f46020494fc03324cf4cb484d502fa0f602347d19267056e40ba933cff90176431c94d909b254e499c94f52a7811a3e8c02480511f92444c8a683ef102e49bc03e529f811a3e8c019810f0902128c24f8157222645149838fc8a537013c2f082bb0351499e00186091dae006c07881c1047a08e40ac8334a4c3226c25e5221809a0ee28a6c5c3006d234e2f18053077d1f6e937930e8993075c19a44b58c6e075a1e1c13f228902ee00186091ff213248a5929f0dae01ec03b912b20f6234c05d87db23f644ac0468fa31ff2015c1e184b5228a1d8c817c13d21d1234e0468fa307ae4d3431244c99ff202347d184c9012602ee0468fa300ae01f47e480bb213600cc46940bb800608c4304808d1f463b5c02581c1017601dc87488a9827a41ea264c08d1f46024c264461d86f21eaa264d13f24de232c933407d805e015c9534003800622a483d808d1f4601f402a805b00ae01748558ff9225618748a2816d0991187626688ee899302347d18145029240ac87482e7233501f6264808d1f4601f47e4802f0c3922a6264808d1f46)) (q (ReplayFast.packedGroup 6 0x507e33486daa83b48c4007922ea8370d2c33181a1041150662ba86952345505e08081070055456e8ad8164a4670d349195415818a00aaa09c32f064a4b82a08c32f064a0afa061c0c3005534e669c811716c5503e14386f494f30afc160804f034d1ffe3ff885c94eb29d453c85b8a3b70a1c38691da8fc31cfc3f0540d880e18e2a05c2850055502638c8766a80f0d2c8b39177050e16e2a02c21f05ae05923a5c55502c11d263a58748a80709745d854018fae21729ffd3d727cd4ff6297844a880b09149fa82488807100c20281d6a5c345dc9708334a7f7074c05a4c3b84ae097461d53f980964c429fbc11909814fd603992c2a7e70a1c19a53f1817205aa9e2d3c505894d2e1cf934a854f0d2c15353efa2b60e1a9f6c04d077d4fae0108130a7d3095c5e253e7a7be2fe29f2c8bd03354f8e2ba87a6a7c301a491153df8f7e30a29eec09703ad320e131825d19054f2e2a693ca854f080c1538334a37b15e41bf91bca7b7042c0b053d984c630a23a4c7490b714f5e9c88182a77f192c9df53d58ac605aa9e9c3510166081a9c6c0b927194f4642a8386a5f7012c97d53cf8236158c0b453cd8a5e10ca9e5c34b021602cc0b053c9813a23329e3c5b9278206e417a53c5865e08229e1c6f925e94f0639d87450b714efe05081eaa77b1a2c34885b8a77715bc22853b9869609b40d081cd04054ede34686930b71499e2aa9266826b0d9c09a528987a24a228e1c05f23854ed62b4939aa2e30dbc8b8490580be24129a9c5ef26a5076e19e81da89fb0f6c27e443d87ce10f2945c3d525154d0e38d9342a74f177c9d35241880249029cbc55b272d40262f49008a67f16fc99f536f8b9a4dba561c25715854c3e2b1930e8f9f01c43e751f180b647c29d9c569232d4ec62b492b8a7270d3c9c9538f8aea4e3a9d7c54711994b561f692d4847f00f411f48a9868222a29d2c57727494dce1569372a5b7177c96d52ff80a64bfa8a6c5572299468602991a0a75b04240b053438506042c9a153ab8e761d14983461d8ad618729d4c33904ba0e1a9d3c3b7247f155491f53a586f6033c0bc53a3a17e04fc81f5241a48210d28a9c11522a54e8634b87ac9c33386429a539f824e49926eacdd502d14e760b580bb01d54e6e22885250b0d4e662b1811702d145e68bc8386a2e309bc8b88390a72f13a48b553958af20dfc3d553938e2a1e4a9c8c6950f594e3e350873d0f4d4e3608a8164a71703a43f687ef22b22204151816aa7131cfc3d353878a06161a9bfd37f08a108ae028822b102d4e163389092a7071a6c2dc53818af6060a9bfd23100ea112a9bec37d0d2e1ea2980c73d26014dee1bf85790f5a1eac3479300a4470dfc9115379863a0d649ba8386a6ef0d6412881c9070e0c7c9bac2cb043d10b6214842d0a694dce07882b8a3b3016c8ec52db80a24b6a804c5bd20114dc62a68401256d46fe03591bea6df0a740cd484d909a06c29b6c069089921d60338874833300fc2e78198a44b007c91248758bf621d29b5c673016219d298fc5cf263d4da602d888e91bf17bc02d88dea5bf00bc96f53678fb602029b2c30b025d4d860259360a6c7014c9ae53618bba07fc0d3535f8db2174433b535d83ea3fe29adc76305814d6602d8080a5970f9c9654905843a17d448253578aca05aa9aac60b24e14d4e2de8618a6a349545fc532b80f64caa9a7c82d10b54d361878390a66b0f7499a45c58426171405e534b873a112a9a2c5d10da608e2568c7090de92b2e384879484bf097c5618ac504aa2c02561c25104b22b2a12fcac315ae097c56845f38be6482a9a1c30b05814d06033888e878f01741e3533f8bd6186a99ec6750eba1e5299dc7130f294cde3ce8d80a66316a433c532f8e6a0202996c83b070a09a210ac21501aa099290bd21701014c9e4628616a61f045c0b3471f8a9e0d3c38f530b82160c42983c6550cc216e297cc5db0bb21292953c3550aae45348c4870925214a8e42388588c6b1df431a8534a53f06440c78242821b043438d84aaa53b047c092802aa527074c12452918cbe194c2dc52798ab615746b85273880248fc21952698fee22ea933c1610fca10da91fc5df0fca20e491ec0af02c1483e05b8454877b15bc1de8454a3db43e47c183d7222d472e1e883e91eb147162a88713229945ee1e6844ea29f029c226514d86aa1e528a5c47109da123a438c55710e1444e19c82512225092e39f85710f55091e125832b048d451639f9168a27f1cfc119512b80ea49c2889c1c903d543a63328432a1371a5c84d50c78fb2147a855c56b21370df48d141bf8c1a06fa843c349231141ee03981bca05f4bdc22748ef9f6a23bc17a502b8812026a7fcc5dd034d3f262d592928ddf1bbc23f402d8de200b27d1c715057d3b5e44a822291571d043d54895901620da421c5e10bba1e6228dc27f06060a8441e88430552225428d848e9153192c2a1878a90e30d548c4429f905220fc43841db863a076c14f489d874603f4246487183d60c74150486d8e2a1e52289c513091d16760db923c801b00342ce48538cc6195c2dc463786a618da424c28305811036206848a902f176c41c47e990920b7a3d7c3530ddb15243ca4687908e201a31bc5490889168630481be8b2311cc26e44a1879616e20fec5a303f911163339188878b45ec15042e588e6) (ReplayFast.packedGroup 6 0x72412994ab18560d040f58827105a4564480816b0a121e2a443c4f9074a122c28c841c8807100c19a451d8a3a52cc050809d069a499c608482fa7e24e346a0451d8a3a093c0cf8bc50dee20bc2aa8c111762221c615482f8dee067c5d881c9185622a44178c108a3b2f141a6839106521472443c1c91151147637b819f0e3214745d88887069a0234a308ee102ae02bca584887839230444548c2a905f1c6c1a692728a3b067ca46403783d600dc417851d110e108a631c25704a6318aa5fc0b9271552f60d682f4a97701c409554b98a024572925c373249552de2a68432a49709d41c848a9868222a492593bea96b15dc8cb54b3833e2ec2a58c1a7057952be1b083691a81520e1b39159106205ac111855929054dd640288090f9a20d49ba54ad8506524c03982f6a9570d9c1b48ba0a9530dcca0c54a788a21a442dc93070bbe10caa52c68f0f510b3616682a8a94714c429384a6a943038477c548d978a094c5d8419f833e453438a819ea8bf18ec438520f91021fcc21180e907fe483aa2ec42328931464247540d88e237562b18dd48faf1f5c11153d9a7b22fe29f4c777272a1eb42bc860528914f860698f46a39f4fa45fc504586de0e427fdc667055f0abc1c84fe78eee0d2c2ab914d10e20adc15591cf02c13f8e1df88d3009a08027edc36f04d60e42156c34b270a1ddc1564fd982da1152156c557229a21c432d81fb0f1e0ab40b04fd18c121aa239dc57523461eac34d8748833f1cec0cf836f1e613c6e9f08806833f1cec0cf837306fe060a0cfd45f033e2fe2165c6210ed9067e39d83890e760db40cf85a1037e41ec0de807706da0dc45f4943f166e30b408a8fdb0f3a3f620cfc73b06da067c5f442bb88f21ce4386940e8433214ca0685b8833f1cec1b88fe306da0d5c195832918562f14a1f8b37185a4fc42b288051016242408a819f04323f44a2e94611de9086610c82130f4a0b4c7ea945d1df203947f442199fc23f4c169812f28ba3f9c77b84cf02923f920cfcb37022a15940aa8bc51172067c10c90331e36039481b4219843240ec78f80e5209908663b9834b05960b4c3d2821304323c743e681430f0a3fec82282bb29195276a438c2a9fc70e2c39dc73b231a3f8ca4e8182a93f11c46ea549da93a1cec0e691951fc635daa4ec73b231a3f8c39d826d1aed526e8ac8164a93351ac59b549780ee4e927f1c30f1fc552561ea8f749fc71cec1358fe2833f01a40cf549385060bca9f0c7fd02a11ceea2f873b17f101ae03593e0a9230e9487b473b861e1ceaa46c15704011ceea2f873b17f1522ea0a92cc8e771cec7f1c34b07213e9677b8fa501c23f8aa44c5210a4a1152a42cef71dc2035c7a6548184b630a28f7d1ef2462081aa12c27d0f99479e2b7844a833f0d2c97284990106067c15e8a75865e080239dc73b28be0e3c5fc473b9856521439d91e714e9026e19a8533013501ce30680730381479e14181ad04e2093c1a58bc51852479ca1f8b3706ce1ec461687790e9a50944048835043e071c19a51e784e230a43d88c2d272a1eb41e7807d244529d639d948504e230ac2d081bf0f52521a39dd485185652248f3828305ea0bcc13894810e761d1c3a2828328620d2ca19922514ea04b4a458029278150ae0348087002203428f3d489290a09c46158999132a50fc5f48b37290e0454125812f184250ac7e88fd505a652340858c1909da479aa46d1db132a2664a46542b8496476c3bc85752706468ca1584430202042c0ad948f88fe14d2a46d42b270715d49c793832345521ea438c28a9171ec454047d78fae20daa44c17b29093c1e78387811e09521e3d88c2ca8bb0d2c0358083033e5172a42d45f17f152061419480a90719ec8d154818e820bd2112c0b927e219fc1128808a8ff0bac3fd547d837209127ddcfbb1e9e034c7f2545f8706517c615547b908a1fe234ec37d0d3951e63a09394a8bf517c9ef547789f2054aa3ad25f23f151ce13681cd23294ee633193b8a8e3060c8cac37b2329517ea2f8c2aa2d713b48b542dd90622114110879d05b951be3a3812705ed51b608a82dea7b715449ed545f8f6a517aa35c56523d5070e0e185a1038a06f483d946980ee0ef2a33c0b328cb15544665463a2c61372a30c07f180d517e0c193911859517602182bca8b70c145f45459a43a1c12a2bc82d10113b5e33f8ed6a32b1a648ca5455869e510aa29c6672725514618a8386a84350840f4469d8d461a74a03544f8e2a4532a26c09d014205842aa8daea6f71eb4344937aa717118429f938aa69f4ea49a79112a897199c4385425a84a2f12a24d16d23c119f61be86a3048a18348de41cb839619f4111544786560822a22c575232d510e3329092a88315d434a937ea87f2f1405c8b36a87b116c1d28420a87715dc34c80cf232d502e0c9940aa87309b40e6837d0d2e4df4202860d11b150de20d90caa86b0ca415e54338efa074419a54318696068438c82bea80b05548ac8831280a0aa2a17c56f232d4fc62b293f0a8035004075542d8e8208f2112c83504491d2e059874aa857068438c82c2a85315d48d147f58fea2022a13c0e90fae20baa0ac0cb2829456e8ad8386a84b2cdc9ea8c20a8470d9c0b55285819a4a128b3c28522cd030e06480c2a3cf11c48f3523d820e48f2a10c19505794f5605c836727a9)))) (q (q (q (ReplayFast.packedGroup 6 0xc7413f8b6329823272a68c0ad02c1533e3a385010ed152f640288090f9a20d413e94bd043d2b2e1a98acaa9870c049f74a7ba2ee0d4c53d4a7f94fe530c951c353066934fe18092a2847708ec69f54cd8bba19caa65c023003a034291fc31d04fa48fc10f54c9914e1cbaa63c301070d531618182de8de71bcc23d828e973f1ed45cf50838a42420a23ec47d0de9530e2da8029051d530612d851ca94f1584a5354b386a64e12a58c6fb25e952be1868390a677153c99d549f8b3e1aa2a4bc66526ad524e33287909a830d641af8d40a90f4c04a3ac55328e952163a281f0a9030d243ca54758cd6424e388879083e3154c84987950cb219ac0f8451d86ce1472a16c6010b714f3e3898790999f52bc64e8365199d46561bc942c9a3b1bc48ca423ba79e347204bc23b012d51c603f814ca8c70bb4121545b8406513602594218bae06a29ffc28b27c31c2c2634227844e135a9e7c7bf1a794a8e9518860a6af1a6437053518c064fd2951d2a3070d4c1638b876ea53f0d8c9e7529397ae0c0c5f4521586f65212343c0532609046e08d856305be1a1c0b4519580260a3a822c26f2089422638b85b8a05f081c101804b26313d56a408bc48e0f1d0c1e586108e071c1c2c687029ea73efc7ad80d31fd13ce67db93e11fc1026ea27809a9cdb18c422a4e6b9fe23f140698f808d07055c3414d758032003c05a4c858aca0dac0b44c8386d64d5a61dc6990b3921d67a48f530f3a3d54044860b0bfe3ce47a58f5107aa21d25cad45b17f12a1634c91968a13381c3c08e02833f0d641c3409b8a122a140c1819f013609ec9d09350950b30ac284809b231a09bca434a1f9ec251d482946dd8bae174c161467d8ade518a083c0cf0cf9026e284918d0136041c0c1819f0a1235dca1d9195019e4e9434c81d5048e422484586dd0b3e19e250dc119022a2e5233ec699048d02ee05d81648b3b40bc12342d78ffa201a083c30f013714240cf834d28420b5c1418375242a041c53d8a7f0306527c04d4107a8420b5c284819f0cfa060c04d918d143d026e50d82830b3a0dd41a682c1020e04040ab809b0b4a29e204dc02b0186074c04d4a1f94362a14141834d06ea4854a4f4a1b86ea063c94f816d292519f6a108bf88b3b048c2ce42d7a842142450d8d770d4e142450d942105ae0cbc0c18d770cfa52c420242d7a842287c6ba8d3f06b2067c6428305275221643fe88571052286c6418e6b1cde39b40c1833914fe29eca58834d0a120cd40e381d30f9a30ec7db944d01fa041c08080c300563f840698f47029601b416b909c943f286ca1093ff1aed286e50d832f284251c42844a1ba96250841a68509033e286c53d8a7f190a34fc6ba8359067209740c183051cde4ea419a8857038e20a461d8fb7289a041c08080c31fc2035c8564a1b943646342844a1ba9625084284818314361a6450f834d057e06341608101020e14240619293048e525c0154a1ba842142438c870d2966286c50f93b69437286c3da8a80a9675084284834d29624854a598a1f943e2a163da8a84a96752b438687190b72188437154b1a8423cc428454ad8322063c12253e9a50a4fa2858c407256d41fe858907f03ce3eda770c2bd1dc2069aa55c5652739529e39587a4a93f0a0c38c870d278d48563be92148d3f1a7c35285b8a93b16a433a548d8b3e101208ec123023a00aaa42c0cf274a51be98780770485508628493f3868641129f4c247252606dc01553df8ef64fca9c5cbb104c230a2987c2490486182496144b5869e21b204bc09709693ee68bb930e9f4b52147d280d301b63ee2987c55710e24fa431787ac8a13513c284406b80d6021291ec555069a48f2284cc2b0a1205ec9ff850902f64d42939d2e509320582284c509061e060a933c473103612b2925c47b0a6948fe0d682f29daf191c76b5225900e1ff40a74ed781424e2a250c451089e101c2504ca786ee51ba5a3c71b246520be38d8551105d1a0e7708683057923ee5a38ccf28d63272284c34d1dae1de4284855710e223ec1bf87ad22ee18bc9f445099856329c28493de91570de44554ee1857a178416045098a124f5c76bd44f185a329c3da8c2a994f14245fc4c6380f204c261dc34d013a055ca104b8d8802114434594a6863f0c7c9f849019876318c65348fb83061426a2785089153456498746e98ac613b4a4f4509833e14241a6924b0dd1147605c851c905f042ca5c46e98a12527228eced727e11426a548508863f202c18f45098dd20d340bd8509296614740aa819f105a09f41418bc5039252ac4178c2b100a1dcc1a087cc905b0afc2ee8a788a3b1474374c17b166d14765e2817b295652cc284819f291a14744028829039205541a6819f18561dcc1a093bf0f9a304413e82bf05824bfc0ab84368a3b4fc46164509a952147431d8bc50dee0d340bd94b304a607242848b9f068222a45c185550dd2240441681eb013a4f6c91f91a48dd31bdc3c585410e362e32284c34d02f61bdc5e2851d0c7652cc284809d27b6028405c81c904a652ac2ec88fb05060db41c886d51dc2202440388350fa6087c0d682f529261c9437481110e8e1d1493385550caa0584912923aa4cf36c46cf8da70aca45aa770c0b927e24f540b28db11b92044420094ad277523eea55882f185620141a088fb0f16150460c45098172) (ReplayFast.packedGroup 6 0x3b7607280e31db952ee30785b89fe313ec6374fbb9fe242fa7d5cfbb29763c0406f8faa9eab10c47aa54f5879e136aa79c53b0a72303a69ccd391fe2039478051b3a366185aa75cf5707aa3d6285ed0b907ae42f286bd0cd07ae435a943d2870791539638c94e49ba337441dc54e58342179210cc5b903a208627f8cd391fe14fb68908f6927da3e327a5cf511e920f547a554d38b3e49c2a5dc0d501b23ba2a55c25318d1529e1e79265037d52661948321057d523e2d081c106ee048c966548780b6235aa42c021002602d29f8c18d27e151862968533089550fe29e853b18294f6e1a693daa01f11dc807543780fe05429fec3ef21ed4fae4928457124144869f5910307ae44829f8c19104054fb61ea8f76a7d70f8c1f790eca7b314ec29c8d56a79f177433c4b0f962e115c58753c589ee2bf261bc257186d2c4629d8539162134f69fe84e4956b024c8214ab3956a34f455953ada10a0edc84885df05854e2e2e985d7057d4e160718ee8a66314f429c8d66a52713dc2788d62a51f2b3c56d8251160937460298dd0a3c73b8c7a380e31eb545f67738f8508363d9a597c521165d42be27b8c1e850b0a141988287291d42261a6940b05820afc0c69416a087155421948a9915222c2807c285251d40362cf93309ae70acc6b94feb8a7a14ec58a4fc18022003c0684d4988be35227dccab3177e095c5f84fafa86e43827d6c5db076d3d562ed93ec9daf200c0b44ab588ca115c55a4dd18696013402893c49b8b49c42d5847e89a313440f04ba995a609445634907920e2ea26b9d085056a12aa69cc0d901ba3e025d4cbbd1a722eaa483cba9120d34fe3349466965f14942254b29952e2cbc12b8b289a7b117c6004d3984a62ac22d8c5b103ad347629e853b0a72368a685c305155d2aae5548f4f0286403a483c90715552ea612e825717512aa68578f47028a403250fc4fb00fe11941fc44bd8ab612f2069cfeb1eba034c7e0401980324faa483c251155120ce29186f4842f0d9c0aa82168d9f1c2c84446c98a9e4f3a33fd38f0aea19fc32c91e28cff07c4a4383210f550b1e1b3939884ab176433b423b82362aea110d15923d5085e8ac88450552059410b82da83df19fc2b2815504fe0d943ba825528da0724483880510661e94a728220838f09fca36411b8476060c07cc09b038e0dcc1a3823b231a15d47aa87ab0d9e03e41c88c2904961d641638a1b20861b2481f40f9871e1b3c0e39293068e0dcc8c682750aea1eac39291e904761de412582c70236286c07c943f1fa903e63a580f90a3a41347d783350d8603840f78a1e9437286c69c4ccf86c6333a5cec5d122f908f61b9823c94f70d442ab94eb10e121d63a594ba8237342c69e8b9d1b8a09fc181811a8477071c53f817b272a1c941bf809b27b251e4125823b14f6046443a8bf90f7e30aa53fc37f0ef20d547dc48759a7a35cc6e8833b10e903e622180f894f737146b587bf1b8d03e60af81f70a6a03e428e48fb9dce3f140a28fac90eb35cc685882586b234fa3ead4331a3a06a23a5c02100360342378c66d0da31c443c946cfa32a071a365d18d04e91476378828e871b09fc08dc36302350c762ec872285af0d443a5414b82960b5c0b241c7985a026c0e38bd6862b15441a880ad2759071e76b8c29038e2fe2112c161253608020eec365294d071e0e383450f62026c11294af03ba1ddc9c28557229a21c499d8acb0e22196c18a820d039a0dbc7f1839114f629fc19a875f0b724dcc15c8161003603e4987849903c21a7c18e946110e90c7636586cf23da301a18ac1c7068a52bc0bd831d1eaa453437b933b17d22f1459b88fb0a3a201418a883f29a63062112c1c704d6093c1a287b1013607743bb93850aae4534438933b0dee1c4431d865b03f605ec1c7838b0f1e058453d827d01e203f40879373002e003c16493c127162f1459b867f06d215949f882250a3a2014404880b035a016c18a883f0faa242417c82a10f4a48ec91384b11822209403f8461071a1b429c5cbc518222cdca1f846106d252aa8b9c36927e1071e0e38ed78f7230a20e3c09b17ae30a40e38bf8907b4b94021801b021d071e0e38bb1068e07748a6933b0dee0cf45f48c1904fe0c0c07f82a1107a45640bd949883bb1ec461541c797621ec4a79833d068e0c340bd836f0eea26644ca8c2b166e4534438933b02aa0dac2b286f70e221c2460c80ff038e028460894850cb204449e3816904fa20143e6883f03b9071e99d8c190c760dac3bb899513320dbc9c5869f29ea2014404882905d61fcc0f581c7066a45cc60886770a7e3b5c318914b016e4eec6105173932a26641b7948505da45cc2338c06a9eb26644ca869f06d6320c9cc80b7184215bc25054f3a71605ec5d88bc5166e072428e548586920c34a4281f103720be2a78c1b910dd53be1a494af86da52baa76c349267553ae0fd8160a2e707ac07481c722e553a619b82a0a9cf02dc9dd54e585b205a2a71c3370672311aa70c1272749536619b827f070e536442b43c5878a1e2aa6fc3330a69537639c847909b5536e39c874310a5536641f80ff054147fe30591fea9af116c07654d581fe452a667c807108e333aa36c1c9067a1f329e9c66927a5333e13f830328d91e2e19f878a91f7333c9f888faa9a703fc18182a0a9830044010810e863b)) (q (ReplayFast.packedGroup 6 0x1dec1ce942c9d4f012c0f9922e9c8300bc0188e0a9aff21b42f1839b0efa14cc2968527031a47fc3038d7f1db21ab40014d7f90da181c1d18ea71da639942de805b09a60fdc6bf8c2902863902753c6ad02923b1461481431c7d3a5e20d83aa9aff3a9c74b8ec70c0e21b2693c4cb0ea1348e1f183ef1d2124164828dfb1d4e0f5c74b4905920a37bc1f08e90920b0f4c1f68df0812302444824c298bc60ac2589c49f0ecd2c2e72e80671d452c1e35a8e730c0e39f2436c77d0ef606341cd85e30b71022e2c491d50d9a3af2030c39d0efa1dec0c6808b0b72179c303806123aa3a72045c5dd0bc2022c2f78e631cce1b048d7408b811649f476a486b9d523a641eb8e008f0f017c1088786909b0c3c82247d18b820f54924461b8bde186a1e4c06509760f223c3c5ef1099085e1ae833704fe0e1c10b88548ea70cbca31469d8ef21a72381c34f0a9221b236ec3730f551b2e08a91eb06064892315c401236917ee35d85c4891f07cc97f443b83e64fe2154c5fb243d0a665ef87b917dd03e604682a90baa17443ab80f90532441436190f685331d5c3ac85d1055210ec07c8299091e1b0c7c083d7222a3ed409e9066891f3e3c1eb91231f6a04f48384299a1ca1b0c86e40f988760aa407c85d50ba2175c3ac87530eae123c365862b07ca3e240038f5b007e120c14c93f7257d18ae3a987590b76175c2ea80f9055210ec3ab85d1091e18ac36586c31ecd1b2e1f983ed0292432a315c62b07da0524867462b9ec23e8479b8f6d09060a6401f8703243a066a247c48f0c563d847b687b10f7e0f4c5ff8f7b0e823ed45ef92f71e560b447a2462b87da0524365448f8c861ef43df8bf327622fe221dc0f917e210ec15485d10ea6302c3c885490f86301a21dc2a901f21efc5f843af875e1d1c3a08d8e875f348c39f8d268553188c2e880f910e210ec1548bfb060a1e1c5f542a9891e1d4c3ac85d10eae188c07c88710876354436e8d850f6a0ebc27682a8891f123c3a987590bae0b0c2ea87570fa218aa36ec7570ea61d642e886230baa21c421d82a909023024a8884fb1851123e3118bd90c46302436e848e8fa31d5c3a987590ba21754438843b05521e0486783d307da436495e8f608dbb1d5c3a985d509021d6431185d101f221c421d8bfb0dba2fac18082a90f82544461446dd8c4603e45fd85d110e21e1c21d448f8ea61d6431185d10baa03e4438843b091e2fec60d86fd0f0e2fac18090d10eae1d4c3ac85d110e210ec15483d307da1b723c3c7410f6a30c236ec7570ea61d6431185d101f221c421d90db1ec61f04916873f276235da365c6cb21a1123e3ab87530eb2188c2e885d501f221c421d848f18351b2e3c090ce85530aa4872462ba1ce43441f290e2891f1bf45fd8c13074a442486884eb0602308c3a38bea8877188c61743af9b321cfc6c643a78a5e149425242e58a52161a167c2cf1616115c58942cf88ca117c6bf42cd8a9a1292157c46308d22c1a154c78121cd03e62e886230ea61d5c1729131276203e20f1d50f181106661a282ae81f3188c17280f90331077e195839083331d5c3a987590bae188c2e885d505ca44c42dd8c2903c6306c3ab87530ba2175417286230eb244c460494a722120e9c20587250f6630c43a0873f17d6308c0cc878102320234838843b1f6a0f5c891419988e2156c29e87730ba2175c2dd91431d92425c87387870332204c46882cd091e223442882a90c56077c32842cd81fa0a5c36e8bd8855322649cb82cf05990666238931f03360664247827f03be223444c82a9059e4e5a0f1cc091852529c884840b09021ecc61890952286425c01f83af10d61f440cc81d903c61b2c86250958f024254872803f257e46141d754a789ea13bc60d94a7184544c60c080f9181230a489884ef18461cfc3d98c30a26303e4a8a8c091852115c8978781226103e63de80f91575545660987bd1821442688487812209544660d84f30a8a12942398c22aa1f01fc55e443b9f1e1e047c942e58ea617449b785d50c46175c3ac8757185e302c21d8c152a220b9455f808d00fe3ccc7c78f5d1f26543c7b442e5a6de13e42798c1d184a15141725511a6de30bc6058c2b2a2213bc612873f2a271edc6195511a6de30546058c2f08b2001c897913121ee4374a87c64705320e940cc93f7a43a1c0a21dc7530ba24dbc31185d50eae54449fb8c1d0a9a12ac252852f02ae10ea9fbd36f185614e4605950f185e118c39287b718660dcc3a0824b17da30942ad84710b0222c444c93f6aa231d5c9d852958a8e4a542c3550f89de13d46128c1d294f1534172536f86921e4a963c5390ab64b1c8a552f98a9605828aec54509fe457291bd2f90ce61df491b50bd8692510a38ec37d0f51196632c93288cd719ac38e879880e701cca5350b5a17a0fbc1f190b48de30d4c3785343869a4d0a23ec03b26dd0a36146847ca6ef00cc0034837906e4dda8a7c56f229d0a7e19e829e91df01e4477540b869a505ca0582c49a9713ec27b8d4a99330d9464c550d899a4a02a85c35f06b60d64650550989f613dc60155079ed20f9c7c647e5857e1f9415e55058aba157c59e550386420bdaa80c55d0abe156c5cd54ff8aba157c55354fd86ba4e62a7dc0772475508e05c942281ab3e9406c80d501ba3b9aa7cc52d0a661142a7bc56f09b9) (ReplayFast.packedGroup 6 0x1ddc0c6820b1d76177433c867303ea1aac73a90e51d7217b48f2848509123acc75f87612261082e00580fd120a02f40c68e0b29462d742f0820b09fa121460144fd8efa1dec3bb8ec51d86239c339420b8a6614b429385310bda082c27e8ec526c238625aec00b01fa382ca5180bd16b9382e0058905017a382c7108b5d9ca22d742448c029ca303f41938527013a0582710c0bd064e0cb42f087610eba388427e8e511d16387497d91091cf5394605e877d064e0cb43bb93610cf238440fa91091c1d388605e877d064e0cb43bb8ecb1d1219e40fa91091cf1382e00580fd120a02f42938531095a300429685330782112c0c6877b017a1784282898d180e4ef48fa46f9a4325182005c905017a3b6c9918edb1c164a6c29885270df2129448280bd001630162098c008be717b435f91d6801717cc24080bd180a4d8470d85ed00163a3a602d0db1d952d7676a93611c4117ce240929b009e0f041e18e6716ba17cc8a193610b963b525aec3c3017a14b41968779066214c498e8c0d25ca1d5c272806905ee30140bc8be116ba1cac72851438bae02f42f9936125f6380c73d805d006a4ba4072932e9ccf1ddc2098c150f02399a76dce0b25361be402783311db63ae41e1923328413b6e705929b1d7e24148a18ebb1db639d48c291651c2d46163bb841b22ab1e0460a4edba2863aec2f6929b1d7e172c05e86c10c323a5e462918700723a5a37cce0b009e241405e8edb011a37dc02e80350df2385c8aa8eb91802106c3e88ebb11964d7493792d71ce9455694d8ebf017a45544c48ebaa2ab175c05e877d0eee063487286728df34a6c75f85cb120a02f43be83330ef60cb43bb818d26c23aec8b28e750df2175c3c089a50b72180c2fe8e5d048a3af41098bc893131ddc3c08c0a8df30e543bb8eb90bda1b0460189891816300430c86f90c7e45528b2c905017a1ddc0f98c0b1802192c5d64e9782ae385a01cc0391d2d450e02780bd064e0cb42ee935d1cee39d4898ce8722130e44873c38517e143963be877b11cd3b6e705890507821df43bb90dd0826105476d85d721ca19cc3699460a1cb175c05e877d0ef6063470e92fb1cf626342dc86030bfa398c871d2eb1da517ce2eb80bd0efa1ddc6ed8e1d006a4d743398e0f0da603942f98e1e9db7105404681571c36376c02e92890fa13a3e9458e1a9ccf3a3c4c8877d0ef60cb4198818d0bae16e430185ff05ea399c76d82d317c5437648280bd1801382e48280bd1c76300420984151c7e4d8470550db8bda002c94550d9856a528c3915095a4aa4252868d1fb0efa1dec4c685b90c1a459472c50c59816300c37e8bd0a12b42545ff50978f3a2ffa84acbf90f662ff273bc04f2671239e4c686210b7102f604688e7210a02f46fdcdfb07ba0f5c7494dfb9bee0f446f740bd811a239c84280bd1be23a441f48ea291cf239c04989058a66149c48248e78a66149c4738905886a4d8421948e7920a239c1e1929b10da457c2ff8768920b239c04680bd0a4e14c46fd868723fa24126fdc3270a4e0cc4298871b26b612a2473c8e7011a02f47008ea907ba3ae2473c0bd011a239a691cd231be20f546f748e7a41237dc1f18ea28e5b123c84240bd817a49ac6fd41a586660c9c0d281a90bba081a05ece771cfe02f474c9085091e1ac673f818d0bc638cc73086b125fd123e299852726c6123c21c40bd9cee0fd4473818d1d26178c4368e330c0e397475e886d0bce1cb402d908508164bfc0ec88c51186233c42f80bd20e318a43568650817b0f0475d93630179239e73b8e930d0e024c38d88e69bf739dc73f8e011bde1a1c0498dfb0b7e1c6c7034dfb831a39dc6f785e310da181c702852d073a149c3be853323fe382473f8e011bee024c240886d0bce1a1c14883f10d6a37ec24d8e070dce1c1491493269cd338146f28333065a09147348de69cef39dc1f383ef24d637da7b1c2f31a4d39de73f8e7724d6380273fc18d0bae3b1a73bc3e91d7139a61098bba9a4f1dec3bc860b1a4d397e35f8619118a461c7228e37026e391a727c39d0a4e14c4077802b258a0ccc29984cd247603149464e45806a47da719c77d0ef60e74a5d44d99d16000c76a8589118a461c96a813d1d8a38cc72740a39d063a6474885eb1d4204f472384d90145390e46793c30c9938ce26780a28fcf1b3435a8e7c81471dec3bc860d05e21d42047c86d0c0e399435b852d073606342f185270efa14cc8ff8e6907ea03940478e5f0ec2399c842933f08164c94463408f81ca0fd443686071cca475446287e7027e05147218e3301de01e415991bb2342055c04781d91c1a00bc0514e358d9a37da712c86d160e16fc4738e7f07ea49ea583ce2507ea18643668b069c4b39d475186071c4a3af2715c3ef1d25389635b8616817b39d48ee80bd1d7a3a8c2238e2a91cf16fc75f43c7a2fe186a0b8c1711ce64b4473f85e30ef61ddc15a87230946126c71a81451ced05c6436805b118647ec1e38e7d0c0e05c473943c7a3e2389446191fb0bc60e6c2f7805b11ce0b248ec820d0efa14cc2968527031a22e4722927702323a041e391ff1ce5114e30c845326b138f609b8e3c8d630764436805b1cf2181c7668f631c3607fc7658eb90d6203942e24f6390da181c76681d900b639e406f85c50d763ae2764ca3b14821ec45224ec78efa))) (q (q (ReplayFast.packedGroup 6 0x19ec0f241f5834a00e486e8e9b082a38740228e7f1d9617040028035120a02f402d9349111e38bc7538e7a834b43740228e7f073a001401c8905017a1dec0c693610bba06940fa85f310a638cc3038231082a386c70f8e0f1c1a17049b44231831a01142ee8e33120a069473f8005017a3a641188e7111be3962105c2130149011601c8905001602f474880451d564d849918e14808b002c7488039120a02f460240058072241400580bd031a00142eb8e7f1d220114755841328c21df43bd85fd145e16e2022c00b1cfe3a442eb8039120a02f43be877b0ef206349b0820b1c2a3ab420a8a2f0b7217fc99b8eb0800b002c0028df1008a08be04185330a5a4db2002c039120a0014117926b1c0637bc9b081f5047e376c35585e9259508fe1ce8039120a1df43bd818d26c217740fa85b90d56179c30392cb1c3d08c61ce877d0ef6063474d8e9d0bba181c2dc422f800a0e7401c89050efa0ccc3bd832d031a3b2c74c93610bba069470d8e330b7239e420a8e610c0e3b34122821317810016935800483e723f40f2c22f29f10016118863b073a00e448280bd0efa1dec0c68e011c0a37bc2de86bf0c0e0e4c20985b90bc2381c0f28ddb047e4ac446288c3118e461c914888b23ee0ea40028e430b2e0aa46f282b31bce07cc927829109fa1c02159c43d088e3772154c07b11fa01f46f38ddd01ba11aa11fce010bde379403d88fd0dca304a0f2c4130d7e16f48e08867230e234446286150b2617bc3288de503ca01ec47e8de6846300e405e926b1c0237bc2f4823f1bce0aa46ed823123810aa633d89051d4e53e211fc03924d637bc20986af0cf618ec482824f0dbe304a118d187118a4ac20d3cc1d0f66307a0d1c2b30365062e1068213265637920c4c73526b1029606f805b268d00e600580bd0efa0ccc3bd832d0eee06344828ea3073a069c01c8ebb0bba19cc0d288531c6639d43038e5d048a3af41098bbe8073069c0ec8e9300163a8c73f8eb90b820e4c1ce80bd0efa14cc2968527031a18ec31e8ebf014a3af431486ad0bd2402446288c3119e461c32780391c2e07cc36f899b0f961b9c37d8ec117b206848ff40a580163a8c73f8eb9034e3a4c2e080bd0efa1de430380a50d561b043548e7503e608c470b8e5d078e00e2052c1a7031a1dec3be800b1d460e7430385b90346068473f8eb9014a3a1c31e8ebf1d26170405e8589118a230c8c38039047e385c71d81f3031217bc2f58e5d1d8201ec1e78e4b027a4b946fb41899d7e3a4c8c3823f1c763ae42e08e870726149c3bb853103120aa475984a52506120c00283a9183a2f4c31f94b083133a1c75c8ebf1d2617041c987771d821b9c0c492f71cba061c26982d30f96460431f8bec83130cb419882f505ee01ec72740a580163a8c73f8eb90c7a3afc0d381d91d2617046ec80bd0ee2190472e92f700f60b241748ec10dce17ac0528ebd11fa39d4360861511864bc439984b123a502962f586e70b820e4c31486ad2012494446288c30f461e84467918725ea4bc4838864f031200140c58733082210643c480a5075919060058ea30c7a3afc74986411cfe3ae42e080bd1d2e186a320ce7f1d72170405e8e3b078e08fa31ec00b1d460e7405e877d0a661dec29685270eee06342f0929b1c6647fc31e876121b118f67608e5d065a0cc474382f505a62f820d3ce9300163a8c73f8eb90b82241405e8777031a069c70b85f31d76106c01c9187118a18f475f85e11c6630545d78e5d0c8a4d4a31ed1851d2517ce3be8777279d069e02581a70bc23afc9b08ebb017a262227ec4fd175e25d431f87ca89fb1904325898f0f950aa673a83271a4e52bc873420b8efa1ddc369867283eb1df43bb94cc834b1df43bb85dd03ea19e2005c00b055238dc0d281571c25069600582a91c6e4a6c74f804f1d2624143bb81a51ce24d7474d841722a9069604e820b00160aa471b929b009e3a4c05e824f01c6069415984fd03b207947fc8e9a89fb3a0c74f8e931d3217b4366927d090b4cb446342a980163a4c48280bd0efa1ddc0c682a91d364d842ee86790ce6384c0ec81f51ce2439474c80e30d561ddc27e8485157d13f60718779158112163da921304d10aa607e800b1d26241405e877d0ef61ddc3bc818d0c76082c74c85ed0b7a1afc30c88c3131a302c6008c090c96105c5d68e1303e61b7c24290d124323a841548e58890b02f429387770a6217840d084ad218a3a7a154d1fb10be0e540c391b105521ca439587cb186618fc60b420b817a06342eb83c10efa1dec4c685b9007b17f4a30400b920a02f41058c05007a082c00580bd090a1d743af8eb3028e3a1a242c9891d7d00f6105800b007a03f448280bd0a4e1ddc29884850bc212b427e85ed0be63afc2448c1d181e190c8f245f3a3ee45fc2f944fd9d723b3c2098489181d121610585c7001600f44828395017a1df43bd87770ef2063424284fd1d72104c60a8991131e305c1d58c130c7a16e443186af0bce217c76687cb243218147308ed10e4e46c227ec4850416241427e84130d7e304a27ec20b0b8e02f427e92fb1c2e00e48c388c50fa113f6242820b017a39d43608c08890b082c31d800b007a02f435584fd090a4bec37244fd8416241405e8c051d7112162e385ed0c3223148c391f70072385a105c00b120a02f43be8327065a) (ReplayFast.packedGroup 6 0x21b42f380bd1d7e49f400180bd000a21b4343829100623acc75f85bf00163af446292290e0a1b9c760860b0c1a3a8c72e93410e5a39d201ec03100063acc0028687052221b42f192ff017a149c29882b51cee3afc2548e3b11a6121c2478e75006a3ae42df800b1d7a1adc47c87770ef20c3c6e08dbf0f6a3592005c6070c1218147518b0b00163b0201cc74309b500c6001803900623afa01cc0050936024a018c031000a1a1c19383310dee30a416040318006001434382b51d7e00c443680390c1a3b042df86e70efa0e6c3bd85e324323af430185e705224bfc05e87790d661e7430a88c524521c1424088d3283e30c2018c00510da00e430180308073000c01c87631d7100e63ad8003000a3b0434382b51d7e1b9c72e8291017a16fc30d88c524521c1424080928063000c75c402f98621ecc617400b8dce4a84915870480070014001926b00a608ba001c00b000a178c01c802f1cee00f400180311cfe1ac49b18eca8063001443685e7017a3aac7548e3926c24d8c2fe8603006238547398ead0416396a001c03d000a178c0178e770d0e0ad401c800b10da179c97f81d9073602f43be877b00063aac7578e3926c24d8c2df80311c2a05c473986cd03ea2c1c72d88c7243220ec7568265042a04dc1068e291c920b9c83d4003800a1cb40c680050bc638cc01e802f0006023c72a4003800a21b430387e70d0e00f40c685e31c6605c4296839b0a4e1df429991ff005e0ad401c800b0bce02f402d8003010249bc4658e24807b001401c800b25fe076443680bd1c0637c49b093631cfe181c6ed8de71c021f9c70280e303164c5a017c039000a21b42f1839b0efa14cc296832d0a4e0cc40c68045005e37c46f48e3323fe181c6f282f51c120b4c734402f808a00e400292ff03b221b42f1839b017a1df43bd8171005e180c30792191d5239cc7428ead0fce12148ea402f808a05c401c800525fe0764436802f0d623aa47398e5b0bfa016c2fd8eac805f01140b880390016001443685e7017a00f49b080571c2a39cc7428e5b005e1b34052805b11ae084c75886051d59015e3098171000a21b42f392ff03b2178c1cd80bd0efa14cc296832d0a4e0cc40c691ff0c0e0bd43f3805700ce01747378e8d0416395a02ec05d1caa022c463883b1a1609a202ec05b11ae3a042e28ed8807b001497f81d910da3aac73d8e8b1cc6181c6bf805b0b8a3b4a01cc0050e5a0f043be800507361dec2f186f9000a21b401c803d1bce38d435d8e010bfa381201ec039001602f40b8803d0d9a1aec02e8ed31cca4d8496f80be80bb001443680bd0bfa3b2c730936125be386a01ec1710016001443685e7017a39ec9b093331c1d00e6005800510da00e401e805d1cf639e49b085fd1c1e4cd473e405d817a00144368039007a05c400585e700ba17f43028ecb26c2019c905405d8146002c00292ff017a4bac76990850cd2302201ec3c1007a380201cc0bd007201746f38de525d6381202ec00b017a017405187db02e2020401780bf26c2438c73d4171801603940708e7b26c2383a05fce0f25d6387a051c00b1cc639949b093351c1900e6309800b000a21b405e8605007201740518e631caa4d84072806726cd028e002805d10da18141e0800b017a000c0518e7b1d024d8446b8e0f1cde038490b81708147017405e80e501464d62001c613000a178c05e803100ce4d840018e3f11ae39dc74540a3817a1f8a033c0050bc602f40178e411cee015a01cc00510da181434380bd1bca382403388d71bd20ad470392af267d00d6002803910d9002e31d800500161cb401a40579c36383471194871c2100d6002886d006a39fc30386de806b0014436803d000a178c1cd877b031a4ef436f400b800a21b401a804500ae002a030c4b31845015e36386af1cf217f473e40458e5a001201cce7f007900d635f800b817a3022002c04500c24cac03d81f3031a01140308e330b76015c73f8005007202f40058e991cf200d420983ab01ca1b1c921400b80ae001401c80bd0d7e02fc01c80570d7e063402280611c6616ec995820d1cfe001400580bd1ce203940c48e8301461864463883b0d89062601c80051ce2039402b86bf031a01140308e330b764cac10692f7017a4b241748ea10bd64c5c72f81d90345018602b80451cfe001401c80bd034a062435f85bd00c239c472c878700b6389c44784471d39018601c8057017a00140228e7f034a062435f8e45230e23149a980611ca9062674c8e791cc200d42e3841301ca06241d541a580ae011473f8005007202f40d28e99006a171c20983ab10ce222c95980451cfe001401c890501b603847168ea71c35069602b8005007224143bb81a521ba105c70992fb1d4e17847138e9f01b607963c08abe834b02f4002805700721afc05fc0bf1c89015e0228e7f073a001401c8905017a1df43bd818d21ba069474d8ecb006a10542e08e1d03ca3b4c30385b90bc23b5402b8e630bde016c0fa8e7b1d4e38bc06d808124de232c93e41f58bde0394366845280af06940c6877b0efa01141ce81e51da6181c2dc85e11daa001474d80351cfe3b2c01c80bd00f623f403e8e7b1c5e0394366805701021f74937918711964b5499f8ec500061d6c26c41e5834a011473f8ecb000a00e433d86b503ca2ee473d41e5834a01140fa8e632656)) (q (ReplayFast.packedGroup 6 0x4e6200fc1550eea0dac18f4017804a005c51d805d13321edc2424017803e015c012801700ba26642d985a5073e0e6c1678555068e410c99e83d4803f005c0128083003e1262041c39f073610d42088436804b01744cc82ab002e42f4231401780ba26642da839d003e005c1cd808b0106446487d80871f0a0f5c0124083810616cc2d28679131a015c1a48029073a1d745978794804b28bc4d78017004a02d47e38920811700a431d81f50db6022c13241f58c760b040fa936f0eba082a160c05d05820b82132c9af145e191c51d422f8666134a047c3db07ea3d9202ec08f005308bc4cc8181045e26642a5820b0052007c00b845322da0174281817d141e02140968a1912a2247403f81171bc10176117899902fa08bc4cc854b08a645b402e820b073a00a400f839b04ca25cc2818a45025a29cc08b8e4b1c8e0f4472442658f6a0992229c22f1332160c1054265845e26641058265045e266410585030b0629bc520822f1332152c1ce8029003e005c1cd916d02fa25b40968085022e1362132c58304c90b864c889a50c9625e2117c453045e13f417043cf8052005c01283ce89fb0aac0148017004a07cc1e7c3550aae513ca2583ce88a705ec2ac87b30b760b842bd839d0052007c1cf8025058224e44b684fd01a2276c22680b90ade114a2ddc22f0b6b4fac22f8465145d164e08781608b134fbca7e455985c20aac4d442b386860aca27ec69905c1118e4d487b3134908be170822f134a0b8415587b31351022e04583d48107007c00b808308c5123e08a84878172094c7e941f383e62a543e08a2a83e71eec0f944118b661694208867683eb07d454489bb0c8e2952224c55f0b010b86224899904620b82224c05d05c3123c1cf839d05c211342b4848685c30b842d985a5073e0e6c224904304ca19d2247c48f05c113666fd8e4885c30b8426c801f002e021427e8ec907aa116c2338a5089fb2484499892508b20f5226cc5ad0b4a1892269c00304050b862d985ad04ca15a44cc84490a421aa405287770b6616b42d2801f06de0d248438677039a09ac19a839104860b8496144879332121c4d444b39a4621aa24fc00306660c9c1358202891f0e7c1cd8555016610d2243c7b7133d12161188a44834b09ac0d244118aa619d2118c23102f61042241c1432005111613180ea88230aac118857904ca10443de844488d70d0c9a6446387aa2632229c12d14de045c7eb44458f86289a208ca890f82288a167c2cf1266119451d42cf88d2118c49042af859e117415743d5873a0e6c20891ed07aa10f61f18f6688331d5c9ca4411873a0e6c87580a3222d0eae2c082b7910a22da156c37f04950aae1ce801f073e00942ba869508aa4e448c680d083ff03fc36541ef900616020efc2c103be00942d994b303ae09d40f781ff29de0ab20ffd14d06aa1ddc15581fe855b0d543bb80290b6a0a3c0ffc389066907bea59827502f60d541c8837306da513c4bc898112fa25044c2899f03de26a20efc2c110e218ec2ab83550eee16cc2d280290b6a19dc0bd82ad03be058404e809503fe53b4a57828f066a0d5c4c9897d13222504489899f04b652fa0ffc87106aa155c0b081ff056e0e247f342b7a86a0e420efc2c110e216cc2d28677055a45341aa8157267600a400b810f10320adc0ef42ad86aa00a400b8a7b07160ab41d542c1a29a21c433383550aae0b040b0817b217a104482282650ab2266401480170832015c24f944f021d106649089af145e255409a89c6882345341aa8557058205840148017056e0eaa1efc66510e10f3e05a83ab02c10f2614f8856878f0d4c3338792875b0d4c22243aba676043a117c553045d09a613490d71ebd0ea6a7e811724490bd608a83031fa90ba6333908685c70dcc12542c1802e009485e944b01690ad61aa816085670c24971423f868608fa154c553096909a6a7583e307de4322132c7770aae45b211fc28306120b02118c39d003e0e7c0128575231a4812117c39f073643a210ac54910c9077e0ef820080bb152c02e421384d6460a105c057131907d60fa8a510c9626da0fac6430c8a26c20f9c7b3144d06961b7920680af005c00f808500ad068ea648820831717dc1e440a5814a288c3dd8a8e814b1f0c0524189a2420f841fb83ed21dd05c61e983df1ed502fe05f87b70f662a2205fca8f0f7a2a52052c7b71455015e02b80a4817b0fac7bc40a5873a0e6c0528f691eee0f447c040a5873a0e6c05283dd07d243b2052c39d073643dc1eb9114811f15a49a5405780ae0e741cd808e81470fbca4a408f811e3d941ec8f66811f0f941e98f7480af0fb402b408b803e005c042408184da4c4a033c34310990186442841c80bb1de42b5916c80af0e741cd83f307c243aa029c56b2571011617188f2807b167c2d48676806b42d47a540319eaa4b6c0b0400b8c5e527c33940058a925202001c5310a5a1dec3be80bd000a0e6c97f85e310da000c0188eb3007a3a1c005848111a6123c73a80351d72011430792190c1a3a8c75e88f91d82136c35b8060808b011427181491bed011672e8ea31616189c4608ec10c0a3af2005c003007a3a1c0188eb3000a21b4296832d066214c40058eb91cfe17fc30184db05ea05040a38e4b029238ec8df8df68017000c01e8e8700623acc005929b028e38ea005c003000a) (q (ReplayFast.packedGroup 6 0x40ec05c9374891f00748cd42d1891e0b4431e903a85a30b64168909c891f42cc1689046890f1be40ed836d06e628241488321061e1ca450287b3030227fa0edc7870df20dc449f81db0df20dcc1b789bd06da28241b8801d004e04ac08a89dd003a008c06884871275076e38786f906de076c01386f906da00741b8812b06de008c068878912ee123c48847898df20dbc00e802306e203441b68015004e06344d68a0513c224640e4825329da0cf405c801f1fba043c14a8fca83b726ac1b6836f138226fc3ba815506e20074013812b022a076c4028c8483b70db41b789c1060609fc19e8357107e1f340ed838920751c3e37c836f06da0dcc1b883570e921e1c4dc8a9113e225a4502870f13ad1e1e3c386f906de0db41b983570ee61e240aa855f0f3227cc4de8a0913ba0cfc0e4827f0f9a20148f547998f661e1a3c4c7870df20dcc1b887b312dd1e1e10786f906de0db41b9837106ae26cc540896113fe273c38789e88e931bdc8a6470f84fe05543ba946d100a51aa37cc6f90e1e083c3bb877913421cb64d387b313291c3e37c832726991be61a391768ce319c41a993f08dd30dc41a491768cff24c405c89d2841f060410746798a0a16be2a288648b4f14142a2867e841f05f48d587a102fa16bc4d0820f122e1c3c4f1420f8a96169c1078a130a0a21922dbc72b0dd1083e2d7817d13420cfc3b985a70b6e15ac30c820f0f7e18642b583070cf2257453389fb213604543cc89ca8cf315ac2a586790f0e256233cc30706ba4e648ac8855070e095c8c6856b0a961e1c4e4420f860e0cfc3b9892b121a24640aa835d2732045c13f87bf100a201c8ac87cd1262211c42a909b05b60e1c10789148b6f16bc37c45a78e9200540138481021e169c2db85af0e46152c0be872d130e007401383070f1225a449a8679152218640958a05022a38c43cc918d13ad1e6612b82168cf30c1c2b287990cf2045c53587a18ace4e1a3ccc4f914791e2637e87890f321ed44b74799831e402c00e80270c3204ac4a5900702320b644ae873f20591e2637e854106ba19143c487bf0f32299c2b593868f331ed43df8a8a8f131ed44d3801d004e15ac30c909b0256532c8038fcf022a246405c89c08e5b05f42d7872c8e9316bc07f817d0e5b245c4f189f10e1f1d244f185af13e20cec4a3856b0c32278408a872d0e1e426c3c4470f928e0d744df870f04ae456a3c4c7bf13d91e1e28285868e931ed44f946f98df226822d7c215002a1d242828027021e25fc28185050b4e005441c801d0b5e49c404280ff13161dc63b88787203e0fa480b478787ae0f7480c47719e223c3c1e88f128e93085428285030e9205f44ac474994b200742d79271004e058c08b812d1462169c00a8839003a0214493807f1e423c8c1e88f248e7701fca3b473584c60e1a396c303060a278a394c193031a3e8c4f047278eee0d548bb470f928e02e44df46fb8ad6426a37cc7b5134d1ba613f94c48dbf0c041c646cf8ca61b3c8d185210a56462419286388d9f0c8419591890a4a18e206acfa501aa3b7477f80df1f511b363658f25209a050c80046cb8d963c4c09e90108d9704e409b8f5a8d8f026c58446c582e23d92360c249295a030a35fc7730a82213a35dc1d50cb11ade3bb93708d471cf4351871c8d6314fc44342cf859e1eaa357c47b023e137a00bc0210036005a356c55f284519168a5864527311a8639f87090c861a7234fc1cd0152031c815469d8ae21e9a12ac55710e2453430282548d0f152433fc5670b0d19e61ae8675a44a05a2328c56b0a921eac16791a28c9f045c37446459122201a321c6a10d360b02320c6410f621ee45fe464198661efc5ff463f97f630c43da8c2e85a30b54168909e8c7b411c16990328c531e5429087ab22ee118a30dc61b0c3b1874313cbfb0f7a2ff230ec7c30f8230ba30dd3e7185518161a98acb0de2462432d82c0859f18148c4862f059d18663a0861c8c2b18bc30382c08c1b0cc43bb832700060af439145ff8abe3b5c2c045fb809a3d541df85df0f31005e00b90888be7005ca054219802e08622f4c017282d178e00b867e8bc3005c367411d802e04722e7c01729b507c600b81f08b8f005c9f445c5802e1a7a2ddc0171719128600b84a08b73005c9de45b5802e4e0a2d9c017291516b600b873a8b4b005c9424559802e5052061c0170185143600b869c89fb005ca0344d9802e4b82269c0172825127600b937a890b005c3a44463802e4c02229c017275510de00b88528823005c9e343d5802e4eda1e7c01727810ef600b929c873f005c953439d802e4a421cdc017260d0c7e00b9190839f005c0e74309802e1c3a170c0170a190b3e00b91e08583005c2dc402b802e00aa155c571271109962f585bf0c2d08c624e92ee8417011c1dc41f383e60fd41f38dee83e738ac6fb41df80060ccc1938201103608ba0c2c161094e12a402685df08560eea052c3cb0779022e009925c80bb13dc63d400d830a173c01f800c80af2244441401780ba2664118801703e602941aa9443079d00a62b587a6802f022c02e899900ae077c00b826b0051077e02e81de81070db404141f58612471a05fc36f04d62362045c01700ba2664155944b08c500a600b8345295e00a42d6836f039a1012043d2690b01020e18492f280af08c405f402586d6) (ReplayFast.packedGroup 6 0x217627383930732214e3a4848a909b0e641ca8117097d20ee33c8a14892b0d0c90d44918922142c24a40c3818605e23e5d23d201e11523cbc1cd06460a241018803009600aa3b5c1cd04da40ba396c3970732213a389c07511d91b1e61f87bb18691aee2ae855f17251a8619d877306ba0c143e593d08ca302840e48253284e1c9a167c3730692154c16746438d8e33b231fc63f1b2a1ef46cd4641809e508231fc7b70f62364a30ac56902e9182612286770ce61c243d746058c5e39b22f9c6410c7d17a614e94590335178e2ec8631048907c62e18616803b00740f844c7803a131a167c01d059d178600e86ba84670074119411d803a04722e7c01d0c29171e00e86428b8b00743024255803a09522ddc01d0d4116e600e86508b6b007476345b3803a17ca10cc01d043116be00e85e88b5b00742f145a5803a17822acc01d0b9d135e00e85c489ab00742dd44a1803a128224ec01d0b71118e00e85b488ab00742d94453803a16b221bc01d0b49104600e85588187007406143d5803a12721e7c01d08c50ef600e8452876b007421b439f803a10421cec01d07a90e6e00e83ce86eb00741de431f803a0e7a184c01d07390b9e00e839a85c3007418f42c1803a0c22123c01d05c1091600e82c080570074015406380c64b4a107d2fd0f29064e53f8182804f152c432401d803a26840138987041e1f043da8995134e15ac84d88ab122225ec12b8192804f009c4d041db866e076a0e9c5670a064ae20c9c911134225ec4c187c106760d6c4ca817d127e02e40c8c115060a456a086c6952889009e0c0872d068e064a011c3a10a6900760118910802b0054137810d0a0216bc0c140158d32063c2b78015003a11cc2808247004e4bdc2a78590804f091c280874706ea49fc124908b0c120c941998026831f11cc280856f079600e2013c1d527c213642f086230ed5007600a84730a0215bc00e874724fe136c1e5818f05ce009c3be85e1299d063e2808473003a1d1c2b784db08820dd40868699048a0ccc26b8535061a46aa00ec6990ade0074013832d06660912013c015018e033423985010ade15440c8831f256e0784253840709b600e43cb401d88e6140497b803927e90056086869908e614042b78027003a00540c794ad0b8e091c196836f025649fc26e8441235613520c8c551063e52e2092c7bb164d04369d2811f024a5384067837b0d3211cc280856f0a9e041c126826f065e06440e981d5005604347da87390e86115416085e1076a0e9a086c4730a0215bc26d83cb0bc21bd41608623076a1dac08683108a9f4bdca7a41f1869207c2177c6e30c5e1b92176c2ef05da0cd2263c54f0e261b2432f86530f2a1d941918621098e0b0241bc4750c55209607c9304903346ac432480384da45d23c9c3550f251f9e2e985d10f2104c6009800f02611f8e2fe85d72555047608e93a48ea7404c09b8f5c8b8f0dd42e3460d8ef618320b8c3e102e1028e1f380a28c130ca43a9407d80fa18223eec6d317391abe2b986ae8fb70d147ed40178026005a0fac36d03e919ae2a9866a89a70cac269422f864e08ba3e8c0031bc51f2e1b0940485bb0d9416e47a390ba20da3ccc317247d0c4e189937888230dd4208422586a20892341c34d0d05171ea5685c6894315bc25047899f5a3742304c609291d08662dc82188f0f0cdc412472786824efa2d6c3790b59134e19984d28dd3306c3db8c1e8afb15f417a81632702008c29c86e90f6e53b42f18c1e8dd315f417a8163270242f429c94ed18351aee1a48373059d19c614586f48aff11942348c088afb0bd41aa933b29e50b3e16791e8890b15bc542423384661a9c35d84848a234cac17c4389839a4f4a17ac53d0af60e245fe82f50c350e262be857f0a7214f460e943f0a22142c2878347157e0e2461987b7185e05ec59d867117b621349ed93cb179202745da867f84a61e1a338c67f184a19c45f6946b022a0c0c40387fd286e302a338c36b06da52bc1868747049e09c41378bb517920cf433891728cff0dac08b93991baa1c943958bed06da52bc186824f04e209bc5da8bc9067a19c60e480b929790e261c4817b16750e261b9824b184a045c1c4919517d90e261b9824b184a0d8c6ea872504790bd62bd925507064f5a0c9c19103261de41b98334857b1ddc951420f933a1efc4d041db86ba530c94f418d8e4a1b7a068c30104fe53a2011c72701a2076c1a9820f031a1e8c374838907160dbc1b68ffb0f3219c4011811b0f1202740ab82bd0f960bd43db825b0f0e25ba17ac027003a04ac5f589650cfe0bd44f647cb86de27743db89d2890f095c3c340d183b60d4c243820f0e4e0dcc0c14023803a008c0b980d08cff19fc4b241db8eee076c3e58349071645da3e5c1db04e6083c7988726826b157c09a41db83b61e8e10781830e4e0dfc4ca89870f76269a107c703041d1e660c8818d069208040ed46e98eee1ba23c4c45f08d229323c3c6ad01721fd215ec193031a0d2c15e42c5858a1d8415e47298abe47aa387c251070d1be62a994928c7b400c839829d2061123e1a692f8890f1de41bf9176856b155c15a41db83b61be41b7897712f6094c48841db8df20dc41b681db0642064c0c6830f057e0af42478715090e0dbc1b9835712ee24fc4d3897b134207240aa85650eea0d0408a91eb1222)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc6c1fc85370a7614f46428167142a298c5238a610aea0b3a0b3c16906ce32140b38233110e53b45494233816e08cc26189d914a615d48cf44c38aea1782119ca2513ea270c50883550cd608ca229c0bb004e29742298a83004e130c4b1892f004e4e4408d44c3804e158c42688a1101a24bc9ea918d13a1114e013856108a6218c4b14453804e47142cc423f8ac20d94395811909860c0c13f87e88177009c40c8453047e258c05d84e30b3329f4013817b0f6a2872271c481077e009c1c9817b1076287449789eb06be0c1c07f84e310ae0bac3a4849089c7009c9d494b313690efe1aa85570bf60ad402892db077e176c3c940bb804e08fc22984810962138c05d853f0a82292c53e8027125e163e1ef811a89d71d843ca40bb804e0e4c1cc80bb111a123407f885289c7009c1c984e28757009c275423f88a612042588027072608fc2c783ab09c7141c74a43ab88a608fc2c78819090212c401383950a0e3a942718df90f761ecc3db859900fe0eaa2ccca0d147228b485e8a3e8b1f14e42b08775090212c42cd83930732163c2cc80bb0c120fe4446848d091603fc09b87b30f6e1e7438088e111a219344478027072a141c44d91231eee011c40b489b89c63e447c791d3001e205a271c06f29a6138a447c02707260e54283910721da3da403791d28757220c48d423f8a72114c2b08393072e08fc44783ab0839223e22f84531032220c3dd891a847f08fc229488382f6243a11fc23f08be18ec3d98871126d21f6438896b02f6289211fc5390ac20e4c1cb823f013a0eac20f423f847e14e42b083930732160445982eb091a03f415a87b310db1eec512423f82f614e42b0881907260e641ca8581116222cc44c82eb097a1234245872b01fa03fc37b823e90cf52a44b344539032009c22989a310ce2a0c4b887c110d9219e433802712c61ef43e089672952253a433c86710ef1ef43e0939102f62882433c027272229dc3df817b1439214e4f5883b804e026c497445387260e6441d855b0a72114c4b8885305d622cc2c0886714ae0f7c54687c310db05ec514486788be24f2229c5390ab60e4c1cc8395229a21c453f86f70bb2122c4468899097e0464229894c9077009c5418a7f12c520660138399072e055447c8563022e213443688a10fa620340b4831b114a14e429f8a1d14fa292c1a3944309d7046c49740278302009a11fc94d047e252205dc399072e1dd42b08850804f206401380bb142e2834275817d129e223c4368a2910ce289240cc0bb030220ea304c399072a1822013c503004d1fde8a28a2087f30e641ca889a821b10042a3918d021a51047e091a7248220e21bcd14d06aa4e9a05dc0bb07f2139c1bc8503149223e40be895686f305f41fc850307f2139c1bc83df11be0fe41bc84e70c0a233c47c87b514e1181634a810d271e44ac30a4445809a45821fcc17d070620621bcc88302fa0fe405d93b10f721efc52b837914a50fe6273817d07f2254c47c850314690fe646c84e702fa220c131856908ce01fc1fc860510ee21f404e91590fee111405b88c10a8e10048d393af27664934920925b0b9e37dc37587bf229e453446f48c18176255c281835d1181236644188d911cd24369d98905a3a6493246cc0bb1246151c90884e70a0624b447c88d89107241427385031105241605d93b1149d23f6848922125f123ce2b5869522d24e6c2c38b2f0c1644aa0edc07f1f0102ee2a5886509ce076c28180bb14e205f447c89708c131cb493040bb8a0602ec30484e702fa237c8a6831f0eaa1a3c01446098ad6426c28184e7115605f4304835d11f228d44e689fd125a116c1fc80b9022a526c43b46098ad6426c4a9890f128a116c12b835b067618241c3830502fa2532304c85b10f618241fcc393072a01fc1fc48df94da23e44b540bb8a06139c05d888394d223e444148798aca214242ec3b9076e003ca6947f1a63612320edc1db11b2076c3da84e710ba1fc443c817d12d521e605d8879110705f44b348798c6e05f44a1485d88b618223f8c0a104ba1814304c17d12a5181603f8393072a03b41fc88790fe1076e3ba85650f6a076c28284e711f2140c52d41db82aa139c1cc83970a7e2144446850311f2217453640bb8f72237c47987bf03b61814549856b1156281c1ae8115231a276449b807f017202ec222460583b623cc1c98399072e453443886f70c7618248e2860514c5182646f81630d56102c1bc46058a7e1074441889109f2122a1bcc3550b7215ac438914d0bb21ddc2a591c5271e1c2430485bb0b8a178c29a847f003603cc9388161283a18120edc7bf0a96237c5218a3f06aa45341bc85b9231217644fb89c504b2513c2dd89e503b628d247cc563109a374ca7e48f388b2118448f48df82fa237c1aa87b912e216e44a2825910e20de44a6914d0bb2152c355838307264cec9c785bb274e17144af812f04ee046481e48e78f7224f22dcc37d0b71237e3df896a8f0f04643c348d982fa243a46bc283194d233e3da897091371cb444d84be91970d542dc488f8aca0dac9cc84ed111d23069cc8a4890db158c0aa8399072e13b435f886c89870e641ca872b0985223e40387d31099221e642816906ba28a2436c89b109921ae35390aa90cf158c42688a1101a0d542dc83572731218e42688a1101a00921bcc3790b71) (ReplayFast.packedGroup 6 0x148c290865f0ca618a41e783290dea1e9c347830884671b2428084c70cbe194c0c6c7430e72091205dc3532675018634486ce80af0ec41d985c70466465a013c027017601840c68a5d00ae13b453240578176009c11f8a7d00ae258c0c68a5d10a615040138393073203fc37e8493111a0e5c54182e3228a147c50e423f804e02ec49780bb004e163c0c683130176009c525805712c6297411f8397016a2a0a1cbc15507320e5c3ba8878847f21c431d914d0dee0e4c1cc839710fe22342128493013a03f415a4057804e02ec0c68a5d02f620ec50e892f13d603fc11f8a7d14fe2a0c02b88710236199c33289b50142292a02bc027017629741c98399072e1ee48a6887114ee1bdc31d866514960c4c2128057092508fe01380bb047d063605d8027238a29f40c6896302f6287411fc7bf14ee08fc3d68452847f009c34a8452831b063405d8027238a29f42a8823f143a0d1c497809b07560fe453294b9031e4dc43be85a487f302ec013806109e628da11fc027018106360ab8027017624bc0c6811a829704540a5418d804e02ec0c68a1d238a29f408583470aa224bc0bd8963075627ac19f8061047e52a469f89d1150626d48d281c9094628dc00f84f304fe2994500830d299d0eae0aa8773004e0e641cb83f9091627441d594a91506159430f91728917009c4f5823b047f009ca54801504de2a0c53294af047e280223bc57306ea05e20c6c0bb004e471453e818d14ca1efc3da8a77228a2a0a0c6c0270176042c4f591c514fa1ed454187bf232a29dc500939122d206344b140bb80c202ec27d84f714650e5605580af00550c6e2e985d10f25059e1e694f6816b15d42ab87770b5a4534438938f0b8a1c2438885e30b7614d423f8021002603cc05a82b4817702ec03091c509f628fa05dc7b300c202ec27d895302f61ecc43b84be8177157c3b9853d02aa1cb440281630f7a02ec0138183127a13c4171892c8177157c0b180270d5a060c1a38477295246344ea406180c214dc3d980610a6e02ec0b38a6d0636257c1ca85990f76285a18dc0bb02ce14dc18d8060872b29243db83df14d10c6e3dd817b142d059e03085370ac60e540bd8167063653b44ad431b870615741c983990a72453437b848b05d622cc2c0831b08be220a0b3c59b0d6e42f40aa855d0eea1edc52f944f02ce03fc4f7459b8b3205542ae877529da513c52389e701fe059a2ccc1550aba1dd41c98399072e14ec428888d116245342c086f708be122ca768928872b158c030853702f625ac2cc8a53126e15bc1c983950f6e2a1c2cd880910f6287c51f459b990645cc05b8a8513b1166603081550a6e15743ba8399072e14ec42888b10b02117c49b456380c214dc43680610a6e1eec29b839307320e5c2b18a110a76453443886f70c76471450a848b1126221420e845f1235158e030853707be1edc51042c18e9e0b0229bc027132d138e0f084e489870ad42ab92670f250b3e2ab84c280c302ec0138061059e138c29b856314ca0b8c50e45638ac6285ca5487bd14d1158e17187bd0fed14de53682e31449138e01384e314fa29b48a287c3150d147e3df8a7689c7009c27187c114c9138e3df80270f82451453b42cf81760184549893d004e2a0c16784bf8f8228a2167c347059e009c541853d0ee60e641cb81550abe147c40687bd0d5a11de8f58a8d13be282c1869044889311ec08f810124b10b3e0bd897080c301841aa802707260e64438914d26761bdc1678a8314ae298c29c866509162a3417588b308ee28a449e846902f611244b84477804e1f0c54142cf86aa018401382cf097a2994524944309c50b3e1aa933b00c2009c29b856308ee14e41898a65059e287223bd14d10e217642dd914d0dee0e641c98355267614dc24582eb116629fc0138a65097e11da2b1c061097a29a41ef8a48897b453425e88708a6f291c52d8a15059f15c416744bfa29a21c42ec84690b7624b223bc44912bd01861aa802707260e641cb840b08ee21c48a6933b0c761bdc18984bf097a299452d806114d1138e3e18a68897f102c189802707260e641cb8a8314c62a34030c48b08ba018444944bd8bb216ea23bc40b004e0e4c1cc839710e247148a6831f0c760c4c37b84bf0916224c442841d097a299423b8a82897f296c23b8a62897b115c25e938f14e112f652184778d1e0aaa229c7b515050fe6013853d0a86292a189c0270626297429f8a4a862714e429d8a4682cf0e4c1cc83970a721fc205dc0bb08a6059c189811908ee0fe44fa84bd144a1ecca3c8a28897b471450a43f9822e04641fc84bc846708cc31544bd897a1f0c3e084e3238a51e425f44e393f2280c1ef8a06897b291c3e187c114be0f7c53043f98a76156c1c98399072a0e5c1fc845f0b0222c44598899110212f420e87250c764e5443884bf10fa1ecc51444bf8f821eec54944778176114c0b38313004e060a189c11708ed059e22980bb02ce0c4c23bc17b12b653b44b587b30f7a219c4b843138176114c013818308ee1f043e187bb06260d5453f933b14c50c4e543939115250b7e18982de88ef28548e28a250f661ef4514939114410fe61fc835512361eec23b933b12b511de53f893c87f324dc3e0891a8637255c4a790bd121e11a44b3423388ee10420b3c3950732156c25f88a1101a055447c8169253e)) (q (ReplayFast.packedGroup 6 0x1084073831f0c421a44371824f02ca027c089856506aa2194275914d0eaa18249d4885522b2320c0b491eb016e0444227924705f22f9a0b2cc77188a016463540f39572014c15b800d1ab218dc63080a110e218ec18f91c51ac6188434886e31a9a093c3a4400d856e0594079800d00a62ae42d68dcd06be52cc35b8703276234146c6850500b236e20b2c0f3001a0adc0298ab904c61c0c2d6816481e7003415b805315720d546b685490eee1c0c8a691c50e1233946b18569080214d46a693a708fe119c8d3807f01fe006c07984991e25034607f80d0801b2fdc15b8053157200346d48d8d0e0634148a691c50dee36e41d284f901fe0c1c248947f0e75003655c8053056e2fdc00683550b72098c3818165a38a05f407387b9013d044e5a98b8b00b22dda04fcd091b76363c02cc337060e03fc1c387ff0e7500365fb82b700a62ae4350800d19920d6c38180b502fa34146e68b97066e45cc8ac8855060e0e1a006c00d17ee014c05a87b91b5900365fb87b900a60adc5fb8ab90d4215241aa87950dee462431d84610e064cec05a858f199a34246dd83370a7e05f45cd80b905460274050809f056a320407e85c50bce0c1c1c3885510ae216c8ac8831107e22043f9942302ca072ca7482a501d6145402c81130502003420e40b586aa4cec05a44d5803649c215bc2b709aa1cf2367c3530cce1dac1e342b7856e35ac39e81831b4e2ae404d8d0300a629fc6e4835f0d9e51cc63e825d01420c1c9d4885b0fe6187c6c546cf80a629fc6e4835f1b4e2ae404d8d03198e1b3c63e80a1060e1b469d488571052517c88946cfa896014a15bc73d056e13561ef80528947100437584d488431a54a0c9169271e1b3c1908737079e0c2436842b78e7a014c55c855710e245341d6863b0dee1c743dd879310e218ec2ab83ad094646346d68c812a02117c05091c51b76363c29d84f5074a160415b84208947155c1d6831f271e128a3c9c05314fe4714a278dbb1a12014c53f8dad15723204050825d060e03fc14f87ef0c3e363a38ec0530aae0eb455c8d5918c2117c050879316de157c8a686f710e218ec38e47939ab22ae40298557075a3184050845f229a1bdc438863b14fe49e438ed1c5289e33946b1853b252603fc2c088b311020baca2e469f879e1c72336c5390a7636722f2c0ad00550c6e2ab8452849b03fc0a7411d86a60dec0e681910eee1a7c06793a5023a0bb418a80ad049a0efc15a84d7009e0c6c388866d0bc91d3e336865b04891cf655c811b0e7a16ee2dd87c30f76373239ec18314fe014a35bc6b704ba09846b646b798c2098c63f46a18d4232941318cc88d43095c12d8d6c8bf7168c8dc458f86be17ea02bc7790af220dc02b44a3973633346d6813519010ebe3de811a85bf1edc613422385be0594392880922b200a441a88550cf6088a16fc35d060a04540b28809100e456441a884710aa0b7a029cc2500a6163c294886b0f6a309a0c8c77b2391039e1af835d1735014e2c78529075e128c0c880530f6a1814666405380a605f455c825706b615a420087b51736320433c80b903921adc6c786c100fe02749bf80e70cf61f5a029c5472722014a251c3af1a7e0642013c4a310710036013800c8ac7009c97a43af8a52163c0c88563157205f41d78cb918e62e0412b81c90f6a02e43508dad0c3234aa1d7c73d0cf20ebc61c8caf197a097432580a10e93116c1d288890c3d0ebe2a182570f6a1d241d78c811736363c32580a108b60a8a1d7c619075e45a23a4c25706760c141c3885510ae4564414864d271a2cfa1d7cb6118a60ebc05c845b0ca1158e2b187b5084a36b22b1c17d0f6a2ae433c84251b7633345cd8d8f074a02e41a888fd00fe116c2b141918b1e2ae40c885288e831efc3da8dcc8e7b0d741ad8b44832305f43df833b172e33241b380b90f6a095c6e6861903222faa396c7130dc51c9e24b862a8d9301fc9ce46c1a75e205c8d346b78ad2003c7e0890c808b17441a287db039a109c05f86570c064fd4122877b00891a2637186718c4210121d9c345076519ae05081c904a607aa326c25303921c9a058c70d0e321272040c37b0cd20d2c0e6826d277202049ef822f01620e748b386c08c3f01fca6b458f8a5206045fb410d8fea320a029c4010ad21de429a840100a60434a208497234d158e7f6942b1ecd0a8e05c80e90fda1fbc8ac88810546508a294c5631b8e14a455c858f023635ac3da93911b910e2613683888c130c1c5ea45fb86b633322b1c5fb0a52163c2b193910bc117ee2c785291ade17ec3e18dca883f02741d1841e8bf735bc3dd93911b9d088ea2882228bc31ef43e08d6c8b7735c43db8d6c891709ac245459b84ea11aa2ccc27108d5163e29481828ac71ecc3e08d708a53158c55c85290235158e2948c250f7a308a29bc1150bfd14a629494a9184d14a661087b31849020e04194fb03e914861da87968a3f155c17444c78e7a00a2231c57508c512fe66791ea8947004c23f44638f561cdc231449386f6463a245c30f27e5114e9c785c4884b45a434a8737271e0ed410c83f98c461b6a1d9c271295d0eae8de844724450e662dd88330b8d0e5e3b386230ce209121c9c5a50ece188c9ff824486271d0445585290626494c8e8868f0d120c24849824486270a2c568423f8eee12d49c9834f0e2a) (ReplayFast.packedGroup 6 0x2c02c826b02f60e3c0ab8239246201c403482af0d9908e602c82e30016055c1c7826b0b261404157808d0d9a133c2668239089d164e005815702be01641c7838b02f607b4135856f05c60d1431287470e86132428e93bb030a136a28ec6350d51136e68e82af039f542434d400b8016016413582e3068a05ec1c5838f039e140429b82af011a058436684cf099a08e459741cf839e11cc2a884db02c21d1c01688250bad073e7e0874b0a6e164c0b0852709b61d1c28e8875066a53dc1e681ce89b71da43b685d309b5002e02c817b04d60b8c1a2838b071e192428082af0de608e43a3874300151bce2808d1d09ce113c266932b10de1a6ea8285dd0b0222c48ac91eb0d5a2eea11cd2391f921c8c11c87668c9301641c7838b04d60b8c1a286250e8e1d0c39c800b0942420c4128161107a0abca848e6a8c4b1da43b685d30c4a17f42d584a08bbb2cf43db8b3889c348c403883cd09c1175ea19818c89b715bc3b684db079618922e3c1cd04d61f6c26bc20109ae39da29bc74b1f82043a26bc2070bba0802005c00b24721f5435444c98a621bcc19a449396961ef45a4449188f21bcca19824487d7063428e943282571bcc26d84df079a4672090c7d9070d016602c812128a61ddc418812a873333ac3d98ce8824304840a642df9abe1ecc6b0406589ee03fc37e83a500ca1244324889111fe1e2a0a6c57b2129019627b80ff074a01fc2488893112e21ec40082df07fa05342f68065250e185a1bac3f707d63d9a0fbc4fb0bfd072e27b85368243451402cc059023a072c58087b702422c120e5c7c30f762c94090c24b06520aac39f8398823b047458087bd160504763e187c1164502ee1ba87c30f761f046eb405980b252cc2bd80bb02520dd205dc05929661f0c3dd87c11bae1d34156913f0496350c5d18cd106ae095c35681f722b2343c42a8337298d016608e805908e6140405d83750ae244fc39f824b0556136c19483210656181c9f08121048a154431a41218e2e1d942e885d704f2080a08ec7c10f761f0c02c80bb1bae0ab409082ad023901660e580590926513c1ba44938af604a2229c11323350dd61ba87b30f6e35e21bacd7b0f7a35f20e5d38100b21fdc9ec81cb0f661edc2ae8d791aca35748a688710dee18ec27b85811166220417586b11aa1072e156856f1af61ef46be85570fea17141e581cb06ea02b4272852f08f6104422641cb855a35ec3de8d7d0aae17141e583bf229a0d440b0811303961d74972843d1aa9072e1568d7b0f7a35f41df81cb1ad101663e187bb0f82016424981218f821eec3e1845305760d2c3e087c3231a513c12582ab19a22e8c09085c7090e02742644493855a114ea278dd687331bc41cc845280b301649c0411d8e9a46349c7824b05562fac1ab869b04aa33446878ba304ae1ab419b94c280b31f043dd87c3055a34446e08dd70eee155c378914d10e22b2c32d805919a604741bd93a509ae124c3c7811f051d016612b835b00b236623c4c80d1aa91c8668c8d17074a345238cc6e30dc218841da4437a49610da367c52327991a7603b84e483ef15bc15d873f0d3a1eac195832906964e3c2e3865d034213240fb91568c131c64311876e8bbf0edc2ef8788878f1c84304435384c6095c5e342ed970a1edc5c442378e4a4e52102c093040904ae2b786cf075a0d4c37883c70a461c2424e82190e8618841e586112912139403b82370e960bb40954831a8e615bc1d686f1078e148c3848219093a1d0c31083cb0c22139403b8127037920663d98d66901b1ecc6a947ff85ae15540598401045507de3bc81f706fa09e22f4d139226e409487c84890b961b9c2f44129855a060a090c46908be1ffa015c129024200aa3ffc7c11b651fde234845f1ab91fd62ab87430b891fc658e8b15074a2c323f6c30b11ad1fa627b8b1e8fc313dc58e47d78a464c5232ec66f0cba091221ac75909c108ae21a822b0871132619581a1283609e4100443da3da028c21e90ea80171aa400584c88f270da464c437581520dd23b5c40905c206123a4c41108f60784a7b473d88ca117c6c045938a4611ec2c9471d87961d0c27046b78cc6156426f8479076a1c8c310876481870dec06146a188f2137a349c305060e3372304c3b105990dd605683748bcb11946a445b988c209122c7c043056913260e8820888c311e437a41cb9ac2072c6aa441d81521792152c539054902963a1869101490ba61da82190c46539216fc3a5143d0ade29c853b16fd0a9629d8da485472dd43d98b7285031a5c3f041d783ae2e943de8ba683af1ecc3db8ba2839713d4a484125824a2c9c3de8b24824b1ecc3db8b2281cf039c3e0812481cf2c143d98b028023014c073800d069200441378165a08a03ce8a6831f0ebe1a4c371401180a6039c006855705d242f400894850aae421c04a86530cbe45340c083490eee53b4a27831f0c4205941c7838b066a03cc15c401180a60ad4073831f002218840b2c6910dc5044e00d800f021d00460298777001a0d240738557210e194c174838b004242f49af838f229a197c0c094ed289e043c00881d7066a4dcc079c39b01e3141c3b640e7801a2ae40c0811b01ce014c167800c81cf0b7c611409f9b721edc6dd4021804203c4264400d80a600341ef8ab900a60adc006863701e61c0c8e2854902fa))) (q (q (ReplayFast.packedGroup 6 0x6ae3bb80030ade32b4634813516ea21c48a683550aae00f438a870904aa178c319862f277606ac29a420f9aba1edc6b042038af604a405d41df800615ec094950b01761f0c3dd8c891b6a334c6a280a1060a1b420d5c173099106960d28ca904c230d20d2c25b04a631920afd4ab195902fe1318ac304ba30f2010c55706aa15bc05f926d08220ad492584070041012e0d5804f00960ad205fc0410b1d022638487110941000e02c81df000609ac1a2836f0722073424a400380b202241d9808900b2077ca39851f00060a0403380ad802a164a044c05903be09ac1a294af00b2077c0d280cf019a15bc135834506de0e440e6830f099202b40af80bf080a022497b859f0b521394339919d0579057e02c800303be0d141b7918d039a1a941078124815b0dbc13581cd068a084c24f8203015a057c145948d035106960ef856f00b209ac1a2836f0722073421381a50d4a0dbc18784c921164bdc272875b09b906de0e681b685d34c640cc422b8a9e2b020efc51d00b209c4174818f0ade1404239855109ae169425284a903be236c2ea822a85d3148402c851d04e20acc1a2859905760c3c194832b28624f4c7f1849d057606f417486210e0d14862c880030a3a016428f852104e20d14a578593a9fe164c2d087b3154a2ba458e81ff15e916865538b1f15d607fc57b45938fc21ecc3f4459182f601622a7c7b3157d148602c94a90a3b0164171800309bf2af43db8ac089b71fec3fe82eb116a144c2c044d78efa42c2268cb1129da3faa267c7430c21129e592845d162d125616b80b309ad083e3bb88710aae083a229c54d0762129a21bcfe501b63d3a039c56f00e64cac69e420f841e1d3a21ac62f0bfa1b4c354428b8ade110c21b41b7836e0cd414581b90a410cce29d857d166503667f490ad01b23d6a177d0c11f0603647f9428f82f6114c15a423989ee306a115c4730dc608ac3038038840f516c103422b8dca0bbc2ac85a50ec9089685f90b707da3d320f6c57b0c7e07b20f7cf811f8a037c85f41ed9b2e1ecc6cc402f845600ba0e2caab155205240a38f0a81eb167c96c400380b2000c0e28557229a52cca76944b02f60b8c1a282af01ea139c3b0839106560d5c046822502ae53cc2ee86cb0bfd03d602c8003068a0714a57914d0e121fd4a59944f29da512c17181ed039a0dbc15e84c9051e15bc07a84de83db023415795091f0242fc0f1825b0f6e2f2a0e2c0590006513ca76887103f60ad4a59914d289620f40bd826b0a6e0e3c2ab85c50fea0efc17182af0c4a1d741e5843d18121edc60641bf967a1ecc59d4185979601963d98bc8801713dc27d8d890f66361a001c05900060ecc69f800b00ce0aec41785df05d21d0c3108691079606f4308400b800634fc02c8271076605ec17183450962002c822839106560cb40c28064837b071483d85a1037a06fca34418588e614042a8818f256e101c0c285a502ae1294842820080cb34fc355806483b72d343d98b4a80cb3474a828ab32a1216040ed88b122b201940e191eb1775019668e8b3516562ccc0328b3a83b7076c0e181ce83b72df43d98b7a8387157c0f786ac8017000c69f805905c6002c280808d156603ac27d81da801701640018271011a34fc2b783b302f60b8c1a2800b039a0dbc34c84c9084e02fc20280cd01124bdc301859f09ca0edc8ce8335096603aa005c0031a7e347402c82ff076605ec171800b09ce2acc0e141cf996e1ecc65a41c3aa0a03ac2c0807f116222d48ac87fd02a2054c0e186ad022a2eea0e1cb3501fe2caa005c05900060ecc0e18271011a34fc0bd82e3068a002ca848fab244203ac03f8f4f1e023d047b4821117860e945e040eb981a1ecc605400b8ade21d435b91ef0dca0f3421a40038016000c91e882f00f71554059946700e3205c8d2400b800620bc02c817b09160b8c00582b309b5002e02c824f000620bc187817b09160b8c00580b71a3a15ec15793ad285601c42678f6701d61fcc45b85810aba157c35d82ed074a2df2005c05905c60e2c001882f1a3a0c3c0bd848b068a15ec157808d00e2133c6fb8f8100f6002c0f68495039d01ee171882f099e3e046fb817b02b6453c20384090b5e0f3422792391fa206340fa81ce80171b340b084cd11c9000e02c800b01660b5c00183450b8d000e02c8345001602cc00182d702f614dc03d4003a6e2063c001407b80b20b8c00582d70aaa02cc03d422b8f7a544a001c77b0666000c32e820880f710042b7822b089a465c29883cb0a39002e03d805905c6002c0bd8345295e15bc2bd82af047207341b787db019a132404680711bee0cd48ce84d10eb613941e58447080913466fb856f1f02133c095855109a21642038c07f00e108e6157807b00b20b8c005817b068a52bc45c82390a0234742a74239855e01640bd856f068a08e42398551246e16441e691ee847350ac29b84cf20463e0409b906680f701641a2800b295e15bc11c8593039a0dbc3ed81a509924c3c3ad807b0d39164e11c82af0a02347402c800b02f6153e2738059068a52bc171869a847301640058239068a52bc2b781cd06de0694264930f0a9e01ec33e42398ade01641718345047211cc2a8818f0a3a113c9dd83cd0ed5133e2bd84f709f618fc6c242399a3a0abc02c82e3001605ec1a294af039d01c631f81e28017) (ReplayFast.packedGroup 6 0x32da0ded4ed0a761edc2ae8cc109ee000c56b8c3d08be160405088b310e24534a27888105d618ec37b8c93084603fca244163893e01ca03ec07d19aa1ef4669407d8f661edc668407380ba00840de802100fa01741a38adb000630fc05081a50a76157c0398ca106c6058a0dec17b03b5058e08a81f7039d01f602e806480e714eca57824f00fa073a02ec05d004201cca76817b056e15f4268407380ba00840bd83331fd5017601082e300e6058c58b805d004253b40d28da509ee070c0de416380ba01cc0108163038e117c09a8253014205ec438863b03562df20e3c0731581058e0018bb680bb01cc010805d034a058c0dec17b1711058e58b82130385021e64583af19110176010807300ba021c0b181bd02f62e9a0dec0a104a601cc0d280210c9606ac0bd8b7c82c7080c0104087800605ec5a1405d80e6000c0d280210abe0d9c043816323d6045440285ff09ee06f44178b1f026a01720dec0031fe20d9c0aa8135164e2bac3b981c682c72bdc09a8c58810f0c343a3836d00060d9c04390af06ce157c0aa81c30bfe16045678b27022222cc0e483410ee6509417b40878a0206f408881f7181901ce010879b0f661edc04380731b66058c0bd82ec82c753b46d084f7000615742508d2f04ea53ba039c08706d21dd401084a529da06ec039816303fe07240bd914d16fe2d445af86f709ee0b020ffc003175d058e00183690aba058c0e482af09ee0c7c31081ff04a645cc05c8809106a087c92281ad0cf61c1a0ffcae103fe2bba0b1cc5118e2310c04cc4f703fd01ce0108087013201cc5994099894a058c04c831e894b021c3d98c1483eb06b40fa44a1a9da36840ff944f19f10abe0aa8c711a5233d4a3584271009021e010817b010e000c13a802109421edca7694ef0aba0abc11c8581116245645f5946b167112863cd802e83ef115c0fb4087810e127e18f802102f602663488098824f1334437408780061ecc3cd802102f62ed4115879b026a06fa03ec4fb010e187a039c127061a21bc03e807283771c5415d9393061e06ec18486d90e861d9a24ac45708be2c32213c3690eea071a205c09722a24f72109c4fb1b01080e0bd8aa6837b1d1c1868511240106ee1a487152726514c235830f065220b204cc6210ade0f2c26781bd03760262010c0210406084c3e187bb0f8236cc8a28db68427080c0108213228a10163dd8c1687d70d4424a41a58e7a2c3a010c40b004102fe05f81a48337170c0cd43658ef620da135c36504d50efe05d8d76875f1aac1d742df8006004210bc301042d0b7619c87a2857b13c496342a7845e0a9a135c1190b6d095618f8254846717c434042138042080c3dd87c3097a36d2010c02108ba117c22b82030f761f041099145161d084e6cc84bd1b2d083e22f84a68407008410185e515f5080e010818b88ae117c57c412188ae3542062c49d22a1016640c8d68804300849c040378e8e0faa010c02100060ab4073803705924e7c05b80590f761f041358d9b19aa322c183807f06b6095ca0093a880b30084156821300420ab416f80e7006e4e7c05b800300b21ecc3288c6880b335f4633855d04a6083a010c059055a00843dd87c31976334c41886c715b6028412e8871196e18ec0d54021855a01643bb857306b61eec3e1800302420b241bb8127273e1d1c010855710e2453427185d90e1214bc062849d06120f2c8f34121800600dc57b8acf251e2c5c5928305067214ec11983870fd22c7c42b944f229a0bac57581210dee03fc28940c589622b0c13b903f1e9a430c39888f110e6062c9d184c5217501665de87770ae6016453f835510e2080c32982dd06ee049c9cf80c5019600849ee82bd03220efc18483cb0c4209cc48383c9806a2fc216ed14d0dee155c01b8aed15f62b1458283610a7607243ba91c5096a2bf49e28adf058303fc19e851a840721c48a685d90aae016453f87770ae609dc33b91c5080e18bc10185351a96454426290bf04a6097a15ec5570eee11cc17084d709c60b04261428b83be33aa135cd130fda351a090caeb0fd20c1c2c081211175084e65587b31959080e63287b718d1077e3db8ce6835713ec30f80d18a761fbc3f98881116e108c28a8580806f000c48380d1006e06ac0ef855d0f66080c050820f0a7615bc18f91c510e21a441e5863b0426352c2c042139166483c45b420f814214ec10787f3116e160427d8d52841f187c6a94203806e03440d581df1946345c0e4914505be157418f91c5289e1d0c34883cb0c4218449ec8d5719c206b427b827f0606160416e88b083bf45146568d61039202840ef87ef105219346be944f10e233ac31d833d03d5077e8a2861f1aa906ae8a28003189e3174634853b0f66319c8e2944f229a317c62086f709ee03fc18184db0e76316a068c03700064514a8587bb0f8206ac068825d04ae1b1a068d50b01a2077c050950b238a513c438914d04063314349863b0dee325c9d480ff0791080ea2788710d2618ec9a741dfaa16316418291c5289e453463d8c4d0dee5362068cc751a660ce4182838710ae20fc8e2944f229a369467e86f701a106ae8a28db71916351c12e833901420c141c3885b0fe6187c6cd40378006077c0d2857b0252080c107853b03561dd43db879318ca32a468f80a1039221c48a6863b0e2a339c13f833d006d)) (q (ReplayFast.packedGroup 6 0x155c438914d075a1bdc18f944f238a15dc00681a509e2156c348863b0a76160445988b711020bac3f9824d04be097405080e9084602dc1ff845084bf2c7ca6a8aea849b3134a6a8c7a824304849c88239821a0e0c9c0422f86720d6c3874121a4ae043600a810d013e08bc1268a7f0aae0d548a685bb096a4cec37b812108ba1edc11c412199ce359407f812105790936086861d045f05ec04fc10d013e08bc167914d0dee0d5429d801504be2dc45b7845d0ab613c42c0944f267622cc5a7824d16d9097e086809f045e0b3c438914d0bb218ec1aa85570ef214ec00a855f04be19dc31986310c5e0a3c22e82a309e2045c2c085ff116222cc1ab889911021ea419a872509821464211809d056a47449b942a386aa513c99d91d119ca358c0398d1a851f1de46b684f1022e15d4a1487a70a6a0d5c392846f1ba9097e04f831b045f0434117809e84ab117c08e422f845e09543de8b3a84ab2ce4117c53b002a08bc22e87bd002213c408b85ff06ce0d8c8ca918d193d08be29d80150af614a4117845f157908be08b84f10bfe0d8c8ca8bea84072dc43de8b72835717846b7409f821a0054017855706aa453437b80110356027c6bd933b096a117411c409f841e00540178011229a1bdc04f95010a76160445982eb289e53b429d8c1f29aa2f720d5c015021a00bc008914d0dee0d542ab853b0f6e080c0d5802526760952101c7b7002a00bc008914d0dee027ca80853b0406117ca768aa30eea0554012880505d62c6c238840d109d080e3db914d0dee080ca2794ed045d095625a88051aca339c126c2eb29a9092607f8644847335a40108cea845f2d540108b8e8407045c1b585fe836f1caca06409f89e213dc2dd94ed013d043608693910af6060ca54810c80bb1c6c02e418b8232045c5ad410d8af604340bd818b289e42520c8c1190e5645aa0c5c015021a05ec93c853b002213c40c88871229a471431d86f7031616040db88b319c6220417586b119bd06de37b84f10a76160445982eb29aa2fd20c8c203021b06449c0801500225404086944f045e08e40d281b68473513c11c422f80ce513c1a39343295e093c11c824d08be2a9c5938acf163e095456d81550682192c238880503921afc414840f03d5043600a857b045e53b40788249021a2cf2124c22f0af60054a7680f10022453437b95010a76092422b845f153a0dac0128805100e0bac423825f0e5609ac3278ae284bf2bc4a6a8adc849313c429d8581116245644228025165a09ac59540f1863e1884a76830d0e8a03c2117c01500225404124825f045e06de278853b036e160212fc347061a4114117824d89e214ec2c088b122b2093412a80a1037e19fc5e54255954e0b1c56d424d96862b3c9ea8c3e84930044a8082398f661254278853b0b0222c48ac8025037d08be22f822a844f0d3c38a939306160a0c4164165a8f605920c8d44b0321084e37e94d4807b09b401e41918322080e0bd814c807b0ddc1a881cd00790646a2580150a7615ec0c8852909e2084c0b18d7d022e0dac10142138766084c278853b174e351c593811706c6117c2ff4213967613c429d811706d612542ff41f7901624240ee4191802a540429d857b0f6614a427881f702c6084c1ab8367195a07341368699160a06441244213822e13c429d82038bfe117c07341f789e20054a80853b076606dc0d28580836f06fc458915923d62fba0c8c0b708be22a42c040bf817e097a08fc69723a250e2064c119022e2a62054c34b0ef21c549c986f10cb618a202ec55102c2107c256403d807a064433183b5073a51f201ec26d039a0ddc1a88803045e02a40db8335048603243cb402181fe0af200ac03d004244fc2028015007a2fca00ac015007a0174044c7b718250176171803d182d00560bd805d068e0084140826f007a2e2403394af002a33f202ec17b00b900566998073002a369202ec7b3004209bc01e8347037a41140798067170e34c467d8073002a368a01ec089004201741bd857b03ee000c0ff8777274a538408f914d10e20d5438887150e1200f415c84d883ff0ab41df40898042017434c80cf03ee07fc044914c83ff0a040a641f782f601720e7c1cf18d21f0464541cf8f761ecc633416586060932095c18f0b49034692f87d680bb008489f857b030601742ee802106de0174001826f00ce06f40df877729da0d248228557063e13ac3a1856f02561c7419a828f24be4fea056caa70f662a9202ec021231a15ec0c180ad02ca073ca7680d1289e01743db810d97ba307c0398bee80bb117c2af853b00ba08e42c040d18042073c1a494ed02ca0dbc056845f00061d1c18694ef044e093c0c88871229a18ec01e82550bc618bc0ed80a1021a307c27b80d129ce03a2086c0a108be539c08641db97661edc5db41cf82ca00ba043c57b2326021a0b2c02104de0594010826f037a02b422f853b039e2fbc08a83630bfe005485741cf88be14ec3d9836b002a2fb408a85ff09ee3072056c57b0306137c010836f04de11ac0de80ad02cb0d240b240ad815a00820e3caf70f662bd20dec347295d06ae0d587bb0f862e920d5cb710f6e2dd20b1c2a30f761f045d3409981fa2122039c55f01310176458915923d62faa010c02105c601745e0805d004201cc0b181bd19a611740018adb187e028432382610356) (q (ReplayFast.packedGroup 6 0x45140788d9b1b8614e408e80e680b320bca2a855f2662451402c80e72846456445880610f11047623281c281e3366c27a8dc2817f01f400b9455017e2dbc3e08b98817f51548a2816280fb006400b80f100fa35b43e0944f1b9501f600a809505521de43a6824b06ae4dc408e80bf0f82350c2af807d060a04548a9867522b203f442a82d7045e321a05fc2a9023a025412582ab0e9a347c33d83570e52202441a8003160202fc63280b92489047610187c1174503c63e180f1289e06aa078c015012a0aa43e1824b0ef24dc499887bd1ace0d5c3a68d210406072c234811c80fb13dc6df406b8a7a14e45c8406189ea103a00cc06b00c201f464a87bd0f66006203ec07d00d6018485e8c930f6e16b464b407d80c20e0c0358017013e323a030c06b191a1f0c3dd87c11926325c64a806101e101ae07b801700fa1ecc03594a9179501f6a278bc880d701ac3de8bc680d7513c249807d05c6332c278811705c6332c668837308d60c3c56c846900d60d8c091406b8bfe142c0358dd50e364f6c08587250ece10ec1614123a32a327a07bc0172701032ea29822680d714f429c8cc28033324ca548c96802f05ec00c8017032601ac6548a7f233101ae65687b7195100669c88017003203a485e81848033005c0c98c8d195a03a415487b31955005e00c8017032615ec0bd8a7f15be33a49c883af19cd006600b857b019600640af94b301d1006600b80cb032a048c0c9801900d60d24074855306e203dc27d807f04ea0e4404684eb1e9d065657587b715cd057e092815f0f6e0ebc689415f9a221ecc687412384b6094c62440f799e61edc67740cb8326005c00c806b011342f4074406b802e015e5ee87b317b5006667581df19d602241ef8398802f05ec00b8193272215e41bf857b14fe07fc1ad939508c600640658120803329fc9c88277017e048407c837f247a006402b87cb00d63ed41e440cba47a0b5c080841108aa318c92640198af210043bc85550a6a0d341bf8285066a006491180970f59006607b80190b6211fa04ac0bb0aa60ec200bc17b01d2005c1a7855328860ec200bc0e90326039c05d923d002e35f429e819500a615dc69f81cf03920d0409180e91a7e057c27892791ad2025423880b1019616042328d54819715541a688b3019620a4175863b03d602740b0889d2349005e074923d01761ecc0ca8577002e048e1b294b506ea05b480740178aee014c91e8d67012a19ec05882351a420ddc185801708aa10440918904832b48f40ca80ba81f71d9c9889498812b155491e834d0aee10041ba94b502ea0a1400d810111da05840b9816d01f614c419a80950db50dd620894b4832b0aec224857306e9032e45b887b116620a42aa923d0aee100495a88cd0746027405581e9032a16cc065844d0782287c6aa44038a66100a207c4650b0110363e19080876312d405d4105a01e041407b881c86cb1a442008365093a0b9c1d894b6880b29fc07443ff87be03a21e7c7bb15d50f363dd87c11a250e563e08d0e83271f0c0c983830af60e541ad87bb28f234441dfc2a901d10e5607883df28f2495a0c9c7c103260e54591944f15cd0e561ff8abe83271f041c1857b072a0efc68787bb032634421dfd44f070615ec0908d4319a20d6412b83bf03fe4e543bc85790a521c942ad84f1079a11bc238862b1b7d0e563dd83cf072a0ffe1ef80f0879f03c4154939124ad0f361828119098222843ec884b22f10dd62088375232e493433085ce872b4e4468943758aaa15cc2008411119a11341e6839486b751e41df43398bf611fa199c35d0b110c6e7ad8f5f07ce3d5a17bc2f71a9d0b1e17682c685ef36543da8d9285db0bb41ba820e85db0f941f883f31ed50b1ea838f80858301441dd42bd80f204b215cc137204d08d60c8823503b908e67d68238854b09fc15241918ac20642030c5530cca1e443849443064251d403083cf294a09120b2c26b023213b40b242b797ae09fc5f442af8dd61182156c8952489088642a851704410a96183916f0349012e1aa85571086012a151c62307390a3e389845084db09b434c871883ef07dc94f425f8c46198c37242558d1e131a126c72b0dbd09268b994570c9908e64698208841f43e489683ed1f0506de9f681890d890486078805d024103c6074939101e24e02090cc150f7a304a086c119022e2d7a078d4a901d30484044c0e900ba0222074c05d01d2043429e8db7238a0a92074c0e9021a03c48e2817b0f764f62078c0e9021a14e4285805d002a15ec8e2866d056e13c408b836b1baa1cac69487bb01e24f62090c05d182d043602e8c1701d2513c3dd805d021a05ec5f9410d81d2155c1aa87950dee1eec02e80150af6043427891c5024203c46708b6b1aae0dac124412182422d445bf8b5f29aa09ac42588968243045c012836b024233d40db8cd68243201c423880505d653541358d28821b005400840e98f66305402ec0150a7604341c187c10f8603a40908239272a29fc3928dcb28f2156c2788beb060a04641078581116222cc45a8845113222043fe886122d613040a78d0f1b7e146423780fd069a0172107ca7f04a904863e187bb070615ec2dd83bf0aae0d548a684b526761bdc6888dc101fe083c15e40e9821a0e0c2bd8121032603a20d2c307066e0e1a074c121021a1eec1c180150472) (ReplayFast.packedGroup 6 0x7600e802f034e03a4a59801503b500760d3817b002a177405487b7015a11a401781a701d200748a686f7002a01ac29c80ff09ee01cc01080f703862fbc0088175061a53c4606811128e101ae01794ed00d502a60d3817b002a177401781a701d2007405681d9229a1bdca76801500d630c42be80ff09ee01cc1b58beb02d60c34a77801104ea53c42bf80a8815b00540d384de805f00540d3802e80d700540d386e8802b00540d383fe80cb1a640354015834e15ec84a806504de02b402980150aaa1a640cf847900c102b6032826f02f60d1ca5784b1025e031c05681a70af613c4283808d0202410483380e51e4d02b60d381af015a01cc0e340c7818e069c2bd80e900ca50ec0c140c780ca069c063838901d1031e032826f0aa2031c0298473033e0052063c1a700ca09bc0bd8347295e0a442a881b3020213c4258812f06de0e4434c859d0dc60334063875f0ec60b8431e419f890a1a649ab84010dc619848f385b503c1047627481c281d70c040cf4065834e0ffc0d380650299027e37c870928860c94a3a8665035619ec32c82450c421b6a032c1a701d234fc032817b217a069c0758053013e2edc3d98bb4813f06dc85e8555034e0cf412981c9023a1dd43d98369037e055435680b90356007c33d827f013e2fb439c836d061a52f208ec1c9036e094c19e90bd034e2cf4619815506ce1ab405c8773100a51b413f8bef06da0c343a394bc81d704743d990bd036e069c2788b3b05ea03aa08ec1b7034e42f42788c330a7a2cf4075c11d01d506ce92781b302c1019685e8065034e2f2a0e7c55b08ca13bc2c041b7834e03a41ef81b6839719541de82cb072506de0d3822a835f2c743d98b1e834f02d42bd81a10c3605ec1679195034e15ec0d783af05c600442ad85750dba1c9459d84bf17d906be1718011034246545f5855b0aea1b7439284bf167106ae35680b906ce0ab20d3c1a70f7a0b3c55f41a7957a0686a5493912701067e19b819e80cf1a8c033869e81e3114c40e870b01e10656001840c812b06543e1809480b7016c0744195872a339a0c9cbdb0f7a2f620c4c3232a05040608b8119020106161e6839882eb2f2c3db8bc682e32f743db8bd882d714e4322409599d21ef4673405b812a0a2a019c03300b5058e910823882bf139c17641258a82084a022c6d30089048e8a2860482430d2482240fb8032324207cc56f09c503de29c84da817f341c2748d0080d7154c33294430f221b6ca3a9497064a1c2403540a9822217fa040d43b002d019e2698638801735d415a400381020a44005857b0006019c0c14081a89e0a44005918d005d016e02d93e5035d000e148800b017e000c9d0808101d1000e05f8291001602a400193cb01ed02a6148800b017e0dec07480a9024103de1bd81cd06964f7c24580950ef215e43d6850d272a459c33781a101f211fca72842f041103c61ce8060817f03c405f8291001605eca1d827a817f02fc078d44f024102fe154829100160dec05f93a1055211ac0a640bf86f611ac30e40bd8a9a0b341d3843308ea0b9a05bd3ed036e06240b880bc816334e421b8fba810f09745d94083a71629e203ec539038501762d1859f0ea1002e07b800b0032005c02e82b3049e0d0c8ca828306da513c09084b1017e100c03e81d7024a0d9c9cc80b9010e03c440481c90e4a20d40fa821e80fb02fc91e855506860a0c18786831dc2020c1de843880e31c34058806080bb03dca278121002e006400580fb02460d9c9cc8809106a12c4038805d016e057c0e380b917de1ecc69a8c570c9e1e7403e415f84560d9c9cc88070fa613c42be81a7023a06446064123a89e01740df410196d21ecc5b340fba89e017401740f1822e0d9c2788dd50a1604740f6405da9520172076c4831e4d01761b9846b289e048402e93cb04e901762aa837323b612c402e83730b3502fe141830f28620db41a182d728660e6c04140b78e360c3c1a193db02162d1c1618329050e0e4497d93f90b3e1d443b3407184e2166419593d280bb0b5c080847f00b31de42ba86fe8017002ca2780528017017402c801900e2005400c801701e2005420094a900060d9c2af81550686002c18782bb01da02dc0b58805017e1dcc3d98acf03920d043e6855504fa027c34880b105ce2ad415f409f880215bc04f40bf861e02fc076c2bb0ade50bc9268123093902fea5490bd164e2b3415d84010ade0d9c05b8fc102d6202440588351212155405f867b013d02fe18792450f4a093c392846b00c202c407d400b802a52a485e82f50abe508c404883501720d9c15d80bf0016047205fc015080215bc00180ed0f6602fc63740ed880215bc63680bf80fa19ec2aa809f82ea4dfc1e582e7119901f6129924480e30b8c00183670abe01c409280b9010e094c0f684650d9101c6154801480d7188436b86d92652091202ec0590032005c02e40618dc21b8c31082e680bb01743d982e316790176001801505520b8c5528ba716821574129805d0aaa48f44178b9116f60184232807f116e1fcc076809d00e2233202ec82f00d5016602c805d002e01f402c80bf013e057c3e08daa82bf08fc3dd8dac813f027c6ac40bf802a016600680bf00fa016400c41238c465024265860881e310042b782bb08e614042a6818f078e22b41224059a8aa20bc02c87c10f76))))) (q (q (q (ReplayFast.packedGroup 6 0x42400b806702ce12ca033c6210c4603a2016c4e7010a03f40bd8177059e00b49cf92cd022213340b8812b03b603e41138337029e09fc1ac87f90ffa211442c82db01d608840d6824f00ce041c0a64171a73e0144021817b02ee0b3c0b88017063e18840e04171a73e014402182cf02f605c40e0c311050209a20b8c419212900b60ad802c826b04ac0ed822300ce089c64d8171066e1bf4152402d817e05dc016801681f304ac18381da805b05640b680cf010a012402782cf0206044c0bd8573005a18843b187570c460d6c0e084e510de11e4264828109220914139863305a241fc0db402da72202140bd8573005a14bc07c4035806a01f207cc0510086112c047869103b604d418f8356805b05640b682cf0ae614d407c84430e8e00b437182290db502161678103298205ec0bb8573246a043c1768477274a055c0ad8159010a07cc29a91ad03c203e4221840b0e861d5c39c8017076a1b6a0f9c7790eee42520b3c3cb01d24904311909100fe07cc70041098eee1de40324085859e040c0879235022605ec0bb871d0d5e1d2439f80850eee03a400b92410c4642440548064820715cc23985510a02042408181570822059c23b840929be40aa0b3c109020610440ab8473065605bc815816705c10da685e819e86cb0b3c0d54363860600621aec1a704a606821adc27d02ed0d5e3da8170858f03fc16342f78f722e9a051c321288d023e17b843d0146023a1a7c4cb26a90d0e7878f1307ce3c5a1a0d0cf21c210547e1433d814e371219ac10d022a2e02187cbf3060a2f8a180c01d17450bde21e82f707d20f447bc42f79ed60f7487742f58a061a1a176c47308f6043a175c71b22b908167d6820485cf13b4173422984520cd2110c359060a1cd20b4c56506d63c6c0b44217822a03ac110821685cf0c1c07f83a885bb0b740d342df82f6025216ec26f04750b3e0108176859b167ca4e41498a8e4ad20a2c145200a414c0a18f2a828b051480a81371ec1051609e81391e3103b60a280ed0292051c78441459e3e413c0a28ffc8597045c08c8b64854309fc18191eb100a20fc017c0ff0aae0d1c01787950dee0a8419e81a0858f0c0c13f86fd07890aee2ea85db0dc90ade22386e285670c8c53a42ad8f6a05aa119c79d0be20ab439785970b1a46cc11942ad8be223ac45388d5119208cc2c586168007000c15b42ab8006190a154c003143508ee001823a8517000c6a0428180062e5213ec003239d09ee0018af284ef000c56a4275800636ba128c0030f89092e00187c8847f000c3e342398006327211ac00319b108ae0018d2c844f000c69242238006360a10fc0031631084e0018d9e841f000c65f4203800636f20ffc003170507d60018b6283db000c55041df8006356a0edc0031a9d07660018c4683af000c67b41cf80062b920e3c00319fd070e0018d0c837f000c56441b7800631520d7c00318f106ae0018bd6834f000c5e241a180062ec20cfc003185506560018c2c8327000c60c4185800630420bbc003157505d6001846c82e3000c6c9416b800636c20afc003164105360018d90826b000c6ca412b800633b205dc0bb2971047e182811506ba095c05c822281cf1c94073411da1220144360411b8ba223da080cb730f622dc207bcd6f0f6235b2074c77b0efa0912073c37d02ed03861909302818f01bc93840bf8882029a05dc4d70255016e001805a815b000ca0140a9858e057c054820f07d2440a054c3f527f9027e7a390ad01c23eda04dc0db1fc101ae0358003120102560018b368113000ca71408180062fe203ec003180d01ce06c80dd01ca3be2035c00315fe2b241288ad480cf000c6a78b0904ae32c2032c00305ed016e5cf8ba0805f000c01740578ad214d2017c3ad02350086001809a803b1efc3da8ba48033000c5f440178006046a00ac33d0cd5000e00a80210006065400a8021003a016c001c003005e1f0c0108019002a005c5aa402f816a008400e86268043000c0d0802f0042101400a81a1010200be00c801d002a2d643dd8b4e8043005400e81a100ad006600e80150032008405d802f289e1032017c0150032008400e805a8043000c00c801d002a02d404a401980060084074806700ca008400a801901d2019c010801d002a52cc0178c4d0f763102017c02f00ce094c04f4067804200740a6405780060612017c021003a039c1df801d002a0f3c56f40218006108402b801d002a008402982df05020aac00c867b005e312c3e08c408043015c010846500e5008600a802100ae019c212801500d61f042438c4b014233ea035c01d002a338409a8c4080cf12c402b801500ce047c00c806b01121f0468080bf00f9022600e801526620474671406b80ae0054033811f00321ab48ac88b10cd2153403593c9090d01ae00e801519d214f40e78cde80cf0054035801926fa1a5c84d86a30e6e14ac17383f900cd01ae02b86ad22b222c403581cf00e7005403987c119e101ce00e801519bd01ae02b86ad101602e40aa801d002a143c29e8ce9189600bc16e867b23a2336a02bc003003a005456f87c108422ba2017c25303550076001801c802f1eb43538016803b00bc00a801d02e100be167801d002a064a010d18d00310076a548089000652a402b8015834e007400a87c30f6e2ffa00ac015034e00745fd87bb1861) (ReplayFast.packedGroup 6 0x4884102404980be012208dc6d30235050607484fc827f0c1c1828bcc826b1d046e5411f8baa0b02084c00d048e014a050c0a10ae2140c2a5858681e70f9401840ed89f200c2072c00d210e014a06cc7390d4101fe03f8030813703b408f407380e6036404d8f4681c70374778409f81c6027a06fc1c501be038e07991e281bf038c07280df11f5038e07181470269038e78980e31dbd03b608480ec826b4e140f74133856e023a069cf5301a652847d3412d8eba4532095c25d186d04a67858f1301ba3bba093cbaf024309745f9411f81da1d4c09d813f1e1900d601a8030815302a4018410d88b200c2084c139028204f478a4107917a018a081c4171f5d012e018804b11da1dc207cc021035503ce07280df1f7d034e06d80d71dc500d601a91cb1eae0f7486440cf86161f92065c2bb107103161a08fbd08263efa047c08f006102d61d2803081430b8c094407d892e1b3a018c031030201f2018cbf10062028435580cf00f90286050803100fa152c1c1817d018a451405a88650cf2003407980d2814300c403e854b014232cc002886501e632d2018c03118190286018918d1819022633486e480631ed460587b9000a3022005c52305c900163bf86ab001600542a4803101120284002408980621dfc355800b002a1c0c188404b8686012c80c83f52035012e1f783e9204900c63bf86ab001600540be877f0d56002c00a80310a0a0de4005877f0d56005417a812f0062023428286370e0603e43bb8089001a0f7c1aa914d00960c7c3ae85e704aa1b8c139810726e608b405b8103019601fc0038f3f06363e0c79285c3005d041e04686cd016e032c081cbe117e230345e8824d1661032e22d807f061e0c6a05bca97156e2ab41738ab081131dfc355800b03020052018c77f0d56002c10a8014801700c42a4886510e2199433380f90cbe194c1cd803101960c7c31080b7056a5214005914d030202242818761025a040a05bc0cb10e2199c32f865300620c7c310800b030202241cd80f9016e1db4281923b02071b8c17c81b904e502de018914d0a9202863b08864811305f4018c87101120c3432f8653073653bc36c87670e120c243c6876d0196199ca7683490cca03e4018800b24e6141c050860f011e01f2050c1270c2102260bb88710cce06844388667019618ec33291c5229a1bdc04080890626061412e80a1016e0c6418b835f03d6070c101882b060e03fc42094e8816f097405080b7038e041c42b8103070d041e0508881287a04aa05bc25d034a215c12e8307016e0a7a081c081060e06aa07dc08b23f103e68a687090e221272079c0cf0ad6426c28180110c3205f419d8be1060a0e0c5988fb90665034e30c8be106b22c345bd8d87023e193c0738cb4819f02d4067918d196a1efc65940cf82fa031430c8be1019e047c3df8b0c819f1efc5bd40c58c322f845bc811f1579029695a80930fc900be93a8266802b0054017819f014a07b453f815f04f6513c8e2802d039e087c0b2800c816f03fc0c940a5833e01aca25819f005e0292056c05f10be0122052c18314fe00b40518281001a0084040828b01120e1c42a8845003206ac1358194814702b4040400b86aa4cec1ef8113001500be16f801580d6228c0cf80850aca42f40aa80a3014a00548f588050a3e00bc0df8277084e073a017c51f0aca47ac40487f3217a00bc0eb80fb03b2094c050861f055500be28f8565005e53b4150820e805f1594181827f23d6201441f94ed02aa109c01781ae802b09ec1158239046a45cc4028829289621c40db863b0029029604285650e3e008410f827b23d6201c3e9819103762ae2051c12104de03ca042d4a9032901ae00b8abc80cf0cd40868d2a80cb03a426c405788c20a34096404f8a8e100402b40498bea4b3a021cabd00861efc3dc8b2680872c0c3d88b048073151495b4035a19643541eb8f5a805b05ec016823b0072471418f83df056a512c1bc83cb0c4204cc021806b04e600d2021c039059e08eca2583df005a0ad4099831f079618848e2837902f653840e0807c807305ec11d9391212900de1a894d0805b00b41bb817b059e0c4401c802d06f60ddc01b83cb02ee0b3c081811325ca0cac19080fd02f6012413c831f00850126140835b1e8e01fc03e4043850209cc69f8163026a01fc18d403982ee005c0bb82cf0206044c972802d06ee0dec0bd831106b60a04320817302ae3ce436c80a304e500de0bb8017006e05dc167810302264b94016837706f605ec188835b050205cc0ab8f390dae113a01bc2cf0206044c972802d06ee0dec07e817b0ae600dc0b9924d2122070409a4037805a05bc0168177002e0c7c0b980a4805b00dc016817b0ae608ec9c88065063e0f2c01c871d0d2214bc7ec403782ee005c016808500a2010c2b9803729ba02dc3108623018a091201bc177010a010c028802d272201240bd82cf07960c7c0548067019e0d6c03f80371e9e3e0436c827308b6519c13a82ad03bd00de0bd8085008600b4028817701520b3c0248067019e0d6c22083cb020600dc1f282251dce1b6413994671f0a106c27c8212806f05ec1ad8623010a012402780510086004c16785731e921b641398351006e082410c815b065e0aba033d39f06220a040698f5307ca0fcc7ab402d810a01240288043020605ec0bb802d0a4e)) (q (ReplayFast.packedGroup 6 0x3cc0d7815b1eba3d7c7ac858500e302fc389400b8622021c044808d00c201fc1a6817d11fa002c7b3809b1e4a01c405a8be5022a2cd2038cb33022a2f8a005c09704ae098c0308089010e0c441a688fd0a960234000824f0376304c0938bc104da21940998071050e002a04bc08d00c2021c188817d01120d3447e807f012e3d9c04d81bb1e42345c08a8b6a812f02340308087062205f4044807f00561c8404b809b1e4a04545b580bb816a2cd204dc54b0f424d9204bc07f037206ec0798c13024e2dac08a8169084a3582044c089010f028c1ad81cd049e021a044c545011a01fc127802b0a0a0224188809f1eba06440ab80bb00190226282808d00fe00ac0448f5d032220bc00640898e360a44282848100c235cc04485a700190226030807f011a06447c081b9037604847c98f330b9a065c40a881111c6231438285950dce185c7ca87591f190186127806106b6028c0e68087a42a060a030c061010e06cc0e6802b011a093c1f5809a80c30234127800100c2111c0e9872c80c303b432a8089120e0234000802b049e01842d580970a0a11d42d280bd01e210c4985809e812f093c0468089120e000403080ed0056025c04f881b02661b4c30a4097811a00043bd824f120e0c44143870d00161b8c047809704823d5445f848e80171d8c3ac800b0de903b6127808926ae241a044c08d0056093c0448311013702cc04f4089849e4c2404485fd011a00040e9825f001a03b404d81d3001a064403f808d000200ac45c810502322f7a082cf1f0ec63c9a076c19100fe19ec015825701362eec08c81510ff2456448194fd03ba2f2c1ea8b28813709040a0402b823e04ec14082ff01361414281802b01d9018603082a30245029637a824480e31d7438681228057151c1278569080201c414280a5120e00ac34c907d2822526433840a5869619a405240ed8502026c281800d00fe047c1c2808d049e021c0d981cd0ad24854097818b1bc21ffa04dc11f0502074c04d83850502047c5fa80ed17be01fc046800d02323c9c2b6812e813704ec08f871b020a0a0417f808d0216026c17587cf0001047e09d82ff02be04fc38d819b210a0b0c08f876e8337042c255413f82be01fc187838502760bfc04693ad027d057e18781bb00fe0e1409d828105fe023428293ad17ea02d47b3413f97ea03b40ed413b827e2f7c1818bce824704cc37182bb07390006091800101ba04ec12780d500fe057c372819b0a0a206c0478f6725ee07a461d8211120e02240e3419b849e035440d80a882bf093c091813b000a000406e807f02be1d8c3ae87570b0601cc7c48f8b070a2ff43c08f850da63e1c3d3909682bf04ec1278623024603540d8819b1a72048c09d824f000a000406e807f1ece4a540af8f7503224bdc02981e90b4e084461d81c683631b4c9da4123849e077a000c07f00023c0c77f813b049e0354372881b035e3bea000c24f000201cc03f8eff02760a0400281bb070a2ff45f985691876048c2a384a3276610d4783400180fe3bfc09d824f01aa000418887630c460b3c69c80f31df6066e02693b10775000603f8f0303d64bdc0f485ef02761aac12780d506220a4437293611de607c42e188c51186204442f819b032e000412981b083d701fc7818eff02ce3bf20f4cef501ba3cfa09dc24f00fe03540d98087039a07a40ef8157025204ec18880730272051c07180b10a0604ba09dc1b3010e04ec1be944f0be504ee12781cd00fe090ca3792f701c603540ab8129027204ec03980b1054e1d8c40d808e83d3093c90a41df859e077a071c0e31e49077e140831100e5076e05a8f68838f071c05a8bc083b33dcc0ad8f7e8397440488f81631f1507267be815b1f1106167298184838f2fd412b8bc283670d4c0e34087810e09841318baa810f021c5fd41a182fa05da0c9c17d059d061692382f88297018c16c92e6826b3e6c89b816f224d03de5b487b116cd034e06980f70f7204d2069cdcf0e8235c2057c505102d007e00f808481573e0c20b8eea813b3ba477287df1dbd02160c0817680574bfc94b93612315007e0c0800385ba05ec1388365013a02540ec833f030a1554069838b068e058405580af071e09bc0d081c9010a02e4148824f22e6007c404800305260a5441a87991f9a00ac457409d849e09c416e836503b20cfc0c2855501a60e2c1a38161013a068416f81c9017207a441391592906320c0ca40d381fa09c41a38365052206142aa81b302f6076419f82dd04de052c41e853700fe0e3c06980950342064c1b380b90392150437e86451de6004414980a1003e0652069c15701a5052e0ed86d900fe03f41b2818502f60b741c781cb00320d8418180950172052a0e5c6610caa0e6c58981ca83b706140ab930c83b30da40c2419f800a067a0c2c271030206840c2818105ba0b7c00294a9032a09240cf4185830206120ebc08d011d05063468140839f181c94041c797f62ac412d8bbc80630fec01841c587fa00c20e0c3ed006106fe1f780308377116c01841b988ce00c20dbc3e9006106be1f38030835b0fcc018419189e600c20b9c3e3006105c61f0803082df0f74018416787b600c20b2c3d90061058e1eb803082bf0f4c018415b87a200c20aac3f70061053e1fa8030829b0fc401840cf8506033a017c5ef005d04ae0958ba880bf) (ReplayFast.packedGroup 6 0x22f423e40c18a4a025405683cb01ce543406087df211a40a409b9074812b02b47b68f970baa047c1db83bb0152003c47680cd0182025208fc5d51c065194027804d1072125c06c40ad823e3db40568f8f029a3e12056c0b11c0605d49238f451c0642143ef885d1e6e3c64054849b092e02ac0f08fa10a6a3c1423e843f101e02b47cf411f829e05a40bd811f248e05dc84287df10ba02a424d8497204e04dc0a7815507823aec8538007227a00f40f0847d0c0e3fd4407913b10be47c208fc14f02aa0f0406084c5023e3aec027411f8fbe0edc2cf811e82f7053c0aa912e82ef3aec0bac16b092e013a0b5d465009e013441c85a30b3e135423f4169829e43ea078c0f11e250586046805782c2015c7bf814f223d0586894808d1f3a05bc89c415f839607640db816f21e9056e0b981671e25052e0548065244105263da8c1c814b1d7431180a4828f3c9479081af1e51027e7cd809f1ee1050644f80f882570e1435c812a805f1704017413f8d7a2af209dc5cb005d04ae6b280b51825000e0a48002805300a400140af815e000a094c6ed000500e601c8002809f013c001411d823a000a093c6c10005042630a800281f323d400140e790ca000a071d2f90005037e9d9800281b34ec400140d18f5e000a066c5670005030627f80028173141400140b18a06000a055c569000502a62a28002814305fc00140958b0e000a039c585000501962a3800280bf160c001405b80b6017c7c581af1f39017e0df81b72271016e8888f73029e4402020c003113e010492d91a680af059c0b98f8a808b045c0c58b670f6a2da2021c043003a011403f81171e4901160938042803b0074055402d824e039c0424021a34e000a00cc1810005005e4458174802b23b40079262800705dc02d8017002a000c010804500320d741b78699068e411434486e30dc21d643af832f0ba218842308064803300842b7802d002e016c001801906de1a642ce80cd0d121b8c3709351065e0c940ea85d10c4245c4032818d0ec61d7c02b80d88033005c02d8021005a000c04a801900fe02340d381151e3a02e445c8ef68043016c0bd8017000a014c02d94a9008a008433d8095003207dc0ca4021802e016c0018021008a001402986e300fe0aa4097808d0322041400c83030355011600b805b000606f200ac015002e0ecc02d40158182005c07185590cd218ec050805b00fe05ec35580150042000c046804500e60bfc054876509ce140402f813b016205a408a80188163005c355801503ea03e40ff8b35067e150c16340a9802e008406080e30cc6195c35580150efe02a4122818f063902a6039876100b6005c00180210182038c022808d0cd21c2c02f80a880e7005c02d8003004203040718045011a15641a2876d0ece14049d381ab06c603b2022c08d0ab201fc0bd83450c42011436983b501a20e44194832b08c21d7403982010c82037a039c15709c202c4094814700e5034623c87630ebe034437a828d05661074270917a81c7030402d8017068a008400180e30212188431187590ebe081c19781d10b7103461e1944d284203440b0410980b6005c00186e481c7016c1a28021002e000c1c8819901c2513437240c180b601fc0bd80170d560054010800300220aa409780c1011a06447958f270f02141c79683150ec20ba2060c05b02f60aa409780170cd2198c008805b00fe000c04681911e4e141c18a83bb1e42038c0998f250e2602060ad8f2280b70204060801702120014000805a82134f5c00b40f7823203dc16540e381c63c72048c0d70121039e0868127157902160af81a1153e05dc0428b170c3204245774085810a2b84a27814a810b02140958b15000a2af457d80e70f722c5a073c1a1153e2bec0958b15027e05dc30c80a115de2ae40a0838d01ce2b4a095c17702d62c5c30c8aef0256060457d416b8f6a057e0428afa827f2bec183813e82971ed458a412b82ee04240be8a9e821305dc0a58b1506760284084830506661efc55e86fb084a04aa0a5c17711960df4569814101422ae20a0c30502ee53f48ac8855045e2b1c31b8abd04b2085c09fd44f15c104ee0e1813b04061bf47b8413b840602d40b540298d2a00a4050875711e5042e3bc85790a6900060c9800081d7342c558400182fa08ec0be819f000251e43bf817d02f64252000c17b02fa05dc0008081035600640758855108a00b4008826b0f0e08dc0ca41038206042a093c1b90376304a05fc0bf1f0d048e91382d30bf21b9c0d141218bf2052a08fc2b90079042e08590fa817f02fc87e410ba232058c7c241038206056c0b78f6c820743c40db8f7a8203053c044908d228103c678b81671e2103b607880ed036e06bc7af40f1a1963d6c0df90de81db3d5c0a790cc818b41a40db9058817f058c0db911a817b3e3c0b79122803b007417b8300815704045ba40a382c6418a035c06b223a3e240b190fe813f06bc0df8f88813744cc0db8f96812f06bc0df8f84810f021c8704089836e06b488240879ec206dc867403f800e4ddc01f8f6680d701ac879816f1ee101ae0db81c880c30d0408180c4807b44bc88c950d20d500ce0558f9680571f3c926400b853a00ca000c17d0146002c000808104c600f4035400b82fa09f2000c24f011a00ac030807f00020224043800b1bd2027c7ad92211eae))) (q (q (ReplayFast.packedGroup 6 0x415c35a8232806b02c492390350eba1d5c91688ed20be41847908055028601fc0918fff0f3a45340ab905d1f62415c08d8085082e0042018c017007a00c40468070806301ac025875d003202c405c8001229a003408b8b35006202d402340318096000405c80b10032003408b8b350eba45343ab803d002e00c40338b870a8200d2018c0170eae02c400c800d00da03f400080b9022e2cd4238861309ce14fc246889310f60234018406d80da12ec8648139202d01b68698139203900d6238861309ce0be40c48077091a224c43d80311fbe01b424c80e2806300d40af813d097600c203bc0fd0272038c990803480d7012c3ab875d0c2600f400c80b10172139c000914d001a045c0c58b3516d62dcc0c48471016a14fc0358893024a123404c8b4e80d721ec54d81bb00fe0712025c01703ad011e0338b87232a1ed45c4403d802e006405880b9000204bc1648047006a023c3ae875700d6057c373804b00ee00f40a1829b1eea3d9c2fb8489254a2374978872f0f3a02fc9a28871002a05243c08d6680ef005c023808f0eba1d5c0588001025e01dc2fe802d0d321a2c4579163072d01de0588017000204bc023808f0eba1d5c02f802d0c424544225852f072d012e047808b025e0564077923b02ae48d409687cf00ee0a0c15f91c70106113c3f1811b01c1011e058800101f5009e18781bb01d5005e05c8027008e082c8469091002e00040254025804a3c8a026c07d20ca053c8314047804e01340238140809b013405180270172005c053c1570239028e013804b02da03e2026c0b9004e457c95d804d06f20b5c08487dd28c9007608b801c804f028c05c80a7014602c405c885d00ca23b493891d30b56167c06f8027056207843068766814f003c94c92bb0ecd028e05880b910ba491c7da834f001e205c0b5809786620cb47b140818d9a3c3c0d78f1680e301c482b80a31e4901c6040816f036e4152027cab7157e1bf4556404b8162022c05c92bb000d00f680c8f1302c6407a01dc11701ed005e05080170d9a04dc0a1816f209500ae25d80259e52059c7924017814201c436681391e52059c79140078162012c00588230172024c056804f039e0284003807f156e03fc0538aac800f002c411802b002a02e402580ad009e073c0508093002e001c7c18f750b921af42f68617118a20448f9847d00e21d847c440178016208c01580150172012c056804f039e028404986c3002e3de479785bd004a00ce7bc8617118a20448f9847d00e21d847be40259ef217bc2f58f3d05e2015a00bc00b104600ac00a804f039e1b0c05c804b015a028404981671e6a00ec2e4802500e20a5c01e844522c23bac019801303ce1f3c0ce8f031026035c00b403d802a02a443881350f022f6a012c00b104602e40498f3500e600ac0728015009602b402781cf0142025c08884e705fe1d84185815110e204d43fc8781053a45646898025007900ae00580b9009e073c02f8fad015e004c01540a181e20284810816f2049008e910814b0156013421588390b46008a056c0930462029e1a680ce809f02e4005804f014e04241dc40a986160b0a053c00b0172013c00987cf089d0286078815b029e407a027c04f2501025e8ca804b801602e402580b10262025a02ec4291f59012e00580b10172055c02f804d1072168c1d09221085611140a58093025e042c050842f00ba0cc4193804b0ecd025e09383b8812b4a040e7804f90ba167c06f883900261f3a005d1df0015012e162831080170004005403f85a6013a005c0b9011e46dc1d084cd2502167c9238fb500b601e40e78095025e022c91d93650ec20b2418681a900960034039914d0016025c05b8007007e01fc2f48f87009f1acc119400b815610048d2804f26fe083404d8e5d1bee001c75c8ebf0b86002a04dc09b1c0206bc6f7409b829e06dc74c4097805a1b8c36d900d03f607e4071409581da02e404791b70742133494085a90b3e3ed403c81cf025e0af491d87670512012c30688ef073e013c190836d0286038ca4280950e3200b47c38f4d02563d9a04ad2c104f102260a380c5037e053c82b408181023c8203ec16f02e641a2038cf5b1eb2059c7af404989763dd201ec00116ad00e6081803d0071005601c8015020600f601e908d25760134a32403d809200f40b78171017244ba024c03d002a44640d680b9017900f67c2803d002a040c01c8f7b02ca02f47018049009a4aec03e805f085d0126a32803d802a040c01c8f7b1f0a059405e80b9211900e600a80391ef63e140b38f96807300e40a7816f224900e68998173223100560088015012e026a008c0150072004401e8f8501e601cc7c7403d802a00e400881c1036e01cc89740399c0606dc75d4011807a491c073807100723c149548f2b1f0a01240a2875702ae0be477680010022035c06440498ec6039a01ec0b101cd00e600a80e7036e0f042738601007a0e8c01c4015815a012400a80d9010f000c20080ab00ca1c9c053816a802b02b400a80499d963a6c2ea85b4802b005404a90fb011202b488592a920b600e609e8763010d00560558095015a012400a8039211a44cc0d6810100e6029a00ac85d002a02a48998535035a125c8a04049a10a02540568441087e0304923885d002a44cc0d6914109361f7c84c8ff7228e42a48a490290092) (ReplayFast.packedGroup 6 0x84087830b155d002600380110eb61d8c0588003001a023402d92470ec21b8c09991d3039e015404480092182429489b8ff305de0b6410886e70242045c8e14009836e027c7a18f511e061b9c2fc82d9042203740da881f10421fac4538009022e1cca006c0110ec6075c003c0110eb602e43b18003011a004c02b800d01261aac3b082ff09ce005c00381670bd63df479786e70b7e099401988c5118e02840a99229121601443fe80cb102e216412780150f021c04128824b0f3e0692003c003001a004c00880170ec602343ad8057000a02c47bc80070039005e0088763011a1d840a78135002202e43b1808d000a01fc00b80a100a2205c0f28014802f00443b18137000e008a009c00d017200443b1808d0ec21d6c058885d012a005c42e8025029e017c0098e3d1c99009692380250156004c42e40259c0e37846f28ddf0fa23824083847c803b00ac029401380ca05ac216881700ba004c007833c802f019405c8051002d003605c808d014e003200bc81702ae2332006c0110ec602c405c800d014238ec039885d002e05aa006c003000a00443ad8763016202e40068053000e009400e808710b90036016800d004b37dc09b8e4a801b02e440b800f00263eb4847805d00221d6c3b180b1003200b402f800d085a0cf400ec161004604dc024400380221d848a68002802f205c00780130bb6480c02e80a100be0cf42164003800202e40018017004a205c0088763005a02c401480890eb6017c0398027005e007403d82cc803b49c403d801b0bf611fc02c801c805f03d40fe9271003611fc00e8779255a4f8a014c0c7005203d2016c0110ec6001a013c0110eb61d8c058830d047a002c029808d00760222012c0b10172003c938859f0b520b3407a936b00ca469408e8036802f000c04680110ec6023c05c881700a2423c02e8f550162017c00b4023809a009200bc013006e0ce48d44003811a00443ad87630006058405880b9011e00e4039801700a6009c35e86c3222e3ae425d906900462332013c003002e519400180b100221d8c047801700a62af403f807300be02e4049875b02c21d84215815702ba02840168bd901fe009c6df402d816202e414282c4804f00e404785090f02008c0158f7c802f00e400887630ec202c4029802d002e1af409a8f830f0201fc55f401780221d8c3ad8161157a01fc7ba80070055000e04680b100221d843ad80b9002a005c361800310ba078c04a80270a1205aa013cdcb10ba491c013811702322e8c6a1837705fa0cc40b5402790ba37840b54003800600b200bc01500221d843b180b9002e000c013807f005e43e489b87810fe100be03f813e804f3e0c04f8f670d7a1e0460980b51b7d008609b9025037e406200bc015016200443b180b910ba005c03f816b027e3ae200bc85d1bee05aa008c0270eba45340138011002e000c058802f004202cc3ee402f880202ac1478108804f004400b802701da001c0448139027a02040ab8020805301bc8e9804101bd009e008802700de01a407c40278932005c010801180e6009c0088031002e006405880b9005200d4017875505f603b409e8001229a003408b802d166a00fc7b3402f806a00a40138011016200c49238017011a03b409e802d007a3d9c79f802f1f0500f60188027017202c400c8017248e004401e83ab01da016c16a82f9053100f6076813d05f2019c01e810d001a3d9c08b80ba807b0b2c69d8115172d00d600080050d5600a401a8027002202c40189247002e006405c803d0eaa0bec30580ab01da49c409e8139003601d404f86ef001a045c29a843f0102055c0228f671e7e04ec7c14045804e004409c813d016200c492380170032139c0218f6f013a3bec0488f3a808702e459a8005016200fe05a804716d500f692382f922d2003408c8045001900a60138011016200c4923801901721d743ab922d0e26180447682f9015600a49f1828f25ba101c01e8623014a09141948287259a044c03386cd03760324006403d800200f412286f5064604a400e403d8fce0072014c031016223b400d80ab248e009c3ab82f9245a1d7401a8011002e02e421f803d023600fc29a847f0052010c033802d0d9a055c030813d22f9010e20c93a51f9100a601880b1248e009c3ab82f9003200a434c8001070100fe0588031248e009c3ab82f90e26004400c92cd001a045c08c8b2c807b03442578870803b00740694035804e00440588031248e005c00c83310ef21ddc196852d05e600f48e984470c0e01bc0bc80e9006a188c01d80d2807b00c401380b1248e025c299852d0022005c05c828f0ece00d4a7c807524e2167c976860c806b03b404d813d1bed009e01892a9000d004601880b1006a00f491680730022392c0db8de0802300f40588031248e1d5c17c922d006a006427380110d9a06dc013810480230064058800d007a00c405588ed00361804389922d0eae1d7401a80b9229a055c089800102b2004423f8535087e101c9f182450c46010a008c287281e0afc96e87e30236035400880850826106c7d9403d802e022401880b100de474c0c28e53006a491c01e904d035e414201ed3e3017200f40d7903920f241dc169879d1a6e02d4699403da0d240dc836803f20dd00d60588031248e005c8249035006a41640448e5300de41848e982d320ba)) (q (ReplayFast.packedGroup 4 0x73c044801f000e00443b180b10006003404681cf0112001400480530232474c007801b029e004a010c5c10b7e027c0a790fe803f005400bc5eb0c2e483403140159e7e06bc79d4009800e00443ad876301620034046805b248e1d840048f6b21f2428c88785f90dce005c22381cf1fde022406d80152172473408b8120802b02c4006924700221d8c003800921461d6c001808d00b6005c0e7808905b23dac87c84471fde036c3b0910f000a02e436a80150f022bd4185804e802f00443b180070012000c0468f6b0eb6016c8b4910d0f3a01fc5604009800e00443ad87630162000c006808d00b6491c00286ab0ec20bfc004824f00a6005c8e992710bce00b404480211d6a3adc8529137003e44d2010c1b7013e3d0c6ff8dfd1f32007e2e5801d8f3a061c37384b9096e0b6439788e911d6158c46a890b0c5a1a1411f825104361e143c190c7070d005e001800501620024029800700221d8c006808d00f2022400b81b7022e1d6c02d92471e860b6403a8f03001e006c00f805f22d2007436a80df1f32010c3ce821d24ca030c650401d80221d8c001800d011a1d8400381b7013e026c0448005002a021c3c08413008649946984017800e00443b180b1001a023403c8089001e006c3ad805b248e3e0c85282d9002700443b180b900fe) (q (ReplayFast.packedGroup 2 0x4434400380221d843ad876305fe02c400186ab000a001c0069247011a016c0048021001e1b8c1278053005a0224005814f037e005c850400b8042027c00a80131bea37cc0058f86802706bc6f68deb1ede002e2f5800b003a0222007c0110ec61d8400380b100060034046800900421d6c02d92470d56) (ReplayFast.packedGroup 0 0x190006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31076 : (runProg 6 (evenMask 217) (s31076,get4 s31076 0) p31076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [12] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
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
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h64 h72 h76 h78 h80 h84 h100 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s31076 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,(R Z7180 u104 104),(R u1 Z3 1)⟩,⟨Z1142,Z4495,Z1142,Z1142⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z5373 u20 20) u84 84) u100 100),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2604 113),Z6008,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3672,(R Z7504 u104 104),(R Z164 u20 20)⟩,⟨(R u29 Z1261 29),Z4706,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2136,Z5498,Z2136,Z2136⟩,⟨(R Z2808 u39 39),Z6488,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u78 Z491 78),Z3877,(R Z7746 u104 104),(R u78 Z491 78)⟩,⟨Z1414,(R Z4855 u72 72),Z1414,Z1414⟩,⟨(R u124 Z2271 124),Z5636,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z2968 u60 60),Z6741,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4264 u20 20) u84 84),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1604,Z5279,Z1604,Z1604⟩,⟨(R Z2457 u16 16),(R Z5760 u100 100),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3169 64),(R Z6856 u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3503,Z7259,(R u65 Z28 65)⟩,⟨Z1170,Z4539,Z1170,Z1170⟩,⟨Z1947,(R (R Z5403 u20 20) u84 84),Z1947,Z1947⟩,⟨(R u124 Z2659 124),Z6092,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z263,Z3724,(R Z7589 u104 104),Z263⟩,⟨Z1330,(R Z4779 u72 72),Z1330,Z1330⟩,⟨Z2180,Z5531,Z2180,Z2180⟩,⟨(R u103 Z2830 103),Z6564,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z554,(R (R Z4012 u72 72) u100 100),Z7776,Z554⟩,⟨(R u93 Z1484 93),(R Z4897 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z5661,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2992,Z6769,Z2992,Z2992⟩⟩,⟨⟨Z927,(R (R Z4306 u20 20) u84 84),Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5306,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z5798,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3228,Z6875,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,Z7336,(R u65 Z62 65)⟩,⟨Z1194,(R Z4584 u100 100),Z1194,Z1194⟩,⟨(R u103 Z2016 103),Z5432,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2743,Z6220,Z2743,Z2743⟩⟩,⟨⟨(R Z325 u39 39),Z3773,(R Z7661 u104 104),(R Z325 u39 39)⟩,⟨Z1356,(R (R (R Z4798 u20 20) u72 72) u84 84),Z1356,Z1356⟩,⟨Z2212,Z5568,Z2212,Z2212⟩,⟨Z2853,(R Z6624 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4192 u20 20) u84 84),Z7818,(R u12 Z575 12)⟩,⟨(R u29 Z1509 29),Z5220,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),Z5701,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3032 124),Z6811,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z985 u84 84),Z4374,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1765,(R (R Z5331 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2525 49),Z5849,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u64 Z3280 64),Z6985,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,Z7360,(R u1 Z101 1)⟩,⟨Z1217,Z4667,Z1217,Z1217⟩,⟨Z2046,Z5458,Z2046,Z2046⟩,⟨Z2772,Z6428,Z2772,Z2772⟩⟩,⟨⟨Z366,Z3845,(R Z7707 u104 104),Z366⟩,⟨Z1388,(R Z4829 u72 72),Z1388,Z1388⟩,⟨Z2239,Z5599,Z2239,Z2239⟩,⟨(R (R Z2890 u104 104) u128 128),Z6719,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4234,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1564 29),Z5252,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),Z5724,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3094 124),Z6834,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z1107,Z4422,Z1107,Z1107⟩,⟨Z1827,(R (R (R Z5353 u20 20) u84 84) u100 100),Z1827,Z1827⟩,⟨(R u113 Z2557 113),Z5968,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3357,Z7107,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3464,(R Z7207 u104 104),(R u1 Z8 1)⟩,⟨Z1146,Z4510,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z5378 u20 20) u84 84) u100 100),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2614 113),Z6024,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3679,(R Z7539 u104 104),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1292 93),Z4716,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z5505,Z2156,Z2156⟩,⟨Z2815,Z6512,Z2815,Z2815⟩⟩,⟨⟨(R u78 Z503 78),Z3885,Z7751,(R u78 Z503 78)⟩,⟨Z1440,(R (R Z4863 u72 72) u100 100),Z1440,Z1440⟩,⟨(R u45 Z2297 45),Z5642,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z2973 124),Z6748,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4273 u20 20) u84 84) u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1638 80),Z5284,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2490 49),(R Z5773 u100 100),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3176,(R Z6860 u104 104),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3528,Z7278,(R u65 Z32 65)⟩,⟨Z1177,Z4551,Z1177,Z1177⟩,⟨Z1956,(R (R Z5408 u20 20) u84 84),Z1956,Z1956⟩,⟨(R u49 Z2682 49),Z6136,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3737,Z7618,(R u78 Z281 78)⟩,⟨Z1336,(R (R (R Z4784 u20 20) u72 72) u84 84),Z1336,Z1336⟩,⟨Z2185,Z5538,Z2185,Z2185⟩,⟨Z2835,Z6580,Z2835,Z2835⟩⟩,⟨⟨Z558,(R Z4023 u72 72),Z7785,Z558⟩,⟨(R u93 Z1489 93),(R (R Z5194 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z5673,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3015,Z6773,Z3015,Z3015⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4312 u20 20) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1733,(R (R Z5313 u20 20) u84 84),Z1733,Z1733⟩,⟨(R u113 Z2511 113),Z5803,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3259 u128 128),(R Z6893 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,Z7343,(R u65 Z66 65)⟩,⟨Z1198,Z4599,Z1198,Z1198⟩,⟨(R u103 Z2023 103),Z5439,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2751,Z6260,Z2751,Z2751⟩⟩,⟨⟨Z343,Z3797,Z7688,Z343⟩,⟨Z1360,(R Z4808 u72 72),Z1360,Z1360⟩,⟨Z2220,Z5573,Z2220,Z2220⟩,⟨(R u64 Z2857 64),Z6641,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u12 Z585 12),Z4203,Z7834,(R u12 Z585 12)⟩,⟨(R u93 Z1530 93),Z5231,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),(R Z5708 u100 100),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3038,Z6819,Z3038,Z3038⟩⟩,⟨⟨(R u29 Z1044 29),Z4394,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1791 u39 39),(R (R Z5338 u20 20) u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2529 49),Z5856,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u64 (R Z3290 u60 60) 64),Z7029,(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R Z7371 u104 104),(R u65 Z115 65)⟩,⟨(R Z1227 u20 20),Z4679,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2050,Z5463,Z2050,Z2050⟩,⟨Z2776,Z6444,Z2776,Z2776⟩⟩,⟨⟨(R Z377 u16 16),Z3852,Z7725,(R Z377 u16 16)⟩,⟨Z1395,(R Z4836 u72 72),Z1395,Z1395⟩,⟨Z2243,Z5606,Z2243,Z2243⟩,⟨(R u113 Z2921 113),Z6724,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4246,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1568 29),Z5257,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5737,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6841,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z1116,Z4450,Z1116,Z1116⟩,⟨Z1831,(R (R Z5358 u20 20) u84 84),Z1831,Z1831⟩,⟨(R u49 Z2576 49),Z5988,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3382,(R Z7120 u104 104),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R Z7240 u104 104),(R u65 Z20 65)⟩,⟨Z1154,Z4519,Z1154,Z1154⟩,⟨Z1930,(R (R Z5385 u20 20) u84 84),Z1930,Z1930⟩,⟨Z2626,Z6060,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z195 1),Z3710,(R Z7543 u104 104),(R u1 Z195 1)⟩,⟨Z1307,Z4730,Z1307,Z1307⟩,⟨Z2160,Z5516,Z2160,Z2160⟩,⟨(R u103 Z2819 103),Z6536,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z512,(R (R (R Z3986 u20 20) u72 72) u84 84),Z7757,Z512⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z4869 u72 72),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2301 45),Z5649,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z2983 124),Z6755,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4280 u20 20) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u128 128),Z5296,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2494 49),(R Z5779 u100 100),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3205 u128 128),Z6865,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,Z7313,(R u1 Z37 1)⟩,⟨Z1181,(R Z4562 u100 100),Z1181,Z1181⟩,⟨Z1969,(R (R Z5414 u20 20) u84 84),Z1969,Z1969⟩,⟨(R u113 Z2713 113),Z6171,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,Z3758,Z7638,Z292⟩,⟨Z1345,(R (R (R Z4788 u20 20) u72 72) u84 84),Z1345,Z1345⟩,⟨Z2189,(R Z5546 u100 100),Z2189,Z2189⟩,⟨Z2844,Z6596,Z2844,Z2844⟩⟩,⟨⟨(R Z562 u76 76),(R Z4034 u72 72),(R Z7800 u104 104),(R Z562 u76 76)⟩,⟨(R u93 Z1495 93),(R (R (R Z5198 u20 20) u84 84) u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),Z5678,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3022 u60 60),(R Z6798 u104 104),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z959 u20 20),Z4336,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1755,(R (R Z5322 u20 20) u84 84),Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z5810,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 Z3266 64),Z6922,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,Z7347,(R u65 Z70 65)⟩,⟨Z1203,Z4608,Z1203,Z1203⟩,⟨(R (R u103 Z2027 103) u104 104),Z5445,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2757,Z6288,Z2757,Z2757⟩⟩,⟨⟨(R Z347 u72 72),Z3813,Z7694,(R Z347 u72 72)⟩,⟨Z1368,(R Z4815 u72 72),Z1368,Z1368⟩,⟨Z2229,Z5582,Z2229,Z2229⟩,⟨Z2863,Z6668,Z2863,Z2863⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4212,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5238,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5713 u100 100),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3051,Z6823,Z3051,Z3051⟩⟩,⟨⟨(R u93 Z1077 93),Z4403,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1819,(R (R (R Z5342 u20 20) u84 84) u100 100),Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z5864,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3328,Z7055,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3647,Z7378,(R u65 Z125 65)⟩,⟨Z1242,Z4691,Z1242,Z1242⟩,⟨(R u45 Z2084 45),Z5474,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2780,Z6456,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),Z3856,Z7736,(R u65 Z440 65)⟩,⟨Z1406,(R Z4842 u72 72),Z1406,Z1406⟩,⟨(R u12 Z2249 12),(R Z5615 u100 100),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2934 113),Z6732,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z757 80),Z4251,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1582 93),Z5264,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2420 109),Z5742,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3105,Z6845,Z3105,Z3105⟩⟩,⟨⟨Z1131,Z4462,Z1131,Z1131⟩,⟨Z1835,(R (R (R Z5363 u20 20) u84 84) u100 100),Z1835,Z1835⟩,⟨(R u49 Z2586 49),Z5996,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3394,(R Z7145 u104 104),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R Z7249 u104 104),(R u65 Z24 65)⟩,⟨Z1161,Z4532,Z1161,Z1161⟩,⟨Z1941,(R (R Z5398 u20 20) u84 84),Z1941,Z1941⟩,⟨(R Z2651 u20 20),Z6076,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,Z7552,(R u65 Z233 65)⟩,⟨Z1322,(R Z4772 u72 72),Z1322,Z1322⟩,⟨Z2171,Z5521,Z2171,Z2171⟩,⟨(R u103 Z2823 103),Z6548,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4002 u72 72),(R Z7771 u104 104),(R u12 Z522 12)⟩,⟨(R u29 Z1474 29),(R Z4884 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),Z5656,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z2987 124),Z6759,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4296 u20 20) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5301,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2500 49),(R Z5785 u100 100),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3209,Z6870,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3545,Z7326,(R u1 Z42 1)⟩,⟨Z1187,(R Z4575 u100 100),Z1187,Z1187⟩,⟨(R Z1974 u104 104),Z5425,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2731,Z6200,Z2731,Z2731⟩⟩,⟨⟨Z308,Z3763,Z7646,Z308⟩,⟨Z1350,(R (R (R Z4793 u20 20) u72 72) u84 84),Z1350,Z1350⟩,⟨Z2208,Z5553,Z2208,Z2208⟩,⟨(R u64 Z2849 64),(R Z6608 u104 104),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4044 u72 72),(R Z7806 u104 104),(R u12 Z568 12)⟩,⟨(R u29 Z1502 29),(R (R Z5204 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),Z5693,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3028 124),Z6806,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z980,Z4362,Z980,Z980⟩,⟨(R Z1760 u100 100),(R (R Z5327 u20 20) u84 84),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2521 113),Z5839,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 Z3273 64),(R Z6974 u104 104),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,Z7356,(R u1 Z90 1)⟩,⟨Z1210,Z4650,Z1210,Z1210⟩,⟨Z2042,Z5453,Z2042,Z2042⟩,⟨Z2768,Z6412,Z2768,Z2768⟩⟩,⟨⟨Z359,Z3829,Z7700,Z359⟩,⟨Z1380,(R Z4824 u72 72),Z1380,Z1380⟩,⟨Z2235,Z5593,Z2235,Z2235⟩,⟨Z2879,Z6696,Z2879,Z2879⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4226,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1554 29),Z5246,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z5719,Z2382,Z2382⟩,⟨(R u124 Z3087 124),Z6830,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z1095,Z4415,Z1095,Z1095⟩,⟨Z1823,(R (R Z5348 u20 20) u84 84),Z1823,Z1823⟩,⟨(R u113 Z2553 113),(R Z5922 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3339,Z7064,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3654,Z7386,(R u65 Z129 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4696,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u109 Z2121 109),Z5489,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2785,Z6472,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z452 65),Z3868,(R Z7742 u104 104),(R u65 Z452 65)⟩,⟨Z1410,(R (R Z4849 u72 72) u100 100),Z1410,Z1410⟩,⟨(R u12 Z2257 12),Z5621,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2952,Z6737,Z2952,Z2952⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4256 u20 20) u84 84),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1592 93),(R Z5273 u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2424 109),Z5748,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6850,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1136,Z4479,Z1136,Z1136⟩,⟨Z1840,(R (R Z5368 u20 20) u84 84),Z1840,Z1840⟩,⟨(R u49 Z2590 49),Z6001,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3432,Z7165,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,Z7181,(R u1 Z4 1)⟩,⟨Z1143,Z4499,Z1143,Z1143⟩,⟨(R u109 Z1905 109),(R (R (R Z5375 u20 20) u84 84) u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),Z6012,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3674,(R Z7514 u104 104),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1281 93),Z4707,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,Z5499,Z2150,Z2150⟩,⟨(R Z2810 u39 39),Z6496,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u78 Z492 78),Z3880,Z7748,(R u78 Z492 78)⟩,⟨(R u12 Z1416 12),(R Z4857 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u124 Z2274 124),Z5638,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z2969 u60 60),Z6742,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4266 u20 20) u84 84),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1606,Z5280,Z1606,Z1606⟩,⟨(R u80 Z2468 80),(R Z5769 u100 100),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u64 Z3170 64),(R Z6857 u104 104),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,(R Z7265 u104 104),(R u65 Z29 65)⟩,⟨Z1172,Z4540,Z1172,Z1172⟩,⟨Z1948,(R (R Z5404 u20 20) u84 84),Z1948,Z1948⟩,⟨(R u124 Z2665 124),Z6096,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z268 u14 14),Z3726,Z7591,(R Z268 u14 14)⟩,⟨Z1332,(R Z4780 u72 72),Z1332,Z1332⟩,⟨Z2182,Z5533,Z2182,Z2182⟩,⟨Z2831,(R Z6572 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z555,(R Z4015 u72 72),Z7777,Z555⟩,⟨(R u93 Z1485 93),(R Z4899 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),(R Z5666 u100 100),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2997,Z6770,Z2997,Z2997⟩⟩,⟨⟨Z928,(R (R Z4307 u20 20) u84 84),Z928,Z928⟩,⟨Z1712,Z5308,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z5800,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3229,Z6876,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,Z7337,(R u65 Z63 65)⟩,⟨Z1195,(R Z4587 u100 100),Z1195,Z1195⟩,⟨(R u103 Z2019 103),Z5434,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2748,Z6244,Z2748,Z2748⟩⟩,⟨⟨Z340,Z3793,(R Z7665 u104 104),Z340⟩,⟨Z1357,(R Z4799 u72 72),Z1357,Z1357⟩,⟨Z2215,Z5570,Z2215,Z2215⟩,⟨(R u64 Z2854 64),Z6632,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u12 Z579 12),Z4195,Z7824,(R u12 Z579 12)⟩,⟨(R u93 Z1527 93),Z5221,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2337 45),Z5703,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3033 124),Z6812,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z986 u84 84),Z4379,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1787 u39 39),(R (R Z5333 u20 20) u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2526 49),Z5852,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u64 Z3284 64),Z6987,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,(R Z7362 u104 104),(R u1 Z102 1)⟩,⟨Z1221,Z4671,Z1221,Z1221⟩,⟨Z2047,Z5459,Z2047,Z2047⟩,⟨Z2773,Z6432,Z2773,Z2773⟩⟩,⟨⟨Z369,Z3847,(R Z7709 u104 104),Z369⟩,⟨Z1391,(R Z4831 u72 72),Z1391,Z1391⟩,⟨Z2240,Z5601,Z2240,Z2240⟩,⟨(R (R Z2891 u104 104) u128 128),Z6720,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨Z724,Z4235,Z724,Z724⟩,⟨(R u29 Z1565 29),Z5253,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),Z5732,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3098 124),Z6836,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z1108,Z4426,Z1108,Z1108⟩,⟨Z1828,(R (R Z5354 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z5976,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3359,(R Z7110 u104 104),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3465,Z7224,(R u1 Z11 1)⟩,⟨Z1147,Z4511,Z1147,Z1147⟩,⟨Z1924,(R (R (R Z5380 u20 20) u84 84) u100 100),Z1924,Z1924⟩,⟨(R u113 Z2615 113),Z6036,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),Z3691,(R Z7540 u104 104),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1293 93),Z4718,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2157,Z5508,Z2157,Z2157⟩,⟨(R u103 Z2816 103),Z6516,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u78 Z504 78),Z3889,Z7754,(R u78 Z504 78)⟩,⟨(R u124 Z1443 124),(R (R Z4864 u72 72) u100 100),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2298 45),Z5643,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z2975 124),Z6752,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4274 u20 20) u84 84) u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1640 80),Z5292,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2491 49),(R Z5774 u100 100),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3183,(R Z6861 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3530,Z7285,(R u65 Z34 65)⟩,⟨Z1178,Z4552,Z1178,Z1178⟩,⟨Z1957,(R (R Z5410 u20 20) u84 84),Z1957,Z1957⟩,⟨(R u49 Z2687 49),(R Z6140 u104 104),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3739,Z7625,(R u78 Z282 78)⟩,⟨Z1337,(R (R (R Z4785 u20 20) u72 72) u84 84),Z1337,Z1337⟩,⟨Z2186,Z5540,Z2186,Z2186⟩,⟨Z2840,Z6584,Z2840,Z2840⟩⟩,⟨⟨(R Z559 u76 76),(R Z4026 u72 72),Z7789,(R Z559 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5195 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z5674,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3018,Z6774,Z3018,Z3018⟩⟩,⟨⟨Z934,Z4314,Z934,Z934⟩,⟨Z1735,(R (R Z5316 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u113 Z2512 113),Z5805,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3260 u128 128),Z6894,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3579,Z7344,(R u65 Z67 65)⟩,⟨Z1199,Z4603,Z1199,Z1199⟩,⟨(R (R u103 Z2024 103) u104 104),Z5441,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2754,(R Z6264 u104 104),Z2754,Z2754⟩⟩,⟨⟨(R u103 Z344 103),Z3799,(R Z7689 u104 104),(R u103 Z344 103)⟩,⟨Z1362,(R Z4809 u72 72),Z1362,Z1362⟩,⟨Z2223,Z5575,Z2223,Z2223⟩,⟨(R u64 Z2858 64),Z6656,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4206,Z7835,(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1531 93),Z5233,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5710 u100 100),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3043,Z6820,Z3043,Z3043⟩⟩,⟨⟨(R u29 Z1057 29),Z4398,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1808 103),(R (R Z5339 u20 20) u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2530 49),Z5858,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3318,Z7041,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R Z7372 u104 104),(R u65 Z116 65)⟩,⟨Z1229,Z4686,Z1229,Z1229⟩,⟨(R Z2053 u39 39),(R Z5467 u100 100),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2777,Z6449,Z2777,Z2777⟩⟩,⟨⟨(R Z378 u16 16),Z3853,(R Z7733 u104 104),(R Z378 u16 16)⟩,⟨Z1396,(R Z4837 u72 72),Z1396,Z1396⟩,⟨Z2244,Z5607,Z2244,Z2244⟩,⟨(R u113 Z2927 113),Z6725,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4247,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1569 29),Z5259,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),Z5738,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 Z3102 124),Z6842,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z1119,Z4451,Z1119,Z1119⟩,⟨Z1832,(R (R Z5359 u20 20) u84 84),Z1832,Z1832⟩,⟨(R u49 Z2577 49),Z5989,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3385,Z7121,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,Z7241,(R u65 Z21 65)⟩,⟨Z1155,Z4526,Z1155,Z1155⟩,⟨Z1936,(R (R Z5386 u20 20) u84 84),Z1936,Z1936⟩,⟨Z2628,Z6064,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),Z3712,(R Z7544 u104 104),(R u65 Z221 65)⟩,⟨Z1309,Z4731,Z1309,Z1309⟩,⟨Z2161,Z5517,Z2161,Z2161⟩,⟨Z2820,(R Z6540 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u12 Z513 12),(R (R (R Z3988 u20 20) u72 72) u84 84),Z7761,(R u12 Z513 12)⟩,⟨(R u29 Z1469 29),(R Z4872 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2302 45),Z5652,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z2984 124),(R Z6756 u104 104),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4288 u20 20) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5297,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2495 49),(R Z5781 u100 100),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3206 u128 128),Z6866,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3538,Z7320,(R u1 Z38 1)⟩,⟨Z1183,(R Z4563 u100 100),Z1183,Z1183⟩,⟨(R Z1971 u104 104),(R (R Z5417 u20 20) u84 84),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2714 113),Z6184,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3759,Z7641,(R u78 Z293 78)⟩,⟨Z1347,(R (R (R (R Z4789 u20 20) u72 72) u84 84) u100 100),Z1347,Z1347⟩,⟨Z2197,(R Z5547 u100 100),Z2197,Z2197⟩,⟨(R u64 Z2845 64),(R Z6604 u104 104),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4036 u72 72),(R Z7803 u104 104),(R Z563 u76 76)⟩,⟨(R u93 Z1497 93),(R (R Z5199 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),Z5679,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3023 u60 60),Z6799,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z960 u20 20),Z4350,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1756,(R (R Z5323 u20 20) u84 84),Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z5812,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u64 Z3267 64),(R Z6924 u104 104),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,Z7348,(R u65 Z71 65)⟩,⟨Z1204,Z4615,Z1204,Z1204⟩,⟨(R (R u103 Z2028 103) u104 104),Z5448,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2762,(R Z6372 u104 104),Z2762,Z2762⟩⟩,⟨⟨Z354,Z3818,Z7695,Z354⟩,⟨Z1369,(R Z4817 u72 72),Z1369,Z1369⟩,⟨Z2230,Z5583,Z2230,Z2230⟩,⟨Z2867,Z6676,Z2867,Z2867⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4215 u100 100),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1535 93),Z5241,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),(R Z5715 u100 100),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3080 124),Z6825,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u93 Z1082 93),Z4406,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1820,(R (R Z5345 u20 20) u84 84),Z1820,Z1820⟩,⟨(R u113 Z2550 113),Z5865,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3333,Z7056,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z7380,(R u65 Z126 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4692,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u109 Z2110 109),Z5475,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2781,Z6460,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z441 65),Z3857,Z7738,(R u65 Z441 65)⟩,⟨Z1407,(R Z4844 u72 72),Z1407,Z1407⟩,⟨(R u12 Z2251 12),(R Z5616 u100 100),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2939 113),Z6734,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z758 80),Z4252,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1583 93),Z5266,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2421 109),Z5743,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6846,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1133,Z4466,Z1133,Z1133⟩,⟨Z1836,(R (R Z5364 u20 20) u84 84),Z1836,Z1836⟩,⟨(R u49 Z2587 49),(R Z5997 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3395,(R Z7146 u104 104),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,Z7251,(R u65 Z25 65)⟩,⟨Z1166,Z4534,Z1166,Z1166⟩,⟨Z1943,(R (R Z5399 u20 20) u84 84),Z1943,Z1943⟩,⟨(R (R Z2652 u20 20) u60 60),Z6080,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z244 u77 77),Z3718,Z7559,(R Z244 u77 77)⟩,⟨Z1323,(R Z4773 u72 72),Z1323,Z1323⟩,⟨Z2176,(R Z5522 u100 100),Z2176,Z2176⟩,⟨(R u103 Z2827 103),Z6552,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z531,(R Z4007 u72 72),(R Z7772 u104 104),Z531⟩,⟨(R u29 Z1476 29),(R Z4885 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2308 45),Z5657,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z2988 124),Z6766,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4297 u20 20) u84 84),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5302,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2502 49),(R Z5788 u100 100),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3211,Z6871,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,Z7332,(R u1 Z43 1)⟩,⟨Z1190,(R Z4576 u100 100),Z1190,Z1190⟩,⟨Z1975,Z5426,Z1975,Z1975⟩,⟨Z2734,(R Z6204 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z321,Z3764,(R Z7652 u104 104),Z321⟩,⟨Z1353,(R (R (R Z4794 u20 20) u72 72) u84 84),Z1353,Z1353⟩,⟨Z2209,Z5558,Z2209,Z2209⟩,⟨Z2850,(R Z6612 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u12 Z569 12),(R Z4046 u72 72),(R Z7808 u104 104),(R u12 Z569 12)⟩,⟨(R u29 Z1504 29),(R (R Z5206 u20 20) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),Z5694,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3029 124),Z6808,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z982,Z4364,Z982,Z982⟩,⟨(R Z1761 u100 100),(R (R Z5328 u20 20) u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2522,Z5842,Z2522,Z2522⟩,⟨(R u64 Z3274 64),Z6975,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,Z7357,(R u1 Z91 1)⟩,⟨Z1211,Z4651,Z1211,Z1211⟩,⟨Z2043,(R Z5454 u100 100),Z2043,Z2043⟩,⟨Z2769,Z6416,Z2769,Z2769⟩⟩,⟨⟨Z360,Z3830,Z7702,Z360⟩,⟨Z1381,(R Z4825 u72 72),Z1381,Z1381⟩,⟨Z2236,Z5596,Z2236,Z2236⟩,⟨(R (R Z2887 u104 104) u128 128),Z6704,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4227,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1555 29),Z5247,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z5720,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3088 124),(R Z6831 u104 104),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z1096,Z4416,Z1096,Z1096⟩,⟨Z1824,(R (R Z5350 u20 20) u84 84),Z1824,Z1824⟩,⟨(R u113 Z2554 113),Z5956,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3351,Z7066,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,Z7390,(R u65 Z130 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4702,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 Z2122 109),Z5493,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,Z6476,Z2787,Z2787⟩⟩,⟨⟨(R Z455 u77 77),Z3874,(R Z7743 u104 104),(R Z455 u77 77)⟩,⟨Z1411,(R Z4850 u72 72),Z1411,Z1411⟩,⟨(R u12 Z2260 12),Z5623,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2953,Z6738,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4258 u20 20) u84 84),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 Z1593 93),(R Z5275 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z5749,Z2435,Z2435⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6851,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1137,Z4490,Z1137,Z1137⟩,⟨Z1842,(R (R Z5369 u20 20) u84 84),Z1842,Z1842⟩,⟨(R u49 Z2591 49),Z6004,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3433,Z7176,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3462,Z7183,(R u1 Z6 1)⟩,⟨Z1144,Z4506,Z1144,Z1144⟩,⟨(R u109 Z1906 109),(R (R (R Z5376 u20 20) u84 84) u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),Z6016,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3675,(R Z7523 u104 104),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u93 Z1286 93),Z4708,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,Z5501,Z2151,Z2151⟩,⟨(R Z2811 u39 39),Z6500,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z495,Z3881,Z7749,Z495⟩,⟨(R u12 Z1419 12),(R Z4858 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u124 Z2280 124),Z5639,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R Z2970 u60 60),Z6743,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4268 u20 20) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1624 64),Z5281,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u80 Z2474 80),(R Z5770 u100 100),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 Z3171 64),(R Z6858 u104 104),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,(R Z7266 u104 104),(R u65 Z30 65)⟩,⟨Z1173,Z4547,Z1173,Z1173⟩,⟨Z1949,(R (R Z5406 u20 20) u84 84),Z1949,Z1949⟩,⟨(R (R Z2677 u84 84) u100 100),Z6124,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R Z269 u14 14),Z3733,(R Z7606 u104 104),(R Z269 u14 14)⟩,⟨Z1333,(R Z4782 u72 72),Z1333,Z1333⟩,⟨Z2183,Z5536,Z2183,Z2183⟩,⟨(R u103 Z2832 103),Z6573,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z556,(R Z4016 u72 72),Z7782,Z556⟩,⟨(R u93 Z1486 93),(R Z4900 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),(R Z5667 u100 100),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2999,(R Z6771 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4308 u20 20) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1723,Z5309,Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z5801,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3237,Z6889,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,Z7340,(R u65 Z64 65)⟩,⟨Z1196,(R Z4588 u100 100),Z1196,Z1196⟩,⟨(R u103 Z2021 103),Z5437,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2749,Z6248,Z2749,Z2749⟩⟩,⟨⟨(R u103 Z341 103),Z3794,Z7670,(R u103 Z341 103)⟩,⟨Z1358,(R Z4802 u72 72),Z1358,Z1358⟩,⟨Z2217,Z5571,Z2217,Z2217⟩,⟨(R u64 Z2855 64),Z6636,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4199,Z7825,(R u12 Z580 12)⟩,⟨(R u93 Z1528 93),Z5229,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),Z5704,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3034 124),Z6813,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z988,(R Z4383 u100 100),Z988,Z988⟩,⟨(R Z1788 u39 39),(R (R Z5335 u20 20) u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2527 49),Z5853,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u64 (R Z3285 u60 60) 64),(R Z7009 u104 104),(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,Z7364,(R u1 Z103 1)⟩,⟨(R Z1224 u20 20),Z4675,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2048,Z5460,Z2048,Z2048⟩,⟨Z2774,Z6436,Z2774,Z2774⟩⟩,⟨⟨Z372,Z3848,Z7713,Z372⟩,⟨Z1392,(R Z4833 u72 72),Z1392,Z1392⟩,⟨Z2241,Z5602,Z2241,Z2241⟩,⟨(R (R Z2892 u104 104) u128 128),Z6721,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R Z745 u16 16),Z4238,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1566 29),Z5254,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),Z5734,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6839,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z1111,(R Z4431 u100 100),Z1111,Z1111⟩,⟨Z1829,(R (R Z5356 u20 20) u84 84),Z1829,Z1829⟩,⟨Z2574,Z5980,Z2574,Z2574⟩,⟨Z3372,Z7111,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,Z7227,(R u1 Z18 1)⟩,⟨Z1148,(R Z4515 u100 100),Z1148,Z1148⟩,⟨Z1925,(R (R (R Z5381 u20 20) u84 84) u100 100),Z1925,Z1925⟩,⟨(R u113 Z2616 113),Z6052,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),Z3707,(R Z7541 u104 104),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1299 93),Z4719,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2158,Z5510,Z2158,Z2158⟩,⟨Z2817,Z6520,Z2817,Z2817⟩⟩,⟨⟨Z505,(R Z3982 u72 72),Z7755,Z505⟩,⟨(R u124 Z1446 124),(R (R Z4866 u72 72) u100 100),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2299 45),Z5646,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2976 124),Z6753,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4276 u20 20) u84 84) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1646 80),Z5293,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2492 49),(R Z5775 u100 100),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3201,Z6863,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z35,Z3531,Z7290,Z35⟩,⟨Z1179,(R Z4555 u100 100),Z1179,Z1179⟩,⟨Z1967,(R (R Z5411 u20 20) u84 84),Z1967,Z1967⟩,⟨(R u49 Z2693 49),Z6148,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3741,(R Z7635 u104 104),(R u78 Z290 78)⟩,⟨Z1343,(R (R (R Z4786 u20 20) u72 72) u84 84),Z1343,Z1343⟩,⟨Z2187,Z5541,Z2187,Z2187⟩,⟨Z2841,Z6588,Z2841,Z2841⟩⟩,⟨⟨(R Z560 u76 76),(R Z4027 u72 72),(R Z7797 u104 104),(R Z560 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z5196 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),Z5675,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3020 u60 60),Z6776,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z936,Z4322,Z936,Z936⟩,⟨Z1736,(R (R (R Z5317 u20 20) u84 84) u100 100),Z1736,Z1736⟩,⟨(R u113 Z2513 113),Z5806,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3261 u128 128),(R Z6909 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R Z7345 u104 104),(R u65 Z68 65)⟩,⟨Z1200,Z4606,Z1200,Z1200⟩,⟨(R (R u103 Z2025 103) u104 104),Z5442,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2755,Z6272,Z2755,Z2755⟩⟩,⟨⟨(R u103 Z345 103),Z3800,Z7691,(R u103 Z345 103)⟩,⟨Z1363,(R Z4811 u72 72),Z1363,Z1363⟩,⟨Z2224,Z5576,Z2224,Z2224⟩,⟨Z2859,Z6660,Z2859,Z2859⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4207,Z7844,(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5234,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2360 109),(R Z5711 u100 100),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3044,(R Z6821 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u93 Z1070 93),Z4399,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1809 103),(R (R Z5340 u20 20) u84 84),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2531 49),Z5859,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3325,Z7042,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R Z7373 u104 104),(R u65 Z117 65)⟩,⟨Z1231,Z4687,Z1231,Z1231⟩,⟨(R Z2054 u39 39),(R Z5471 u100 100),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2778,Z6451,Z2778,Z2778⟩⟩,⟨⟨(R Z379 u16 16),Z3854,Z7734,(R Z379 u16 16)⟩,⟨Z1400,(R Z4838 u72 72),Z1400,Z1400⟩,⟨(R u12 Z2246 12),(R Z5612 u100 100),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u113 Z2928 113),Z6726,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z755 80),Z4248,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1580 93),Z5261,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),Z5739,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6843,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z1124,Z4454,Z1124,Z1124⟩,⟨Z1833,(R (R Z5361 u20 20) u84 84),Z1833,Z1833⟩,⟨(R u49 Z2578 49),Z5991,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3392,(R Z7129 u104 104),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,Z7243,(R u65 Z22 65)⟩,⟨Z1158,Z4527,Z1158,Z1158⟩,⟨Z1937,(R (R Z5388 u20 20) u84 84),Z1937,Z1937⟩,⟨(R Z2649 u60 60),Z6068,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3713,Z7547,(R u65 Z226 65)⟩,⟨Z1315,Z4732,Z1315,Z1315⟩,⟨Z2162,Z5519,Z2162,Z2162⟩,⟨(R u103 Z2821 103),Z6541,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u12 Z518 12),(R Z3994 u72 72),(R Z7769 u104 104),(R u12 Z518 12)⟩,⟨(R u29 Z1470 29),(R Z4874 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2303 45),(R Z5653 u100 100),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z2985 124),Z6757,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z883,(R (R Z4294 u20 20) u84 84),Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5298,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2496 49),(R Z5782 u100 100),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3207 u128 128),Z6867,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,Z7322,(R u1 Z39 1)⟩,⟨Z1184,(R Z4567 u100 100),Z1184,Z1184⟩,⟨(R Z1972 u104 104),Z5420,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2719 113),Z6188,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3760,Z7643,(R Z296 u72 72)⟩,⟨Z1348,(R (R (R Z4790 u20 20) u72 72) u84 84),Z1348,Z1348⟩,⟨Z2198,(R Z5549 u100 100),Z2198,Z2198⟩,⟨Z2846,(R Z6605 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z564,(R Z4042 u72 72),(R Z7804 u104 104),Z564⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5201 u20 20) u84 84),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5691,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3024 u60 60),Z6800,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z962,Z4351,Z962,Z962⟩,⟨Z1758,(R (R Z5325 u20 20) u84 84),Z1758,Z1758⟩,⟨(R u113 Z2518 113),Z5813,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u64 Z3268 64),(R Z6951 u104 104),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z7353,Z88⟩,⟨Z1205,Z4616,Z1205,Z1205⟩,⟨(R u103 Z2029 103),Z5449,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2763,Z6404,Z2763,Z2763⟩⟩,⟨⟨Z356,Z3821,(R Z7697 u104 104),Z356⟩,⟨Z1370,(R Z4821 u72 72),Z1370,Z1370⟩,⟨Z2232,Z5586,Z2232,Z2232⟩,⟨Z2870,Z6680,Z2870,Z2870⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4216 u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5243,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5716 u100 100),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u124 Z3081 124),Z6827,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u93 Z1083 93),Z4407,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,(R (R Z5346 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z5868,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3335,Z7057,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,Z7383,(R u65 Z127 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4694,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u109 Z2115 109),Z5480,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2782,(R Z6464 u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z446 65),Z3861,Z7739,(R u65 Z446 65)⟩,⟨Z1408,(R Z4847 u72 72),Z1408,Z1408⟩,⟨Z2253,Z5618,Z2253,Z2253⟩,⟨Z2942,Z6735,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4253 u20 20) u84 84),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1590 93),Z5267,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5745,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6848 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1134,Z4471,Z1134,Z1134⟩,⟨Z1837,(R (R Z5366 u20 20) u84 84),Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z5999 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3397,(R Z7147 u104 104),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,Z7255,(R u65 Z26 65)⟩,⟨Z1167,Z4535,Z1167,Z1167⟩,⟨Z1945,(R (R Z5401 u20 20) u84 84),Z1945,Z1945⟩,⟨(R (R Z2653 u20 20) u60 60),Z6084,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z247,Z3719,Z7567,Z247⟩,⟨Z1327,(R (R Z4774 u72 72) u100 100),Z1327,Z1327⟩,⟨Z2177,Z5527,Z2177,Z2177⟩,⟨Z2828,Z6556,Z2828,Z2828⟩⟩,⟨⟨Z550,(R Z4008 u72 72),(R Z7773 u104 104),Z550⟩,⟨(R u29 Z1477 29),(R Z4887 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2310 45),Z5658,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2989,Z6767,Z2989,Z2989⟩⟩,⟨⟨Z908,(R (R Z4298 u20 20) u84 84),Z908,Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5303,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z5796,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3216 64),Z6872,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,Z7333,(R u1 Z44 1)⟩,⟨Z1192,(R Z4582 u100 100),Z1192,Z1192⟩,⟨(R Z1976 u104 104),Z5427,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2736,Z6212,Z2736,Z2736⟩⟩,⟨⟨(R Z323 u39 39),Z3765,Z7654,(R Z323 u39 39)⟩,⟨Z1354,(R (R (R Z4795 u20 20) u72 72) u84 84),Z1354,Z1354⟩,⟨Z2210,Z5566,Z2210,Z2210⟩,⟨(R u64 Z2851 64),(R Z6616 u104 104),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4047 u72 72),(R Z7809 u104 104),(R u12 Z573 12)⟩,⟨(R u29 Z1505 29),(R (R Z5207 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),Z5698,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3030 124),Z6809,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z983 u84 84),Z4366,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1762 u100 100),(R (R Z5329 u20 20) u84 84),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2523 49),Z5846,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u64 Z3278 64),Z6982,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,Z7358,(R u1 Z92 1)⟩,⟨Z1215,Z4655,Z1215,Z1215⟩,⟨Z2044,Z5455,Z2044,Z2044⟩,⟨Z2770,(R Z6420 u104 104),Z2770,Z2770⟩⟩,⟨⟨Z363,Z3842,(R Z7705 u104 104),Z363⟩,⟨Z1382,(R Z4826 u72 72),Z1382,Z1382⟩,⟨Z2237,Z5597,Z2237,Z2237⟩,⟨(R Z2888 u128 128),Z6713,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4230,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1556 29),(R Z5248 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),Z5721,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3092 124),Z6832,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z1101,Z4418,Z1101,Z1101⟩,⟨Z1825,(R (R Z5351 u20 20) u84 84),Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z5960,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3352,Z7083,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3660,(R Z7493 u104 104),(R u12 Z146 12)⟩,⟨Z1254,Z4703,Z1254,Z1254⟩,⟨(R u109 Z2128 109),Z5494,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2791,Z6480,Z2791,Z2791⟩⟩,⟨⟨Z459,Z3875,(R Z7744 u104 104),Z459⟩,⟨Z1412,(R Z4852 u72 72),Z1412,Z1412⟩,⟨(R Z2263 u60 60),Z5624,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2965,Z6739,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4260 u20 20) u84 84),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 Z1594 93),(R Z5276 u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u64 Z2447 64),Z5752,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6853,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1138,Z4491,Z1138,Z1138⟩,⟨Z1844,(R (R Z5371 u20 20) u84 84),Z1844,Z1844⟩,⟨(R u113 Z2602 113),Z6005,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3434,Z7177,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3463,Z7185,(R u1 Z7 1)⟩,⟨Z1145,Z4507,Z1145,Z1145⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z5377 u20 20) u84 84) u100 100),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2613 113),Z6020,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3677,(R Z7531 u104 104),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u93 Z1287 93),Z4715,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,Z5504,Z2152,Z2152⟩,⟨(R Z2812 u39 39),(R Z6504 u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u78 Z502 78),Z3882,Z7750,(R u78 Z502 78)⟩,⟨(R u12 Z1425 12),(R (R Z4859 u72 72) u100 100),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5641,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R Z2972 u60 60),Z6745,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4270 u20 20) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1627 u16 16),Z5283,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z5772 u100 100),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R u64 Z3173 64),(R Z6859 u104 104),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3527,(R Z7267 u104 104),(R u65 Z31 65)⟩,⟨Z1175,Z4548,Z1175,Z1175⟩,⟨Z1950,(R (R Z5407 u20 20) u84 84),Z1950,Z1950⟩,⟨Z2681,Z6132,Z2681,Z2681⟩⟩,⟨⟨Z270,Z3735,(R Z7607 u104 104),Z270⟩,⟨Z1335,(R Z4783 u72 72),Z1335,Z1335⟩,⟨Z2184,Z5537,Z2184,Z2184⟩,⟨(R u103 Z2833 103),Z6576,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z557,(R Z4022 u72 72),Z7784,Z557⟩,⟨(R u93 Z1488 93),(R Z4903 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),(R Z5671 u100 100),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3012,Z6772,Z3012,Z3012⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4310 u20 20) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1727,Z5312,Z1727,Z1727⟩,⟨(R u113 Z2510 113),Z5802,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3258 u128 128),Z6890,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,Z7341,(R u65 Z65 65)⟩,⟨Z1197,Z4595,Z1197,Z1197⟩,⟨(R u103 Z2022 103),Z5438,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2750,Z6256,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z342 103),Z3795,Z7680,(R u103 Z342 103)⟩,⟨Z1359,(R Z4804 u72 72),Z1359,Z1359⟩,⟨Z2219,Z5572,Z2219,Z2219⟩,⟨Z2856,Z6640,Z2856,Z2856⟩⟩,⟨⟨(R u12 Z581 12),Z4202,Z7833,(R u12 Z581 12)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5230,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2357 109),Z5707,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3035 124),Z6818,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z1042,(R Z4384 u100 100),Z1042,Z1042⟩,⟨Z1789,(R (R Z5336 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u49 Z2528 49),Z5855,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u64 (R Z3289 u60 60) 64),(R Z7011 u104 104),(R u64 (R Z3289 u60 60) 64),(R u64 (R Z3289 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R Z7370 u104 104),(R u1 Z104 1)⟩,⟨(R Z1226 u20 20),Z4678,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2049,Z5462,Z2049,Z2049⟩,⟨Z2775,Z6440,Z2775,Z2775⟩⟩,⟨⟨(R Z374 u16 16),Z3850,Z7715,(R Z374 u16 16)⟩,⟨Z1394,(R Z4834 u72 72),Z1394,Z1394⟩,⟨Z2242,Z5604,Z2242,Z2242⟩,⟨(R u49 Z2895 49),(R Z6723 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z746 u16 16),Z4239,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),Z5256,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z5736,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6840 u104 104),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z1114,Z4435,Z1114,Z1114⟩,⟨Z1830,(R (R Z5357 u20 20) u84 84),Z1830,Z1830⟩,⟨Z2575,Z5984,Z2575,Z2575⟩,⟨Z3373,Z7116,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,Z7231,(R u65 Z19 65)⟩,⟨Z1149,(R Z4516 u100 100),Z1149,Z1149⟩,⟨Z1928,(R (R Z5383 u20 20) u84 84),Z1928,Z1928⟩,⟨(R u113 Z2617 113),Z6056,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z194,Z3708,(R Z7542 u104 104),Z194⟩,⟨Z1304,Z4720,Z1304,Z1304⟩,⟨Z2159,Z5512,Z2159,Z2159⟩,⟨Z2818,Z6524,Z2818,Z2818⟩⟩,⟨⟨(R Z509 u76 76),(R Z3983 u72 72),Z7756,(R Z509 u76 76)⟩,⟨(R u124 Z1452 124),(R (R Z4867 u72 72) u100 100),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2300 45),Z5648,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2978,Z6754,Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4277 u20 20) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1649 80),Z5294,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2493 49),(R Z5778 u100 100),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3202,Z6864,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3533,(R Z7312 u104 104),(R u1 Z36 1)⟩,⟨Z1180,(R Z4556 u100 100),Z1180,Z1180⟩,⟨Z1968,(R (R Z5413 u20 20) u84 84),Z1968,Z1968⟩,⟨(R u113 Z2708 113),Z6152,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3756,Z7636,(R u78 Z291 78)⟩,⟨Z1344,(R (R (R Z4787 u20 20) u72 72) u84 84),Z1344,Z1344⟩,⟨Z2188,(R Z5545 u100 100),Z2188,Z2188⟩,⟨Z2843,Z6592,Z2843,Z2843⟩⟩,⟨⟨(R Z561 u76 76),(R Z4031 u72 72),(R Z7798 u104 104),(R Z561 u76 76)⟩,⟨(R u93 Z1493 93),(R (R Z5197 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),Z5676,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3021 u60 60),Z6797,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4332 u100 100),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1737,(R (R Z5318 u20 20) u84 84),Z1737,Z1737⟩,⟨(R u113 Z2514 113),Z5809,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3263,Z6921,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z7346,(R u65 Z69 65)⟩,⟨Z1201,Z4607,Z1201,Z1201⟩,⟨(R (R u103 Z2026 103) u104 104),Z5443,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2756,Z6276,Z2756,Z2756⟩⟩,⟨⟨(R u103 Z346 103),Z3811,Z7692,(R u103 Z346 103)⟩,⟨Z1366,(R Z4812 u72 72),Z1366,Z1366⟩,⟨Z2225,Z5580,Z2225,Z2225⟩,⟨(R u64 Z2860 64),Z6664,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4211,Z7846,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1533 93),Z5236,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),(R Z5712 u100 100),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3045,Z6822,Z3045,Z3045⟩⟩,⟨⟨(R u93 Z1076 93),Z4402,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1815 u100 100),(R (R Z5341 u20 20) u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2532 49),Z5862,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3326,Z7050,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R Z7375 u104 104),(R u65 Z118 65)⟩,⟨Z1236,Z4688,Z1236,Z1236⟩,⟨Z2083,(R Z5472 u100 100),Z2083,Z2083⟩,⟨Z2779,Z6452,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),Z3855,Z7735,(R u65 Z434 65)⟩,⟨Z1403,(R Z4840 u72 72),Z1403,Z1403⟩,⟨Z2247,(R Z5613 u100 100),Z2247,Z2247⟩,⟨(R u113 Z2933 113),Z6731,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z756 80),Z4250,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1581 93),Z5262,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5741,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6844,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z1125,Z4455,Z1125,Z1125⟩,⟨Z1834,(R (R Z5362 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u49 Z2579 49),Z5992,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3393,Z7131,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,Z7248,(R u65 Z23 65)⟩,⟨Z1160,Z4531,Z1160,Z1160⟩,⟨Z1940,(R (R Z5389 u20 20) u84 84),Z1940,Z1940⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z6072 u104 104),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3715,Z7549,(R u65 Z232 65)⟩,⟨Z1321,(R (R (R Z4768 u20 20) u72 72) u84 84),Z1321,Z1321⟩,⟨Z2164,Z5520,Z2164,Z2164⟩,⟨Z2822,Z6544,Z2822,Z2822⟩⟩,⟨⟨(R u12 Z519 12),(R Z3998 u72 72),(R Z7770 u104 104),(R u12 Z519 12)⟩,⟨(R u29 Z1473 29),(R Z4875 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2304 45),Z5654,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z2986 124),Z6758,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4295 u20 20) u84 84),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5299,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2499 49),(R Z5784 u100 100),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3208 u128 128),Z6869,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3542,(R Z7324 u104 104),(R u1 Z41 1)⟩,⟨Z1186,(R Z4571 u100 100),Z1186,Z1186⟩,⟨(R Z1973 u104 104),Z5422,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2720 113),Z6196,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z3761,(R Z7644 u104 104),Z300⟩,⟨Z1349,(R (R (R Z4792 u20 20) u72 72) u84 84),Z1349,Z1349⟩,⟨Z2205,(R Z5550 u100 100),Z2205,Z2205⟩,⟨Z2847,(R Z6607 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u12 Z567 12),(R Z4043 u72 72),(R Z7805 u104 104),(R u12 Z567 12)⟩,⟨(R u29 Z1501 29),(R (R Z5203 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z5692,Z2329,Z2329⟩,⟨(R u124 Z3026 124),Z6801,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z979,Z4356,Z979,Z979⟩,⟨(R Z1759 u100 100),(R (R Z5326 u20 20) u84 84),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2519 113),Z5816,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u64 Z3272 64),Z6971,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R Z7354 u104 104),(R u1 Z89 1)⟩,⟨Z1209,Z4619,Z1209,Z1209⟩,⟨Z2041,Z5452,Z2041,Z2041⟩,⟨Z2764,Z6408,Z2764,Z2764⟩⟩,⟨⟨Z357,Z3823,Z7699,Z357⟩,⟨Z1374,(R Z4822 u72 72),Z1374,Z1374⟩,⟨Z2233,Z5589,Z2233,Z2233⟩,⟨Z2873,Z6684,Z2873,Z2873⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4219,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1553,Z5245,Z1553,Z1553⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5718,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u124 Z3086 124),Z6829,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z1091,Z4414,Z1091,Z1091⟩,⟨Z1822,(R (R Z5347 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z5871,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3337,(R Z7060 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3652,Z7384,(R u65 Z128 65)⟩,⟨(R Z1251 u72 72),Z4695,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z2116 109),Z5488,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2783,Z6468,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R Z7741 u104 104),(R u65 Z447 65)⟩,⟨Z1409,(R Z4848 u72 72),Z1409,Z1409⟩,⟨(R u12 Z2255 12),Z5620,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2946,Z6736,Z2946,Z2946⟩⟩,⟨⟨Z767,(R (R Z4254 u20 20) u84 84),Z767,Z767⟩,⟨(R u93 Z1591 93),(R Z5271 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5746,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6849,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1135,(R Z4475 u100 100),Z1135,Z1135⟩,⟨Z1838,(R (R Z5367 u20 20) u84 84),Z1838,Z1838⟩,⟨(R u49 Z2589 49),(R Z6000 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3399,Z7158,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R Z7257 u104 104),(R u65 Z27 65)⟩,⟨Z1169,Z4536,Z1169,Z1169⟩,⟨Z1946,(R (R Z5402 u20 20) u84 84),Z1946,Z1946⟩,⟨(R (R Z2654 u20 20) u60 60),Z6088,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z251,Z3722,Z7576,Z251⟩,⟨Z1329,(R Z4775 u72 72),Z1329,Z1329⟩,⟨Z2178,Z5530,Z2178,Z2178⟩,⟨(R u103 Z2829 103),Z6560,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z551,(R (R Z4011 u72 72) u100 100),(R Z7774 u104 104),Z551⟩,⟨(R u29 Z1483 29),(R Z4888 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),Z5659,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2991,Z6768,Z2991,Z2991⟩⟩,⟨⟨Z926,(R (R Z4300 u20 20) u84 84),Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5305,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z5797,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3218 64),Z6874,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R Z7335 u104 104),(R u1 Z45 1)⟩,⟨Z1193,(R Z4583 u100 100),Z1193,Z1193⟩,⟨(R u103 Z2015 103),Z5430,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2742,Z6216,Z2742,Z2742⟩⟩,⟨⟨(R Z324 u39 39),Z3767,(R Z7660 u104 104),(R Z324 u39 39)⟩,⟨Z1355,(R (R (R Z4797 u20 20) u72 72) u84 84),Z1355,Z1355⟩,⟨Z2211,Z5567,Z2211,Z2211⟩,⟨Z2852,(R Z6620 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4190 u20 20) u84 84),(R Z7810 u104 104),(R u12 Z574 12)⟩,⟨(R u29 Z1507 29),Z5216,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2334 45),Z5700,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3031 124),(R Z6810 u104 104),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z984 u84 84),Z4370,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1763,(R (R (R Z5330 u20 20) u84 84) u100 100),Z1763,Z1763⟩,⟨(R u49 Z2524 49),Z5848,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u64 Z3279 64),(R Z6984 u104 104),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,Z7359,(R u1 Z100 1)⟩,⟨Z1216,Z4659,Z1216,Z1216⟩,⟨Z2045,Z5457,Z2045,Z2045⟩,⟨Z2771,Z6424,Z2771,Z2771⟩⟩,⟨⟨Z365,Z3843,(R Z7706 u104 104),Z365⟩,⟨Z1383,(R Z4827 u72 72),Z1383,Z1383⟩,⟨Z2238,(R Z5598 u100 100),Z2238,Z2238⟩,⟨(R Z2889 u104 104),Z6714,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4231,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1557 29),Z5249,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),Z5723,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3093 124),Z6833,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z1102,Z4419,Z1102,Z1102⟩,⟨Z1826,(R (R Z5352 u20 20) u84 84),Z1826,Z1826⟩,⟨(R u113 Z2556 113),Z5964,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3353,(R Z7087 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3671,Z7501,(R u12 Z159 12)⟩,⟨(R u29 Z1255 29),Z4704,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,Z5495,Z2133,Z2133⟩,⟨Z2796,Z6484,Z2796,Z2796⟩⟩,⟨⟨(R u12 Z475 12),Z3876,(R Z7745 u104 104),(R u12 Z475 12)⟩,⟨Z1413,(R Z4854 u72 72),Z1413,Z1413⟩,⟨Z2269,Z5633,Z2269,Z2269⟩,⟨(R Z2967 u60 60),(R Z6740 u104 104),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4262 u20 20) u84 84),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1595 93),Z5278,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u64 Z2449 64),(R Z5757 u100 100),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3158,Z6854,Z3158,Z3158⟩⟩,⟨⟨Z1140,Z4494,Z1140,Z1140⟩,⟨Z1871,(R (R Z5372 u20 20) u84 84),Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z6007,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3437,Z7178,Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31076 ok31076)
