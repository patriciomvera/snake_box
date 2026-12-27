import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s29127 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 9003056061838852423768) (lf 57349)) (node (lf 125906229502117) (lf 900815587818102830) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 7822230227550390878248) (lf 4362592303) (lf 4362592303)) (node (lf 1826971) (lf 7674737322161552801800) (lf 1826971) (lf 1826971))) (node (node (lf 4899020807) (lf 3424567) (lf 4899020807) (lf 4899020807)) (node (lf 59926403915789) (lf 1135023665269669972) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 8264952088618760306734) (lf 44535120453641) (lf 44535120453641)) (node (lf 8929278100447367282850) (lf 127552879132686) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 12013723795) (lf 3342691) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 7822320290746845429784) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121509793800333) (lf 116560447045686) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788191944845393964) (lf 101166076067876) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10330573028832560988168) (lf 10469531676) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825639449) (lf 8265096193911231774748) (lf 3825639449) (lf 3825639449)) (node (lf 122610110881991) (lf 13153894427) (lf 122610110881991) (lf 122610110881991)) (node (lf 1103514964915290292) (lf 7305739405685070168100) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1335443) (lf 3473689) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 1135006073083625524) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441187619047702584) (lf 117659019165736) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305037) (lf 6051207673089068548108) (lf 15101305037) (lf 15101305037))) (node (node (lf 900812294652502150) (lf 3522881) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8707709974640019669132) (lf 6715326495137909162008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125765) (lf 8265042160611307880494) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443613413) (lf 9002983963562884136974) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525703317) (lf 3187075) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759972) (lf 7084261378811794538524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206729) (lf 117660629778496) (lf 15101206729) (lf 15101206729)) (node (lf 1648378493627318318) (lf 134151559610406) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 972878684850651272) (lf 819744752982736926) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845495992488) (lf 95668115193886) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 53332287348821) (lf 1098968476816801819) (lf 53332287348821) (lf 53332287348821)) (node (lf 974937) (lf 8560118003799113007142) (lf 974937) (lf 974937)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335525) (lf 963875879145463872) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681079912863791333380) (lf 8264952087519248678956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827031) (lf 7969732107153134878732) (lf 1827031) (lf 1827031))) (node (node (lf 112711552966797) (lf 3457353) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384971407) (lf 7379472332187444281368) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107132035209) (lf 8264961099116549947444) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 7231952420594004721684) (lf 15638257863) (lf 15638257863))) (node (node (lf 47832447049751) (lf 864780748853870616) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730988573316399126) (lf 9297933718055750565916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974708232082422267924) (lf 9298113886230101524552) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1941737) (lf 134153572876356) (lf 1941737) (lf 1941737))) (node (node (lf 990895282651873428) (lf 783718705078321192) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564861) (lf 105563719991326) (lf 1564861) (lf 1564861)) (node (lf 123709622509781) (lf 8559928836122088685576) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007731) (lf 9002947957855609290808) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2617434119) (lf 3440941) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160329) (lf 954875284275494988) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027736542807803314182) (lf 9298059827641410191404) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 876647) (lf 8707836057283482812428) (lf 876647) (lf 876647))) (node (node (lf 95668115988618) (lf 3490135) (lf 95668115988618) (lf 95668115988618)) (node (lf 12282388627) (lf 7527082313574408159256) (lf 12282388627) (lf 12282388627)) (node (lf 44535388872717) (lf 123157382692916) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638012073) (lf 114359276273686) (lf 15638012073) (lf 15638012073))) (node (node (lf 7896026205551489900690) (lf 878294296783290396) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1515577) (lf 7527136358968959959068) (lf 1515577) (lf 1515577)) (node (lf 9002984002601856041108) (lf 10402988040) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329415253) (lf 134154915053656) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 319523) (lf 810742501865848876) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 9298113863140357341214) (lf 8389107765) (lf 8389107765)) (node (lf 778333) (lf 135249057988616) (lf 778333) (lf 778333)) (node (lf 135255903944894) (lf 9002947964452679057476) (lf 135255903944894) (lf 135255903944894))))) (node (node (node (node (lf 1106053) (lf 3408145) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 1135002771931029550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228243487) (lf 7379517376979811090472) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 8560226073697495678984) (lf 1810525) (lf 1810525))) (node (node (lf 4899282953) (lf 3359035) (lf 4899282953) (lf 4899282953)) (node (lf 11068532865973856059404) (lf 1135030259721961539) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852101) (lf 7527091332868290822190) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258181) (lf 135249460641806) (lf 7047258181) (lf 7047258181))) (node (node (lf 29139004497941) (lf 3342697) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 7896125281440327368728) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707800064226900869260) (lf 8265096208204882935862) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639757) (lf 118758262374436) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 119307280507029) (lf 963859940924637212) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825541145) (lf 92369580261406) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415255) (lf 13288824902) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 8781478931584518651940) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 872488965) (lf 3440925) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 12214362166) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 9298113868637915480104) (lf 565315) (lf 565315)) (node (lf 16980353237) (lf 101164465455116) (lf 16980353237) (lf 16980353237))) (node (node (lf 11476770955) (lf 3227973) (lf 11476770955) (lf 11476770955)) (node (lf 61026049777679) (lf 7895918115857467949080) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035271) (lf 8265060175009817395246) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 101165002326036) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108525670533) (lf 3473789) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 6420223628153316507676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 8265096213702441074752) (lf 14430150867) (lf 14430150867)) (node (lf 16040943791) (lf 114361557975096) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302683) (lf 900806791725080606) (lf 1302683) (lf 1302683)) (node (lf 864792845361676440) (lf 7527082316872943042590) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510288983) (lf 1044942876092203076) (lf 6510288983) (lf 6510288983)) (node (lf 7986683961) (lf 7305793459875714990136) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 13221601413) (lf 13221601413)) (node (lf 15637749927) (lf 918844280247222339) (lf 15637749927) (lf 15637749927)) (node (lf 125907840344261) (lf 7527091331768779194412) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510321745) (lf 7231871351402665394188) (lf 6510321745) (lf 6510321745))) (node (node (lf 918828892453707914) (lf 3440973) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1433769) (lf 8264916047727113371672) (lf 1433769) (lf 1433769)) (node (lf 8560226109437932765320) (lf 8265006135112823734324) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 8560117993903508357140) (lf 16040911015) (lf 16040911015))) (node (node (lf 118207768879251) (lf 918817891968114712) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091751) (lf 95667980976156) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307530389) (lf 123158993305676) (lf 119311307530389) (lf 119311307530389)) (node (lf 1990771) (lf 127556637229126) (lf 1990771) (lf 1990771))) (node (node (lf 10551816850382935736334) (lf 864783498371137576) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564851) (lf 7527172388865490616350) (lf 1564851) (lf 1564851)) (node (lf 123709622509721) (lf 8707529810309797806088) (lf 123709622509721) (lf 123709622509721)) (node (lf 139104664527069) (lf 9076770962947600744504) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10134560903) (lf 3408175) (lf 10134560903) (lf 10134560903)) (node (lf 3154468875) (lf 1135019269370642508) (lf 3154468875) (lf 3154468875)) (node (lf 1035945575462789314) (lf 8265060173910305767468) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990885) (lf 81373390077966) (lf 1990885) (lf 1990885))) (node (node (lf 5435940877) (lf 3391835) (lf 5435940877) (lf 5435940877)) (node (lf 31339638579237) (lf 7379517368183718068248) (lf 31339638579237) (lf 31339638579237)) (node (lf 100344827939109294114947140) (lf 9298167918430513791028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 6125057705276382412822) (lf 16040960235) (lf 16040960235))) (node (node (lf 13745439023113) (lf 783715955829489692) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655861) (lf 7527172387765978988572) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254343) (lf 666609718919331852) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566517) (lf 135255500439656) (lf 8389566517) (lf 8389566517))) (node (node (lf 1400995) (lf 900827139401121836) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 8264916056523206393896) (lf 12953559221) (lf 12953559221)) (node (lf 778323) (lf 8560027915313891016712) (lf 778323) (lf 778323)) (node (lf 794689) (lf 8707908145663846449220) (lf 794689) (lf 794689))))) (node (node (node (node (lf 1597573) (lf 3522833) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 900818886352986164) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581247) (lf 8265006128515753967656) (lf 1581247) (lf 1581247)) (node (lf 6510321693) (lf 6789041407241773760524) (lf 6510321693) (lf 6510321693))) (node (node (lf 92919001325701) (lf 3506491) (lf 92919001325701) (lf 92919001325701)) (node (lf 15906218155) (lf 85772107743256) (lf 15906218155) (lf 15906218155)) (node (lf 48933166948361) (lf 7527136368864564609070) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 9002749776382260445198) (lf 7315693605) (lf 7315693605))) (node (node (lf 46732801187861) (lf 3342701) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 123155503644696) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712209) (lf 8265042170506912530496) (lf 1712209) (lf 1712209)) (node (lf 16980484301) (lf 134151425392676) (lf 16980484301) (lf 16980484301))) (node (node (lf 101715094446217) (lf 1008913529384468508) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719529) (lf 7084324430306089467934) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804653068439) (lf 15570526312) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781943) (lf 8707745998485074772004) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 1135007169977540662) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 7527055302971760164908) (lf 1614019) (lf 1614019)) (node (lf 16980353181) (lf 118756651761676) (lf 16980353181) (lf 16980353181))) (node (node (lf 1155085) (lf 3162439) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852366) (lf 6641584554839210524696) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128106595147913) (lf 123156980039726) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 118757188632596) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822230220957885309074) (lf 702645109250031640) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424767508519) (lf 9297915703657241051164) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 112163608428616) (lf 1744981) (lf 1744981)) (node (lf 16040943791) (lf 130854232637496) (lf 16040943791) (lf 16040943791))) (node (node (lf 10478020865789331144716) (lf 10603749406) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1007677) (lf 9297969747952281223198) (lf 1007677) (lf 1007677)) (node (lf 6510288981) (lf 76974940848136) (lf 6510288981) (lf 6510288981)) (node (lf 7852597337) (lf 8707746009480191049784) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1105927) (lf 3309863) (lf 1105927) (lf 1105927)) (node (lf 11342749833) (lf 954873077803057219) (lf 11342749833) (lf 11342749833)) (node (lf 117111747289221) (lf 7527136367765052981292) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890961617) (lf 7674674273965792755724) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 2080497675) (lf 3424597) (lf 2080497675) (lf 2080497675)) (node (lf 1581229) (lf 7084333434206809341976) (lf 1581229) (lf 1581229)) (node (lf 15772262603) (lf 7896107282434980642868) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 7969885233938512265236) (lf 1908841) (lf 1908841))) (node (node (lf 118207768879239) (lf 954846689523949592) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669463) (lf 98966515908636) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704738771141) (lf 123159530176596) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662547) (lf 118761215164496) (lf 16443662547) (lf 16443662547))) (node (node (lf 86441664369572064459407374) (lf 918841537642201128) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 855787295240175770) (lf 112160789856286) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 119311307448473) (lf 101164197019656) (lf 119311307448473) (lf 119311307448473)) (node (lf 139104597278908) (lf 7674737355146901635140) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 11208351879) (lf 3375413) (lf 11208351879) (lf 11208351879)) (node (lf 15772000427) (lf 15033720928) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575395639430) (lf 7896161321232462676012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990887) (lf 8559964868217642598414) (lf 1990887) (lf 1990887))) (node (node (lf 149538950201356) (lf 3375457) (lf 149538950201356) (lf 149538950201356)) (node (lf 33538930286629) (lf 7379562404179991855128) (lf 33538930286629) (lf 33538930286629)) (node (lf 100344827939109294114897932) (lf 8265006136212335362102) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 7969732112650693017622) (lf 16040943787) (lf 16040943787))) (node (node (lf 48929945346057) (lf 864780749122306076) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772715033) (lf 7822338307344378200092) (lf 31339772715033) (lf 31339772715033)) (node (lf 103367511432038939215151174) (lf 10403037198) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576213) (lf 135255903092846) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 29140078338053) (lf 11543273516) (lf 29140078338053) (lf 29140078338053)) (node (lf 12685058205) (lf 7379481348182792060968) (lf 12685058205) (lf 12685058205)) (node (lf 679963) (lf 7969741112153366380552) (lf 679963) (lf 679963)) (node (lf 3326211) (lf 9002947965552190685254) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 954862087988478004) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819226783) (lf 8265042157312772997160) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 6789068428839538032652) (lf 8389369933) (lf 8389369933))) (node (node (lf 756688309476966532) (lf 3408193) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15906218149) (lf 6198817661073102192664) (lf 15906218149) (lf 15906218149)) (node (lf 57729796874249) (lf 8265006131814288850990) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 8560117990604973473806) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996881045) (lf 8265105198911463276568) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223433) (lf 7896125303430559924288) (lf 6510223433) (lf 6510223433)) (node (lf 139104127393965) (lf 114360350015526) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 828746454143238280) (lf 756694358199435294) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 8264916051025648255006) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798002144061571222) (lf 16509747227) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913385) (lf 8707836070477622345764) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 12886237248) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613893) (lf 8264925065921484406828) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 134149814779916) (lf 6376054815) (lf 6376054815))) (node (node (lf 42334217805837) (lf 3293511) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 8264898033328603856920) (lf 16040452267) (lf 16040452267)) (node (lf 128107668906181) (lf 9298167915131978907694) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798631) (lf 135249863294996) (lf 7986798631) (lf 7986798631))) (node (node (lf 1237015) (lf 810737553325326360) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 94568469331996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 117661166649416) (lf 64327135043605) (lf 64327135043605)) (node (lf 1958125) (lf 114362363281476) (lf 1958125) (lf 1958125))) (node (node (lf 85837127663780156267462668) (lf 1008893184392585246) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 417835) (lf 100066161770526) (lf 417835) (lf 417835)) (node (lf 6510288969) (lf 78074452492296) (lf 6510288969) (lf 6510288969)) (node (lf 860217) (lf 7969885253729721565240) (lf 860217) (lf 860217)))) (node (node (node (lf 4764803079) (lf 3424553) (lf 4764803079) (lf 4764803079)) (node (lf 128104447385737) (lf 13690830915) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670170696942895236) (lf 9298023798844391161900) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709958095056) (lf 7969930265536739541004) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 96217938911367) (lf 3359063) (lf 96217938911367) (lf 96217938911367)) (node (lf 7717953587) (lf 8264925054926368129048) (lf 7717953587) (lf 7717953587)) (node (lf 1679437) (lf 7822338320538517733428) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 90170020102166) (lf 15638257865) (lf 15638257865))) (node (node (lf 118208171532423) (lf 1134990677303123992) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 7379517370382741323804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 138553498501216) (lf 134704470204565) (lf 134704470204565)) (node (lf 1108019665060905138) (lf 134154378182736) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 999903581552459926) (lf 1134999476013858856) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575901) (lf 123155906297886) (lf 4362575901) (lf 4362575901)) (node (lf 1008925627905638552) (lf 118756383326216) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16510730462) (lf 9002902928456405270596) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 13356032135) (lf 3506485) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 16912449603) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 7084360467899201519662) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925315) (lf 107761669537806) (lf 1925315) (lf 1925315))) (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 7896071238244798824472) (lf 64324987297813) (lf 64324987297813)) (node (lf 130305886871693) (lf 8265042165009354391606) (lf 130305886871693) (lf 130305886871693)) (node (lf 59930162339885) (lf 7231952421693516349462) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 48932092846089) (lf 900827138327379996) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953542169) (lf 116558702215196) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038939215052822) (lf 11007123492) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664330421) (lf 7305658340891777351716) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88255274414894044026257412) (lf 1135001675037114412) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091037) (lf 7895990182247599030312) (lf 16980091037) (lf 16980091037)) (node (lf 1810635) (lf 7305793433487435923464) (lf 1810635) (lf 1810635)) (node (lf 3514795) (lf 8560262142076933308496) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 9076843038133824847960) (lf 286725)) (node (lf 6641602578041397330052) (lf 918829992434565166) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592287) (lf 8264952085320225423400) (lf 4362592287) (lf 4362592287)) (node (lf 1728715) (lf 7969885227341442498568) (lf 1728715) (lf 1728715))) (node (node (lf 1677795333) (lf 3473719) (lf 1677795333) (lf 1677795333)) (node (lf 11068316684945203691532) (lf 1135023662652096579) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333745223) (lf 9297969756748374245422) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 129751902421006) (lf 1876069) (lf 1876069))) (node (node (lf 14161207443) (lf 3178857) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 8265042148516679974936) (lf 101716973740197) (lf 101716973740197)) (node (lf 130305886822541) (lf 117659958689846) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788191944442740780) (lf 107763145932836) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10330573028832560971784) (lf 13087506460) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953443865) (lf 9298167905236374257692) (lf 35737953443865) (lf 35737953443865)) (node (lf 122610110881943) (lf 13154607172) (lf 122610110881943) (lf 122610110881943)) (node (lf 9298262528114529304756) (lf 7969822192339821985828) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1597587) (lf 3522841) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1135006070465912884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575609) (lf 123156577386536) (lf 12953575609) (lf 12953575609)) (node (lf 16980386013) (lf 6789077436038792790028) (lf 16980386013) (lf 16980386013))) (node (node (lf 900812294652502148) (lf 3547567) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1433647) (lf 7084261376612771282968) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 9298059828740921819182) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 9003056021156922195982) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108257235077) (lf 3219847) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759956) (lf 7526983236581629083676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159329734856) (lf 123158187999296) (lf 123159329734856) (lf 123159329734856)) (node (lf 201218077835310) (lf 135251071254566) (lf 201218077835310) (lf 201218077835310))) (node (node (lf 237595) (lf 819741998096760862) (lf 237595) (lf 237595)) (node (lf 864792845495992472) (lf 8264925058224903012382) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48934106603593) (lf 936849882931986459) (lf 48934106603593) (lf 48934106603593)) (node (lf 974905) (lf 7674728331454972461094) (lf 974905) (lf 974905)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 1008911876090257472) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115941660810297348) (lf 9297969755648862617644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967038111) (lf 8560027917512914272268) (lf 14967038111) (lf 14967038111))) (node (node (lf 774704907278172292) (lf 3539273) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403384938639) (lf 94568200896536) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107668906121) (lf 7527136372163099492404) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 7305739396888977145876) (lf 15638257831) (lf 15638257831))) (node (node (lf 84023517438318590189256710) (lf 864774695835664408) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107957927) (lf 6715398554930970476572) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400518164) (lf 9298167929425630068808) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1941713) (lf 135253084520516) (lf 1941713) (lf 1941713))) (node (node (lf 990895282651873420) (lf 878297596123529256) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548467) (lf 7822284265248361283614) (lf 1548467) (lf 1548467)) (node (lf 119311441764553) (lf 8707502788712033533960) (lf 119311441764553) (lf 119311441764553)) (node (lf 2072701) (lf 9076734934150581715000) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764917767) (lf 3457325) (lf 4764917767) (lf 4764917767)) (node (lf 8560118005452542083208) (lf 963882476215304259) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 98531217821732469624815622) (lf 112161729380396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106994141370981130044981282) (lf 9002983962463372509196) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95668115988614) (lf 3539287) (lf 95668115988614) (lf 95668115988614)) (node (lf 16308953267) (lf 98966247473176) (lf 16308953267) (lf 16308953267)) (node (lf 59929625501773) (lf 138550545711156) (lf 59929625501773) (lf 59929625501773)) (node (lf 1049465172316979368) (lf 118757322850326) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7896026202252887867526) (lf 774708756574732316) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558581) (lf 105563585773596) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 882790748243132424) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329415221) (lf 135254426697816) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 352291) (lf 819749701120606252) (lf 352291) (lf 352291)) (node (lf 4094009373) (lf 8265105202209998159902) (lf 4094009373) (lf 4094009373)) (node (lf 761939) (lf 6125057697579801018376) (lf 761939) (lf 761939)) (node (lf 1024097) (lf 8560262135479863541828) (lf 1024097) (lf 1024097))))) (node (node (node (node (lf 1138821) (lf 3440913) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 819754099167117364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 8264961092519480180776) (lf 12953575607) (lf 12953575607)) (node (lf 6510321749) (lf 8560262102494514708488) (lf 6510321749) (lf 6510321749))) (node (node (lf 79791760605869319544422404) (lf 3391803) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532865973856010252) (lf 5829873772398985314328) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874309) (lf 100067235512366) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 6125057700878335901710) (lf 7047258149) (lf 7047258149))) (node (node (lf 46731190542357) (lf 3178861) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573477) (lf 9298077831044803428376) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707854109071898132620) (lf 8265105215404137693238) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484325) (lf 127554355527716) (lf 16980484325) (lf 16980484325))) (node (node (lf 101715094462601) (lf 963856087936163868) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 7895963155152276619294) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164807) (lf 13288562758) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 9002839860469435924516) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1409359877) (lf 3473693) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 954863182198366262) (lf 57727112241189) (lf 57727112241189)) (node (lf 581699) (lf 8265105207707556298792) (lf 581699) (lf 581699)) (node (lf 14832803997) (lf 107761535320076) (lf 14832803997) (lf 14832803997))) (node (node (lf 13624254603) (lf 3260741) (lf 13624254603) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 8264852997332330070040) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912455614601) (lf 9298077843139431333934) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 107762072190996) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136348821) (lf 3539325) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 92369446043676) (lf 1499191) (lf 1499191)) (node (lf 16309199059) (lf 9298113881832055013440) (lf 16309199059) (lf 16309199059)) (node (lf 1958119) (lf 118759604551736) (lf 1958119) (lf 1958119))) (node (node (lf 1269907) (lf 918823944785068062) (lf 1269907) (lf 1269907)) (node (lf 499763) (lf 98966650126366) (lf 499763) (lf 499763)) (node (lf 53332287348761) (lf 1044943973456347206) (lf 53332287348761) (lf 53332287348761)) (node (lf 958569) (lf 7674728341350577111096) (lf 958569) (lf 958569)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335497) (lf 918844288233209928) (lf 101716168335497) (lf 101716168335497)) (node (lf 125908377215173) (lf 100067101294636) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510288977) (lf 7674593209172499939340) (lf 6510288977) (lf 6510288977))) (node (node (lf 7527046286980775231620) (lf 3457357) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1581231) (lf 9297933715856727310360) (lf 1581231) (lf 1581231)) (node (lf 8560262138234951729288) (lf 9298023803242437673012) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781959) (lf 8707691946493453205524) (lf 16577781959) (lf 16577781959))) (node (node (lf 87421443301511) (lf 918841536568459288) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802505339063) (lf 8264925057125391384604) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510599237829) (lf 138552156323916) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852679219) (lf 129755660517446) (lf 7852679219) (lf 7852679219))) (node (node (lf 10551960965571011592206) (lf 900812295390167080) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564843) (lf 109961766567966) (lf 1564843) (lf 1564843)) (node (lf 119311441666201) (lf 9002677715489687502856) (lf 119311441666201) (lf 119311441666201)) (node (lf 139104664527037) (lf 9003056044246666379320) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11208302727) (lf 3440943) (lf 11208302727) (lf 11208302727)) (node (lf 7181033515) (lf 14227767363) (lf 7181033515) (lf 7181033515)) (node (lf 963880284776317062) (lf 117659287601196) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876163) (lf 82472901722126) (lf 1876163) (lf 1876163))) (node (node (lf 5435940873) (lf 3440987) (lf 5435940873) (lf 5435940873)) (node (lf 31339638579221) (lf 100065759117336) (lf 31339638579221) (lf 31339638579221)) (node (lf 100344237589254090412032012) (lf 7379562420672666271798) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 6789140491931134230550) (lf 15906726091) (lf 15906726091))) (node (node (lf 31337759301653) (lf 810737553593761820) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558569) (lf 109961632350236) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106488855) (lf 9395462156) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 130857722298476) (lf 7852564533) (lf 7852564533))) (node (node (lf 1466531) (lf 918828892922937388) (lf 1466531) (lf 1466531)) (node (lf 12953559197) (lf 9297933724652820332584) (lf 12953559197) (lf 12953559197)) (node (lf 778315) (lf 8707601867903835865096) (lf 778315) (lf 778315)) (node (lf 3187075) (lf 9003056050843736145988) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 918833290969448500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292335) (lf 109962437656616) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 7674485122781442850828) (lf 6241820749) (lf 6241820749))) (node (node (lf 110511187370117) (lf 3522875) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125901) (lf 7895909108658213191704) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259970569) (lf 105564793733166) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 6789149494732342476814) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980840614172431630340) (lf 3162479) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 138548666662936) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395977) (lf 9298059838636526469184) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980484269) (lf 135250937036836) (lf 16980484269) (lf 16980484269))) (node (node (lf 119307280490633) (lf 1134996726765027356) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719513) (lf 7379472335485979164702) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116066455) (lf 15838961772) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 7969885242734605287460) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 900825483422752832) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630403) (lf 95669054717996) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 127552744914956) (lf 1826911) (lf 1826911))) (node (node (lf 3020136461) (lf 3211591) (lf 3020136461) (lf 3020136461)) (node (lf 11142328850567594819598) (lf 6715371531134182948888) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311039013061) (lf 138550143057966) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927751) (lf 127553281785876) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822230218758660702340) (lf 711652308504789016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 30239992635415) (lf 6420241642551826022428) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610181) (lf 8265060189303468556360) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040911023) (lf 134152767569976) (lf 16040911023) (lf 16040911023))) (node (node (lf 10478164980977407000588) (lf 13087522846) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516147) (lf 7084369466302363254814) (lf 516147) (lf 516147)) (node (lf 53332287332377) (lf 6051162634893771505672) (lf 53332287332377) (lf 53332287332377)) (node (lf 7852597305) (lf 9002893914660080746552) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1006706695) (lf 3326247) (lf 1006706695) (lf 1006706695)) (node (lf 15637749925) (lf 1008916274136809539) (lf 15637749925) (lf 15637749925)) (node (lf 8412670172896167502018) (lf 105564659515436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976714764496) (lf 8707691942095406694412) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3154239499) (lf 3473749) (lf 3154239499) (lf 3154239499)) (node (lf 1581225) (lf 95667712540696) (lf 1581225) (lf 1581225)) (node (lf 13758980235) (lf 8265042163909842763828) (lf 13758980235) (lf 13758980235)) (node (lf 7047274537) (lf 9002947938064399990804) (lf 7047274537) (lf 7047274537))) (node (node (lf 118209782161559) (lf 963853888912908312) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968418967) (lf 8264952078723155656732) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311307415701) (lf 138552693194836) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662515) (lf 127557308317776) (lf 16443662515) (lf 16443662515))) (node (node (lf 105014031999119) (lf 13087604776) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548349) (lf 8265060166213724373022) (lf 1548349) (lf 1548349)) (node (lf 123709622395033) (lf 107761266884616) (lf 123709622395033) (lf 123709622395033)) (node (lf 139104060407996) (lf 7969885260326791331908) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 13355835527) (lf 3391797) (lf 13355835527) (lf 13355835527)) (node (lf 11745452171) (lf 15033172035) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 8265096202707324796972) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 90169483231246) (lf 1892547) (lf 1892547))) (node (node (lf 149538950201352) (lf 3408225) (lf 149538950201352) (lf 149538950201352)) (node (lf 31339638464533) (lf 7527136356769936703512) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724082885) (lf 7527172402059630149686) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071986469458493610) (lf 8560027923010472411158) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 31337759285257) (lf 864776894858919964) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655849) (lf 7896125283639350624284) (lf 3825655849) (lf 3825655849)) (node (lf 103366625961301253300994070) (lf 9530466318) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664576181) (lf 135256305746036) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 55528894341157) (lf 13087637548) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091061) (lf 7527055300772736909352) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608356753915930) (lf 8560036922513145774088) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3350935) (lf 8560262136579375169606) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3375385) (lf 1204363) (lf 1204363)) (node (lf 6715398561535624495238) (lf 954862082686738484) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564847) (lf 9298059825442386935848) (lf 1564847) (lf 1564847)) (node (lf 6241755165) (lf 7231790286609372577804) (lf 6241755165) (lf 6241755165))) (node (node (lf 900803497552822404) (lf 3440961) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12684992653) (lf 6346391613663047041048) (lf 12684992653) (lf 12684992653)) (node (lf 57730333745161) (lf 9298023799943902789678) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 7305793436785970806798) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108525670547) (lf 3539315) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702859460773) (lf 9298167903037351002136) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709085556937) (lf 8265060184905422045248) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298226494919463764140) (lf 118758396592166) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 972861642219094152) (lf 774708756708950046) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101716973658265) (lf 6715398556030482104350) (lf 101716973658265) (lf 101716973658265)) (node (lf 9076770979996205891734) (lf 16510050422) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913369) (lf 9076770951952484466724) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 4630814725) (lf 4630814725)) (node (lf 10920724715757726105608) (lf 12885450816) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 46734412161093) (lf 7084360466799689891884) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321431) (lf 135249326424076) (lf 15101321431) (lf 15101321431))) (node (node (lf 112710479093899) (lf 3342663) (lf 112710479093899) (lf 112710479093899)) (node (lf 12819226791) (lf 9297915701458217795608) (lf 12819226791) (lf 12819226791)) (node (lf 119310502109321) (lf 7084369478396991160372) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 7305649324896429572116) (lf 6912794663) (lf 6912794663))) (node (node (lf 30238650343447) (lf 810731500307120152) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 7822194192156302082076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 123158724870216) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040927441) (lf 118760409858116) (lf 16040927441) (lf 16040927441))) (node (node (lf 103914386137229) (lf 1134993975838007326) (lf 103914386137229) (lf 103914386137229)) (node (lf 417819) (lf 8264961087021922041886) (lf 417819) (lf 417819)) (node (lf 6510288921) (lf 6051171642093026263048) (lf 6510288921) (lf 6510288921)) (node (lf 729145) (lf 8560181064089500958776) (lf 729145) (lf 729145)))) (node (node (node (lf 1543626759) (lf 3457321) (lf 1543626759) (lf 1543626759)) (node (lf 12416524425) (lf 13691805772) (lf 12416524425) (lf 12416524425)) (node (lf 8412670172895966150788) (lf 7527172396562072010796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709958062288) (lf 8560226075896518934540) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 783713206178758790) (lf 3408215) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282405043) (lf 9297942723055982067736) (lf 12282405043) (lf 12282405043)) (node (lf 59928551710789) (lf 8265060178308352278580) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257833) (lf 91269531746326) (lf 15638257833) (lf 15638257833))) (node (node (lf 118209782210711) (lf 734173611149213724) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 100066027552796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406084) (lf 8265105231896812109908) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 135253889826896) (lf 2007157) (lf 2007157))) (node (node (lf 999903581552459918) (lf 1134999473396146216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389140541) (lf 138549069316126) (lf 8389140541) (lf 8389140541)) (node (lf 977398781112287384) (lf 127552476479496) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 16510730430) (lf 9076689904751377694788) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1122313) (lf 3522869) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 16913031292) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 7379508373079091216430) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 108861181181966) (lf 1925283) (lf 1925283))) (node (node (lf 10134659219) (lf 3162467) (lf 10134659219) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 8265006119719660945432) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510062301381) (lf 9298059833138968330294) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792233005) (lf 7674674279463350894614) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10330428896601853558792) (lf 918823944650850332) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543157) (lf 117658213859356) (lf 4362543157) (lf 4362543157)) (node (lf 119311441748167) (lf 11140382747) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513980628) (lf 7969741127546529169444) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 99517413531813) (lf 1135001672419401772) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808193998979228) (lf 8264925063722461151272) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1810587) (lf 7674728314962298044424) (lf 1810587) (lf 1810587)) (node (lf 3547567) (lf 8707836094666878156880) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286739) (lf 3326217) (lf 9076897081329353392216) (lf 286739)) (node (lf 8412526040113757855906) (lf 11678277678) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309039) (lf 9297969753449839362088) (lf 4228309039) (lf 4228309039)) (node (lf 1663131) (lf 8560181037701221892104) (lf 1663131) (lf 1663131))) (node (node (lf 2751668233) (lf 3506487) (lf 2751668233) (lf 2751668233)) (node (lf 11068532865973856059428) (lf 1008923970718318659) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933166964745) (lf 7084369475098456277038) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315726437) (lf 130851414065166) (lf 7315726437) (lf 7315726437))) (node (node (lf 1220629) (lf 3211625) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 9298059816646293913624) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898132676) (lf 123157516910646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484331) (lf 108862657576996) (lf 16980484331) (lf 16980484331))) (node (node (lf 84122774184073) (lf 954852741669879836) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543145) (lf 7084306415907579953182) (lf 4362543145) (lf 4362543145)) (node (lf 135804250415303) (lf 13154345028) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041811574325428) (lf 8560118002699601379364) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 7158066364012550996100) (lf 3375389) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 864791194952532022) (lf 1384489) (lf 1384489)) (node (lf 12953559225) (lf 138549740404776) (lf 12953559225) (lf 12953559225)) (node (lf 15101304989) (lf 90169349013516) (lf 15101304989) (lf 15101304989))) (node (node (lf 1006739467) (lf 3178821) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 7379409281792660979736) (lf 34637770711055) (lf 34637770711055)) (node (lf 110514274869385) (lf 112161863598126) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 90169885884436) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136316053) (lf 3416479) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 86871887822876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 138551351017536) (lf 5839167571) (lf 5839167571)) (node (lf 201218077802542) (lf 107764488110136) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 253979) (lf 864780749256523806) (lf 253979) (lf 253979)) (node (lf 833265998702641304) (lf 7084360459103108497438) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 5973401685) (lf 936849885817864248) (lf 5973401685) (lf 5973401685)) (node (lf 7986815065) (lf 8707745999584586399782) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 10000375941) (lf 10000375941)) (node (lf 12416524455) (lf 1135012670153392192) (lf 12416524455) (lf 12416524455)) (node (lf 97926681115943859833552900) (lf 7084369473998944649260) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826975) (lf 8707601870102859120652) (lf 1826975) (lf 1826975))) (node (node (lf 918820095354028164) (lf 3375437) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1433773) (lf 7822194189957278826520) (lf 1433773) (lf 1433773)) (node (lf 8560262142083443769540) (lf 105565196386356) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 7674674278363839266836) (lf 16577847527) (lf 16577847527))) (node (node (lf 84023517546404981246148614) (lf 900803493190197272) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957911) (lf 7084333436405832597532) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307530437) (lf 116561923440716) (lf 119311307530437) (lf 119311307530437)) (node (lf 1908945) (lf 114362497499206) (lf 1908945) (lf 1908945))) (node (node (lf 8117414155484147122316) (lf 810740302842593320) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548459) (lf 8265006123018195828766) (lf 1548459) (lf 1548459)) (node (lf 119311441764505) (lf 9002650693891923230728) (lf 119311441764505) (lf 119311441764505)) (node (lf 8389566573) (lf 8560262128882793775160) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4765048839) (lf 3506477) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 1008918473160097859) (lf 1400875) (lf 1400875)) (node (lf 12027736550504384708614) (lf 7822338316140471222316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892581) (lf 8707908114877520871436) (lf 1892581) (lf 1892581))) (node (node (lf 783713206178758790) (lf 3211609) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 8264952076524132401176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 59928820162573) (lf 7896161325630509187124) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 130851950936086) (lf 1925227) (lf 1925227))) (node (node (lf 7896026205551489900678) (lf 774704902311346204) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772813353) (lf 7822284264148849655836) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834291348) (lf 972862740790706184) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 64329148440629) (lf 129757942218856) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1351843) (lf 864785697394393132) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 9298167906335885885470) (lf 8389107757) (lf 8389107757)) (node (lf 761931) (lf 6789140484234552836104) (lf 761931) (lf 761931)) (node (lf 1024065) (lf 8707836088069808390212) (lf 1024065) (lf 1024065))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 864790095440904244) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 7379562412976084877352) (lf 12953575599) (lf 12953575599)) (node (lf 6510321741) (lf 78074720927756) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187370119) (lf 3440955) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234469) (lf 6346382606463792283672) (lf 11611234469) (lf 11611234469)) (node (lf 44535120437257) (lf 8264961095818015064110) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 6789140487533087719438) (lf 7852630117) (lf 7852630117))) (node (node (lf 46732801155093) (lf 3195245) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573461) (lf 116558433779736) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854107422429315212) (lf 9298167919530025418806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 129753378816036) (lf 15906676941) (lf 15906676941))) (node (node (lf 119307280507017) (lf 1008895937198424092) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974313) (lf 8264898036627138740254) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116164759) (lf 13959913552) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880247) (lf 9076626836764408348708) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483101701) (lf 3490077) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174537) (lf 963870381587324982) (lf 31338833174537) (lf 31338833174537)) (node (lf 614467) (lf 9298167911833444024360) (lf 614467) (lf 614467)) (node (lf 16980353229) (lf 108861046964236) (lf 16980353229) (lf 16980353229))) (node (node (lf 11476787339) (lf 3293509) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 9297870665461944008728) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107668906183) (lf 116559910174766) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449944167) (lf 108861583835156) (lf 7449944167) (lf 7449944167))) (node (node (lf 6641530511650192507012) (lf 3383707) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772796967) (lf 7822176177757792567324) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916691) (lf 8265105220901695832128) (lf 14295916691) (lf 14295916691)) (node (lf 16040911023) (lf 127555697705016) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 918821190502998046) (lf 1269899) (lf 1269899)) (node (lf 499755) (lf 7822230222052832739358) (lf 499755) (lf 499755)) (node (lf 5973401673) (lf 1044953871208480856) (lf 5973401673) (lf 5973401673)) (node (lf 958553) (lf 7969876246530466807864) (lf 958553) (lf 958553)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 13422362691) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111478853765) (lf 8264961094718503436332) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 8707610877302113878028) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 918828892453707908) (lf 3375445) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953428137) (lf 6641611576436974796824) (lf 12953428137) (lf 12953428137)) (node (lf 8560262142083443769480) (lf 7527172400960118521908) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 9002839851673342902292) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615985504407) (lf 10201096216) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 7084360458003596869660) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007239381) (lf 8265096220299510841420) (lf 134705007239381) (lf 134705007239381)) (node (lf 111830139851395719213236274) (lf 134153707094086) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10551960982613777399830) (lf 900812289283219496) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564827) (lf 8265042151815214858270) (lf 1564827) (lf 1564827)) (node (lf 123709622493385) (lf 90169080578056) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104597410012) (lf 9076843020541638803512) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 13355786375) (lf 3457327) (lf 13355786375) (lf 13355786375)) (node (lf 11745468587) (lf 14228676692) (lf 11745468587) (lf 11745468587)) (node (lf 1035937878814244998) (lf 123156845821996) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876131) (lf 6789077437138304417806) (lf 1876131) (lf 1876131))) (node (node (lf 5435924489) (lf 3473755) (lf 5435924489) (lf 5435924489)) (node (lf 29140480991253) (lf 8264961083723387158552) (lf 29140480991253) (lf 29140480991253)) (node (lf 100344827885064449117683724) (lf 7527136373262611120182) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 7231862349700968775702) (lf 15906726059) (lf 15906726059))) (node (node (lf 48929945346069) (lf 810733699330375708) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558553) (lf 8265042150715703230492) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426915254295) (lf 10403020812) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852433461) (lf 134156257230956) (lf 7852433461) (lf 7852433461))) (node (node (lf 1351717) (lf 918841537910636588) (lf 1351717) (lf 1351717)) (node (lf 16980123837) (lf 6641611585233067819048) (lf 16980123837) (lf 16980123837)) (node (lf 1007711) (lf 9002749773083725561864) (lf 1007711) (lf 1007711)) (node (lf 3195139) (lf 7969930297422576746566) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3162391) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 12080930868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292319) (lf 7822320299542938452008) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 8707502790911056789516) (lf 8389369941) (lf 8389369941))) (node (node (lf 110512261111941) (lf 3350935) (lf 110512261111941) (lf 110512261111941)) (node (lf 12684992677) (lf 8264843990133075312664) (lf 12684992677) (lf 12684992677)) (node (lf 57730333810761) (lf 7822284274044454305838) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564517) (lf 8560036925811680657422) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321931657363) (lf 3244399) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025317) (lf 7896161310237346398232) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448841) (lf 112163071557696) (lf 5436448841) (lf 5436448841)) (node (lf 15906480301) (lf 101166210285606) (lf 15906480301) (lf 15906480301))) (node (node (lf 119309428007061) (lf 1134992876326379548) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107875993) (lf 7527046288075924013086) (lf 101717107875993) (lf 101717107875993)) (node (lf 9076798002144061571270) (lf 16375513115) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1112522164304265398) (lf 8560181053094384680996) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 918839888039215168) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663171) (lf 7822203208151649861676) (lf 1663171) (lf 1663171)) (node (lf 6510338135) (lf 129751768203276) (lf 6510338135) (lf 6510338135))) (node (node (lf 5167620109) (lf 3227975) (lf 5167620109) (lf 5167620109)) (node (lf 11745452199) (lf 7084306412609045069848) (lf 11745452199) (lf 11745452199)) (node (lf 128107132035269) (lf 8265096203806836424750) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 129752305074196) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822230220957683957892) (lf 756694357796782104) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 7084324429206577840156) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 9298077857433082495048) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040960233) (lf 135252279214136) (lf 16040960233) (lf 16040960233))) (node (node (lf 10478164998020038606868) (lf 954849988058832926) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516139) (lf 7379517371482252951582) (lf 516139) (lf 516139)) (node (lf 5973385289) (lf 6789032397843495747592) (lf 5973385289) (lf 5973385289)) (node (lf 7852466233) (lf 9076680890955053170744) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1543577607) (lf 3375401) (lf 1543577607) (lf 1543577607)) (node (lf 101716168319113) (lf 1135017068199903304) (lf 101716168319113) (lf 101716168319113)) (node (lf 7822338331541218279556) (lf 7822284272944942678060) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1013431976714764496) (lf 7969876222341210996748) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3154370575) (lf 3490133) (lf 3154370575) (lf 3154370575)) (node (lf 105564794618024) (lf 7822203197156533583896) (lf 105564794618024) (lf 105564794618024)) (node (lf 15772246155) (lf 9298059832039456702516) (lf 15772246155) (lf 15772246155)) (node (lf 7047028777) (lf 8560262109091584475156) (lf 7047028777) (lf 7047028777))) (node (node (lf 118208171532435) (lf 1008889885857701912) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968320663) (lf 9297969746852769595420) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771093) (lf 123159664394326) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880275) (lf 129756331606096) (lf 16577880275) (lf 16577880275))) (node (node (lf 855771350710796430) (lf 1008898686447255592) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575925) (lf 116558836432926) (lf 4362575925) (lf 4362575925)) (node (lf 1008925627905638600) (lf 108860778528776) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1139544861982818492) (lf 8560181070686570725444) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 11208417415) (lf 3424565) (lf 11208417415) (lf 11208417415)) (node (lf 15772016811) (lf 15033983072) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453701) (lf 8265105209906579554348) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892515) (lf 91268994875406) (lf 1892515) (lf 1892515))) (node (node (lf 149538950184968) (lf 3440993) (lf 149538950184968) (lf 149538950184968)) (node (lf 64325255864357) (lf 105563317338136) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912724082829) (lf 109963377180726) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 9076536757075279380502) (lf 1941613) (lf 1941613))) (node (node (lf 48929945329673) (lf 900809546141335580) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825655833) (lf 8265060165114212745244) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151126) (lf 747675606019432462) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461525) (lf 6789149506826970382372) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88255274378863047984037892) (lf 1008900885470511148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12684992669) (lf 95668786282536) (lf 12684992669) (lf 12684992669)) (node (lf 1827037) (lf 7674674271766769500168) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 9002983994349209714758) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335435) (lf 3408153) (lf 1335435) (lf 1335435)) (node (lf 8486322024707362447522) (lf 1008905283517022260) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1564831) (lf 112161460944936) (lf 1564831) (lf 1564831)) (node (lf 8389369885) (lf 7969660049559096819724) (lf 8389369885) (lf 8389369885))) (node (node (lf 900812293645844612) (lf 3473729) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15906218125) (lf 6420178589958019465240) (lf 15906218125) (lf 15906218125)) (node (lf 99135164195684672269221896) (lf 7527172397661583638574) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 9002893891570336563214) (lf 15638241477) (lf 15638241477))) (node (node (lf 86321931657349) (lf 3252619) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322458773) (lf 6346391615862070296604) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027432137) (lf 9298077853035035983936) (lf 14027432137) (lf 14027432137)) (node (lf 1957999) (lf 127554489745446) (lf 1957999) (lf 1957999))) (node (node (lf 972878684850667668) (lf 783715955963707422) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288604825) (lf 7084333437505344225310) (lf 106115288604825) (lf 106115288604825)) (node (lf 9076798002144061472918) (lf 16509788278) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913337) (lf 9076843009546522525732) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 9463472261) (lf 9463472261)) (node (lf 10920940896786378440740) (lf 13087801408) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 97926681115943860034904130) (lf 7527082324569524437036) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843423) (lf 6789140486433576091660) (lf 1843423) (lf 1843423))) (node (node (lf 95118293049477) (lf 3408201) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745419407) (lf 6420241640352802766872) (lf 11745419407) (lf 11745419407)) (node (lf 128106595131529) (lf 7379517383576880857140) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 7969732111551181389844) (lf 16040927463) (lf 16040927463))) (node (node (lf 47830836387863) (lf 819744752580083736) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104703966975552176150) (lf 7895981168451274506268) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762089264516544363790356) (lf 138551887888456) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1958121) (lf 127556503011396) (lf 1958121) (lf 1958121))) (node (node (lf 846763051944411276) (lf 774711505823563816) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1007667) (lf 9297978755151535980574) (lf 1007667) (lf 1007667)) (node (lf 5973286937) (lf 6124958618387998687240) (lf 5973286937) (lf 5973286937)) (node (lf 7047159865) (lf 8560226100085774745656) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 2617368583) (lf 3375405) (lf 2617368583) (lf 2617368583)) (node (lf 15637881001) (lf 954875282128011340) (lf 15637881001) (lf 15637881001)) (node (lf 1630279) (lf 109962706092076) (lf 1630279) (lf 1630279)) (node (lf 123709823844560) (lf 8707800028486463782924) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 86871016292486) (lf 3424599) (lf 86871016292486) (lf 86871016292486)) (node (lf 12148170899) (lf 6715425574329711493144) (lf 12148170899) (lf 12148170899)) (node (lf 42336231399437) (lf 116560312827956) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241481) (lf 101165136543766) (lf 15638241481) (lf 15638241481))) (node (node (lf 6715326495144419672198) (lf 711654507528044572) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 8264961085922410414108) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8117540287063797563540) (lf 9298167936022699835476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566579) (lf 127557845188696) (lf 8389566579) (lf 8389566579))) (node (node (lf 8191210140077751713934) (lf 1135014319756378152) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 7896161313535881281566) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627905540248) (lf 129751499767816) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16510599358) (lf 7969930296323065118788) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 1677795335) (lf 3359031) (lf 1677795335) (lf 1677795335)) (node (lf 59926403964965) (lf 963886874261880899) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852103) (lf 7527082325669036064814) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990851) (lf 114358739402766) (lf 1990851) (lf 1990851))) (node (node (lf 12013707411) (lf 3195235) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 9298023787849274884120) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306155323589) (lf 112162400469046) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788191944845590604) (lf 8781623039076013375510) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10330573011789929414664) (lf 918820090991370268) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339638497305) (lf 123155772080156) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804250415315) (lf 11141341222) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513980596) (lf 8560036937906308562980) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99517145063557) (lf 810743601377476654) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564735) (lf 7084360464600666636328) (lf 1564735) (lf 1564735)) (node (lf 1827027) (lf 7969876220142187741192) (lf 1827027) (lf 1827027)) (node (lf 3383707) (lf 9003056057440805912656) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375377) (lf 9076897090125446414440) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 13087653934) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228309023) (lf 7084369471799921393704) (lf 4228309023) (lf 4228309023)) (node (lf 999920077649821850) (lf 7969930263337716285448) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 4899151881) (lf 3522871) (lf 4899151881) (lf 4899151881)) (node (lf 11068532857727317475340) (lf 1135024762163740739) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729259986953) (lf 7379517380278345973806) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 134149948997646) (lf 7852597349) (lf 7852597349))) (node (node (lf 29139004465171) (lf 3309929) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702591025331) (lf 112160387203096) (lf 134702591025331) (lf 134702591025331)) (node (lf 8117504253868195217548) (lf 138550679928886) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726093) (lf 114360215797796) (lf 15906726093) (lf 15906726093))) (node (node (lf 101715094462613) (lf 954848888547205148) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543129) (lf 7379454321087469649950) (lf 4362543129) (lf 4362543129)) (node (lf 119311441649815) (lf 13288128539) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 8707691955289546227748) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1089541) (lf 3391773) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 864791188510081078) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115624304824) (lf 8265096200508301541416) (lf 106115624304824) (lf 106115624304824)) (node (lf 14832804045) (lf 91268860657676) (lf 14832804045) (lf 14832804045))) (node (node (lf 9597722763) (lf 3195205) (lf 9597722763) (lf 9597722763)) (node (lf 61027123585063) (lf 86871619387416) (lf 61027123585063) (lf 61027123585063)) (node (lf 119311039013063) (lf 7822338317239982850094) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443547845) (lf 91269397528596) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516339626117) (lf 3441021) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 8264852999531353325596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7718215763) (lf 7896161332227578953792) (lf 7718215763) (lf 7718215763)) (node (lf 1958123) (lf 108863999754296) (lf 1958123) (lf 1958123))) (node (node (lf 1286299) (lf 864777994370547742) (lf 1286299) (lf 1286299)) (node (lf 864792845495894168) (lf 7379508364282998194206) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 48934106603545) (lf 972885282054144068) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986815033) (lf 8560262118987189125158) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 11074117765) (lf 11074117765)) (node (lf 11342766217) (lf 1135012667535679552) (lf 11342766217) (lf 11342766217)) (node (lf 117111747322053) (lf 7379517379178834346028) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 6789149493632830849036) (lf 1843297) (lf 1843297))) (node (node (lf 918828891447050372) (lf 3391821) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953444521) (lf 7895981166252251250712) (lf 12953444521) (lf 12953444521)) (node (lf 7969930299079227113608) (lf 7822284277342989189172) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 7969822183543728963604) (lf 16040911047) (lf 16040911047))) (node (node (lf 87421443301523) (lf 918823944382414872) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669491) (lf 7527055294175667142684) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771155) (lf 117661435084876) (lf 134704738771155) (lf 134704738771155)) (node (lf 130857723298000) (lf 118760544075846) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1302559) (lf 819747502097350696) (lf 1302559) (lf 1302559)) (node (lf 1548443) (lf 9298023791147809767454) (lf 1548443) (lf 1548443)) (node (lf 123709622509769) (lf 81372987424776) (lf 123709622509769) (lf 123709622509769)) (node (lf 114852565098911132447113276) (lf 9002983986652628320312) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 9597689991) (lf 9597689991)) (node (lf 3154485291) (lf 1135019264605519939) (lf 3154485291) (lf 3154485291)) (node (lf 118210990497927) (lf 7896125292435443646508) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925349) (lf 9003056020057410568204) (lf 1925349) (lf 1925349))) (node (node (lf 1006739465) (lf 3359067) (lf 1006739465) (lf 1006739465)) (node (lf 1482805) (lf 7084369463003828371480) (lf 1482805) (lf 1482805)) (node (lf 59928551661581) (lf 8265096207105371308084) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 135249997512726) (lf 7449976939) (lf 7449976939))) (node (node (lf 1253401) (lf 878296495806578716) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 8265006121918684200988) (lf 31339772813337) (lf 31339772813337)) (node (lf 1761367) (lf 1044920334828765192) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 134155988795496) (lf 8389566549) (lf 8389566549))) (node (node (lf 1368227) (lf 900814488306475052) (lf 1368227) (lf 1368227)) (node (lf 8389107741) (lf 94569274638376) (lf 8389107741) (lf 8389107741)) (node (lf 1007709) (lf 7969732104954111623176) (lf 1007709) (lf 1007709)) (node (lf 8389402689) (lf 9002983993249698086980) (lf 8389402689) (lf 8389402689))))) (node (node (node (node (lf 1335429) (lf 3490065) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 864790088998453300) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575583) (lf 105564391079976) (lf 12953575583) (lf 12953575583)) (node (lf 8389402717) (lf 6051171644292049518604) (lf 8389402717) (lf 8389402717))) (node (node (lf 110512261111943) (lf 3473723) (lf 110512261111943) (lf 110512261111943)) (node (lf 11611234445) (lf 6715317487938654404632) (lf 11611234445) (lf 11611234445)) (node (lf 57730333745221) (lf 9297978763947629002798) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 8560027918612425900046) (lf 7315693637) (lf 7315693637))) (node (node (lf 29139004465157) (lf 3244397) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447589) (lf 117657945423896) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854109071898083468) (lf 109964048269376) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 130852890460196) (lf 15906676909) (lf 15906676909))) (node (node (lf 119309428007063) (lf 1008892084880957468) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107974297) (lf 6641602572536254922782) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804653068487) (lf 14496235547) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 8560172045895129923620) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630585349) (lf 3522845) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999399) (lf 1008906378532118582) (lf 57728185999399) (lf 57728185999399)) (node (lf 680003) (lf 7379481350381815316524) (lf 680003) (lf 680003)) (node (lf 14832738461) (lf 114358605185036) (lf 14832738461) (lf 14832738461))) (node (node (lf 13624270987) (lf 3342661) (lf 13624270987) (lf 13624270987)) (node (lf 11142328842320922066958) (lf 6346436649659320827928) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119310502125705) (lf 117659421818926) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274567) (lf 114359142055956) (lf 7047274567) (lf 7047274567))) (node (node (lf 7822122132367603810436) (lf 734172511369134104) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772698647) (lf 8264898035527627112476) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929188018558074372242) (lf 9298167925027583557696) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1958063) (lf 129754720993336) (lf 1958063) (lf 1958063))) (node (node (lf 1286173) (lf 10940039198) (lf 1286173) (lf 1286173)) (node (lf 499739) (lf 8264952079822667284510) (lf 499739) (lf 499739)) (node (lf 5973401625) (lf 5460866824533992112136) (lf 5973401625) (lf 5973401625)) (node (lf 958521) (lf 8560172056890246201400) (lf 958521) (lf 958521)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 13221798021) (lf 13221798021)) (node (lf 12416524453) (lf 13423370312) (lf 12416524453) (lf 12416524453)) (node (lf 125908377247941) (lf 9297978762848117375020) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025179345) (lf 7231952416195958210572) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1171471) (lf 3391829) (lf 1171471) (lf 1171471)) (node (lf 1417385) (lf 6715398552731947221016) (lf 1417385) (lf 1417385)) (node (lf 8560262142083443753096) (lf 7822320306140008218676) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 7969876226739257507860) (lf 15503777959) (lf 15503777959))) (node (node (lf 118208171548823) (lf 13087473688) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 7527082315773431414812) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510599237781) (lf 9298167931624653324364) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577896691) (lf 135253218738246) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777399822) (lf 918826693899681832) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466539) (lf 9298059819944828796958) (lf 1466539) (lf 1466539)) (node (lf 123709622493337) (lf 91268592222216) (lf 123709622493337) (lf 123709622493337)) (node (lf 139104597409980) (lf 9076897063737167347768) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 10134610055) (lf 3506479) (lf 10134610055) (lf 10134610055)) (node (lf 11611234443) (lf 14362001475) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 138550008840236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925351) (lf 7969669057857863204878) (lf 1925351) (lf 1925351))) (node (node (lf 149534520999944) (lf 3318163) (lf 149534520999944) (lf 149534520999944)) (node (lf 64324987412517) (lf 9297978751853001097240) (lf 64324987412517) (lf 64324987412517)) (node (lf 100344827939109294114947084) (lf 105565330604086) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 7305649325995941199894) (lf 16040943819) (lf 16040943819))) (node (node (lf 31337759301641) (lf 819744752848519196) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543159) (lf 112160655638556) (lf 4362543159) (lf 4362543159)) (node (lf 65426780905495) (lf 9396248588) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329169461) (lf 135255768875116) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29140078370853) (lf 11544059948) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058221) (lf 6715398561528040243240) (lf 12685058221) (lf 12685058221)) (node (lf 778267) (lf 6789149491433807593480) (lf 778267) (lf 778267)) (node (lf 3219847) (lf 8560226107782356140102) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 3211543) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 12080144436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564855) (lf 7896107275837910876200) (lf 1564855) (lf 1564855)) (node (lf 6241820701) (lf 81373255860236) (lf 6241820701) (lf 6241820701))) (node (node (lf 110512261243017) (lf 3375425) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611185293) (lf 9297861658262689251352) (lf 11611185293) (lf 11611185293)) (node (lf 48933703852041) (lf 7896071250339426730030) (lf 48933703852041) (lf 48933703852041)) (node (lf 6778560549) (lf 7674674275065304383502) (lf 6778560549) (lf 6778560549))) (node (node (lf 117108257235091) (lf 3285391) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025301) (lf 8265096191712208519192) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223437) (lf 7822338327135587500096) (lf 6510223437) (lf 6510223437)) (node (lf 139104127590605) (lf 108862791794726) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 119309428007049) (lf 1135014318951071772) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288703145) (lf 94568603549726) (lf 106115288703145) (lf 106115288703145)) (node (lf 8191327264458147414166) (lf 16375832692) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974965) (lf 8560262117887677497380) (lf 974965) (lf 974965)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 918839882200670272) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728707) (lf 7895990184446622285868) (lf 1728707) (lf 1728707)) (node (lf 6510338079) (lf 130851279847436) (lf 6510338079) (lf 6510338079))) (node (node (lf 5167751181) (lf 3260743) (lf 5167751181) (lf 5167751181)) (node (lf 11745452175) (lf 7379454317788934766616) (lf 11745452175) (lf 11745452175)) (node (lf 114912455598217) (lf 8265105211006091182126) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798663) (lf 134150351650836) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822230220957885309060) (lf 774708756306296856) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93694038668630720082395158) (lf 7527046286976412385308) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610133) (lf 116561655005256) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040960209) (lf 108864805060676) (lf 16040960209) (lf 16040960209))) (node (node (lf 10478164998020038606860) (lf 963857187447791646) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1007679) (lf 7527091324072197799966) (lf 1007679) (lf 1007679)) (node (lf 5973385241) (lf 9002641686692668473352) (lf 5973385241) (lf 5973385241)) (node (lf 860249) (lf 7674737348549831868472) (lf 860249) (lf 860249)))) (node (node (node (lf 2617319431) (lf 3408169) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160357) (lf 1135017065582231619) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412634141899923931268) (lf 8265006130714777223212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709958095064) (lf 8560172032700990390284) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 96217938911371) (lf 3539285) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691421747) (lf 7895990173451506008088) (lf 3691421747) (lf 3691421747)) (node (lf 1053954476615417994) (lf 112162266251316) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13282128667113555558440) (lf 8707836061681529323540) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 100615985488007) (lf 1134996726496591896) (lf 100615985488007) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 7084369465202851627036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206549) (lf 138552827412566) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880243) (lf 130855843250256) (lf 16577880243) (lf 16577880243))) (node (node (lf 999886538786652302) (lf 1008913530189774888) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575917) (lf 117658348077086) (lf 4362575917) (lf 4362575917)) (node (lf 8265118743802991411352) (lf 114358336749576) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 16577847487) (lf 8707755023276515573828) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 13355901063) (lf 3473717) (lf 13355901063) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 16912769148) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964805) (lf 9298167914032467279916) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990891) (lf 101164599672846) (lf 1990891) (lf 1990891))) (node (node (lf 1204243) (lf 3473761) (lf 1204243) (lf 1204243)) (node (lf 64325255864341) (lf 7822284261949826400280) (lf 64325255864341) (lf 64325255864341)) (node (lf 112713566560397) (lf 7896107283534492270646) (lf 112713566560397) (lf 112713566560397)) (node (lf 59930564993069) (lf 7969741119849947774998) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 48932092846101) (lf 900805692213452828) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953542185) (lf 9298077833243826683932) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511405016791359471638) (lf 10403102742) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 139104664461493) (lf 7231871364596804927524) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88255274414891845003001860) (lf 1008900880973979692) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091053) (lf 7822203205952626606120) (lf 16980091053) (lf 16980091053)) (node (lf 1810643) (lf 8560117987306438590472) (lf 1810643) (lf 1810643)) (node (lf 3482023) (lf 9003056051943247773766) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597579) (lf 3424537) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 1008905279020490804) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1581121) (lf 8265060171711282511912) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 82472767504396) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379454317793297612932) (lf 3506497) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739076749) (lf 6641539518842936737816) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614661) (lf 109962840309806) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 8560262105793049591822) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (node (lf 6936804533563976614036) (lf 6715326497336932417564) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206733) (lf 116561118134336) (lf 15101206733) (lf 15101206733)) (node (lf 201218077835366) (lf 129753513033766) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 972878684850667656) (lf 810737553727979550) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 7084382990303170461848) (lf 7379481342685233922078) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1777753) (lf 747687706351681572) (lf 1777753) (lf 1777753)) (node (lf 974953) (lf 7231952430489609371686) (lf 974953) (lf 974953)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 10000343173) (lf 10000343173)) (node (lf 10920940896786378424328) (lf 954868679756505152) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 97926090784102505085681668) (lf 98967589650476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321375) (lf 7231862344203410636812) (lf 15101321375) (lf 15101321375))) (node (node (lf 112710479093893) (lf 3424585) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 6715389545532692463640) (lf 16040452263) (lf 16040452263)) (node (lf 119311039013001) (lf 100067638165556) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577798375) (lf 8560027921910960783380) (lf 16577798375) (lf 16577798375))) (node (node (lf 47832447000599) (lf 819738699561877528) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407757334) (lf 8264916049926136627228) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 8265096218100487585864) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1958097) (lf 129755526299716) (lf 1958097) (lf 1958097))) (node (node (lf 990878240020267148) (lf 878296496611885096) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 94905178124558540946620442) (lf 7527136360068471586846) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 103971162662587912732344344) (lf 6789041405042750504968) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1024123) (lf 8707800052675719594040) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764852231) (lf 3391789) (lf 4764852231) (lf 4764852231)) (node (lf 15637749897) (lf 954875276826345539) (lf 15637749897) (lf 15637749897)) (node (lf 12027664485213765386246) (lf 8265042159511796252716) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 876645) (lf 9002947933666353479692) (lf 876645) (lf 876645))) (node (node (lf 95667109314694) (lf 3473751) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308936883) (lf 7084360455804573614104) (lf 16308936883) (lf 16308936883)) (node (lf 59928820162629) (lf 117659824472116) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241449) (lf 108861718052886) (lf 15638241449) (lf 15638241449))) (node (node (lf 7895918115861830975622) (lf 756694358065217564) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 9297978754052024352796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406036) (lf 9298167937122211463254) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679221) (lf 129756868477016) (lf 7852679221) (lf 7852679221))) (node (node (lf 303139) (lf 783720904101576748) (lf 303139) (lf 303139)) (node (lf 4094074909) (lf 8265096195010743402526) (lf 4094074909) (lf 4094074909)) (node (lf 1008925627771322520) (lf 134149546344456) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 15973728446) (lf 8560226106682844512324) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 2751537159) (lf 3408183) (lf 2751537159) (lf 2751537159)) (node (lf 59927477723173) (lf 1008922871206674499) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874311) (lf 98967723868206) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990819) (lf 118756785979406) (lf 1990819) (lf 1990819))) (node (node (lf 14161191059) (lf 3309923) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 109961363914776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912724033677) (lf 8265060179407863906358) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429720636300764741676) (lf 91270471270436) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10330573028832560988180) (lf 918841536836894748) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639465) (lf 138548935098396) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748119) (lf 12349038648) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513849524) (lf 7231952429390097743908) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 125906229469349) (lf 864786796906020910) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592311) (lf 7379508369780556333096) (lf 4362592311) (lf 4362592311)) (node (lf 1827019) (lf 8560172030501967134728) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 9076897076931306881104) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p29127 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22da88bc6b70ade118a88ac9072227022c401c8ef10050d7e0c68069013d0d761ae83c906bd444601e90cea21f1a6c37150a983be42a2886c58708dd442e006800902b9245e004815e88d310cc234484f83c203e40b5832f042a05144278819922e2062884c26109860282194c07308d90c9619483c30649441e30f863b0ca9415e03c9056a20b0484315855ea207161423451018bea43fe20b87dc82cb00f404c8013018d05860b2801502c143f687e90ff1e1608cc79650ff846e08e478050fd9bb6374411a8dcca1f7371c6ef82f91b9943e60f28047040543de1c4838515bd43d607d812c8f0b187c2e686548eff1e14334877ea1e7195c25f8658a1e3188c2908658a1df0f043ef50ed9252218e48c8862a1d71da43b68d2aa1d3099c15850e78d56082a872c0a70185438e3a7877ca1c30d2c1a383d0a1bf104c1ab50dd81f6057a86dc51715e543662078426a1af02dc5ba4909912a24220fac1df00660a040fa50d581f604ca869c0a701bd434605380daa19f029c063503b835240ec30342238d9a088a32ec0df04de029c150465b8cba17d432d4893877e228c4494881923e2202866c4310d4e116c31585592015432e315900a8387069c0e150c9814e0312863c1ad034e0312862c52b0eb1430e0f4826f00490cc61988214a183005c3404fcf8d76118621584609f933f3c3d987b11f913f3e7e787bd200942fe215806508c51e7616d83d08f371e743cd8fc4a17b079c3648680a177248c40050b99092240a458c8b112421ffa85bc7671d0d234648f88d0a16b10c425d804308b142ce1ba838719d5110621484409c3700cc01d8e1aa163248445850af83be07d2856c069013542ae2148689091611023a8c7510c0d42a6179868b006e07da853c7790fa1429607d812ea14710740ec50a1829e190c0ee40cd8c8a10743ef40c98192002c066509f8a2e03c2810c4152041427632087930fb9426e0d28407027607322f2c7750ee21a020ecc1a903b113c631e909889db13b42f284f0a13310443ef508f8c72069409e81cb211715d483fc7f51069095631687d2826f1f443e9874f0d421a02098c131001a04da051c1e500821aa418a82550411028605180090141418602684548fdf006c00a864301b91fb600387ef0fd935de37784d6903f02ac27a80c688d701dc2354471923e207a235c4330b261b2c23840818d3a114a029c05500ae01640298051010239ec76f8f17057a079c8498f4908d61b347a787a71e4e09141a6821a88d7424c7a481e7211e088c79383550f4e3d3a071c68b03e9020602a805700a6014421980811aee39ac76d82bd0d9e038c23890610c8610540ec408181da015c0298051010239f478c82bd0d9e424c830908f1ea60d5479487a71eb5020603f807d0102015c029805108d61b3c83f908f2116426c84990991d01422e367908f20fe0af484590999cfe1ef473b508f83ce426283fc43320fd422e0f386cf057a3a0425482492116423a84dd0610d9e10cc071815b08e14266122834d0441422e8458220a12f105c3ed50958b0a11ba849c1e70d86092410f509185c60f42847c43309521b04237508d809a04ca845c153156d11ae028846b21163c6a235c43308d5422e02890831e3a10cc84684710d96422a846c05121063c742c9908b8f4a3c8a844c5290c0d244e4908912a10f1aac0278456915b23bc456483f924620fa842c74f0f2911ae2c384a708d5420e25490818d8241e283fc587094e11ba423c0fd07a11fce025831d02650aee3f98846856b0aec15a83d0a0fb02bc06e507b886611aa83cc43308d941ce2199072a0ef18743088c76a0d318dc6364831a0d220c283ac2230d921b343f050738d9e11b2838c6cd044141be080815ca0db03ec0ae506b8a36195280ac625202941a649688f0824704a408d8024822f045c0918024838318ac0e050678c4e1572832c6cb20c710cc2385053834e414a830c1e70d9e088a828c1a720a1204e48b8812921f2474487505f8c4618945bb487b8e9e1dea3fdc7fb10f54176311905b87e61f4a82cc923114d415e3678220a0ab243c48e88a891c323c446cc92d11b1237640788f290bf249442f47f58fea2372442c8e111f22212822c1a72089414e317905187d6070a827c8ad11de2112826c62d0a192396453892311c9030631780c0a09721d448f8828a08b18c48225049914e248c4825047835206b406e504587f2070a493c875123e249a821d0430f621ecc79550439e5a1ed47ae50419e663d843de8f66a07f02fc0e1503d83d207ac1e8502387fe408a3fbc7f7101a03c2413c899101f249441347f98ff2203a81dc10303b140e617f889910e724944395037886a10dc303503585ae0bfa819c5a50a4a14fa818c3e50c3a4042817c2db04db09b41f783d0a05b068c30e81b4a0570fc408f900a8ffb1ff446c8574a053070c0df83f10265409e20083ff190d409615883b90675408e16b833aa04306a40a681d8a03f1a9c22c48fb907a2126490884881c3038400980e291431fec45047eb8fd623ec331486d923221b2433c92d10cd407607d802483b706a40ed501b912e40664968830907323e441c50178cc6240c49088fa8183069c060901587ea070a809c7f9105940460d180b3036e403e078900d904e249440441c1834e04840e0500b834e0702804c4d10a09) (ReplayFast.packedGroup 6 0x38867108ef31dde3bb4357805f006a464c8d151c78ad634e277acef31dd61e9c77a51c58c7e075a8e1c05d03c23a947128ed901f200c405287eca3833c242b58ed8a37f156440c51bd80da41ea7cecf9d1f1a1e947c251bb80da05b28dcc41503a946de2708440a36b46cc78350439e0e410c01e91b39ce603a471251afa09246aa821c069208646bc04d51b1a3561a2401c890520b2110a8d7c18b1e0146b63578460a3571a2436b51a99f9e469e892913ea087410c034825f0139410e03490432331468e27090aa9f3b1ea47ce51999e121ef478551859e1611fc782516d9e1211f47824f9d8f7a3e7289dc63f03b544a631283f1038542d63de8f92a0eb18940df5043831a026a820c2bf207f1b2410f50298d9e11ba0b6c6c108dd05160b68144a04740dc8c24221848a08820a1c0630285407e0d39028a0230f8c808492d8d6644ea492c6b30e41247e0f390749237410c82049198862468a480c03d233123fe033919891f3065489448ef886242d219ac065066923b6032916c8f371e643cd40e383be038a0dac1a3036907260d281c8839f06940e748eb8c5e40fa3e3c7bf0f8d07e60ef81f883ef077c0fb41b7834606da0dcc1a3037106c60d181b08367068c0d9443d885210f221fc429087d1116214844491ab0d8c81141d1834a07420e6c1a50399072e0d281ca842f078410b44638856118a109c1e10425117e215845e88cb10ac23248a3891e407a443c8a3110d20ee451883a905f228c41748239146208a408c8a31021225647c88d4800f22540034805912a201245cc8ef1171232e48c88ca91832464460485b9232216a406c919101922fe48f88be90eb247c43a4859923e2162447c925111d1fc649287f0918f24944634891925a224243ec92d10f91d3648d874c8cc7240433148e991fe198a2f9c8eb0be5239e47685f29123239c2f9488f91d217ca1dfc891077d223644683be9117223c1df47f191160efa003c7f1000d457e0d3915ea34b1b1c234516f80be45ba883c5c1220d44fe032913e865310cc19450e783ca439a0fac69103e93f3e0328fcea15318f48774e1b806e386a850c1a9214135de21a8d76a0c308d4854505f88624182040c431010140560d390148a5f188482f427783d209da10fc1e7043d08760f3821c89af10d426b41bd834e06f20dfc1a7037d07160d381c484170794105420983ca0822102c1e50409081e0f282068437079c10d44558862115222dc43108b511be219846e85cb07ac1724437886e14ba101c1e50405075e0d481d683bb06a40ee41d58352075222bc43108ad114e218845286ab01d41aa49238d96248a148c1e90521424e0389092a13b105c84e50878862421a8d1c4ff08ad46860a38024a33f091c04e519d8c5604ca8cdc4a520f1466612d8098a32f01b4831501f8072407a8cac6c720f141ce257806d20e5464e8958460a2a31a8c8a8502f882640ba416c82d077e23e4448519185ce04ca8a2c06b04964512429c89510a54576117915ca31f17dc2ca434386860f428c6c067231942e685c86d6a31b0264838c00b01bd0d560f3835520e1448e89186d68443079c110821f06860ad28a2c1e72289440e3659102a31723cc467c925119d407e2148689203d46261229056a30f209c210517f885645fa8c2c7510c0e040c29744438852110a10ac1e1042945760f086b122b90a463768290a3070fcc1e8513b83c245bc154913a844701d40f383550445415e0f39056a30300ac0ba808aa2ff15ac2315057869a415a8bec0ab0c0d451636691449213201448486d6a2f7229c0455175832245d22c5c58f0b15443603b910c8a9315243034923886601dc2c9846e909f0184427491d8d8211b6219806d08d92436491890c922b247448a5109832e44228bcc68f09ce0d2a8bbc19322eb00fc04f51738aa2176a89ec69d227945c631e8658a27b154c89e4889925a22241df516f8d6611828b6c32f227d45ae0c99169807e026a8b3c4330d8212c4236516583ce415a8b1c185013d159601f80988ac315842fb8564a2c318fc32c4459886211628afc62b037d248601e809c902b1b0c12686b9897a1ae20a2c0390a6a03e42218145114a248440a515d865e08528a8c431009245428adc3170aaa1e028acc311060a0f421a5c6e70dfd0d1e1a3834b2259455e3ab83d0a2ab1cf4066515381f20512886c6c1086612b48865093857a424a88bc2a301bd0cd62158335222e44fc892d125117145462818456a29f140427b86068b17162c303509588661afc2569094a29b19043ef4291856e0a440568276a297061c1d251498ea60f4247ec92311fa198a8a3c1e704411ae634e86e28663078402b86b9066145161a78220a28710a40178442a27b10c489e50bb901e20ca453d0bb114d4506017859ca27b013489e513f83c21aec10a513d8972116289dc8b9224a084a89cc197014144de0cb913584b60282899c41d226319140ec512f80120064353855108b144b614d828f07a144ae82c88b2a253155418b8132a24f1e5436284f0a24b23bc4284583853a140c063457f8b0615fc3035123a162240a890c29b0376439288fc6770ef5167621486930a66110a2cdc59b0bfa167288ec07920e5446e2e291198a52166285ac74f0d4e1a0280fc535088522de353855121692066218901e828710ac23181431032)) (q (ReplayFast.packedGroup 6 0x480e355804f08b548060558d76a3ff09dc1e851fd851a47ee3788276a3f300bc04551f78cee199c3c051f581f60c4c09951f3849e0c5410451ef809e11622c0c4f309f615ee2c0857b0c0d210e42181f6a2471ab489144b58d3a12d448c51bf809a46fa48cc0491231095e12b869f0e4b0c4c104472385ea47ba330c7230cc21c92840c077210147c634b844089531b0425451ef8d2a07da8dbc697236d134626886f2a3db0b6c1ad48439086044a8f5c6b5042547a61ae832f1811479e31187d2895312a419444ad8d8212b437151e5852a08843328209040e0c0c14682b507a20d2410d4295852a0c3c10151e3851a0f428f0c06b01314776035809ea15b06348565123a24611828a2d1450881476e03380a71de5474601c82f303ed471e261804104b20d7a8e1c061065e08528e0c8d10be546e63548208a35f17d42cc502f84b20104035902ea3231a7c10351858bfa19528bfc03b0d2e457417988af057607da8aec5350885451682c89050dad445e34b90af209e110a817c6c30d3e451c10f8209205e081a888c6ab041142d602184b7013942ae3558206a0cb0a5c103504380d2062c04c503f8082080a7cec007117611927cac83f06d207da7c7c06b048e02627c6c83f03ed3e2e03684b101393e2603691669087204c4214f83808612f404e4f81823e0fc47bcc62f20153dde01d868b0dae241482c883f088242bc26c827922213c0e01d844303ee14c48c84ef58d6208c4109450f80ae08c48c045098a1217e42874e2190923bcc89f801b1c4110fe01c843e9de71aec0328849222e084a161c2c3207d153e8d791a28a93153c2a4408f811e39ca778c06322fd0a4e14986b78dda050a17bc86311150b8e16d831e81a70b8c86240d184ea1a02047c08f05ee3c1c0698ef1228a3c4c06884c30f423c22068c05f08e6451478986b708c222cc82c824b00d63c2c0688f090976065c78191a3066a3892778c2f71e023bc426187bb1e113bc678087b91e153bbe895916e9ddb156422d47ed8de2050e054827681a70bdc7bb808f05ee3c1425880d19e163bbc3d291451e25023e7398eff05ee034c2618f0901a20bdc78380d30962130c0478ef32382196c3258d5481a30bdc06984c31e120bdc0b384731dda3f3c45986bb085601740f080d3097a12c42618ef1031606447818ea51db2470407c80390fda03440a14ef18f763c02776c2f701a612c478240d3811e0bdc77a8ef11ef2034c77f8f091e160bdc25d84731e0e3f3c45d88531166017c21591b31e063b64776803d066a457400a8f0111f21eac7884eeda0b2470c75280392156136426f8eec9eff137c85540d39dfe017c2398fcf1176214c784819701a63c2a7bccef505ee3dde78484af1e093bc677a808f1e0e01a4778818d03163e5c3dc8f829deb1edc7854ef380d23bc619a91b29ddf3c2c3de8f00887f14d421f4eed9e1a3bae14e81649dd3105c1e84ebf8c461f321a2c34502c5390e030915c866b00f404c40f7881a109a069cf0122ba3b62047c25f011d025630f855c811f0bdc047822508e6096c04a80d31efa3e148e88f95095e0cd47cb40d384b6034c04a82f701ee096c3dc8f7481ef096c11284730d6203dc3dc8f7f1c863e6c7c04e43811e12bc7c18335a0ca3e7207bc05b04b6089423984a5097603dc7c08f83066a24b48d48f8d1f120cac36287b1210a3e2a07bc05b22ba214445c8fcf2169025612d80951d1e034e3dc8e8c812b096c11282f708e602547798ee91dd61ac40698eef1f9e42c448180f723563bb207bc4bb0f7a3bc2069c25b011e419477a409584b60bdc0478097044a11cc72180951eee3e547be8f8f0856017c7e781e1238e46a445988bb0656214c0b1821301ee03ec75f803901a61fb27bbc22520863de47bb805f0d5e3e642305043844a471c3dc8f811efe3e6e7e78f99a162240c8d54f87883a38f632281da812b390c71e82f71e16096c0478097012a08942398f991f023dd43578fcf235242c4195890302c6006c2c18f9b1f0d3e6625d8f990f7a3dea7ccc4bb011e025c04a822508e6471c3de8f931f9e46a4858832b1206058c00d85831f323e6e34286d69c87096c17b84af1c863e0c2358f9c9c873c2c3de87a708d63e6a71ec25b1e0e390c3dc80e91c79390e0748e429c430cac0b14cf582ee3c2217bce7323ba0bdc8ed8f0720860bdc8c291dd19ea38828d1c035234538860359029048e027c021803d1c4133d667a8afe9a731a4c2214cf59a7204fc09e8cf523722f2a8efc13f08c5477617b80a1237a4614821825b044a3b647828eff23a23c028edc24d0141461617b918501414766021869d08ad475e1548ba0a30b097c8c251c78d621aec7ca51b58d7e1b8a17bce73238e46f417b91b5007a410c8eb819722da3c1402f8ed91e023bfc1978fcf0d7622ec429821705521cf478751d7807a475c8cfc06b233d475e0cb8f051db23c047858eff065e08bc8d451d587d6402a8e9c40f03a9471e8de82f720863b6478491c71e09474619791a8a383470478242f79e0e0bdc8de8f0308ea3c128b6c24d00d6027217bd1bd05ee064c8b642f7a36a00f478391d1032e22dc19291850d3a11642e78ea51e023c4417b851919c1461678391bd230947468de916da2da3c1a8e7c62f037d47368958462a39715748e4c6030a0d464e123806b2081) (ReplayFast.packedGroup 6 0x185c979535f8c364d7a845d08b039948be0e7922f01e54d9e31c813d03994d960a6841506ad4d8e30e81b6a6c318bc0e147198e3209529afc0b5036d4d7620d872f0fb50cb61dc83ff065a10828e6c3ff04ce10841df832d865a0aaa473c41d03a90ef6020825123e50a7e023829f04150cfe01786890d5e0cfc04588010ffe416485884430b4a4ca219fc6af005e1a242db85af239a110a19ec33f07660cf21ddc3bd0776239a1d7c3b1075e239a9adc0fd24153bd602b8ef49e07416441f8f029ddb01347765359897a24729abc03b0d2e110a9aac06901f606140b14ea19de244948e14e9f9d421eac74f535385f207da997c6a3265d4d460329122a69f41649a4534d801241e285cd0b9042524b6032892ca15f00ec34b90aea18300648605113a3a205cc8898844a3a31a5c8e8534b821a07da9a4c68908814c9e24f9326a68b011c9a25347830a02629a2c6a5053e081a35cc6bf0d714d0e252809ca3e70a6495a48a7914e46024efc6a923e504d62ac813490871a5417c884292d325a405989dea65b1a9c996534188f6118299fc5510f0106b630281a70bf606b406480c300921412823c2bd208d4cf635a848b0456153a99dc34d04354ce62e985c908d1039600480e4a66f1a1411886d6a08f06b40d4807101c9363699b87431b1a358403390469b1b36340768d6ca66f1d0c6c68d7101d235b299ac89908414cce210889190c6227226ec4dd112148b60b8856b24594cc62529216a65b12cc99652e980964ba2997c4b309fa4cb62a88452a65719dc38d532980b2118a09ac31d02694c9e35184fd08ad4c96116817901154c8e4de80b312bd4c86337871a80a7014c0fa5195894e4652029c8451006014a8a9c567065601540b49152a63f1b0c10f531d8c024c6e1e687de93d702d44f55319827a072a853c62907e6429a98bc31504094c5605c81b68e1b1c1c3868680a6271a8c350855aa6231bbc303530f8c5602bc303530d8c22497a985d045008a4b520aac15502b20092984c5290b861572974c31d25d14c1e21884350a094c1638587050d014c0e3b987770d01405e04280f48df31be437b901682b71054321815b03b14c0633886650f014bfe822863107f2402c022845b219a1c2c3ea52fd882a05340ea52fb8c86053c0eb52f98c86053c0ec4157882a055c0ea52f78c224bca2ccc6a7237e116405f81c48517180c2ff8598850f0a2c1d68286a5eb171496f52f387c602cc0db52f19fbe382423d8feea02f405c36b52efa402181a494c61912524a4a96ac63125a94b961eb92e4a5db18c41fc87d0a5d721d495c52918c624a42974c6a904154b6631892d8a5cf04848af52b787e24ada972c26705114a361f9928ca5c71cbc96e52e18c4a1962961c793258532f61bd836f19794b7e090855ca5bb106c3ef52db8c4a40aa96cc11f25a94b5e3119170a5ab0fe480552d3820a41d232ac63b0b921952968c7690eda3502967c411258d49fe16b836901aa49fa945d28b05054b36366821ca5970fac91852c987da1f4a940c62507d6402c208863d2502109a963c3e90732109a962c07104354b0e0a9835aa583173c92752bf8b9e196a95ec87505f94aee3209098a5730f740f7837f06014ade08f81bca56b1a9410352b381fe1d5421b52b1869a01d483652af87d2109a956c62509e24aae39f9170a553222442e8284a54f1a9410252a5907221ba951c20f0555249e49382fca543147c3109170a49b187c92650cb87d6432a94fc3b905f94a7616b836905f94a6e1f58426a533104421352978d521a943ea529587da225638882548be30bfc4388879111222542f8853ea5271bec30c87c6a5230fe43e9528f87f20702946c6f50fa54a2e43a8860a5130ecc17f52878a4a16942ba52858c7619625e7c7e5179d499e1fb926683f707ec18f52838d461162940c1950cad49fe203863902821e240e8833b24fb220441a527b8b92196a93cc6a708ad49de364821ca49f18f492752758c7a1952939c63d0cad49c641788d6a4df14a42cb4339841e0ce2936c105201549ae31d85c90cad333e3b38769199d49a64368882a4cf188c932c7130fa5498e31f9020a4c31b2c234525f821206d292ec5290ab5496e095900aa4b3234429d45478a8e181a92bc62523a9495609f833aa4a70b5c444524d8c764932923d24709d5494608881b8a49f187c32b524d8b82195a925c6c30439492691f817aa48f232c41552458d9611b2921c6a90409490626b8606925324a446584eea47f203c40e523d8096080a91dc69f040948e63129050a46f081410186650012087a91ac625038548ce03b907aa463102c1c98426a13f02dc06a81cf213e48be4068836a45b015c24286bb011622c4231522b830a4372914c69f244f01041035225a37612c40a9809ea37712c48dd501d80de4072911c6bb0425460e3c0877b05b6460a910c0fd05c947ee8fd83d08fe715543f9405380a6022a90fc6b100ae3bd410a82d7080a222e158886d1115487603990d2a43701140635219883a19143ee521780e646522ced17b0b3934e629c8d38858701c4161521585ce07da280c0490a02115a909c02b09224572908c047040d483e2508458a25744ac7e751ef8d5647ba12bc04b04ad3c0e34b8f02a41b190c0ed520b8ea60b92904c04b0d520c74104520791b615c2902c04908a9))) (q (q (ReplayFast.packedGroup 6 0xb4469752cda4ee4b343ed514780d6451aa17c013018950b643e881aa85704ec19d54298e3a0ac2485c9131215509e04385bd030550963f28cb8a7eb1f946ac53dfa7be4fd2a11d42307060db4605542395da0dac55c5421810a0224581541fa7ce4fd248fc645083a247aa08d4111a19409632280cd243207640ed871d0f0e04e406790249c7b033471e871d019e0ac2381c64527d91c068c381b08cbf1c0c32f8700a83b0eb42105417829e0672a0ac70709a1501637a82888333066408f87e525aa35629dfd01901aa4dbe19985ed039d4b0e81b8136a14302d480741998fca42841c7819908261cbc9ae92dd0f1a1e442fa86011ab20fcc3e9903d14ea4c12850c7e5282e42841628361278a4f2ca0c50a1a82e0e6c16a87e5282e0e6c1f793bd06c2356438988950f9e0c548508d5f165e2d745a59405041e0384925d3bf249639d26afc3d908422264407935f1a9109c61e582a08333505c16d827103320fcc9b792c31abe03849d693f505aa1ee43dd8e811cfe1b842ea53f981c24eb46a480b51c19357e20b81a9029a03341e888e713af1c9c9ce419984e21f94a0b82db170632e463b92c307b210040598d5f20422f9406a93910c7220cc41b9019101e203444b92f3036203bc21085e3020a01ec3d187bb211604e40cc4271a82e0b6c1f793f90e261f4c3e782cf0ee61ddc13885fb0bea0fbc20b91010fbe40f4393860527ea0e144eb53f987de1f94a0b82db170632e496183d90802357c9fc8be52722406444b8421070a5052138c1a9029a4d9420a83d106b61b3413890c1043d505e68294170fca0b146ac83f3112a0dbca0dc0c91c5231b405b8d48a82f34141b793bd0fca505ca0cd41b1ab20fcc85388952831506e210936b07b22cfaa0cc899101e2df41ec93b326be4da463454178fca4fd4850c3ef035210740669219207a1c9c3958d590e261f3c3b98777214150561678c2ca8270f649af5411985a083c65c540f8bee165aa06c18f03b1502e0f59394a813139c7d551a184e20f42199c1a52032219c19988888297052c8d0540780ce0272a02cb2701aa2d2aa01c78724311fde3fb8836a80303c49ffc7f910c94ff60d0819d00d20272882c5c50a52441211fc0890daa08fa9fdc409039d0d0615583b90681342e06c8d0aa72303542049390a7ab4d940a693d5043d4fe620b81a926ca05341e888e704de01c406f53f790c620aa9fac0e1275a39da9f9c0cf11cd4eee9f892b6a1431e549dd90a0a7e3076c05393aaa773107432293ed019a1cac39383ef083a19140d481db27564ee405383ef0e1e080415053ef80ea087a810c64520414fb60ed80ad27554fae3bd8322a7d3219c41241198232049c01253e7870e0dbc57653e5888e14229f1cac927c30e1c71453df870a0e1c55c53dd8802100c5d153db82aa07629ecc38715b14f5e26993aaa7ab01c4473491f923e01c471e53d3827e05fa9e8cb1902822aaa9e7c3cf078a0c82685c0d700491d665768d0b027a2eea16fc2df0eb14e5616e802486670aac19981c88c0b1e449ca41ad8bf618140d6850aa79b39d4739822b1d01486e805921b0385034681e80d107a14f2e20183ff177546460239190a793033c71e93aca77b10049de53c78386402c02290cea78b1cbc06653c38fca348a9e0c20f1ce94efe7398e81046e08ac6dc93a11ce94ef61ff8c8ca7774304340801f01bd4ee6322841d03b64eac81e801f015a1a049dbc2df07a14ed67408e890f4a39fa9d9cb8126be35329d8c6690cca1e529d7c90f10814eb665880d517b14eae0ec81db00de037a80dd01b0841478e1f7830323c54ea6024845aa74f006c0b153a58eaa1a029d1c06711cd465e267919709894e86035821aa73f0ee41564505888e14129cec0ad04ed4e6e22385d10ac14e6618183d0a72f191420e87e0a72b1e3434053878df64e1a9c9c7e5199123ee0fb88fb04294b7e2e892dea72318e40e747318e6213429c7c89708414e3620a83d0a0cb011c832525b87e2496a9c5c1410c7207329c4c61d25e51d863b088fca70f02dc14453858562219c44b537b823e0fc40e2501787e2402a396c0b7202d1ca6394872d0d01427e204909ea3cb09048f25353a6f24dea19fc479067d4d46260916c9d431aec750533788fe4d42992c6b1266d4c3e0d3930e80a7015c99240338066014a891c47f2245153e245854e8b331a9c2cc53418d2a4d4a98cc05926814b0e20b92c2a5eb14a497a525f8c724c628dbc3df24bd143e24d850ea2bb00cc8db51178076445a3e0c03922b90d1608083448b0701242c1474d8f821d3298ac3e326294d8e1f39362a3e300ec8f8522380ca488a98bc6a9262d4e0e1f69298a28312448a04d39807234e2958c187256148ae034922aa5270f94949525b8c56496a9c0c62324e50a561278294a20710cc8815121808a44829bfc40f22753f267e487990f4e1e947e348eb834e23aa9bec3eb03810a7e352829ea6b70c349ad4eed8d4e3bb2855c04f2155479e1f691e6a453096491451d9897a4762814c0792051439e02790e6a6f71914066921920421b143ca5379881e4be294fd29f05054c5630d9314a6ef186c8c39314a6eb18fc2e78656a6e7070c98580c6a6e3185408583e703694dbe1f981250ef20c8a87fc63d21fd4db6310851f0ca54dae1eb84208b33114c3178598a6d3) (ReplayFast.packedGroup 6 0x411e7138e331b62389471b8e390d6a1a2c01681f7107e241436b87b1283d37be1829255042209b40cc82d5048a097412d824f044a42dc322841d288a07649d5801b003a058c13682e70fbe1f7439c873f0e4e1cac2c494651bde2cfc28488ef208e03b47aa87c51eb142de1368305286208440708e0d278637ba823cddb1bb21ec46ef47038c4e4222182c41103320e5c1f48211259a4f2482381a7038606f42fa8317060a42641e887390e06038473a8e871d061f14a08504788224f240cc8397259a0fa41cc826d208e06a432280cd24321c0c9d5944503b21cfc39e83d1001602642358303068a16242668c232842373e6ed8dcf04563732823ccb101c2341473a8405041e411a108d4690422496c85b826d03320b54112824f04b60974122925505ce03849d68e751d0236e473986b10d1600b40fb883f120a1b5c3db84730bbe39fa108c26d216e32c4a1882d5044a0664127825b04ba091492a82e7288e341473a8e811b7239cc108868b005a07dc41f89050dae021c69187e5163551a6322841d27e1519e00480dea16f06641cc839708224f24a3390b71b722c440428c22a16f09b40cc8399072e1044a3493c9259a0fa485b5467814e519c07050b7a4b624040b280671aa218bc73a900b28220c5c85b5469a7924fd4a238f871b7232c45888d05010a10148235447a88e434aa33c645275551967138e331b6238947178e35005a1a2c0fb8499107e24149925451a08a0fcc13682e7214e225459f8e271c6636c471286b1005a1a2c0fb883f120a1b5c3db941f88e6177c7184eaf87e6516c44a80c8967f3abc59f80b518d14fd619a803d0026030a92ac19904da0e6c16a52118b6e356a86bc631034e4a44a2886e901993abe05990d6912309b43f28c5690731e2492a46b7906a0c36238817e84ab518c908831e833309549fa92910c620fc40d387051d5e20e4448819904aa0fc49fa92ed252209b40d392d5208a0c3435b83d1082e507a9fad3f51121518e18f86a90645204640880f4a8c3145469d48919072348a144c8910511517e20a8358a8bb02dc6a750ed87ca0a2487687c6a71b0b6c9c6543f8c821c7484c483984aa0fc494c43bf90720efa9f0c0b120a54f7e05b86fb050d4ece077828310da4f7a6bec267277d095613682551afa0fcc9d9943f16ce066454a8b3f27b203245ba80b727c14f8e01f812ea7b318b4a2e53b3a7b250fc6be83f304aa429c3e787d10dea18b49d993e2a8bb1c443ea53d9a87e09b46be83f304aa1f4431680c927b150fe6be83f304aa1f3c3e885f50e7242629d9c3e30166099c9d993b9a7ee0a226bed3b9287e35f2a2ac36d08410576037815ca833099c14153f980ce026271ec4051111095613693b904aa2d9c5a5819908022a5471e87c3070e506271ed3b904aa35f65b387e517050956a1f877907e64ee4136889501924f649f183e304ce4ecc12a880f10ce22646918199080235f420b8e3d27f14f8e13680c918ae31a40cc80b527c54f661368c991872066405993d91c5150fe9dc9453287e02cca2a841d0c8a4f0c58d8d2f27e24f82a2ad3b928a609b4a18943f016651349e18b1b070e34baa26ce291cee4346868944780124392a1fc26d18ae1f9463b5431819e3e1c9d6541589be47c29efc22905554efe1f2929321da4e1a9dcc3e92531095642e882507c602cc9d982890dea09529d9c3e326d24eca2bac7890a4a16940a08574a4974efc412523fa7ee0a0a8d0c82f288d37ce350869b0e8d37be63b80b31705378e6f78de3046a37ca823cc2d17d22cbc5c687bf07ca099c8239388a1931c9ca0a508b81da36fa823c33310493abe20e903d28a109b6167826c9afb4f9c9de8420903b1e2429283078c72422a136d43127be0c1c389826c860f0fbc96a8317289909b640e93df28620fbc3e783ef060e106c13685fb0fa52076a1883ef103a1f3a6afd23f03052076a1883ef0e3220724c8c61728a9207616893df286235f418b8779103a1ddc1d382db06c20fbc3e985fb082e4ee4880903d23424f746af89910c0920761d3836118222bec5b38d29010a16dc30b810b0306371c758881d0142176425f880f02b63abc0d9943f01d239a26bed43107de1f3ca1883ef0e320b440cc93df060e0c546088c99071e33c41078b6707de346c05a90c9208e389c6be912ca1930f2c150841d18223264678820f178a035492590d100124322a2dd2d5062e4bb2a17c335007a50baa26c631208a0a743ea53df858a4ee49ef5423a84651346085459a66e3c9aa2bc61707b2515608581b4a87b08ac78a53df85a251549ef8c1115f63264a1e8bc4a8ab0b44a29c1991a45514690c80cd0c8a1b14961544f8022008c097544d86e60e24576544b87ce4d7a816c3e720594f0606a93c086ab0d549cb544988f238029d1c0692745511e49587c6a88b076403781daa8870fbc09380bd0379510604c8335007e06f28f1c03d0135411e1228c111932083410d92c500ea07545e280d5208e478c9255431a8620b449e1543f80ce036c00588fea87b035404283891cee3744a1cc06728720262a1dc067013a50e600580daa7ab4f54119822d1dfd4f566e782271b9949261f392492059371643e88249b8737143e28dc2829b05349b2835b0d9a4f52a1bc2351dfd411e8238d70a86b01c403a8e6aa8670dd457d5431a7ea)) (q (ReplayFast.packedGroup 6 0x43122a6c6611e01039600580e48a8f15342a35397a72e107449181d89fdb50247df4fa79fda3fe42438e069f433c041408f2e9f2f1a8c22943278d464ea216ec2dd064d3e1673b8f2901d238a27bacf751f0a3e5c7174b158b762c527cbc0e71bad3e1607480eb1b613df6036804101393dee41881cc9eeb39f470680ed1b713ba605b80b316452c562d485b1162937de18793989be30b6c7744de9a76221ea559cab306de2ad26f1cde91bee37c411582371bc537de6f48239045e378a6f8cde504623dd26f4cde91be2089c1198de29be33e841148df69bd33e147be822d1bd1379e7cb8de7045608dc6f84de79bce08c47bd4f979f2e382c1148fa69a4f16a42d88d26a95f19c421b54ad829e172c2cb54ab816a2cd24ffc0d513fd52a61f881a7272b40f49ca83d0a94f19c4332877aa94b16eca52484f8d6a213a19cc405067152962d88af6a7d70c8c3a7946327d5528e31a8570a74f004c9d349298df60f9449446738cfa19cc3ca54a1a84642ec9c541d18c7205040e8549f88124d9aa4ec361084d0ab613382aca93342ac95390f90a1151de31485e50fa12cfe3b68b3ea85716bc09e86b726cd4b0e87c923d03792f8e0d392c28eb32f8c3ac52c38c624b0a9e8c40728554bd62088396a5334a64a3b8ce8a5331da4a4c51fb8c564bd2889c02f2225468631581c29f870fac94c4e99a8fe3a64340456f9f863bec2b78fb6a29704041e8415d81b605725f1cbe327a10b8600d82e123f5435e8d08c0b18060d8c608411d883a069c1fc90d6817b02f408e81bc86a70d441d1410186a60402896d21907d6436420e864503b20d447c380cd034e04041e882b3059a44b48a581bca8cf002ca33548f8016002406e53a5845239d206dc01b002a036a860d037274a181a74cd0c1003e036a749ce931d1a08ac74c410182020b963ab82e490d70b5c1ef81a304ce1014158888b10d221ac2f3880f10be22040dc828305e60cea93ec40724f949461ef9250a7b707bc60852518c2e49429cfc20f06e64e7c19c52af834606945934eaf8c5e0474a474397872e4aba175c64327b509561cc811f256e4b1c1e48254820f068c08382eb037105ee0bd8eaf0391526e06a922ea8d30424a34450da4864a9c87c90e7247a1432a4cc76719cd525e92192a70f9d525671490f91e01524e16b8b3ea9230f5417f548f817e06faa46c3d507ae31029ebc5ff27ad50ae41a88812855522e13383dd0fe150ae16b8367285545ae25f916a8f8f0f843e354898016006c0995487a5aa4c2c099548588160e44213428590be1fc41778284a9071a9c3c04b3f87be2cfca115481a1764e42a3fc01d002e036aa3ec0e11cd151ee00d801501bd24464298910a8f30d9c19d54778eda3572929c40524a54f4e2d793d2a8eb0f7c08493c3236d51ce3c9911aa8a351cca288cc8a8e70dec1b48cf0a8e30b5c17e546f8956026aa36c36705f51c661fb8718a8d71bd43ad87c6a8d304345c04b3f82222cfa95ec7110f99223695e888ca80b217ca025465a09606c2a2dc0e11c191d7e3af876b0cc551461b78cc085ef0dec21042eb85e60bac17b8282820f0f7408353f390ea22324ebc3ed084d0bb61768282861b0c3441442c187fe4daa159c2c113ad041e412882b1112218c083410f876604e49f982b0820f0ee41748282800f041c0878006855f0acc1da82aea7cb14749f2543d8d3646d2a11c3df0c2e04440da541b807e04b29c5c40727154f26332877ca223013c88853c3905221d417d527d828218e419d927d03994b7634d877ca3434684660837719e146861b2836b19912cfe82582fe909b003400a80988db718741f391a126c50ade02391b884e712ac2cb426d803a003c062419984da4f0c1f982b70c62066436d841305b6069c1e882731d2e4dca330d43d1e590ade0cc93c30db6104c16d832b07e60a8c136889501922cfc6b683d1056a0adc15c8e271c1a38dc02e86b5042e213448a8660a16f0fcca2d84268db7066420d90b7279249549e19423208a0fcc136872f25ba1f6c85388950bea190459f941b0fa2176484283a70db6514aa11d42305920662a11d3c9216e4f0c1f9826d284651441d3930b252222543a18165219e3ca46e880eb1ced514e71987b71c6142de85b9452a8bb1ee4719545184da03249e18e9787e622526face511bea039c74b50d7a07a435aa19c0130012031aa18c01f0022030a9d6c3f30ef218a43ea519f807a467a286c6270a1a180c2b15255a75a49529f3c3f127cd4f0e9e18d5884230844020831ea84311cc8f8541f87d250461c58426a7cf047c12a92b696072c0c2de85b71a7d2c0e58b85b516054f0e9e193c9859606629d6d3e7286549569f38cf0a16f0664833c40d258d411e1ff842097c704fc09d8be28cef19dc33787949d5f11c441a4def8b8614a4448c44720cd0c1693e833684230c7ca318206833309b40cc821107160e3416a4211860a4954108826d03323abc16a824504ba096c127822528a10c1610883f3033209b4208945b1d5e225459f93c91ada383481e80e10c8a03349d587390e4e1cac00f93030f9d084618292550422066413682e71bde0fc492d81bd062e0c4c16a824504ba096c1128891208e1ce439f9464912337bc1f88211038618bc136889128ba31da448c3051bde0fc410881c30c5e22443f280b71a35) (ReplayFast.packedGroup 6 0x392c26f89c314f519e6008866b040e19e438d801f019610c472e89bf12c12776155917114e9265e1558a7513ba259a219c2ab14ea259c21986190c36265c4eec73923cd10ce4b382ab14ea25e44bf861d0c2e29a453091e70b9a1cdc39a84331495259e4b38a3c9387395c724822b1c7d26fe4df89c304563e442708e4493873fa42708e64937f3e942708e4c92c3004400f80cb13a2270c4b089dd137e02e413390ed0f563992725c0110cd6081c783843114f6392c14089ed09ce3e8c1158fde9c97392c1158e5a94f727444ee86fb137d259e1558a750022007c0628a7b206e1f944b34a7b8fca29ec28882ab25ae29d24b3c2ab14ea259c4bf8a690166499c4f64967855629d405a80b712cd40de4bc8e2f0ca2193c6b69036a9a3406ca6045b38b6653426e5c7c51b9554fe27084df1c6954ee05a95358216385a842d0850fb95426976855525a952ee79c94bb1ea9357ea7988ba949f1fdc0e74a078c2254f2219d509086610c479c8f4508f23d4a4f9c4871bf526ce4c8810b1abd23de32688cb11ed0aae3f4953b2a8e550451e82ab1365274e3089010855754fc335801105a2081c4e982cb05a2281c4f980d50812099c84f9535245e296c41b808910da293c155851d2a9308a47835541883a191400f9540aa8f0b4c51e55458e224a42aa1c645083a550697193aa8b2f19042cb553f8c6e26caa9ec64d11ba487a418c8310c9954eea9e8a3d252a54eaa9ec51714b554ee3f18a7aaa7310441e8549b8812526aa9bd01927f554d60e780d5140d54ce31883f925224dce44a9372aa630fdc38987cea4cb0fdc932552f880210829b9c71326e549c6a1192710a7d54b638992c8a7e74fcc17d552b8e264a42a94c3f90389548e1f49522aa4f107497c552585ae0da43c4927ca95b190ca56552385b60e2c191552194c2042c4a5551f8e7e0332a8ecf611e560bd4784551ba7aa5352a68c10b29a1546606f8f8692cf265c9338966aa17148432d49798cb61d144bc527584b20822863c62324e927a60d3951892f3542c32d851f0a42292c8639453016a02dc4bc901513d1431e32d851f0022007c86380c52a3318948ef55178c76165a906c40f2419544e31f95118c4a195aa85d5112a161d14a8984332a2e123c7a45517886610c479b5513886211dc2418f3caa23542ca88843308ee12247a25511886610c4a858f3908fa3cdaa85d5112a16097ca8955158bea402aa89cf5d2a2610c423c8f3aaa2710cc7a3551180220064239809d2a153f4e7e98485093612447ea550d88ee120c6ff5125a24a1192a85d50b2a1a121423b84311ba5543e2478e04aa1b542ca8684330862124479b550d88663752a85c43308623cec7a3847b1bb14c1e3109306aa1310cc21895091e6e11fc79e550988ea122c7a4544989265122a83d44b248f02d492355059052234429e4f3f89ca3cfaa81c76714c1477e31e9036869314e4222434386920d0a8bac06b22e915ae02a856a9dbf212485891df042915b634586d68ad700b40b78233011500d634780348ad315a476f856d1e9d15a62b585691dcd5406a808eab0a663adaa80c5370a6a3d022afc55d24f2157a895c47522565052492c6e7124953fe01d8442a9fb188ca734e218ace3882a7dc197013d4d1e0349346a9f308c402b90b8a9d3017c8d64035806a53a29aac32b0ace4d52470c8e10c9900ae02c802b02e6022aa7bc84d02651c960258724a9eb064c0504331845a0cc2a79c853042d53c60178f7e8ec324343b086fca9df0c7414f51f5809647d2859c6890926450a578d0b315d20dbc57851a7a34e42faa76c047052e433aa75c0fb0312058a8bdd17b228504d60278134a9d3139c22051f9892647e2919c5872465539e1f687d0848701ac020824301395396417944aa9c74e9c9d554e187d606f2a6fc47509be1a3c23080010881472636086e284a71a7c129829904091bfe37382810dfd158e31391c90ac542e635890b8a9bb373c11b82311dfd536e31f840f03b10ade18a82b69d43089c750516380d200fc8b1458f8b1e4982a6cc9c713920d8c4e254d780ce026a8c8c253052e464285fc6bb217d3f067838fc11d8b0be476254d59e023c541148dd083f300ec0fc54d3850237726f6c7c51bd946861f591a0a2db00fc8b654d18366237432654cf87da1f3a8c5d18b0c990bae20782eaa99b1b0423444d18e121342a65c3df036915d631c8574a8c3145ca3052df8c564b7a19fc059067d074620381d0a6eb0fac86c473184ea1cc29a0c61f26e94c3601b9340a43f0f7c98651cd8462487a437c86f239938860378e20a53f0f7494f414588520512a64cb730b422dc26fecdfd0916382aa63c3e3036d531698a8c44a9871a9c22d54c188064d9a9fdc0d527f552fe00980090185140e0248456864f140c19354b59fa637f4a5a8e0aa97b006c00680c6a977139c71754b9899210c42248680815b02b41e854b789263f729c6c1a927194eb638993ac9fa73f4c7f1847b1fe552d623c8e029fa7121c2498fd2a96718343058d16a96318c482280a726e5447e350911f0e35502e308860d0c162dc25eec5a90b622f729bbc3e326ed4cae1f993030fa90c86334932a82330fc4a0583230642079408c540983ca079c1314b1d816a2c729d4c2db2733105c1ab53218cca4c825bbc60f0c2218345bb46618792)))) (q (q (q (ReplayFast.packedGroup 6 0x3a1404d868b267a4cdc73c84a51cf5072e1b081e70f0625ac9d481ad264602cc0f381eb26ca256c0f2813902a6262431c8975063e04940c2898504c62914140899301ce072c41a87f514ba0d643c3928694bb104ca3f87411d05264e3a08ddc92eb02cc1f983e913261f944b8496b835a1e0c99180b303ca25ac52e809712ea3db40c28153031a26242d68f0905e63ac27b6c36103ce07ac9cc4a5d86c2079c0f59399035a1e0c99180b312d607940f3836104c607ac9b28a4505020bcc52e8dc703121eec6ec4a5d81da1d043a28f54948b005c0f2801d1ed91e0e1b080b1256e4b9c8228783148a28843b68a80948b02c497392b706c2079c0f59365016e005c0f2801d148a29746c68f6d9b9a039c06e8e7294bb284c3b78a5c9b1b079c0f5862f239e070c0c283c106ad291617a876714311e0e05892b70cda19fc82292e70f0619ec0f381eb03ca3c441408f6d0e3618bc8e7874303863d641e080ed06ae06146ef41ada1b206b2379c40b07d640f20d6c9ef035a291481086f2948b08940f3800f002e07ac0f290ec835b27bc7c280b3016e089405881e703ca1bcc1c7839305aa104c0d68a4501da36343a2874329ba3d941408f0a9b1b079c0f295491e3106b6112800f03d2005c0f5809d0322065c889851d20fa0f446c681aca22719b4007867f03ca25ec50992e7208a07bc3c18a5d08b65404784507d802e079428e91cf07f625ac388862d03de142c783907d23651bce05b8225001e005c04c86f32226102c21291b1010a358481e51b1816217fc8298946948b079c0f28dcf1b9a1d04a6946f3816602c41c586f3148a25c28cdc40b22e7109481e5113844a0ea2876d4d526ca026286cc22503ce003c00b81eb03ca0d849ea809926ca0894007801703ca079c9ea809d0162007486c8225001e005c0f281e727aa027400e8227046a3c742608f1901d2037473a50d99dfe08bc78584c11e0e03748d94f85844a02c40f3800f002e079400e854d29aa027426080dd1f091bce20f86f3044a079c007801703ca02646e78dcd1ac20b543a087e50826377481e828107e627e2522c3f1208a48d42fc81988de702c40f381e500f602149ea94d5071e17fc49b83f1038602dc31789468bff24bc05989368bf31fa43f18a4487970b5ca3c43c58e0a0f2c3ef85f50bfe1f4c1e286f287970f041e587d30bf21bca867c605212d430e3c78fe4a17b0d8ca4947e18e5e1f826fcd50d1bf142e6009800901894236207863f288a536c9bf81a907da479c2138291068920762d2881c86470b6c1c78322a0771efc30a888e89a33cd479587a51e5909d613a84d0a06f04e40e4501d8d3621ea7a5cf4b0fb940363c7878b0d013fee05993b925ed3fa631e84110fb93f9632087d89fbb188c32b46b788061adc0e64fa587e61f427d1c63d0c461f747a587de9f2b18949394f918c2e04449384f8d869a4e82046c093011a0092008c0a7008a00427bdc1db0782070a7a5c6c50fa61ba409b4e65806e416441f934b29fd398601b86d7236224140868f8c9cbb1a5c29a94fe9cb705a44e84e5780e641ea363c6e90d8e1a0272acf5b1d1203ac6f04e4d81de40340db4e4b8a12439c7834e49883a40ea722c6371ef619323b2c693085242bc0fb87650df11b2636482bf0686087271fcdf10f291bae3758daf8156135a008c01120390bae00882ea8233004408c4d0b80224caa667c01127292ff600894a8956b0044a3b414b8022052a558c0111a15034600880d08c0b0044302472980221ca20aac01102a9045e008811694f70044982470d80221c3253ac0112605048e008812294db00448614a69802242f22f2c0110bc904de00881368d030044340402580220092530c48d282908ce3588057046600b4530821514d20dd40454a698d163e544004a6180ae1a2c119802d1096214441f880303ee0e040454a5b853a433a525c06d233528f60209274914f229c909418f831e12cc996917309f613cc2bf49ed8aa642324f4c06322452776021845493a300b402a808a938703ec0c2803f1e0526fe342805c932f1a2c02e424d80d609348bb49838d8609348a3497f857a4cea02ec2a900ba42e24bcd48b1131253e12594fa922f00fc034818501351f569688ccf19a906ce08581b2850f07bc14346738ce62ad41bd8ab08ce70e041c38bfc85570c9ca4187d483f7003448b401f803e07ec72c84df1ca907ee27284e71fb9007e7fd8e6109c23f9200cc11f03f5004615589790022172400c801e80472344464401f8c7a19ca008c2ab0c7a25fc30f86210c4a008c008812f003e03144c18a6d129e54ec52d497f80324c6c8ef49678c7a1f624b0d0a70bb1252e11991128ce71f7c3ec84170ce51c5620b87de8cfb503486c46798c8a4262335cf231ee20aa4744450787c626421a2c34507a110d67168f0505023d2a155c2ab14e910ce20887da886311fc24c8df880330aac53a89e90031032e44a921a80330aac53a80190a3e4c1c38a8431086a1884a18850680330aac53a8967132e1cfc065897f0e7a0b4416989ed0166006430f89dc8033274400f8011018a29a44bc866b0cfa00642e9877b2a06292c36a8e668033274400f8011018a25fc00c894b2a42513c04c80851b5d032e4b382d11306265c21989670cd600640088431003e032c39e82d30596410410380b50cf2) (ReplayFast.packedGroup 6 0x5c08c893503ca3c447998d9703ce07a40f5841526ca0f440dd8eb705e628341c389388107034411281770cda079c00781e90cfe07ac00e832b071a0e5404180c3018e069c0d681f10efa3c8429b815b082a0f440dd8eb704ba096c7b38ddf0d62015c10a884b10a24164401850f1ec217e489d8e870bb214c40f945f9859217fa29bc0d10cda19fc1c681f10efa06b4007801d065605dc1c883950106031c164947f1d0e096c6ef80eb1eb2147c2fc8a7083e703ac7ac825d09fe3d9c8598f4083e3003c00e832b02ee03441c683950106030c0d383f9082e40f20d6c00f003a0cac0bb80d1071a0e5404180c30eb64bb4068838d072a003c00e832b02ee0e4404180c3018e07cc4ba838d072a14dc3ad81a7044a079419587690eda2a040d6825d082e40f40dd81f121f63a9478581690f323b641a88f1283e313640f381f105f2371c7538eb300ae021c3588a55042a111c425934f1d5506b61ca80171201020e0d69045010507ce4f0876913f1020e336867f0efa38e429b86f303e6020c12d8db08de7079c71381e51c4a0894007802105f2385c099825d04b638cc6d886b10f62015c04382151c62212c2a98f031c5514de49c876912ad06b60f38e2703ca3894112866d001e008433f812d1c2e00dc06e81f305f206b471c892f0f02044412e825b1c6636c43588057042a212c4289059100642cc2878e2b0aa238c20f9c1e71c4e0794712822504ba096c7198db10d161ac402b88fa835b079c71381e51c4a08940f982f90212043471c898504ba096c7198db10d62015c0ba8087042a38c442585511cca38aa06ec9e1126e04244b140d193de05dc0f481eb01ba14dc6b680d11392102c1e883ed07d21e0a068c177035a14dc7148d6d01ba19d4336867f03d6107c16a841301a226241f989108a6f03740d686750cda079c00781e9002e19fc0f581e5003a030c0d385371e0224d416a841301a20d645fe81bb07f2271475482f921c63cca29bc0dd035a003c00e80c30a6e272416a81a70de60fc44c4c37b13891bce209903c8a6f102c94d40dd835a05dc007801d058e030c0d386f3001e007406381e7002e07ac0f282d50826437c29b8f0127aa0cd404e936502a6147406e808e8a6f003c00e80c303ce005c0f281ef0a6e4f541138335031a1eec78d453783ce003c0f4801703ca00742a694d517fa1d1419a818d1e52196c795864b14390b1e0f381e51c4a389c1138e28835b05dc0f3800f002e079429b8e251c4e06b411582291c6636c47c58f830e8a1d047168e2b1c5e44ac71a41ad82ee14dc6b681ad0cea19b433f81eb1382104c06882c707da27243f489d5128f18f497142c793b2251c1c582c6928f05dc29b8783938a2764336867f0efa1da471c4537801e00740618935128e0fe429b878292231f944ec4537801e0074061894707e20fe40dd80c709b206b433680170cfe079419589891d4a24446e68901013a065c784877d1e224e6c29b8a810ed22862488c1e503ce3bfc336867f00fe08c478587410e7a1df47868f0f1e221a343e286b50dce085c48886fc9313003c00e80c3126a251c1f883f903de25d650687e51441251e007801d018624d40d386750cda19fc0f582d50826034249ac1a70de506b60bb800f03d207ac00e82a3035a030c0d3893508160fac1e8493585460b520d6cd6d23360b520bbc0b1035a27bc05b8177264625d482283eb0f072764163c7e5139105de1638a0502ee0b1c4f780b3016e07942ff8f870f0624d406a89ae926b02c421a825b13111e0e7c384170162079c00b802103d60d641ab8e770f26039c06a815f1ba2256c6c689aa8bff005c00e80de858f0b2416344359ce60a0474142c7835a27bc05b82c7139e272495087e913a90b1e163932307d625d218fc4170c8a07641a887dc8397035473b417793de0d840d680b103ce003c0f4802103d6079405b80b303960c7c1ac83570f06264c21a817705020f4449a851d1e0e142407684471b9a251c09784bb0bfe33d475241778162003c0f4802103d60f4449a851d1eaa142407684471bba251c09784bb0bfe3ad40bb8f5e886b0794058800f002e026c4918435132e0a046ee80ed1eaa1d144df499783ca37340768f070e8a50244cb8f0a937f50247b28997890e272a4c9cd790502364a4a3c00f004218bc80f493592f6251c1f883eb14260de451a4783835a072c3c18935001e005c04c809b0dc20b243dc8017003a037c740496b8e2241144bd4935835a072c49a80ed0e821ee46ed493586c2079c0f2896b13261d0c78c8f070e8250247a98935010e08ca4c9c7431bad25ae00780170136026437087430f723d4a3c1c0b1001e005c0f280cf01d2039c4b586f51312026c04c87830e863c1a4c4c7431ee925ae007801703ca25ac04c94d31b9925ae007801703ca25ac1408dcd1e0e026c12f84bf233125ae00780171bba3d5404d825f097e3d943de8f5e863f02dc0d683c1063e03a4073897503ce003c00b81e512d63bfc6e68f0704be026c3a1873f1e1611cc78689bf1e1d25ae140896a92eb02c49919361139d25ae0f3800f002e07943c1809b1326098a3c1c1e708e61b843c18f1f1eca3d54345805d0e7e3daa3c1c7430e723c647a989971ead0c7e20a841328fe102c0f3800f002e07947398e7505023a0c16a8a5d0e861ce4a048e811cfa)) (q (ReplayFast.packedGroup 6 0x3ae40c28ee6861712942e28e5684231aec03289c3109622cc10a9355217d0016112871f1d7200147b9931724860c6c1858f350422044e11c8de0800b00e4356868908521d9c3ae87b10ed21ecc4748f631e6a07840028f230226415c773816920e6378238fd209247a3dcc18987b31e69000e26f86e70d5a122c34484290e3e537c7bf91f1087a22cc00180391e261d8475c92091ee51c7e37388a512261c7a4c6d1931ee23cd412382351e2601041de8f6f131212ec25f8f431eb6137c3d98f73241246e418d830b1d72084401c82791efe415449b49898f7a3d8a4c2c7b71ec525ee12d89758f7a3cd24b8d0931ca925be076894b1c76004475c417582ea05c475c80111dcd13d605584f51aed25ae0d386410a52453c8fd46538b9a14843294963805e45ea2ebc6070af6193c2eb459d805e12442ce4957801a00240b149418082477237fc4e50d2207d49d786fe925f190449743578c4e0d5a49ec6451c911ade20386b68367185c0d9434980720d2249cc4852a1924de342834a926b122ca24492f82a651ca491c637213d1f8601f93468837106c3f0424d89860932125c24b22e9061e0c391f4913f11fca7441f98d2e07e2375c69b21c513e627c86ea90df1a7c51e4839880a4092142c3dd0509041e1f1810686671014199481d913e21ba3c1c405273d0d062028340865b0eac19642e183560b822fcc375107110de1ba93d2871b0f949c342a18c8a4e5a0f9c641201a1f720f5c64103d30fb420881e59e9642620bbd25b225904660f481eb2a71008600e8021208a24bc1fc863126e503161b182d7292100860628021001e07a40f5801d02320b1406181f3054205dc6b682c903ca0fcc20d83d085430a84062838d086e25c21c6c119058a00843f481f28543046416287110c5a008406281f30592416c0f2c1e5001e00740618e251ade020c15083a1058d0a864e4895f137a271c4e294d907b218441ff82d70f060b020f9c00f003a030c0f2898d033228744fa80b31c4a0b240f789d4823317e43e181e528fe046411282a103e620740bb84d90e220e347398e83086a07d49d7865e903b0464150947f071a3832150c00f003a0b3c06141198232031416a81f383d207941fb871305410316010800f03d207ac00e83ed03e64a54165947f126a0b44062817705a635b470683d1103a108c16389d51382248c4cc4935a52a0fb4318952d243524be94881189247145c3fb491b92de02cc4f140cb87be4d7a010c01d0c4600841fc9267019523eea849380886f02cc05a89e50e3228d20bbc8fb02ed0f3621b924081bb4284a0940d18b92505a010c91124ce0464007802103ca020c1e68923123604b406883a31c523aa406e80b31f4202dc4b549238c460f043e9874325ad0f3693380830c4619ec33a80210cfe007495093810c7a135c2e485cf0f2a10dc3ee83cd0c0d246e311800f03d2005c00e83f3199e1f4c30087430cb124468f3873909e107ce0d481f28fef141406a87f691f702cc4f5481d940603544d547998a4a3e423c1c1a3112e2264444880f04f6531a3bec63d26d91bce2e3865a8d6f050440e46958c5a4af20d6c5af035917fe05981b08b231f9453b458d884214de3f493bc8a1f18c4a9440d181a2282c51283791279141631b93fa86af1474282433189164512136cf530f563d620f9c40f07da40f20f8c1e7002e00840f5815f28be058a0ddd4dd1b9e3c741148f0a835b18e409e86b682ef258c05b897a8233003c00e80c30e3209b2068c0d106ce0d8c4a040d192720db4506408383ce003c00b81eb03ca00740bb80d1010606b43ad81f3082e0d5c0dd8119064a030c0c28e2901361b843d98e32837728540f981ad0eb6020c0688177001e00840f2801d05ce143c04b85370186031c31783310d2a54740dd83c103e204cc223925c8377069c0f381eb06b20d5c2ff903d0b1a164431781a70eb606ec8a793092a021da4540469583ce003c01081eb0b8604cc0f883c106b216241ab43318042005c0f980d10a1e025c198815f059217e22ffc1a707f240f22fcc017003a5462198c083035a07940f381eb06ae437c20a83308a6f389417a8e288a1f020c0d681f3001e143c856875b01a2097c48d450f8106079c0f581f3001e005c04d9365035a079486f8331a8fe0cc41c6c9af01aa2812198ce7705ea39ca0f9c08303ce07ac9cc81e501a2079c0418263035a08940bb8017065607cc7128e271c5236c434a82f5005a07dc41e88451092200c89f83311c5a38ec84a89231c6211cc02941f381a2020c0d6875b001e005c00e80c3018e046431781e503ce098c3ad82d30e821f344ba876914ed06b620b81ac83e3003c00e80c31ef2031a0d6c1ad0106034411281770cda079c00781e90cfe07ac0f2801d06560d641ab81f1018638947138d6d1c52460c29881f30aaa154470b8e2b1c361a5c8e8883d108a2124456913f088638b4239892283e705dc007801d035a07c406180831c521eec71841f183ce020c0f58359034e19b400781e9002e07ac00e8bfd07a20fe487141ad801e00740bb8e390186031c0d683f927b106b600e800f0106005c0bb8e390186046449a8f33035a07c4209947f1d0e07cc1bd89ff134907ce4cf80d513f907c600e800f002e046449a81e51e223ccc6cb81e903d60f440dd8eb705e625d20d6c01d001e) (ReplayFast.packedGroup 6 0x3dcc12584a3832a116a125c031237e3dcc125845b8f623d8a125c24b04123784018804d1b36154c82f84590cca116c24384991e9e3d6c2c0846e88b700c4026855325063dbc82f82091bc2015c35880371b362adc194831109fe13cc27d80ff1c76175c0fa8f4f107a3b7c07d8ee686533d6c04d8e54849708246f08037006200541258f4f00e601dc77383291ec60c4472a4329893605c455b4311809a154c4f6905f025e0c4427f84fb0385092e00a80570d6200b401b8031237e3dcc3438487156e242c7ad824b1d1201bc77381711dbe3d8c41e921513d9092e496873f1ee108260188191014100de0188225006e3cd41048f13046e08ac6f0824b1e4508263558724806f0894018804d047208d41178de11e263c8c4a086ab23de04941044031806e3cd4018831b8f723da20c7d2331dcd00de0188f69006e013e357875d1e9d00de3468d9b031e3c8c12284a31bc200dc789804f0d56479483280711c76077e0738e88806f1a340c78f23048a128c6f080311ed21a2c11b845b1c760c6c8208f7103be00dc25084b31e9e3d6c02c912283bf00c47b4868d048a128c6f082371d720ca424c88171eb620fc27f930d265a3dca01bc18f1e46091434684a31bc20c6c8208f7100623da411b845b1c7645447b786e70d163ae401b81df139a15b4482883f11fa4c340fb87491ee60b9c353933e863700c47b482371d721a34038807900ea3a247a78ee7090e03ac72d8f5b100212cc41f912f0635128e02184bb032e477222dc18f1e4609143468eb90fde3dcc45b8de108b6128c72d80e71dce3a24a1a897e88b700c47b48eb90652126440b8f5b107e152a194c473048a121c7a7918922ca40a48a98ee6831f00c47b48eb9109e3c4c11588b51bc2015c22d800b0012012471d818f1ee64c3441e88490426039c15180df1d11063e22d80491c76213c78980311ed208ac19488b51bc21a3475c8d9b094603b472d8f5b031e3b9a251c0311ed21a2c484445b916a3784346845b1c761fbc7b986a70aa2116425984a288b7213c78980311ed222d46f0845b0f563dca22dc0311ed21a34353855108b613fc48acf5b1217026c05248b58d1a12ec89b4329909e3c4c34683291bc2210612d88b4865311cc0188f69045608343468057090e12647a78f5b0652002c0048049232a38ec2a5883d1092084c15180df0cd5152e3468eb9261a07d47b9932f1edd0ca63468d9b264e3dbc1948279050238ec48c84ff0cca4814a19881f0a9615ec2374329a64e3dbc0188f6904563ae401b820d01c620f44208849121e084c39f8f710cd624dc19484d90cca115a45ac4732271213e02789df1ee61fbe01887618f563da23aec6b10d5a3c8c7b880790d670914820468d9ec600c42cdc7b71ed1074e88e8f22815b037c0e980ac8b0f1ec47b94329893e0ca225ac7b91e6905a688e8f4e806305a401885831bc24d648ec88150e7a22dc7a784d90cd63dc47b981790dce1f14346892512161bf2052c0eb1d1100c60b48e891d723d8c2c18de126b2010c25e825f0e7a3d3c7b8842b00be1acc2c384b526a238ec791809d006202940f080691dce15a407c8f9c8b0f3a249ac8f4f097a1cf47b88f5b08fa45bc45a89150b0e03a471d45879ee245448cf8f6f0cd624922c1c1691d1201ec0738e3b096a39520b6c7451ca905a60b6806700e23784791816902eb0c2c789416d82da3c4c0ba830b1bc1128e0768f5a8617464471d80ed02e505d60278259097a501a0b6c16d21263c8a0b6c16d02e71d147ad416984fe3784114802d0d3a002403780731dce3d3c9168f63097244f489784591d723dcc298816901f2210a0b6c09b1ed209fc6f0822902ea097479a817308e6120424b8f4f1ec605b490b913d0b0e159c7b88eb9109e3b9a0b9c09b1ed209fc6f0817504ba3cd40b98229005a015c04588010ffe20fc85887231ee60c2c75c91bf094613de7e78f4e8617026c7b4817504ba3cd413f8de1005a015c11481730116200441f82f303ee1a440bcc7411edd05ce0bc81731ec644f475c417581363da413f8de104520c2c27b84a31e9e05d42b390bf1176214c91180ed054614068698e3a82eb026c7b4827f1bc208a401684f709463d3c25c8f63245a3b9c18585831d7203ec02b8d9b0a021ffc076808b1c76059c0ba912121ba058c20a903c8a03026c7b4827f1bc213dc2518f4f061614022c1c09b1ed209fc6f082291ec6015c8c087ff0a0342c47e744f781363da413f8de104520c2c01680570d3a366c4e580ed1c760124053850108b2115c01284f70a5a181c3f7816d1e9e3bcc3ff883d011605d47b1913d0aa23ae418dd30d1ee50c2e34e8481092e3d3c2568f6284ff019c12f8f8281370c2c71d804904fe3784033809b08e6125404e8f6304b622dc37f8f348137019c024822b0d621a2c36b8905120620fc42491db1e9e129404e809b04b63cd483091c3063509fe1858e3b014e160c7b7822b0d16033c6cc8d9d005a126499294f9120a240c151883f1092038c0fb827f04fa473499b921d1e9d0c2e18580ed1bc10c2e033804306161d7425d8f630b3623fc4ba459b9ec608ac28880970f7a3cd40c5859b0ad2196c3258c2a8ebb010c04e871f84b63cd43de8f63116e1bfe3d98f728617010c033822b266212947b8809d01361bfc12d8f6f1e6a4a0c18589888637))) (q (q (ReplayFast.packedGroup 6 0x8a40ba405380563cd40188f2300523d0c7b1830b1e2609743a28f5b0e7a3dc402984ad1e9e44ac0bc405380623c8c35a822900523d0c34b802f03c210a434c869b1ede3dcc53084df0dce229445488af0fd6243c15d86fd0ec607da015c0311e46015c0148f43005e08b402d802b10a2200c45c805301163d8c0b78ee7221a13da015c0311e4608b402b80291e8600bc01588a5115e42c4402805301163d8c0b3816f026a3b9c8868f4f1c4242fa015c09b1e2600a47a1802f00563d3c0528ee7221a01dc7b1908322823d6c7b980ad0d1e3dbc129831d1d7210fc8c884e11c7502b60148f4308821f0426f84e11d723dbca778e3a814b026c78980311e4608b40148f4323861ad47b887351ede00d48c88e3a8057026c78980311e4608b402b80291e8600bc6cd88ed244644fc77382a30656029445d880500a600ac0458f631d72059c02580fb0fe63dcc34991430a6204cc1848319015a04d60188f23045a015c39e812e815b01bc056815c814b00c47e78f22813700c4791822d00ae00a47a1802f0d2e016c4a58eb9013620043ff9059107e42c485781f70e460ba417880a51eb604d425484f6826b09e40148f4323e213649ab90b1109200c4791869703c210a46cc8d9d1d1204bc39b8f6f006a09f437b8e3b2866420c7a786bb244642fc3f582a50a4a224c3a6412f9e463dc433591ea814b00a47a191f109b203b45308e3b1ede011452d80a4813700c4791805700523d0c02d894b1d7208b41b0802f00f6014c2b5808b1ec63b9c0b380fb221a3d3c3a28f5b1caa25bc00781f11e06159c45990be80b700a47a18037891a05ca018c249006100ae23d802a80631d144b880311c76424c744874501d23d6a018c06b006e424c018403789822482018ce89007a01ac7ad80370062459c7a740319dce016c0148f431b3640bc78986970d86451c195806b00623ae422e8475025e3d8c261894f0136027a097c5690289026e0188eb90d86067404d84c3221e3dca01bc03d00523d0c6cd902f1e261a5c361914700d600c475c92251e9e11d419a818d1ec600dc3e0409b80523d0c23a8d39006f2294858916f0067464c7b840318062159c0198de1049a46ec7b187e10ad100ce3a2812f006d00c601987e11b3640bc7898ee722da11cc26084b11eb63d3c0318030806f424c744403180523d0c22f88b320b250540bc40298052378401b8f69006220547914031806200dc7b4913d1ec600a46f084bd026a3d3c10680650d76026c8b18ee70ad209fc39e866b014206442328f3511760cbca79409b806e3da4014805f84be378201bc0291bc200c40b687e1006e017c7914037826a00a46f0803709763d8c2b48ee7030e22ec429816d02d23c4c2398f4f006208ac72191a70f623cd41958f7303220c5c1d2405f826a3d3c04d8e8900be05a478980291bc200dc25b8f5b0d1600c40268f8f232606447b8898d2245026e0b48f13026a3d3c0148de1006e12dc7ad816d0d1600c4026806701363c8c04c87e1232606447738f71131a27a20c3c16d0052378401b84bb1ec611cc09a8f4f0d5e00c477887e11dcd05b6014871f1bc105a601b80291bc200c40b48f730ab23bb4974831d2412030404b813082d300dc0148de10976116a09ac0291bc24d6425280371ed100a601485831ed104be0758f5a8067424c0b64029806200dc0198eed1ee600a4259845a806700cc014cf5b00523c8c0758e8900e205a2019c03708e600c425984ff09fa3d8c71d8f6f025e3c4c11b803302ce05c41198ee6825f13ec27f80370966112422380291e4601ec018804d02d2077c00a8075033e407c0974029806e11cc01886b1046200a410488010ffe20fc8588241088e04d4259849f09fe13f47b18f4f1c763dbc77881f51dce061c7894135806e090422480290062245409a8f12848300dc0188eed1ee61ec47b185530966480c7ad890b1e25082602b8231006e11cc03d803104123c4c016808b02ce0ca42598f6302e23b9c125823381f6013422384ff09f6407c8524209805200c43558135849e1c92014c03708e600c479a82331e2604d40148e3b052e4ba437f413580621ffc4248e430f663b9c7b980fb1dda4ba40608134805300a423980ed00a63d6c2598f6283bf09043924169806201346cd8169047208dc79a91e51e2505a601b81691ee20afc3598f350f7a3d8c2598f5b01d63a24076850082d305a47a786af00f600dc23986d1006201346cd82091ec613343de8f35048a479478983111c76077c77381711de222c44e841df83ce00c402680fb25620d3410d8ab103bd0c461048f63006213fc125ceed0b0d082602c80370062154c2598f5b224603b43428e3b064e3dba0b4c0370942261207fc225208100de01891bf1ee61ecc01891bf1ee600dc78991ef0aa6116a01bcf3502d200dc1228f22806f3cd401891bf1ee6116c0b4825b1bc2015c3588209006e00c40268d9b032a154c82f92831ede0ca418884ff09e613ec07f80fb1c76175c77381f500663d3c76f883c841305a40188d9b04b6378424d848709323d8c7a78f5b032a154c188905f01fe13cc27d85d682d308246f0824b1e46128c24381688947092c79181e7006e00c48df8f73009a128c2a5855320be11649418c150cca199c2ef86210ece1db460d8d0b17fd152e01891bf08b63dca125c031237e) (ReplayFast.packedGroup 6 0x137c44f80e9116638ec82c829721f20d241898eb88007089401880291e8600ac7b480051e2608dc6f08985232612bc25f8f711e9e000c7ad40058062017c11280291e8600ac7b486891b3601648208f710dce47940238e3b006a139c45288a9115622b4858890f10260d2c37e8279000a022c7a7405f80563da479a898d02250166112802b1ed200a47a18d9b00260024038806b00f23a246f08f4f04723cd414a8059052e0a3471d86c9014a00d202cc2950406081c18186650cce0ad410e827706850156352829923e608140058009061e0c0c11082b50cde09dc1a1821a806f00a47a1802b1ed21a2402a94ed14b647e478980451cc23ae2018c0291e8600c46f0809f1ee6017c82c809b1ede00d471d803700563da41128239046e3cd415b8f12806f00a47a1805f20b2026c7b780351c7601647a7803700c200ac7b480311bc200bc9a484d90d121b5c48188490e7e1ee479a80ad00aa091416782c9025e038ea1990d2813f00ac3b0409b8e8600da030c02b01c63da201bc02b1ed200a47a180311bc200bc02f90592692136441f8f5b09c23dfc71d8f6f00c21ee43d58f351ee6026c78990af006e09e43e487cb013d038e35881d2813f39549e380c881370c5414f406180563da4112806080b300ac7b480291e8600c46f0805f20b242cc29886af01363c8c118833f1ec646ac35780591206241c8588803265247e42b381670bb5026e0158f69096a00c46f0805900563da40148f43005e017c82c93490d12091404f8f7101c63d6c89184e11efe026a071c2450e8602b6288802b1ed200a47a180311bc200bc02f90592692136441f8f6f09b600d471d87ab1ee60adc7898237215e09e449480c92522306a04fc245006237841618e8901d61cfc7ad409b9c763dbc030c237268a3c4a02fc0311bc200ac7b48d9b109622cc0308225047208c411b8f351e463c4c88e8f4f01163dc407f805f0026002493b829523fa0d0a045cd9b22de3a2415e807120e2479202ac05700aa3c8c8c48ee680c324140148f4300563da43dc8f35009e46aa02fc02b1ed20a8c15f8ef51e45013e015804f1ed100de82c883f23e24d5c85784d90a6209e488f403180563da44c2802b1ed212d40188f23048e44e2018c0311e2600ac7b48037045e3cd40518f73226e116a02dc3bd1e2500de0188f13006e3d3c029c2511ef900de0148f4300563da43588f9a806300ac7b48985006200dc89c8f34806f00ac18d403180563da40188f4f006e212c12d897b1e6a3d8c721818e806f00ac7b4822b00523d0c01d883f01c61a240fb905926ae4d2435881e100f610a401b8f6f1efe1be427387650a4e0b64408874c806f00ac7b4822b0d6200a47a186890e721d0c7b88f5b267a017471d8f771d1100c603280291e8600ac7b491ad04561ac47cc402b8056378402f80371d72014c0c880a100623c8c0308f130056378401b8eb900a6064402d805f00523d0c26084b11eb63d3c7e788b3225641647b791f122ba13647758e3a80a700dc75c80611e26016c0158de100623c8c0148f431e6a089c0458f6300a612c47a78ea104223b9a029c0611e2600c47918f35044e00dc75c805b00be00ac6f0916300a5022e0308f1300623c8c79a82270056378401b8eb9007e016c02f84c306be014e8f48ee6806f00c479180611e26016c02f802b1bc200a47a180371e6a089c8e8917f107a3d8c85884c300a613da01bc0311e460184789805b005637840148f43006e3d8c72e88a52162022c25884f68117016c0308f1300523d0c01b8f631cba22a448788ad0a6a041401b8f6300623c8c0308f1300523d0c34b805b03c210a43a2873d0e823d6c7b88f6f0cb6192c35a84df0dce34fc47486fd0ac206643a487c325b9018602d805f005637840148f430d3e01047c48f4f00c23d8c261808b1d72026c0cb80a3013e1b8c7b980670d7a34e474480a59dde3dc204dc02b1bc201847b191c71dce130c914805b00be00c47918f3506ba0cbc60482d1070a33aa045c02b1bc201847b184c300be53d2030c02b1bc2017c7c48f4f0082016c0188f2300523d0c030825701463ae47b98d39114a42c485f90430ad101863dd8f3480b7017c0158de100523d0c239805b1ec611dc48e8f4e80bf00ac02f405b88e6016c789869f00c247247a7406180623c8c01b8f350056378402d8f13238e3b9c1978061245209e4020847300523d0c23a86bb1eb61ceca038f710cd6085c425890d23220ef471d91791edd016e01b8f3508e600a47a180531e9e11d40b9405380523d0c01d80311e46089c0158de100da1b048869177221e3b9c75c8f7302d603e429c8842806f00ac8848de0805700a47a180370e7a014c0158f3500623c8c02b80291e861d047b7805b0116095c336869b1e263dcc11485332282167488b88a502e20a044248ee71c760044097408b9ee21d047b786e700523d0c34780311e461ad4029802b1e6a015c01781e1085236646ce805b04ae3c4c114808b1ee614cc8a0859d222e2294457817110921fac15d8213042a1d2c0fb82a7291621fc1e5408b80623c8c0158f3500b6095c78982291ee21d047b786e700523d0c34786b500ae0784214808b0e921fac3a288a514c23d6a045c31704ba4b743c085310aae258c0b392c90751016e0188f2300a600a47a187411ede1a3c75c8057114e)) (q (ReplayFast.packedGroup 6 0xeac2fc4247885201744c38931132a0e1c20e813507a60fcc4b6876d021a07a446b88a10ff64a2421042418fca08ca11cc1df11b615ca119c5210466196a103c61d085210bc10342338a4208cc11c8973085210bc2cf85c70b9a174c5208a3f1286185c085853d11ae208c417843726e226445138a4707a6083211cc1f10a4208cc02e89a6846718f40f88429085e10ac4888fe90f0e08cc8b887850cb6182431289870b3e171c4ae898b29b604e42bb88d9132a1d9c466853a846708cc7f487870c7a07c48b887850cb618842cf85c7047204e489989b5135a08d4a7288d6847310bc2158239046a297c53e857711b6203ca254239885e10ac46688d711b220bc2bb944b14c508d630e8429085e1d9c29d42339fd21e1c488863d03e210a4217842b1376536c8b887850cb604e43048a830b3e171c2e98a8712b215dc08588db119e14f2103c767040e4dc2116c429085a504c30d9246842318e40d2842f085a169c81d821084270694217842d0c7216bc447821191b607ca104c62120d502b626980ac83e307c4a854207a4b220a20f8c1a50b3e171c2e685d30412254c4a886390d6e24fc0f889590c2a081a0f8c639034a10bc21582130ae2236c0f88617042224c2109c78721fd08262e685c70b3e10a42178213119e082431c81f311c620eca60822d0466244411a89730c2e042c29e42358c7207cc471883b07f204d41fe9366846708b42e385cd0426233c104859f0c7207cc471883b2982244451f422d8b8e173410988cf0412167c31c82210c1208cc5418619045a297a119c609034a10bc216903b0c26299c116c51b22e1088631c81f311c620ec0d281df076e4d9a104c59f085210bc53e8209150e087e3b386150a75082610486130c2e298caa2898a842717342e3859f1066236c10f85e103e629f430a861704262a1a10fc5cd0b8e087c31c8a6e843f236c419859f034a07cc53e8207150e082446b882f12222904a2b8213a136262c516821187f2083620b81348413167c214842f0a7a041408592d51315081e214842f085a1efc3b381f5a4b217ca0f9c42f085604f42b941f1885a10bc81d89590c46233c214853b0eb61db47d2893a830702141be818283d70fa43ce41e98a82178c2a141e78d96292a0f2c5bb15e907868db8dc50795077e216842f111d023622385d10c4e048496f8061239614b429580a30176023436c84ce80530dbc1ba836915bd007600e802883a718a40b4418f8f860b9c3b481878efe3cca0bcc0b704ce50041c6417587f252c2007c41107da18b400741738332334a0b7c3f5038505b60328d5f1f9d003e00781e482d7003c0f44169801e07aa0aac00f03e5004600780108297003c867408d801e02320a2c00f0d8d04de007900c826b003c7d1412f801e0baa091c00f2971046600790c0822f003c55a4113801e2f8a07fc00f029503ee007860481f3003c39440c3801e0552056c00f022d02960078a7a8147003c386409f801e29d204dc00f0245022e00788ee8107003c2f24079801e04da035c00f0d010096007802480c745243e8406186ae180c448405f8a92176a02ec63f25c1016e312865480b3035470640558c3e176a027c741252100e60f78300805f10d47064029aa7e38aa013c37726ed00868ce81bc803b52eca9f8f3e802f187c329400f805e0b4416580210cf619d433681e7001e19fc00e80171d32013c0418029018600e4013891b278225a2013cd6d004e108c16340398106079c4cd899d12b600e44d04029805200ba027c2d105a60b2c4ec89c1133226f413383e501aa1efc04189c7066620949c4802912bd00e6059820f1c4d005e00b801d278a546201bc3ef1be100d631f8947275500c628f8658805f00842c88a388057449c7f44029834e0fac08c4027a2e60b1a002d0ab00961582001c02b1ed212d40158f6900523d0c00184931bc2123c4208f62800700ac7b484b5005600c40148005004e13247ad8f431bc200bc0018f69009e00d4482890720b2200c9a494f1234613647b78e3b006e395201ac02b0052013c7a1800323563da2013c02b1ed200146f080291e86009c7a780030d5e1a2436b8903216200d2013c031094e009a01ac6af263100cea8a81d8804f3d8c015859a800b000c0148f4300563da434480351ede00147ad84df00661b5c198854f120a240c0138039007638ec82c88491d723c4c14b843d25d2094481f8f730fc20c4c2998ee71e6a3d8c72181931f1e3c8a019c02b1ed21ac435680331e4500d601a87391ee100d60148f43077a3c4c01d8003006200ac7b486890d5a451436b84d9120a240c82c883f2162244c8578279000a3d6c2a78e3b007a3ddca1980c71d1200748b7805d1e9e3c8c25786cf048e451c7c78f63043e104c3d887c105463dcc75c87210d4206444e186e50d021d4c1ad4005806200ac02a8f688007000c7b78005006a378202ac4bf130900160028f23044a00ac7b48d9b047208dc79a80551e2500d60018f6f000a3c8c018822500563da40148f4300d600d478982351e6a261425784bf032e3d3c7ad89011c76457407488a51d1242c415e91ad1f1a018c773403580060ef47b7400580563da4118822b00b63782001c225006200a47a1802b1ed21a240018f23046208ac1178de11e263cd44c280410146065c25784bf11fe3dcc7a78f5b1d12) (ReplayFast.packedGroup 6 0x283c0e6c7bf085210bc21686150ede07d20bbc429085e10b4305827e826b253409a8139027a44cc4d84135844204d40e681f3049626c408e81f3039a26c40bb87e31505092e09a822103e607341254257865a0cea125c24b0c6a4c2c94892ed07f210a4aa290cd1b0a360411c87430c923ce2125c7e90c6a10a421589a7148e1efc30782391b0e36046c784a104ad07ce0e6898703e61fa44b941f392ba19140b587e3132905ae314816a839b10ac21786350ae6238c411883b034a092c0e683b704721824306860f03e625cc4be9295132907ce0e683fd147647541f58105293a05fa0e1c09b22bd04d609a8981038607cc14ac7e30441093620e864527e25382110c03114e507ce4dd80311512182c214842f085648643c394a311b6237c47188cf10da221c29e853b020a04343ad8a2303e61fa45234211841e0cf20f9c0cd0e3a48643c3841d072e548c9e289db14621e0c50441c3823a26c209ac031085e10b40d2824b0c7204f40f9821111c61fd441d81cd076e17cc3058613131e290c5448a6507d62252011c429085e10b40114031854e070c2988031026a0a8411092810bb508864c0824d052a0a9431c81c30c2e068c1538429085e10ac4888fe90f0e15c40ef88db0f7e233c11089590a7a4b3c0888a22854b16940e14295838604d415289a90b4a0a52152c1c30b4626c414ac2a7038610aca6d81390c2e10a42178fe90f0e15dc46d88cf0a7a042c088894d259e285a129ca79252a2962126c03114dd08d62e78f948387070c51d823514d6187c018863d12223fa43c386590cae167c2e7824d04a606944a9893112b218e430e87bf03bd094e30f863d0cb2195c2cf85cf049a24440188a790f7e29bc4c0861d042509367f48787122200c41298a87137609344ac42538a2200c4129898b0c3a4a841528a6284a725347f487871362093609a842f0856536c09c857711be2304526851104a5077e217842b03bd08d60188135046a4a042ed8f94846b3e543129171043f193c31291d52472069c27884f50a91081e205941e83d3102ca0840238c2613ac011853c80630a9c15085c90b82167c2148031056e081c11a8a5f1292094c45e88cf043e299c15a852f29fa25f48ea875b020a07a211ac207056e0a9c15085c90b82167c214842d046a254412988bd118e09344c39239016213ac27686190dea479c541424d885210b405a861b09d508d615b82a70542167c214842f049a184c14a88d30a7a041492b82bb046a0ad215dc21f13290a5610382b7054e0a842e4859f085210b446088cb04a613ac05880b5247224c2103c2b700620a9c15085c90b82167c09a8429085a29244a28a510c26093452b8207043e25dc46982952471093630982a70542167c214842f085a479ca7e86f50eb6093215bc135149a00c428a8a588063188431d8030856b185c15382a10b92167c214842f0a7a14ec085875b29fa256210fc429085e087a153c1c314750a860e18135054228cc9c08a47254228dc7ca86190a2a2604152c429085a541a150c65b05331cfc2784295919602c42754239885e10ac11c41c3a542070c52c420d841a073212bcf87242e0a82119c1412716083683f85728387070c7ca8135041908b6234926105290836526822d1301070e11987c30c7a4b8c2cf81c3041a173c11683d90c3604d4214842f14a2095c500935f080220a49bb88d10f5e14ea106c1c3046618f4971820d026a176c853861b026a08b44a28a011422100412041c383862602119c1c3046604d43f2822d14ad077e0ef9206845b145411642958e56259a129c4290856021c24e41c3841a13641298625034e18f409a9171052a070c395873b08d20a642a9854525de457a14cc42908563f643d58fd4838718940d3863d12ce1f7c1e084172016070c33b8daf0a910a560d385550a8e457c805920121dd094e09a820d0bb64b6c12387e514f1091e3129171034e18f49769291208a4c0435087050e6e13e408c8966841b136409a85c90b8208344a285150fca08b44ac828d126108362e085c90b3e04d414a820d045a091c28a8a50841b04d44bb87e50a2a08341299267016e259214ac59f0b8213642e4828d052a0a6409a842908560e1c15280870a2a1274461882325a6509a152c7e514ad0a662e485c1051a18940d3863b026a10a4215920505324804303857b0afa3f6c3cb8fd8853318940d3863b25c610a421580cd12ce16142be8fd90c0e10a421584f901c23f5c74d87c513760354504429589b217242e0828d0c4a069c31d81350efe0fc42cc8295053202ac900896710f60a7e33384d6853310a421586070af61d442be8fdb0ef61a6c3cf8fd4852b170426c85c9051a44a43bf428d8c4a069c31d92ed25221a84382813712ce1cac052809f0ea213e426b94890a1d09fe8e0853c84af04d452b926713cd094e0438429085603d424e88bf1015093627480230a75092e31c81f320fe5302120c3d906f2461c8db420d841a2652119c7e513290836541824712b104d6290813483e3113498441358cb609042cf85cd0ba608340f8842f046625644a88933083a04d41f9893b04931db47c84233846629ac123c429085e185c085950528ad083612085d30b9a171c2cf823303e210bc215824712ba26dc49989bb070e0fe4106813513460ff409f87890aee238c45088870842))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c3af40078046001a15ac0230cc5092e58782b51a420af4950824a857b2dec12589471a8e0af405a83e70c3a2f5c15882d31842021472642bd816a0b44064840f29b613c47f480350e7e05dc11193a71c5e38b4713832b06a214548d483891c51007600e94ba8577099c1c642b7a01e4d8a15ac24b041a3482158c0d5195d0aae26286cb232d0a9e902905f20e90a9630e91b68543507415842958802099c9c2936a8497092c6aa428b85ae0ce213fc77f1ec1094e28b8d46849b4edc71f424b8fc6355a11ccc6b184207bc66f42218a2e193210fc13b1c89084e20e81a907da19e49a982b322ae486203ad2c5043601d48e9420da4ae48e431281a70c7a13c47f491711f2a13d410f92b30c0d07ce7ee90f10bb503fea2192b7014e03fa0efd3d12135077631f840f07da423433e8fdc83af188428f916083a73e1c322841d03520b4484c9375225a4f141599159049900161019243000905de3658176826b190409a41458c8214a431487cd0fa61dd409ac3c1078e055498887de811b1a9c2294023844209fc125813503ba10bc2158411028a191490c816b0f0e1b14046872702aa01ac3a78a6f2946236c407824b0f860774011953113e24c54129408d83ba08840eb9379011905164d881dd082209fc09a81450e4e05520a2ca6f044218dc2d481f303a61e1c3cf8a2904fe092c0ee84110fba17d496486e929ce180411085a90c6e0fb409a80230c22068c0a28213047204e4106806314d2077c1ae420d83ba0f3c1ad81df872625320a2c24b03ba4b2411085a904fe04d421583b7028a1d4c0ef813906b60e4c09e894c83bf088431b842f085608320a2c6e900d6051435e8daa83a7088431b85a9004618440d1842f0856074c0ef94a3076e0ec446d88e3101e20ec0db80e9039d09fe0ee843304fe092c1f690990bea01e436587870c6604d420881550046088430881a3085629bc2d48d8b03bd074e11085a903a509fe1e2824a826b07743328667026a092c0f3c3ed022d04d611081e70496199c33281dd07da08cc08b809f14d604d450b424b852a29e2119c70b299d07c631480830f99077611087e91475074e01182210c2210bc21588e1294505de831846b00e6239a09ac023085e0922095c6290fa21f341e187170e1203ec0a590c501f102ae39383c481371e4c20d403182120e0481a40238062008c09a809b14fe16dc2d28955150a19040558a890ece04ac52184110f6e4264963873d0efe3d9a095c135006205dc055c02301561e8400140ab806204d4011809b14fe16dc4aa898f25aa045498590450b4a2a1431881d307f216d452981a7085210ac3c582ab1e6e119c2c580ab0049026e09a8031131e008c04d8a850b5e25549be8a4302ee00c409a898f0046026c54285af03b9026e0188135131e026c9be8a43025605de3f28a88825700c409a898f251e026e84e8031026a05dc4dc81a5004625542de8a530c82263c0d3862b0a52181c2cf8a2f080e04ec1ba809b07d605a42088a890f7e07c4082812b143e0b5c3b483e105fe21c443e8889079609943c383d105161654233906e83e304d401890cb131d026e09a8031131e290c04d87e525aa2a2204dc031026a25540bb89b9145e0dd409d80230b7a294c320898f034e18ac29486070b3e10a4215812b074607c404d84671e4d07c6320801309aa41b488c8ef9089604da0bbc1350062008c4aa85bd14a619044c781a70c5614a430381f102b2002c057817683e3190485141dda51e25520e9c031026a0662061c6430186077209ac13500461f8c2d885a90fd226544c3898b03a625ca09ac023026a079e2d88a6a817f02ec05f8024826b008c3f18233026a4a3c2d48a86826b08cc2cf813523f611340f3815102920094294862b034e190430380ab25cd04d611985b923f64414353812114ae143c09a850283cf47ec0908641223649bc0f3819a82b318ac0ac80c3013607c2119c5bb12b216a40fa8952811b16ec04641d78b5216c453e41778c8614a431581a703ae3dec8be80c2811b16c44a840239302008c0188295011a2a2454280310c6205a4521864107f210a421788952a5607d4971817713ee4bb484e8a7f07ae1d6c517853b06de235c450858c811b0a5453c808d0fd226043188169147507d694892ed0e0a020c0e6c72b218504d64b581210a1d02365378023930208840468a59026a023431a81cd085210bc215842d0a2e183496a81050242047c82280b109d6008c46288c91196286c46c8875075e0eeca5192ed0eb61e8c17f41cd806229cc3f18031085210bc5338a890a2e18d430681cd020a0484541918b0a7907360188a890c1a18d428b8429085a073432688f3118e13ac05b89fb07ea06f20e6c0311512183431a8517085210b405888f709d505de018817714fe184c53241778c16183452f408d826a5514110863502ee073453c81a5085a10bc30787bf111e23cc9be87e70c9a144428c808d146507360bb81f5039a26ea0fac17726fa08840e687e7134d073675781f525cd05de110817714f218bc0e689b51d5e1f9c51f905103eb02ec07f9132839b088453c86351f023abc214842b142e07343b78d811b1e361c6ca86a7241d05de110817714f107ce217842b046505de0d286350c5e1efc307823902823e043df87e703e60fac91891d5145604140bb41f3947e) (ReplayFast.packedGroup 6 0x4c5405c93b88a971f8c55645498fc62ef22a3c7e3168115163f18b128a871f8c5af45418fc6341a29dc7e3188514e60d1882d25e514ce0d192f307c620b2297c5171246146c232452d8c6205a2295c75b299d149e16f8c3c8a3716ec2d88ac48a3302dc58e4437886e2b4a289cbab164a487c5534503816a02dc5994501816a02dc59c44fd96924c54619439b8b7616e42d88b00806b107401a403187be00c200cc39b003105b635d816c83d7102c0f544fb86960ae227bc0670669117e20e8838885f0f5c40e442d87c63fea209c6110c99044e1fc8112881b4eb45a742df81560fcc105809f0bee1f3c38580a5026e0b7a0f2c7e903ca117a10fd31518a5082e1f9809f0fa1079610f820b21b6345427a909d0a262f0468781e519de426c09d8375106a11c40bf84131a3e429c2e1840c8827042c0868b63198a10b4976420b883a04740558155213a1c2c0a2804b1a3e2d8c1058cee843f1fa4217841319222b445ce860d213a3214203821e885f1fa42178413079e13ec1fe442fa13a10bc2048af509fa33b42dd813b09ee391227ec42f09f713ec57a421f8b76087a27dc5bb0c1a42742048e45027633ba217c413177e2bd484e8bb3080a18342dd8375015610bc97692912a561a845c8806b026e099c27a87731fca19345d283a30e6e23c416b83dd1b463694444442f8b76183459084f50c9a54f44798ba5101e10bc98a8b9089ef1844a5981f516c113d631b8bc089e70aa478c44eda98a2d5a209c7e90826117a275c7e318b1104e20e80ab213a48640aa878f0e1607c4a52804b0825082e1758cc480970fcc3bb87ce808f082c02580470a1d04ce09980a90a1d13a67968f291e62516478a44db9f92400219fc2e5067d131639384c489ab1f8c55d44c588220552261c40b21210d2e168834a897f1f4c3e786292601078620281e085eb0bd476244b98eda2f8225ac6110b6512ce28c8c128963010c01f855c895b01a4036926e8953145c66b40c380360034a3d80c2845f1534254822f286d12a678582271e39129e02194c2894b42042ca412fa8ce103c32181a903b204bc057857e894706ac42344a1a172478a24fc0d5154d119631b88310a09036e06d80e5026510de84d8c8a86970d2c38c849c86970d2c217849c87fb1f8c68e43cf8fc62f1a035c0ab026e01ac3958fe4869710d43f4834d093a54c4932862923ee4c042fb871325220fdc323909d079e106c07084651cfa148c2e5843706960ff4419880f0b62345c66380cb16c90f3e84e9219123e3e1c09b808b0d521a6c32e82cf2a3e4e8c03983a11bc60ebc60694ad079d12763f4845e88cb00a41d18e7688bf1f8c692445b8f6e3a8a226c7e3193511263f18cca8883249c3e3443f8936123c6fd443da88a197221bc0e11cfe106e20d8bc0886b1904971442faa6210b605581cd013d01de294859500ee4462215c51716dd0d763c9835c8137190404d44298c22182c5b2441b81aa324a1e7c15b079d104e2068589226510361d180291e550f3e01483a31e510f2e37780af09ad00a61e7802907950ff62828c92879f00a41c3837b15b90f2e573838119750f1e8758ccb0ece331a1e2c375180d0ede1db91fa877717dc8d743b7a4f244121d7d2f1126a27cc7e8438da22246e42ad435f801604cc287414982a205221adc5bb0b622c321abc06d28dd0d3628b8d14869716c45e143498a2e2f4219cc37306710cde107833682930524012434188ce131a08ac149022a067219fca6d07a100661fa8018867b491488c42b985a207ca056c20d03e602b4031d2ed0c624b24350937d20561e043a792d507da48c49ad9051034e0a4c2068063057210ca149c2932a7102b6056820d0c62069c0f983ed20a24b5416592952a5a54cc0ba92c925da02a438592e9067a102ca429091084e05948ad874121c20d0c0dd93b5171603545fc433d841a18c40f992d525da4144a9980a9034e0fb49ad9538866303ec9ae432f802a00240994329807e53da07ec01b01fa47fa189cb1524222c620f9c31325420834189926703e60b0c064894706520c5a196c6230e7e1d0c85487d2865308341898623255603320f9c313041a07cc193d2db063b4a3c12341f3841a0c4c1fc863d25221c1497681a703e61ce43a187d9218e044c98085470aaa13e428741f3841a4bb43bc820d062618f40f9431b86f20424380431986f64da459f880f07664cd2189c3131aa90c5e07082e91c190c56693864c86271fa469040ad823a0832030d3e506ae0184a5f80ac862316c463842ed90be0f54200826705da522a187c08506fa0602184d0f51d510bae16b8369167d051e0708e868067051c08a8032841b08346ab41b787be06da106c2eb128e0832125c0430341083617592a104960c3c10681af05a2038417480c905863832125c2eb061e08340d7824b081e0b449a092c701920b0c184877f1c710836175830f041a2dea187c7e51a410c2e0708e9c86131da43b38ce4817b0fd405e4303817e414a178c63717ad0bae3f18d54855f083c15783410e3a1e1c21942e985622f5a163d0bb25ed0b0e16180b7016a2cf2161cc6701662dca150c4b90e8d095e12b81c90f0e20dc80c896710da225c38e82a084af100c1b6813b039220dc41a901910da220444b82568497092c6ab42b7816a0ada125c7e504950af607d92188047)) (q (ReplayFast.packedGroup 6 0x258426182db03f63b8a2b4c5ab0c6a2094407901911e653041a6864c8aaf1fa45b045278c220ff42d58551027e149c2aac7e9198515463f48cec861b0c3475841fba20207ec1a880fb214a518a13bc7e904ed13163f48bbe87fb1fa468c435f803e08ce3f483fc82d7030c00f8551243205dc1ad86790e5619140b583ed0c8e17642dd824d04662dba126c24d243108ce33c872b0c8a05ac90c80ab0f860d7c3c680fb02620c3405284c504663b4476b8ecf0d361aa476a82d11d7a11e406491f11c3a22a4140890f0cbd15461ad801f0186191c18b93830b560d845b7855112c20e2c0b084fd1dc515462d5861117a204f40d98cd683cb49a40f2435b803e0d6a2a4c37d0365149e1b381b3836646da28dc5e30ff913f609f813d176d137605480c6898702ac10582e18cca0b82099c63107f215c409944378156033490c872b00971e3407d80a500950d7e1f9938d0cf20e2c90c86f10f2203ec04f804b0d4a4f3a086c30d169e04345b8430d8212042c66c42e18e56052a15cd42d0a350aa60598c4884ef149c5b0422186f20f54210401f8fd2007a0f3c3d72a5d07861e58f8683670424186401f818606cc00f81e7023a48643c380cd0e561c9c9e2860d04ee1e5411083f31a42324c5b18cc503c233ba13bc5bb0f1a03ec05281f1009634845b18cc51a3e1494124421f843e2d8a0f3c1b3093a007e066872b2432030c00f81e707da09363ca8221819a1c9c9e29219083a06a43a787572a6209dc1e841e7803e079c0e980cd0e561c9c9e29219083a06a4061822107d20934168827784ee4e742b442218b5618d428b8582803f079c2d581d301864864066872b0e4e1914323878d01f608840b580a5098a176416880c92a3e007a110c0cd24321e3439593c50352030c11083e90aba38fa110c1e70b5618d428b81d30b05079e0e986450186191c15c820d019205ac28b82c3162a17642a841b38c1a030c32381e703e618d42d58221069a0aa432682e125c617d49ae80ab06621e442b8870b07f207c40d942e182c2144c771896100510aa606181e703e616ac31a860d069a193447890190aae2f02110c49d03cf0aa416582210c6202ac32380c3062e16ac07081e705c225842a9820b02c22ee4395813f08663bf473786cd23ae3bda170c1e70442030c18b813305a616ac30686350a2e193447a847109b9079e11080c3062e1834170855303cd0b86306813303cf145c1af4133a5221c2c055952b07d6069c208814b0e560b840f380a5098609dc005813285530b2c2a780c305520c5a1afc5ab0c6a19344789019086d0aa62d586350c1a145c32688f120321552110c64701860c5c2d582d101920aa49c182cb044225841c58e3102c23b8c09e8518844316ac31a860d09fa0882154c2d10192030c18b841106be0fa41cb82cb084e145c070838b02c24b342a48e1f1dc239ac76d85030e7e0aa47724549827e04f42a4435f81860c5c3068517059615fa18bc0ad0572032416182cb062d045e0a5872b05c2045c05290910fda0d7c13b45878fc6323a014c02907463b72289c13f027a2eca0f0c13f03c106ce47988cf101e23c45b181b31a3d13f6479880f11e2406427e949f0a2516161f692e30bea15c22c1c53f140e16063f18ce28aff16ac31a864d11e223cc80c880f0b5618d429f8513140e4d9c2048c7e8afb083c77f457b841e391a2b9cba516421e645e1457181560cc438587d28ad70fbc9c64569a74e239a2aec645083a4fb22acc5251929155e20d925e8aab4e4421644dd971213745dc4437a72210da2a9d2ed0eee4a440d383e91be21bb439c814a868b191420e944522663e1c0d483ed0cf24e0c1598344866f101419b453daa6202ac90c80cd0d8a027a1d8d5312a5a02ac04f85f50e5642620d9c1a30a4a26440d9810b076114be362824c86e30ee417d433786e20cda26ec13f0a350ec629e83b109b9149e8db8cc28a3702141b8818089df18a4989814480730e041ee8038898b1a8c35394ce818710d406144b58ce60df487b4101882219040ec920d03520fb484c87dd05661e3c1e882df02010ab616b85ef1c790796202820f0559030e0f280c30c82104484e87dd21321e3c25a8c890fc632ac39382df02d6044c63e8ca705d62d1a25ac4b503ca05a4318864108221f743c7878b21321c9c26280a504660d2c064808b0e7e007225ac0c3085b1f8c65940c383ca030c304860d0c1e05a46a540c383ca0d2c3208411213a1f7484c878f01860d6c0b4816b0c6210b40b48631098a0b7c119875b16de4bcc4148cfd19ae2c1c43a8030885b42746248b3718ca0bac293435b8fc6352a061c1e5069610b40b486310192030c0b486310c8205ac84c84110fba1e3c84e84c505be08cc098875b06b62a442dd80b704ce2d6c5bc8b5106ea10141ee82d7021a35a42f8435ba62a20a41ad8875096a2bac58682eb15c512d625a8d0100623372061c641213210443ee909d018512d628b80b5021612d40d985eb0bd220ac41488cb11a213ba061c64102d60d2c28d852f02d218c42fd83ed0a2e1e3c2088727098a0b7c1198501172e030c90583d1273a239c2c48551aa3e3962216c1e5069614ac491842d0a7e074c2a7c7e317b514fe3f18b7e885b099c28b9315085a20ac37d880d16261cb41698c248a571f8c63744ef89de14fc37a852a8a9b) (ReplayFast.packedGroup 6 0x52d45808aa50d6e2ba2275c3e30a9907a61e783e903d208cc069800f079e13ac2b38161027a038406a8e6a8b13038406a8e6e89d704cc2a743cf8fd20f3c119800f154612ce3f18afd214e008c57b86b715cd0f3e25981fa846713ec11992cf0b1208cc069800f041a4a541e781fb0b7a13aa2e5c16b161116f64918ac68b13162411984d9259e030a2c4c5bd0b1208cc069834b0732012c7e185c18a7e18dc9fd8833101e4bdc29545bd8b1208cc06980c3252a0d2c32090990b771c742dcc4090c6e4fec06a883710da43a429545898466003c5e892950a9d13ae00f8aa8879f07ec58442338fd234843f483cf0966034c119834b0096248c2754233809608ca1e7c00f00960f3a2b1c267254512ce74b849c879f1fa41e7444d8b622d92069cc7f01a64b3c22642b1986e094c15889d2889b003c2b184b3089a429c3f48c97192a1adc0118c848ac7012c22644b38fd22e72069c4b301a62b343f18c8302674a5409944b381a61fa463c40d3801e12cc069453d888e4f94a358562896712cc54e87e315b6429c011804b15aa2b3c35b8ad6896704cc94a842c81a7034c74b844d8fd21132069c7e901a5112646e92f681a72b4400f8c90815f19c49e4400f815e003c3f482d11989003e00780af0fd233141098580801f02bc57180d30c8a02bc3f4816b198a003c2c043978fc62d52069c0af0fd244b408e8448815f02bc20e92c701a614f424e40d3815e107496380d3093902be05785ba83d71f8c61240af8c8a3e1c20e93ab015e44cc0d4855d03d64e9c0618703123e0fa49db9467019a486421383970d8a11ac2c485b91bee1c9ca8f915502460e6c6f384b31ea116ee126849c8b7323fc7c345b387f60aca2d3d315158d034e1f980ab01a5168e2d0864c8b3b100ca6842b38352107406692191f0e0acc89942418c3a09022cdc2d7080a4fca2ccc3dd0c3602e41dc94748b2b100c293459186fe3a322c6cf07254e392a2bac2311d150c1616b820f271605041824355887e15d215fc2bf06a90ace159914a89131ce4066443f891210fc26244898912125424b8dfe8b0738247d384831c0115d66fe8e0685ff0bfc5cc451b97320bfc5d7427b82ce09ea096c00902590ce616b83388a1718a4932424d80460fcc066804b0e56093219cc7f110fe0ce2228cdf3029507c60559219019a1b140f8408381560b84041417f821205fc22881b289a7300c16b8c0a8427084c7c3431f863e0e8a228c51b10350bb63b681112846412c95c427b8b5e0c4a095c3ff07ae108413d889881f30bb409587090e2e1dc407c814a84f7068c08482d704f50bfe0f78b8c85db1cc409581f10eea1ccc0a540258a12142c22884d300490a1640794c70362179c176427b90e6203c0da81b105f60bfc2f3828104f60a122b4d2a521d1130e31c8d54882b0dec2b441ad870e06b21d5c3792072088216fc3ab24f9011e1fc8631252e011a16cc57520fe074215ac0ab26ba4b8c2fa8078829b07bc60540fb882a0532035c0ab00d5034e02581cc80d703ec0358155026e1dc43304083815607c4041870b01a602920e6c1a91f0e107490c80cd273a14ba025c1cd05bd008e05584c322021e440254007800e0ad401182d905f9149e1ec852684231e241b981410aea221410844efa0324dba07dc5c50a5213ba069c0fb01a515fe29285a5049115a61c28c028aaf13c47f4873f0aad04be9bf863b0596188c09745578b12196a2a9c49f15a50ff65458141151d0d7e3bf8e5e80bf251c02f435b8c2640ca105c20b05a2082c588894706b62c1a097c12f1fb90d6e1fe92ad12220d6c06484f108222c4c1698739259a0d7c71386fb062e2af21fed2ad12220d6c06484f10c7a3fa484e87270e7e03ec32d86590c3e176c36e8e3315222c4c9b1882f12562b0c3d5929284172bd4588820b24ce1f94589436b86d610821e5c0fb21fd082e588894704150cb6a4794d684172c441058af30fca0cb4585420b95ea1f941054333954e0ccc575420b84160cb457e420b84160cb456d420b87fa0334395872700be2b0c1e58b130c46082a1e5c40115222b8c1bd937680bf033490c841d035218f4312805d2a2614849f891331f0e06fc2c483cb00bd0ff61fe832d15950ff620083fd065a2a5c2a9937703e60dbc84e8aee865b0cb496b4553955a2a5ca40941287fb154c1fe81f316260a360fa828c87fb4e4480c889703ce0ff408b8b128aa70f5c2008aad022e4a4405b8aa10dea0dbc99992e48a4f508c1bb9186817302e491f931489fb10041b182d712f2079a262cfdf1ff212447044437a96a3f4c6fc43fd95d60dbc57a435f819238d41adc0b7016a2a3218bcabf041e2aba0fdc16b003e030c323813306b6047408b816107fa16ac27e81fb12c23b8a13bc6b71a2d07ee00f816b06b6045c08e80c302660ff427e81610051045e948870b2a5618c405583f9034e105c2618571022d04ce0b5801f018610440e9831706b604cc85b8bd119fa549466b41338aa604ca0b5c16b003e030c2ab81fb04ee0c3620e8645278a538c899427786be030c0f985ab003e191c0b084fd1dc6258429341fb818605ac00f855703e616ac323835f015607ec0669219278a3e1c21b872b0f1a51eca3380a5025a07c42ec830c83f705ac061801f0aae191c1af80ab03e616ac30884c5027a15a413b83f3214e))) (q (q (ReplayFast.packedGroup 6 0x5a410fc52d015a01e4a928aea82d318dc9fd8833101e0b9c05c82ab02664a540b4821f07f90aae1a585fa82d318dc9fd883710da20cc407840901aa02e494a821f049210ac1558169257601ac304871d08ca43a42a542ab85861fda124c611036e032c97b9423058601ac632421f843e54945ad421f8c6e4fec419880f0c2206dca9282a880f302ac1f6863125da4a449be93010e7201e421941458172044c0998647213a020c2c280e1028a2c542a985d91cfd051605c8113213a0bc4041929507263f0c168940b028a2f740f0c51903be06dc59241df901e23cc1a4864c828b02e494a808307263f0ca0582d10b0a42740a28b490562020c0f0851703be15fc61a41dfa5ee203c47981de83c315fc6534145828a0b0c12987f6828b4fec80c88f11066203ca0581450856077e2d4864c828b0f7c9af82c728463192089c0b9059602e4089814505a2153c84e820d0a7e14ac163842c828b02e41658144832b16a41e7414581720b4c05c854f022605140ca820d257616ec21641958a7e078416387e317d60c14627411381720b2c05c83eb032a044ca42909d041a0bc42a7842d27f620d4238821f0a89044e05c82d30172104408986410fba1e1c0ca80c325761c740a280e105ce0e94966873f0e7a52642a786370b72161c0ef83690aa63a4c26a4113832a051405c82d3041a02e420892cd022609249c585050b0d092641a854d08e2087e2d5813d061e07aa089c113174106560a280b901c20fac20882e71f864df41ce839325864b340ca92bb0e7a153c10f80d50859087e9e681ea832b0b9c3bf80e1041a0bc42a7819503c354942c34195834a4fec20480d5106635cc7438e7305f20bbc734948b032a0c4473f414585a202e208cc5a908c9044e0898bb90b560b5c09f8b8905720cda089c0e10aa62ab454c8aa115360f841078d750c0902e6173849d0fd202e408c81f3019a4864362878b014a051408e8f8709f64f14a3390e5019e02ac20e81e1069a044c10f82ab13a6113210fc4290c9a17a468f824916c5046606692190ace087c04185bd2762046210fc11d0ace0af42d38567069a087a15ec567278a486420e864501560fdca988713097e0af47c386a90879087e21483f3062a044e479880f043d02e605c909d0fd212740418d2705e20b8417381130e5e17e415a814b07f21444214864d11e6203c27a85a2822702e484e87e9093a020c69382f103e6044c21484510ae632542bf8b448ae74fec2328833069a203c38c8c5309eb4bdc5b1445185ce15cc3b68bc2822702e484e87e9093a020c69381f32a8a54ac1a694b30c96044c5ce40b981721fa422881f3086a324a224d28f2601044e31a8bbf172216a428b860d07ba099c05b83cf0c9a2c844799405252102e615187e9083613d424e845103e613ec0899545112a1c441e08145229a02e438e93fb081220cc41b880f10da43a42d1411388a213ec0f987e9093a182c1a6806b2966044c23282ab12461122089c2e7022602e2228c7e905ce11445e041e18d2a022c9eb904c82331b1432281a9015618a40f08118897f54c4389874f097e1e52089c64101564bb4948930102261ce47f2465585c202ac31883f9252201e439c90968ca70f541bb842085170d94145464b88ca324a324c3d506ee54ba319c3d5208d185e87c923d037d02e65d98b2105d62f0a013c02703de0ed405c4613a786532a305c0c30c1518061ee86008c1f0b5c13381ef041e0d946cf888c8c172be400f8d188b472cd4a118c5489db10a431a8b2116ca13b42d1460583de099c3df840505ae0d9495487c511190c161b283048a9b54942a646038fc62ec2182c4090609114667795251989052e20b80ab0fbe11440a585f50e161f320bbc177243113b647888f32032203c9c584ec8c031dbc37d84408bf710441f6952d0e2654c42fa84bf2109053e0a7819a8bf30fdc38984bf056910363068b77081a502a11fc1ef047d009631380248be7100c21040b987c602e21a2c21306890a36aa2828c8267059c0994563880a158a21fc59f087d0e6e1cd8b02898718dc26142e18cde0b822f8c0d3190107a617381e884670b9c119401f89b2007a0b5c16702d503f60d580fc848f23ec12345ef8c22183459b45eb8c5e49b22f3c2cb01a517961bf81ef253d175e1ee81ef0bad0dc61b88282847f0dfc11f45d786ca51c22e5c6110c1a2c8a276c4ed19d9087e10f8d148b7b1c440f840618ba201822d8c7e316610c661ec83188b4f10748998645035218b49e2869527ae408a1f9c6351a410b1e1639390862316a418840f787e60e6407b45898e864a422a5c5b11675146628c8ee9172912ce0249278893f063489944498b62345a155c5b118a90aa605a82a883f70b9c0f4844903f60aac24f854b05961fa4259454b81862c3a24fc1fb0fd20b2c55144499d2e127421bc2e7059607a21fec0c30b96169c54942f18c6a0bc21e7c44908250e2ea5a84371fa624e4a87433389023fca18bd3e306490aae17393c503d308cc069800f079e07a420883e90ace4bd407082ab05a2109c1c58161259a127c7358d731cea0ff418b826725ee0f8c199882485570aac853854485570aac01185448557159c58a86470bb20584155854b0b1205042a6c7e315dd0aae97a8567252a02ac976929125fe027c39584330d7e1b2c3a182ab0142) (ReplayFast.packedGroup 6 0x8446014019801e1f0c298841700321f949658cc880330fd408f82db071e0c8c00c93eb06b2529c9f791ec82d702ac0078cc10d6e2eba069c00f178a034c678414d801e00cc0cc8147801e54ac67440ab801e0662019c0ab006a00ca0a0d1c503b204ce1e093c6806700cc053c00f196100ce01987e5014d00ce00780ab05ce40848998f8703a6191420e8cf10272033ca28840505ae1e2419d888310da486406680330e3a43a462b40a7815600d400780a70156047465c40a58ea20292053c133015600d68998f871f2a00d40c480a720e904ce0558133001e10041739021023a44cc7c38645083a343409c80cf0f122354441886d0fba0334019871d21d231da099c0ab001e04740e98d2e81ef06941f087bf05ae0efc0e840ab81561f9409992ad01ed04ce07b823501561f0c17383c70efe038420d8e86823303540a340f7813e003c17380ab05a24df43e1929901ee2e8c5ef8b990c2a099c9df8bd30c5e414c8ea80b1020a40cc46988d710c61fec2f282d3171903de007937d05ce02ac3e1877f25320b4496580f7001e32d493f8d0881ef02e41f582e701c20b4c9618e9105b2030e00780c28173003c06a8cb0815702ac65980f7001e02ac65c800f1746549432a8c8c815702ac05c83d506f62f6c089c40120364e4205cc0b901ef0b9c12340b9801e02ac20083d5017203dc5f240b98156003c089952b2a8a2e645e992ed252202dc3ad86f525ca2184468800f251e4b5405c8bde822710041ea80f7a722406444b82f68187053462640ab8156030c1f59295246203da061c00f0156030c9508d2e81875514055c0ab07d648c406180f7801e4df49568be51972357468680d381aa0b62061c0ab07d648c40d392ed2522411496a935b052502ae00782e7015634bc5e38c9b1a3a03547ca85cf0ba643ac695877f1a260a9c21d830a817304141ad40ab85ce091c04fc00f1a4501e60428de480970e04a13401f996603545ed400f8fd2003c025801f1781012e00f80b901ee02ac025834b24ca54c4389871903e617d430492e301a601e404f872b0fb21afc3a38511023101e60f08140809703dc00f80791d2e012c3f4834c8097012c07b807926ba10d401181fb214e3a5c3c392d9003e07cc08985a901861fa46224113803e07cc2d48637038e007c1e787e909d901e600f804b086a07cc97185f526ba1e1c07b80b902d612a403c83f90ae216a40618cbe80f304cc0b5804b017212a400f843503e601e4089416b8266007c025843503e61cbc07b80b92a8a044c97b882520324e2c0b58511029632fa0b5c0f72a8a044c099801f009610d403c81f28227007c05c816a809703dc00f80b901a6065474b90a70096008c11981e90226047c28780b103be1fda089c01f0226077e28b85510fd209da089d40b0a0a40644788637022619341638310832b02e406985051066203c07b801f0266248c97b81412a8a05ae3f48b4c8283007c05c85548267007c05c87e9187503de00f849c80f318dc0ca401f8172003c07b81df02d64a542968079015a045c0998a9f003e2ea2099d295095204cc5758ae1080e050430685a91c89077e967843682d702e42c040f78172087c94a816b01ee07ec57140f7801e087c94a80b90472012c85392f500460ec407b823301a6077c1298b9683bf502c1788249164a4bcc5ee81de84930b1c21581128473003c05c823904920b445c74249847202e42f3821f252a02e425482490b5213ec61f42498a0a4064478863708ca104c20685ee8473003c05c8bab043e4a5405c84a904720924069843519bd092606a892313a62d3a11cc637043e4a5405c84a9032a2d4210fc23905a207ec1248239001e07ec05c821f072d094e28280d5106e20d4436888117ce312c0a082ae8473003c05c823920ce0b4406985c10a9d08e605c839704720b44124c0b90a7508e605c800f043f180c97b8825203214142f3400f81724f14007416d827605b20f5d4ab18a107961b1863283c3145c08c41c584ce48fa0dbd0f9247a07120c1c2d7028902f61339252806706a41fa9445017a00cc19f4169905211c40c140c3880e0504061415fa01e06da0a2c2670a71043e034815e81870c1c2f18e448173030c05c82e7021e0fb416882b2821f02e416880b905a6030c9e2842d021e030c066871d24321e1c05c81d3028a030c066871d24321e1c8998f870272033c0b441458a8e16c40a2854282d314ac059886b0a81043e06193c5085a02e406181d30a7e14ac308909d041a030c81080cd0e3a4bdc2a281eb104a16ac433810e828b0794145410f8212099c1ef837d03de152408786128227502c23285a12992248c59d40c38172044c099929505ce05a40f080c300f205a40a28b248187030c55441458172051408981691772078409982eb154e2f5c0358bd483c305a417380b902260514155813303c201e455341e1a52a172c31a85a903c105a617380b902260514099821f022605140b480b902664a54154823901860b2c56b4239855205a411c8b7b086a2d2211cc2a902d20b9c05c82ab01724a54124880f11e620a443a83df0c2208e421a806b19160bac65642398c6e4a5417382530c9a1eb4681929d05a608e2154c16901720aa4a9282cb16850aa617380b905564a5430886372a4a16a415481b7101e23cc326851719f905a617380b90266)) (q (ReplayFast.packedGroup 6 0x4a54a4b80c91c4903ee9188393078603ea030c2d706fe146c0f782b907c618743b485d70882034c43b86f5057a216c030823f04a508660849465043114fea8d931f21f9140e7548dd1109a506a0a9c0b1016e414c15e41438a0602cc5a340a5881203542b49390808b4a5405288fb0089029696a929507d618c43e88eed014a1f4c3828047034e4c2c82294bd028605941d288f90686013c3a184cf02a501161f586310fa2495c91a8045297a521c47c81470cae18ec056443f807e00f4a70427f8b4a1192124c5d904f608d62a1827e84330b5c084946c83f71da401c41cf8ae2073c2b98414839f02ac0e7837b0299073e29f90210a7e02ac05d830b078e07ec1b08429087e24bc1248793046a113410c800328460ac43d48825081203547c890190bd2073a21fc53f015602ec214830b078e07ec21f857f0c72113416480830562104c9fd8833101e4e24167834c8a7f02ac29f457386f602ac1f94571870e0e0405583c68aab0d743f2834c8aa70e742a8c7e50829153e18787e5062115363f284fa897b12f4021845889db123c45188e509d9152e06a840925e64fa4874400f801e4f722a4c00f28d1134e00784d285ff003c17f420b801e082a0b9c00f02e5151e00787588a8b003c86b4543801e4a622a0c00f255d14fe00794508a77003c92a4539801e4f2a296c00f155514ae0078ac88a37003c61c4517801e2e8a287c00f15b114160078cb889f7003c6a744f9801e2e0a27ac00f1a9113b600785be89bb003c6ad44db801e323226ac00f16b913160078cc0897f003c67f44b9801e33e2259c00f19e112a60078d3e893b003c6a6446f801e2f7a232c00f162d11460078d08889b003c694444b801e32d2224c00f18e910fe0078d2c887b003c5e64437801e2c9a219c00f17a510b60078bba8857003c5d74429801e2f1220ac00f15f5104e0078d2e8823003c68d440d801e34421fec00f18810fe60078cda87e7003c57243cf801e339a1e3c00f19910efe0078ce8876f003c57643b1801e2a521cec00f16350e5e0078c4c86bb003c63b435b801e2e621acc00f18d90d560078c68869b003c62b434b801e31ca1a4c00f15710cfe0078c2a8677003c6014337801e2fea191c00f17d10c760078b8c862b003c6054311801e3042187c00f18590c2e0078b66860f003c5b64305801e2dd217bc00f16a50bc60078b8085df003c61342e3801e2cba16fc00f183d0b6e0078c1885b3003c5be42cd801e3542163c00f1a090b0e0078c22857b003c65442b9801e2d2a15ac00f196d0ac60078c98855f003c58842ab801e2f62154c00f17c90a4e0078d4284ef003c6994257801e334a129c00f1941091e0078c5e84670f8c2ff41d986da04ec20180d504ad00860048015004205ba02ac63d0cb6015432c41c18c4a40ac08a41bb87b2461ca2b41a1a78a519a0cfc06d08dd066e31290168267051c05692fb02664be20a9c239037504860908bad0ece2ec2090c7690971046608c812082a318940a38135a4d602b2090c4db1f923f2c3d4900682331d6c3cd8fc920061ed47e64115828e02b40ec80bb823202ec0528147015a427409a8121022a097c123412184c20e8208cc1510176051c056909d04b60e8205dc135028e02b408c8121220a4b9c2e291fb017612ca0a4c00f1a7502ee757819b239e02ec0a44135828e02b408c862b0a5207048fd844b026904660a380ad014a549c32092e3001e4a643bf811882a3051c05681530342067c08ac62b024214a497385c509620edc08a819d02a202fa0cfc00f014a4a643bf8147033e02b20d0c153012e08ca0a9c0a5028e02b40a985c5001e4a643bf819fa13a51447994153801e02940a380ad033e06840a9812128a21dfc94c8fcb0f6e3f1a124c15306b9091e00781fb0efe4a6479941bb801e06ec60c40a5828e02b4052904484730d5421f8239098a12347f14239893252da11ac00f19921db4694423383be051c056843505a9029632081f50149087e0078c5727b63322108c00f0a3507f6007948c82ab43240aa41fb801e1054664837f182107a60078d1106f6334a0f0c1e118521da460041e18ece1db460241df85a207460a380ad03a207662e4863b2a210746162800f07ea051c05681c12a564a643bf95270233027c0ca8119031106660078d58832b003ca124189801e1f945f2416b801e4fec658414780664b6c055411f801e1f945e240ff8f56400a071c5d32a1500ce00c8947029a0064165809f0fca00ca069c3e10c321bec9df83b90881029631881a725da4a4498084f9014900ce00c93c5001e034c019801907f20ad422492ec81a7003c6ac801907f218c42b840339a1a54945f2401980324ab406987e5003200cc96d8cc481a7006401992db063a338a00cc033003202ac2f840198032074c00c8f872266034c7c092b701fe038a069c00f01a600cc9c940d3801e00cc00c811d0c8a10749dd8ce88033003c0198019023e034c9be8411258e339a069c00f028e003c069937d19ce4b646ae40d381a602ac0078cc1175e51443c482df0225047e965800f023e00cc0a3c199001e4e4a08fc033023e02ac0a34019806605ac00c811f8066069c0a683f1023e0b6c6f8838f05c63e049f392b703fa13720a6c00f19c1034e0078d2f25b2332200cc033029a00643f280d3059a02ac0078cc1175e) (ReplayFast.packedGroup 6 0x18c25f8411060a0fe41ff85270a161272031c02d00ae0664055804703be013c03184c5078e0bdca0988270365018e0cc802d00ae011c05581df009e0b140f8806305b107c6259823709b6203c0d8c8990c91018e9af880f113206cc04f404f8a8a0cec18a82df05c60c44220935e808f02ac023833b06460b7c002806100c60c8c13382df07ba0c5410982e3080a0c74925935e808f02ac023804f0a8a0e84095405987f200141fe404f8156011c1dc80c907da0b2c03094971c4a013c0d88e26809f01d496280590421011e08a8047009e0b2ca9980450026086c11741b1841e057606184c480af066401680570c5a4a540558545112a1a5493283a107a6490c780821f04220b5429c8421086a225c0f9901927160b1a05ec0e102ea39da016c199017a00b402bc89507824be42de85a6805b0b2405e8199252a03840ba82250062073c73b825d049e096c1228e811ce636e473a86b100ae00b424c8e7d08e6066494a81cf01c205d40188895078205720bac0b9055505761128e7704ba093c12d82450e7e3a047398db91cea1f7c3ed86b100ae163c01684871cf500b601691150ad904ae06483b91c51031621483c70616528422640bd85a601fc1738115013e13d416381e51132203ca0982d880ff02ac0a6404b81560efa003c3df05ae0dcca3882fb047a08ec3b586d300fe001a018c199066605741f880310c624994206804b06f202ac0b383a32a8a05d473b404b81560474215403183320ccc0ae80ab018a00c402582f708560ff4262836d07fe06ec9bb83cf0b7a0fe2025c031009610b426a8397016609549e28536809700c40258b39086e04ac2a485bd06f2059c05580c909da38a46b78d6b017a0e7a095cb3903ca226443982d707fe0de405581fd07560bec3ad81ef05c61a5406484ed1ade35ac05ec2c907a1012e01881e5113611c444c880f07fe0de40958255021206eca0980b106960d5438893e500960c1a018c0ab09660d3418583c707ba068c0598109043206c410f882510520b2443a80bd006203243ad8694818b059c05580c509660c2c1e3836702120b3c1cf82fd0621031638980ab018a0bdc21584c506da0ffc0dd81f1079d031616285370442226440788732a62499438c875b0c5208dc2a480c4881b047421443f182ba033c7c382aa87a313f409582b8860f0c1c2068173097204ac12343b98a0213b41aa43b586b6074c59c43818856074c17b433789da02dc0e9843282bb0574199c19905a6059c05583a5270505760ae82c68613059c0d781090611057609d8167066614ec0e380ab00520e8c0ae80b91ced0cce0b381c7086a05840558028850b068c1ea828485fb0214281428581660a12065c0ab01960f1a178d467280d0a1e055844a847f0f441f883330862380a0dcc1b907020dfc1a441b986760e241f9415388560c741be852c804f02bc8874005839e045400283c705ee4ddc201840108564f142f84005837204540e78153004e0b8c05b875b0eda1da417884f9000a18a414386f50f9906e608a81cf02a6009c17181ef07ba034c27c81b910c2217c43a8899047d001642f889910c221d408a81cf02a6009c17181ef07ba001411fc2fd07664daa002c86110b204540e78153004e136413c80c9016e045417181ef04f208fc18385d1000a1eb472041b9822a073c0a9802705c607bc1ee80b7050e0a0c37a83b50ca62264439929f0eda0bc431481b8804f009c9bb840308020c749e2833682a70454185861b02a615a4432415384f2045410f80b7039e0c2c30d81530222113418883dd050e0a0c9ef86f50772104c314861b07ba06e417e88790ad3404c97941b98eb61f320a9c3dd02a606e2276c0b701660c12270c2790a0202cc5b44497859e439a0f5c50103d602cc5b04495a31e195a242c36d06f2131212bc2570ed20a4a085c10b079d02f625982b1069a35bc05e447d8a6a13b2225c3c7061612cc175844c846f08dc26a41b587b2504c0da83f902221272220c8270c6508dea0984be84570b8c05a82de845308ac6e08e9504523a3a115c2371b7a08ac6dd4237846e15d2218c3f108fe382a1f8c3d10666125423e8e048667126424b833287a3160c7d3849b090a3fba1e2c4af23790f0e2fb9184875f0e1c1e24037874e00dc1d44271878209c21b5c36b075e24d421843719f623efc2708e5286d70ebc1b5848d08ea38121b5cdff09023f5218dd103234a259a176c539056210242144265870250aa12ac3d9063506ce1ff836a82ff05fc2f081b280230fc491a819b1f0e00448994169821205a48164061859601820fdc373072d055617181d30639054e415882910c621d41b8406185a60b4403083eb02a609540308fc300c20fac0a9923109b617c416b82d3066e0d94168851b07ba07bc0e98517080e051c15a937d089606940d38423008a14142a187bf0c2a180444682bd04ca18bc0aa83d123aa19a4910416d87d64b0c9be8f01008a1dfc2a18f1082a701840e9851705a2146c0a983eb05a60cdc2878085015617c496181ef06fa38947808dcd066a028421f90431f1e01b42398ed91dfe05b4782406185a2146c169833705720f8c05980610a1e0e2405585f103de04242cc81b1057a20a494a887503f61412030c0ab05a2146c15c80b305a60cdc2f881ef06fe525417684250726112c26d80610a0a)))) (q (q (q (ReplayFast.packedGroup 6 0xce01980a981560e82019c18b07320cec2698033005a0b8c168832307ba0c543df861d22660c74203814500c100ce1cc833b05a2062c0cb8191034e0faca70843f00664754056862f077652f406382e5015254e21d6c4730dad0eae2398442872311cc231438b88e61182011c49100450e1624980228707123c01140898112008a1bdc51500450dce2da802286db1234011436b8916008a1b1c5ad00450d562438022868b120c01143338902008a193c47f00450c1e23d802285fb11e401142fb88ee008a16dc47500450ae624d80228547126401142938daa008a065d413019503de20380f680430fd4010410182020d12032c6bb00c9044e9bd8112851b059c25a428b864e0a32019c2e700650066151801885131a7425e42178a3a14f20e6c1cd056501960329125042d04b600a812c84ef07cc488820c83bb12140ee4265a23214a4252425d9bb63d4c0758e8084af2e2406a8bf484a718ec24a4087810e008a0a1c1430a0230c2102cdf5040a422c7084247a98220d423885af070e060211cc239099e008a11fc4e51fd908de2d7909d089101be01682d1035e04ac1c8806f00fd05a659c832307fa0d740b4852a843f087c1c4838506e62b9a10fc3af1565081607580e91b6907761db836307e50766266823f0045075e1b88e4f09be39420dac4c906d6008a0b9c38b0045052621d8022823f15e42f485768227414408a40d3823e0aa2022c23b2832217c42b4039840e0b4c0a4835b054610ac205831d0422011415483dd08160fac089941910c221d4213923106c214b43b480d3007217ac2194045808a275a0a4c2cb0a2d044e0589053066d019e1cb832305160ff202ac0671ced008e02a80231a1d017e084826480ab0524488805f036a2dac02a811302e62c049b482d1158105ce0da8b6b00aa05cc9b88d3682e7015408981b516d62c146a0850705a2318202fc14909e2187c95540558292244402a8bcb104a40640b9814900be251c64f40558292536c2ab84f1022601520b9caff0227044c1688c5c822705cc16582d3022606d45b581d903ba305c0eb857f268230520eec1b516d602cc0b9837f03de044c0ec82e705a609e40da949507263fa495093b10192081471241d7836a2dac5f88b87182e02cc20480d50c7215fc5278c150a224afa0b9c2cb05a6044c0b981d903ae4b3c5ff41d984f206d431d85c926da196c27080c90e8a514a0ebd2cf036a2dac1f18c7b174e334405993910812099c06a8833106e217c40693b282e7044c207937903ba075c9a092c719aa33343ea8d7d18f5044e0da8b6b022602ac0b980b303820a4c9c4882b1052218c43a82570bca0b4c16d41c18f860fb4918802c831f4df40c741b58046343c956814882270b44123402380464a840da4023883e06d40118b6b0382082c0898387006a2f245e78253173e06d4933929117261bd41eb8267016e0a240f34113883e06d40118b6b0382082c1c38253080608dc0f987e52982406444b936b0572530441b886d036a18f420180d503b2044c10f83ad28521c5211bc20b04a606d4146823705f5008e12981b505fa087c1838023213a1f9469a825d01062f2493185da80470c1c17e821f07b2094c0da941304ee203c44c833306aa1004210838706f6082c9318023174d0d5612981b5173e020c931909d0bb50c1e17e821f060e0cce3f28d3c860f06d431e8417218e1cfc3ef42fd87b20ffc1b784211132203ca098d3085f71f946514253928e06d60da81e98fca00b20dac0ab083e06d408a811705f506d60b98b6b036a1f94149802d01060c6425441b58fca0a4c1238b6b04a6107c1fb817307aa02ac932889503d2182431491870369094e200840304a64f1421e40ff85fa1eb43cb80fe85fb0bf480387a120010bf63cf87b720090bee3f2829280bf035420493910392083409d909d043d00d601a805e85ef0cec171879905dd0446088838306fa0f1a088c31106f20cea085c10b07620fcc08884648217152408582f684ef504c407889907b2100c13b821f06de108215ccc2f24ce328a13bcc9f2826209480c841f272242740f9425d87b2107c13b8d35193a035431e926718b6099c11e821f213a1c540f9871d014908f6201836f09de4e3a02ac73f00a908de84e81d9043d074696d81d0843f087c67584b9046e244467d4237843e33ac25c8237255a2d6211bc3e7097208dc679935f1056218c11e821f19d60aec15c4237843e33ac25c8237176a13c438e825d05730b44623425d8c3a12e42a5823d928e321a11bc1d70971087e11b821e825f04bc0ee42378972188c20f9265188e0f5c11e8b59046e04745748af1051a2ed42ce8cf6847b12e43119265188e251c6438267204e08f4679937709d64a3465e423d8972147c25c92d7043d08de0e084b8843f1f9467d421980c21f941584213861e0dfc1df41f182ea0ee470641b3858605340f7835880df0d7427c84fb061e07bc2cc405789aa083c15c4031a26601bc7c3402d80620664016804f84163a5c105804f2a8a0ec2027c20b252a10541db83f306c60b5c1ea83ff0e22068c210889907463cbc6bf87f1009e14ac05984fd04fa5254164850e809f1c64105402d833200b402b804705a2066401680570156011c0ef804f00c7018c1e383d905ed018e1ea83df0615013e016819900ae02ac02381df009e) (ReplayFast.packedGroup 6 0x8dc1d240ef85a22ce403f852b010a04246e3807f008a0b4459c852b054a20bc495802b252a41dc16982e702d20f849fa80a1042e16dc1a5404b808a01fc1f082e700c200ac16882cb05a6012ca4c8f0701de373442680a128363a940858def231a023a037c0b300dd03be07680ef05c601bc19140ef810a14ac1d8806fa8324fdc9c4404b80fe0b9c022802b05a20b4c28e87430142011c6e6850d248648f40858dcb1b91011e044808706910116015929500960b44015929506ba0f74169830f03de0184165804505ce011ca0c88652026217480c802d00de13e4a6385e127f60aa497e944703e101be169830f05a20d740f782e70596084c0b64047816202cc82984f8808b0d741878061073a021402281d30552035405583bf03de0f749f080ef27fe5062022c39d09f202cc0e2402b808e02ac08080470056011409a82d105960b4c0378501019204bc0dc8153025504be03080fb00ea04bc0a9c425056504be0978323072e07ec2bd412f9afa1da40a6406f808e00ac02282d3005a13e4109806f2042082a080c02b05a20402023c02b081e0b4409a80450a020324169863f29b604bca228047035e458432d861f02a6072411881ed02be1bcc07181631c721dfc88f8207003a255ca6141638eb607841f4820702c653ac16e415f86f6021c10592c702bd08c61688135008a032428081af04620dec717423185a60b4409a8045019200ac28081af29b64dfc37980e31c4a42ac00e92b5254e0a444ab83e9271907262808db082a700ac09a82d1008a0324280804702a636c20d7d51f0055011e9bf82cb05a6011c29082f0808f536c169937f0596196c0c6918c80570b4409a804501920b2c1698047039200ac11882330532140412b81af1c1e0ef491487468533072411882330056011c1688135008a140406482cb05a6148412b80a11c1e4b3c81f423183920a6402382d1026a011428080c905a608c400e90ab1c4908c602382d1026a011416582d30a0203247ba80e5256a3892015c1c905a204d402285010192054c6d882d305a208c40e4903f259e0b44169903f040e489c33480a10a421bcc01542318392054c02382d1026a011428080c91b6608c4119c2cb05a650e4071943a8463011c1688045019207248d982991e0d07c67129237247640fc7138e33046236c20e4c2d1008a0b2c07080c903e1011e1688045019204d416582d3008e03840d784f1058506be12b85010e3a1ce439f8e151c26138c5fa8b2b1712152c5f3415f83c20d7a023c047008a057a023c04702a60b4409a80450a02032416582d3035e082c17b8db10a422134a1c865b1c1a173406a8bd527c654d459241af85a203241698db101c6009c17c8e2882a7021404480e30415011e16882d301560844022806101aa04d428080c90596516a022c3eb008a082c91892ad00c20114105937d008d011695680ab00c204d416582d302ce011406a8153035e021416141af83a603bc07980b10a2253848d0832901b63dd20a9c06101aa102416888071012406442f9367039202b409d909d005a0aec1cb404582ce4ab4055806103a606bc16882d3076a00e419b815502a60e04108842d010a0f741078044808f0b44055813505a600b402385431afa0d620b2d09d005904d609a820b05d60b4416582d309ea3074631808502ca03245b783e301660ba45e8937f231a36c20b2cc1d03a648e40708bd101aa05920e2c3e300fe04240f781c5046504d627a82d3183a0bac09a82d105960b4c1b9926326824dfc097840f00ea519c963820316de318c67e8d451a96335c0d183e3080a1dbc3074373859603845e882d105d604d406480d516de318c0598e0c826b189400c813485d70b2c03082eb255a2d1a0b2c167010a05946dc42eb835e057a174c0d501de393440385e12a6d057e0af820b05a20b2c0a180c900c20b4c17b85210de6082c5fa80851b624634426937f1c1a043c1748e1f027a2e820afc2d10596050c064806105a6038c17c8e290732009c1c98db101122ca45f98bef17da186c1bd82eb02be2fdc9a0825685f31ee43d187af1c66000ca1e8e3885ef059c05080871b610b9616580e0856b0cfc2ce831c8323145c2ce82b4828b1b140454027828a06440218027032e0b920c8c197004e05140c592730cb606448de874505990bbe29787de859b0b347a48f5d05f63cf2172c77d249e1152166c2cd068a0e0c79b42cd9e8e0bf479d41c1a4d606462fb83bb248a545a0b5c7e516fd057631d865b21e612aca07414581c6009a07cc61f0abd031e19382fd1fc100ce1dd926a804f062c8998033071e05340198393013e00cc1c78393022a0b64013836100660b0c3f280c7055205141d98b3f01f105163f282a90a4e03e6041846e818f1f940c884030b2a194c44b88992032203ca098199059a13d46f784c301f205aa013c033213a00cc1c981f3071e04540cb8191018e0c44149830b078e0d8c758857f1eba11344378f0901060be40138f60818f0d8c0a280c70fca020c18740c7882e0a4c0638f5d004e1cf42b086b90fb505161b18235018e0cec177876d05ed031e1498f5d0e8a1cf40a540a986e60d8c26e403381520e64168903f028a031c01982cb00c24e842be414587320b440d940c783d212cc168839902ba40fc0cb83991e121e843d687b70382000c78886eb1e15)) (q (ReplayFast.packedGroup 6 0x4bc09a8005013e0b6416183590332504c2fc880f0362029a09ac02d08220c1427d81070632020c24e412f8fca027a094c12b017b0b1405e411b804a03ec10580ab02220ea4794812b058a02f410580ab02220ea420e86451f0e4fc48c68e2901da374207dc025023603ec29080ab0a3a016408a820b0222027c2c482c50e8607f421a93c525c607cc2fa859d0c2e10cc154835b04221bec786411b81f61484055851d00b2045410581112a3e05d407083a91ced03f6110842107b60efa02cc5210a3a13d4290851d01f603f402c811b0a220b6408cc0ab000a0d8403180b526be203c44c842102520464161412988064f14162835a823702ac288831108220c2c09480b5058a046202cc5210a3a016408d8411016a0c2a08dc5210a3a016427680450a42016405a82d880b303f429080ab01f6147408d812900b20b7c002832282530d34002841080b31484055851d01f603f408d805906ee04aa08dc52101f6147428882c3058a0b6408cc09f0156046440680f1019e3e1c0ba41199056227406583f90c920af2083c045082103f629080ab01f61474105811101fa04ac16287431e5e041c714942f21720a5c29f82c2820f082c11580851ba212dc79284e709e903f607d852101560ea207dc5210a3a089437082cf004a03ec06483b901fa1f0c01681cf0656041c1058e3302561cfc3a1825b048a38dc71a8db11c4e1ab4342807d00a3014410a41078a421474167802501f603f43e1802d039e0e5409540fd804a0b3c290851d039e0b2407e809e81f71484012809f01f604063f2819881fb15540ca81e71132217c0cc82bb0a9903ee03387c3022e00b207bc1dd09660d9c1e340efa2d609ca073c52107520a3479440db85e63b4a061c3831ba502fea5381188163000c26887a90f4e3d7203cc147015901be7a983851e71015e02b806e80eb0f2c393871480df374c6ed82fd1ba9019e055811480c30b34026824a80af015c79e83071e91015e1aa83851e6d0156332846c80a3212448183ac80030eac000838a80971abc34488b9120e0eb2004c00908b10116631841f0fca011427d802d015654ac84e808307f20c140f9857f0939011693387e51a9500e66e88f2b02e23b72015cdcd01d639ca012c02b2542001e16882d300c201fc1738039009603bc01281e304ce09a41358045038e01441da9403072e019c107887f110621cc42d8006808b0184012826701de012c03f82e7008a00ac16882cb05a601bc1ad80d505ca39ca012c2d305960b44015804500fe0b9c0778039004a01440378393009603840ba8590804b03bc0258039008a01fc173802b252a0b4416582d3004a015c02a806fa93240fc953820324861474a33808902ea370a02ac2d305a200ac94a8061008a01fc01c804b00aa03bc16582e700de4e8410d8071043a52fc8d980af0b1a14743a180891bda37aa037c0750ed201ba03ac57d072d01be1f0807500de135203ac4050c1d015e030805507c21efc317937d23aa414c08280b100ae0dfc2cd830125160e5a02bc2e70a85015617385410c5e0fac9be81b70efe150c6d0402581de0b2c16981d300ea00940d180571af50096077804500fe0f843df806105a200941cb9403080a0ce2012c1d301de012c022807f07c21efc03082cb004a015c26a840505ae0d94929948b10aa2174434823b2832039c2b1402580560b2c20793d70096011403f83e10f7e0184059828310ba2194929901324a2114431386450062547c244893d27e20092025c039008a01fc1f082e70f7e018416882d300960c8c133805505fe069420480d500f20e4c06184d301ee222ca1f833e80f30b4c022803900960b44191807f00aa0bfc03080d50812099c165807907d6063c1b49231062901e619187bf05c6187405981072899015603082d305a2012c19182670072011403f82e70f7e071c02881550186134c0d1861d01661014a45810710d221fc22f405185960b4c07d404b80fe07bc1688358807300ac025862f23aa0b44025807f00560b4c022810500720d2429581ef00c20f8482980b1283221843b492ea807301fc015929500a200e4173839b0a861dfc2ef8f608073012c0e9807f05ce0b2c02880db065e0b4c19482d107d600ac31781b700c201e402a842320a623ac18190d5017e00e41d240bf8a3a03546dc8e6b01fa128c0b887070fda39fc150900880f301fc17382d3037101560e5807880a30414168804b07d601fc173802b0c5e0b4c0db81d300c20b2c094811b020214740dc805100aa01e420480bf285602b205fc4470b86131c0708467017e081203cc31d042201e202ac105009604a408d810100a20b4c03f82e7005606e416883eb0c5e06dc0e982cb2872015410881751d190156169804b0aca0414094811b0202014403f82e70372018406a805480a30b4c03f82e7009600ac0dc84470a620b441f5862f036e074c03083a523420c0c01c805108120354097807b09ee3e3c036817b1cf239cc73a8e7b027a1a5c01d83ab0d7622948588390825f111c28e942b015a170c1a0410185a6011c05082d100960fac03f82e7005618bc0db81d300c20b2c0dc8101074a00e406a812d81c236e2080cde505fe03540708dbe8097012c077c2d30585012e025807f05ce00ac94a82d105a607bc0b4852b010a0df4077812d0aca3744168852b05a6) (ReplayFast.packedGroup 6 0x3e5428f815104164ab40e380e101f6021c014841b1b720114677813b1cd6442c856404581f600640178151038e038428f820b010e4ab4014841b1b7202847ca863d00ea427487f86df015a176c740813d24b61ee473583531ced00a607d80190a3e00bc0a8820b010e00a484e80ad027a091a014c02f00323e5428f815104164ab40e380fb070e00a42ed828b008900a60a881c724b649340568161027a00a2022c20b010e038415381091b7239e473b80a104c20e8c740819b05fa049c1ab8e7a805f009401781f30c72006407d851f0a220114201805d16de329406a8a4f245e02cc0448c63059e307202ec5110032147c012802f03e6011431e805d1692504c41290192716322c39f871480bb100c31c80fb0a22035406e8a4f245e140404482cf165501160e38c93083634545b193910c3620cc808880f18a6512c9338d24805f00940e380190a3e144484e802f083634545b1861b2022314c93382b71a4900be01780451692322ca09836f101e1f9444c8cb30582499c619404581aa03745ad80450a02499c0b5404581aa100c0d28a4f01e217b43fc87e5085e2dfc9338b38805f33f45b78ca507b2035411e82670089006602e841f01ae017420f80ab01f602a40e38115003203542f8850f001e0de41ea81f5032100660e3805d083e02ac08a801901f6144408d80e1018239e407e90e70e8613fc017401981f602a421c80b901ce006416880d7800a02ee097802c817300640e380fb01720b6416880ab000a00b417680f70f86154c04381290176492409d84b281730064060811a803303ec0548511017200643e180ed01fa003c1f28267055e03ec288808701ae03cc05584c3100e053484e8169058d03f628d906901ae14aa076c0b90872039c16c903106b1039e8fd8078803302e407d80a90a2200b4041909d06ba14146ab84c30812035c1ce8019026a0b6206bc0872935031696d81de806b4a8401a4021804a008400282c9002100867c3809f019e013c002925b023a003c0e790210042004420080fd112e219c066871d21d20b3c2aa40bb85b2090403f40678ba6054a027c04f00ce02ec3e1820d004a035c03c80050fca02ac06284b281af02ec3e1806701ae176407340a980ce175405480bb0f86039e05582348153019c05440d9800a0e8206bc27b04fe0c4a05dc0d9005a02ec06b814b0e724a44003800481b300b408d80d9252a551400240d98176035e0128412817700b4033841f000a07cc0a38117015609241ce406782ca02ac012909d00ce154408a87e50895019e3e185430efe15c40b38f33213a0e8a027c06702b6019c0558025000a04743bf8543039e013c2ec802104f60c7c7e3406783d20176012809e809f02ac0128115000a00b43f28286804305541059545000a013a008c02101560042023c0a1008e3742008c0110c5e030430b81d3004201740e783a91e02122416a9133057e547c90c91551e5e1cbc117846b0d2213a202ec1d301750086008851f00b900460e980110042074431281328043019c008c02101560044010c03503a60084105811101ae0e7c06c80851ba213dc7c340d981ae074c0f4831081af082c0e981110042035c06c8dd1010a04742a740d989ee055c19a40d783a60ea2010c02120ea4054098863f0c4a3dec0678139020a082c0e980d72a26167c0be8821101a03cc288805c81af021c07383a9051a03b4714402181ae0fd40de816f0c565224010944102363dd416280de81af074c1058111208a0b5420c811b0282035c06c81c30a860ea40c3414183b607542fa81bf0fc23dd2098c6250c7e0502033c1d300cd04a60b682d882330354090410b80f21772083c1071e7100ee01d84448213007c3f2841a820f375c1838f448203374c1998f368197374c1b58dda81870db479e40a786e208fc0eb408b85de1f72037c06f1bad017e6ed80c31bb101660af80591e7a0b6c7a4405986d60c9c79b400f84321412002c09f0202017c02c81cf013e0b64007811b000a032c05382cf04f20464083405f80b2046c397814a80b30b6404f80ab039e017c02c808a814f0b6404f80ab039e022e05383590252053202cc05f001e408400781cf01c205d46b88e77072a009c6dc82c30112016473e8f7505360a5c1478343274a00aa02fc09f02021cbc04d808304ea052c34a82e125c64d7419880590b1e1a6c04585d50599003e055800f05b242749e281f3013e017c03f81090fca15fc0d6819901062f5202fc7e502e1003e0e782d9015604bc007805f073a0efc899815b0272355c2d7940302fd017e041810b0262486489983531d51003e09780ab05b2003c20a83c7082604240bd400f80fe0b64055812f02e2003c084817b0552427402f8d5682f7020c098817528f905c6105839d07e618b4041926508ca0c64295416d821201fa0b4c5ed0559058e7de8fab05fa3eda07bc1dd01ee10520afcf451e720bf47a9415582aa00942a84155873a054e950820a826b02cc527412983ce0a1444c411b81f6148a065d46109e90016055814d0252001409a820b0196203c44c809f03ca0b1c1ca81cf023504d6065880f113202ac03180b5013e0de412a85f308020aac9e280a6825302ac1fc84110fca04d208dc2cf0255001601280050235046608c80b51ca204a406490b905360a7414b82c50cba3e1a002c0ab029a))) (q (q (ReplayFast.packedGroup 6 0x28c105409380de0a8c06140919bb60c9c6ea405f80be058a036c10105b60db46ea4069984a1f94607405f80be0b6c1b58fba80c33c9416d8f2680bf3ebc1938fa8801b013c01c807d00e201cc22984550cd2199c005800d079900ae018802b2171004600887d2801301c403980b320f619940044015a0f611a400a94ae80ab12ec4ee4047870e0dd4677404580fe018c844404180be01041c282b91e75010e021804506d60b6c7fb40459fb20c9c7f540439ffa031c7f8404180be3d740118f3c8077020422989dd08aa19949a681d8806700cc7e282fb1f5d00ce22e82fd0089009e03f8071017600cc0138097012201c422b845500aa03c2019c03b004e025c020924500e2010c0c58032808701fc0388043012e034c05f4043812e01c403f8529012a061419e40418076009c04b8071059900ee12f802780e200ec0138028807b0bd406d403b80e201fc034806d0b2e17dc023402780860264013807102ce026c049803f017a067401d803d1d863b047638f8907063b2201ec567007a1b44060859300823eb43d28fb4808311f4795403d8082164c7d4803d1f7101067968f8901dd00ee0388027013600fc0ce803b0b263e24058403b804e00fc05e8041008602640388f3700763e4c75d803d8a6a00645ea403b807e3ab40388043013200f401f909d00c2260c79b8697013e3c5c7a38e2d044e14d48e88b2d108a02d4456803a80c3009c049807100c1026e04e84ab0982026c7a481670ace01c40138043030a1ee4060cfa91f723eec23e8ec28137027403880f8813301fc0388063013214a425684b1012a026c04e404380fe01c40218099095a42d2021c0430256009c7934043851204ac7a487bd051201c409580431fe6030476881850b2e038c25b8819025d030603f807102560a247f98043004e04149fe80c1094e04be3d98ff48257010c0369342808b3eb41a28fa8805f01143dd802e82532ea45ea8bbf176e42f4591412783fe1b7c131411d8d4221ea08dc5290129045674f87ad08b502fe2369245017d03c60418529030a03c2000d27b000104469608000818b03140004035806a0002085d05d000103f675f800080cf019c00040f982ba000207bc1c1000100ce019800080eb01d400040f181f2000204ac095000103be129800081db09dc000405b80b60002075c31b0001039e942800081c70f0c00040df81c6000206cc2a70001035e4b3800081ab08b400040d39fba0002068c6f3000103061048000802f005c00040bd81a2000205dd36d000102e687f800081674ce400040ada5ae0002055d171000102a6933800081474a84000409fa0ea000204cd10700010216878800080ff18ec000407d8c9e0002039c5cf000101c62e4800080cb171c00040638c3e000202ec5d30001014631e8000809f147c000404b8cb20002023c657000100e6328800080631894000402d8c460002015c621000100a632d8000804349340004011a1520002007cecb014e0432003c9470001001626581728003001c007802104b6073c010800f000a0044000832d1cee0b240ba4001804208940078005055e073c02785310dc23cb401481f30b5e3cac25784bb1e4e3c94357804b0d120eb482480008053073c01086e1009e170c79687b71e550086007804f01ae18ac002801101560abc0e783a9008e00a401585290b8612c41c693f91e0239dc01082108057004402781cf000a0abc06b862b001e02ac1d48047005210a4426810f1dba151c08b81888053213401480a903e500a62b385290b8612c404c93f923c201b40348e771e2a3c9c76e80d502760192007c005002202ac15781cf009e003c1d480471ba203ec0428f2906760c4418e80eb07aa100c2f982b5112e170c80c90370071003e007801105920382007c029000a02ac15781cf00fa021c07d86e104ba0b24167805d001e00b401580eb1e523d5c12284f28057089473b8e7d1d0a0e8c122824f00561ab41958e750d160142016c0050156004402e800f039e1c740168e770746155484e829503e60294214402d802205d2014c0111b720b2402e800f01aa034a010c2c502e9004600280ab055e073c01083a3005a44cc4ab801105b20c2403f401180520084002802d22664e9c7c38005015600841d1801100624f1406f40318dc203ec9d1807300e2098c24b81b4805b00a400280ab00420e8c15781cf009e3e1c899802d05b201fc0d08308805b190c294930f02b100a600282af010e008405583a3039e013c6e8803100510016055809f059e02b40318429022a0f1c04f82d9039e0d340598005005a0e5471482c921a2072c158400585b202cc0e787bf0c3a1da49c486db105620a4002886310ea12cc94f82d7080e09f42994063822a0084056802d0f861efc259809f00c60b649e2800f080a0b3c05140ad822a00140f4409f813e02e40568115039e036405e40ad822a036408a80ac817300840f440ad839e013c095850d03663c02054c10f027a3b72051c02d0c3a0f1c25982b103060d3204dc18501dd020e320926e80bb013c3e18083005901167d98fcb1f8e11f4766402f9fce3fd417e9000805345a48f18ea922be04a200cc019059600644a380bb0032251c08d80fb128e02a4165800524b6026c08580830c4e4d7497182e10b1e1e342fe80a30e620cc4227855b0dd60b3200cc02f0032) (ReplayFast.packedGroup 6 0x42405480c9003214646d8400980160004027820b01f600342508009226a38a2004c00b009e042405480088017003c000804f01f6002c05082cf0011003e0708001009e082c07d80871c1a12846dc400b81f60004027820b010e04b2004c0190a31001607d80d1000a1ce406b80510e2a002416780fb0cee002a006c387083500260068005006a0024012800f0e161c3c2d9400f80a248648998001019a1c9c03a8137002500260028051002e03ec000800900ca003c0669219083a09340bb8735023a004403a86a30d4a06d400a832506a244c200ac41d006a000401f90a5226100460088005001e486406687270012019407d800ba762002a008c051001e0024032841d03520fbc045826f2a85003e051800d059e0014007873901ad003e002801526420144190800900ca1e5439c8714801b001c0708025000a014407d8001015a0b543878075043e0e9c0848e768017028c056871a800b001402886dd00ea002c06692190e4e04dc00f400b80a2001436e80750dc200040058025043d002e02880050dba01d4000800d02c21b840058025074e3b72006c0fb01a1002e07d80d1004a03b4003800500a21b7403a80170002025409f813d0a262f545cd840103761f9458f92911779001600380fb0002002403280ed001a007400280e10016081425d8509014e082c007813d17a1003e000801d01f60024005800d0e8e001c00280e1040a12ec284820b232601ec03280ed0b3e1c9c028801700220584087922b065601d405c801b0356213408186830f0e135c11282cf04a2181c0478031001d00467118efb01d239b2005c00900ce001407d800900ca03b42cf80250e8e1c740288017000e002c05c87870022009c1c3841b211e149468f4027870e00945c882cf07122e12008c38708362f0484780a50ab1002e00380e101da00940008161070e106c28987b91ce1001689980a3000a0b3c0048065004a0004105954300164e9c13780110ad60a32008c0fb00120194006801d000a00d4028801700024294000820b006a001c00f855d1c523ca47548f2f0ad613940864005a432001c11180fb0e8e00240328035003a003401287270e3a014400b800105aa3e1c067947b00ce028c056801f039a0fec03a8005028a0044a2e838703d500460088e28801f386c0c080a71036318c46c811f004e07dc173800f021a0a0470c4027907a211442488ad227e50847cf401d803a009c07d8022803b03ec01180fb052e0b3c054800d004a014400380010096028c015942f0a7e01a2006c00900ca03ec01287470e561c9c00380510002003400e81a9006a48640bb802f059e0a3c01b402f85aa032412d8123036a1d548a7401d801a00740549291004d007600680fb003a0b3c01180278146032200ec00701c2009400083a705aa02e41a381091ae1003607d800900ca00940288007000200341d483a705aa0b9c085807501720d3c1a88279040244cc0708109004e12ec0478e79003a025a013c0e1021208a40344023806202aa010c09316fd00560288084801b03ec12d8009000e005405c83512266003200ac25b00ca005200fc0010619005600380fb00020c340064013a74e550a008c0c9014e318c0f58295028500160ff8317024d000e1ff94548003037c00180050e8a000406a82cd000a0044027811113b90046002951f000203b41b180130002001403c804f0a220054169800700322f045928bd101ba1d0c39f8109005a004200ac0191711004e04482931c1500160018028800301fc03880bb0002037c00281a70062016c08980c501b2012440f8044800b000406f8021011a01c404089dd20be008c22a800701ca045407f8f9701fa004c90280050fae1d1c00f801917aa14643b38014804701c40a740159b6e398c15c8e6680273e5c902908704e200168a6873f00750006038807f01a6001400994a70002037c038804108da0b32009c00100e2037c020800100e2037c013845d0ace059c07b8185031600cc3d7802e80031d14000400580e2046c09280630a52156c06f807f000a099403586ea800b01c406f807f000a034c00940058236020c48b8004802701c408d812500c614a42ad80af01be01fc2369079004608e40098077009e438c14f858a801b03847ba400981f600a2001c00300ba01cc038800d0166002483d94cd002a01bc3378013009a01f401c804f2481003601e800300ba01cc051808d01020244136805d001a1cfc98e403d80ba000c02b874500da041a001c07100f20174039819703260094001807d0072013c02a803d0032127c06b87df0e2a2f541e483c10e861f4c6f493eb024204a40a48f40807b1cfc001c03d015a065c038805d00e6028c02a80eb00b201843d187af000640747a682db1e8100f60568071032e00940f98193031a017403980a3093e015404d805301d6001c021886f01c23c1c01e8f591cfa046463f4053864a090c02993a90086017c9d882592369026ea53819f1e5201643d1901d0005017e2b787af0f463ffa021c05f0f5e010a037c05d00e20024a66806e81271f945b1405b80b601e2048c09106660a8c7a4406f80de024c065409987ce26ca026cd911b060bf41c28d89078a358201ec03d1f810126024804d013d008e04c809b1b5a008c6d4409b85720e146d340999ace35941c18d62812f508482781f8812b)) (q (ReplayFast.packedGroup 2 0x645d08bc108020004027820b17a203ec04380090a22000c006800b172d00362888001009e082c00480fb010e00645e08ba117a2000c0548108800703cc406889d00062e5c05487e517b5000e00083d702f2000c5ed81171771002e05b80f5101a003444e936a8013009407d8001009e082c043800b0012) (q (ReplayFast.packedGroup 1 0x2400285db010e427402380210016347c04c8d248017001c2cf87e507b226cc6a94009800a00b400380030002039c2ed40078052000ea8f8007004a) (ReplayFast.packedGroup 0 0x4a028c00180230006000403180aa8003000410580070b3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29127 : (runProg 6 (evenMask 217) (s29127,get4 s29127 0) p29127).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h64 h72 h80 h88 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29127 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,Z7820,(R u1 Z3 1)⟩,⟨Z927,Z4383,Z927,Z927⟩,⟨(R u29 Z1555 29),Z5345,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2321 109),Z6848,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u8 Z148 8),Z3575,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1114,Z4666,Z1114,Z1114⟩,⟨Z1825,Z5516,Z1825,Z1825⟩,⟨(R u113 Z2521 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3774,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1333,Z5014,Z1333,Z1333⟩,⟨Z1968,(R (R Z5680 u39 39) u103 103),Z1968,Z1968⟩,⟨(R Z2758 u56 56),(R (R Z7400 u16 16) u80 80),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4159 u39 39) u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1429 60),Z5173,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2220,(R (R Z6309 u16 16) u80 80),Z2220,Z2220⟩,⟨(R Z2996 u124 124),Z7513,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3436,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,Z4462,Z986,Z986⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5391 u39 39) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2357 109),Z6918,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3619,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1146,Z4925,Z1146,Z1146⟩,⟨Z1846,Z5546,Z1846,Z1846⟩,⟨(R u113 Z2553 113),Z7155,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z498,Z3866,Z498,Z498⟩,⟨Z1355,Z5062,Z1355,Z1355⟩,⟨(R u120 Z2073 120),(R (R Z5726 u39 39) u103 103),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7420 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z617 u80 80),Z4206,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1461 u124 124),(R (R Z5227 u39 39) u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2243,Z6389,Z2243,Z2243⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7582,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1017,Z4531,Z1017,Z1017⟩,⟨Z1735,Z5438,Z1735,Z1735⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6952,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z293,Z3656,Z293,Z293⟩,⟨Z1190,Z4956,Z1190,Z1190⟩,⟨Z1863,Z5593,Z1863,Z1863⟩,⟨(R u113 Z2604 113),Z7238,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z531,Z4078,Z531,Z531⟩,⟨Z1386,Z5100,Z1386,Z1386⟩,⟨Z2160,Z5772,Z2160,Z2160⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z7450 u16 16) u80 80),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R Z720 u80 80),Z4258,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2269,Z6742,Z2269,Z2269⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7709,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3530,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1035,Z4596,Z1035,Z1035⟩,⟨(R Z1788 u39 39),Z5471,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2495 49),Z7017,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3722,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),Z4982,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1937,(R (R Z5627 u39 39) u103 103),Z1937,Z1937⟩,⟨(R u120 Z2673 120),(R (R Z7299 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z561,Z4128,Z561,Z561⟩,⟨Z1413,Z5139,Z1413,Z1413⟩,⟨Z2186,(R (R Z5970 u16 16) u80 80),Z2186,Z2186⟩,⟨Z2952,(R (R Z7471 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4318,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),Z5296,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2297 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7745,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3393,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,Z4415,Z933,Z933⟩,⟨(R u29 Z1567 29),Z5353,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2329,Z6857,Z2329,Z2329⟩⟩,⟨⟨(R u8 Z160 8),Z3589,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1119 u24 24),Z4703,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1829,Z5523,Z1829,Z1829⟩,⟨(R u49 Z2525 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z471,Z3800,Z471,Z471⟩,⟨Z1341,Z5023,Z1341,Z1341⟩,⟨Z1973,Z5688,Z1973,Z1973⟩,⟨Z2768,(R (R Z7404 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z595,Z4166,Z595,Z595⟩,⟨(R u60 Z1433 60),(R (R Z5200 u39 39) u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2225,(R (R Z6314 u16 16) u80 80),Z2225,Z2225⟩,⟨(R u60 Z3009 60),Z7518,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3454,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z992,(R (R Z4483 u39 39) u103 103),Z992,Z992⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5401,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2361 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3635,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,Z4931,Z1167,Z1167⟩,⟨Z1850,Z5554,Z1850,Z1850⟩,⟨(R u113 Z2557 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z503,Z3877,Z503,Z503⟩,⟨Z1359,Z5074,Z1359,Z1359⟩,⟨(R u109 Z2110 109),Z5733,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2817 120),(R (R Z7436 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4215,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1465 u124 124),Z5238,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u60 Z2248 60),Z6546,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3062 60),Z7688,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1022 88),Z4555,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1750,Z5445,Z1750,Z1750⟩,⟨(R u64 Z2449 64),Z6961,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R Z297 u72 72),Z3674,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4961,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1867,Z5603,Z1867,Z1867⟩,⟨(R u113 Z2614 113),Z7242,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z542,Z4087,Z542,Z542⟩,⟨Z1391,(R (R Z5107 u39 39) u103 103),Z1391,Z1391⟩,⟨Z2166,(R (R Z5791 u39 39) u103 103),Z2166,Z2166⟩,⟨Z2893,(R (R Z7455 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z745 u16 16),Z4270,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1489 93),Z5268,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2275,Z6759,Z2275,Z2275⟩,⟨Z3201,Z7716,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3538,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1056 29),Z4616,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1812 u103 103),Z5476,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2508 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3735,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1309,Z4992,Z1309,Z1309⟩,⟨Z1945,Z5645,Z1945,Z1945⟩,⟨(R u113 Z2708 113),Z7307,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z567,Z4134,Z567,Z567⟩,⟨(R u60 Z1417 60),Z5148,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2197,Z6035,Z2197,Z2197⟩,⟨(R u60 Z2959 60),(R (R Z7477 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4332,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),Z5322,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2302 45),Z6800,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7754,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3399,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,Z4431,Z954,Z954⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5368,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2333 45),Z6890,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z181,Z3595,Z181,Z181⟩,⟨(R u88 Z1125 88),(R (R Z4913 u39 39) u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1833,Z5533,Z1833,Z1833⟩,⟨(R u49 Z2529 49),Z7092,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z478,Z3817,Z478,Z478⟩,⟨Z1345,(R (R Z5031 u39 39) u103 103),Z1345,Z1345⟩,⟨Z2030,Z5712,Z2030,Z2030⟩,⟨(R u120 Z2774 120),(R (R Z7408 u16 16) u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z605,Z4172,Z605,Z605⟩,⟨Z1444,Z5211,Z1444,Z1444⟩,⟨Z2234,(R (R Z6326 u16 16) u80 80),Z2234,Z2234⟩,⟨(R u127 Z3043 127),Z7526,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z999,Z4507,Z999,Z999⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5422,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2365 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z247,Z3642,Z247,Z247⟩,⟨(R Z1172 u24 24),Z4939,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1854,(R (R Z5561 u39 39) u103 103),Z1854,Z1854⟩,⟨(R u49 Z2579 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z508,Z4051,Z508,Z508⟩,⟨Z1369,Z5086,Z1369,Z1369⟩,⟨Z2136,(R (R Z5753 u39 39) u103 103),Z2136,Z2136⟩,⟨(R u127 Z2828 127),(R (R Z7440 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4223 u39 39) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1472 29),Z5245,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2254 60),(R (R Z6716 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3066 60),Z7692,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨Z88,Z3505,Z88,Z88⟩,⟨(R u88 Z1027 88),Z4563,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1756,Z5455,Z1756,Z1756⟩,⟨Z2472,Z6984,Z2472,Z2472⟩⟩,⟨⟨(R u8 Z302 8),Z3710,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4968,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u109 Z1905 109),Z5611,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,Z7258,Z2628,Z2628⟩⟩,⟨⟨Z547,Z4095,Z547,Z547⟩,⟨Z1396,(R (R Z5119 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2176,(R (R Z5818 u39 39) u103 103),Z2176,Z2176⟩,⟨(R u113 Z2927 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z750,Z4280,Z750,Z750⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5277 u39 39) u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2283,(R (R Z6782 u16 16) u80 80),Z2283,Z2283⟩,⟨(R (R Z3207 u125 125) u128 128),Z7733,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3563,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),(R (R Z4630 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1817 u103 103),Z5488,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2512 113),Z7062,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3758,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1318,Z5002,Z1318,Z1318⟩,⟨Z1950,Z5658,Z1950,Z1950⟩,⟨(R u113 Z2720 113),Z7313,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z574,Z4146,Z574,Z574⟩,⟨Z1421,Z5158,Z1421,Z1421⟩,⟨Z2210,(R (R Z6110 u16 16) u80 80),Z2210,Z2210⟩,⟨Z2978,(R (R Z7484 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨Z900,(R (R Z4339 u39 39) u103 103),Z900,Z900⟩,⟨(R u93 Z1532 93),Z5330,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2308 45),Z6811,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3327,Z7773,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z967,Z4442,Z967,Z967⟩,⟨(R u93 Z1593 93),Z5377,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2337 45),Z6906,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3615,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1134 88),Z4921,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1837,Z5537,Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z7122,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z491,Z3830,Z491,Z491⟩,⟨Z1350,Z5042,Z1350,Z1350⟩,⟨(R u8 Z2048 8),Z5719,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2780,(R (R Z7415 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R Z612 u80 80),Z4190,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1451,Z5217,Z1451,Z1451⟩,⟨Z2238,(R (R Z6341 u16 16) u80 80),Z2238,Z2238⟩,⟨(R u60 Z3054 60),Z7547,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1009,(R (R Z4522 u39 39) u103 103),Z1009,Z1009⟩,⟨Z1712,Z5426,Z1712,Z1712⟩,⟨(R u45 Z2395 45),(R (R Z6943 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z267,Z3649,Z267,Z267⟩,⟨(R u88 Z1178 88),Z4947,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1858,Z5579,Z1858,Z1858⟩,⟨(R u49 Z2590 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z512,Z4070,Z512,Z512⟩,⟨Z1382,(R (R Z5094 u39 39) u103 103),Z1382,Z1382⟩,⟨Z2156,(R (R Z5762 u39 39) u103 103),Z2156,Z2156⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (R Z7445 u16 16) u80 80),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z696,Z4235,Z696,Z696⟩,⟨(R u29 Z1477 29),(R (R Z5250 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2259 60),(R (R Z6733 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7698,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3510,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1031,(R (R Z4591 u39 39) u103 103),Z1031,Z1031⟩,⟨Z1762,Z5462,Z1762,Z1762⟩,⟨(R (R Z2485 u80 80) u128 128),Z7009,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z343,Z3716,Z343,Z343⟩,⟨(R u29 Z1261 29),Z4974,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1924,Z5618,Z1924,Z1924⟩,⟨(R u120 Z2660 120),(R (R Z7293 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z556,Z4115,Z556,Z556⟩,⟨Z1408,Z5128,Z1408,Z1408⟩,⟨Z2182,(R (R Z5830 u39 39) u103 103),Z2182,Z2182⟩,⟨(R Z2942 u125 125),(R (R Z7465 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z773 u80 80),Z4306,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2291 u124 124),(R (R Z6786 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7738,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3569,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,(R (R Z4643 u39 39) u103 103),Z1095,Z1095⟩,⟨Z1821,Z5510,Z1821,Z1821⟩,⟨(R u113 Z2516 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3763,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,Z5006,Z1327,Z1327⟩,⟨Z1960,Z5667,Z1960,Z1960⟩,⟨Z2753,Z7343,Z2753,Z2753⟩⟩,⟨⟨Z585,Z4152,Z585,Z585⟩,⟨Z1425,(R (R Z5165 u39 39) u103 103),Z1425,Z1425⟩,⟨Z2214,(R (R Z6294 u16 16) u80 80),Z2214,Z2214⟩,⟨Z2991,Z7492,Z2991,Z2991⟩⟩,⟨⟨Z908,Z4362,Z908,Z908⟩,⟨(R u93 Z1536 93),Z5334,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2315 109),Z6839,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3337,Z7797,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,Z7821,(R u1 Z6 1)⟩,⟨Z930,Z4386,Z930,Z930⟩,⟨(R u29 Z1556 29),Z5347,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2322 109),Z6849,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u8 Z152 8),Z3577,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R Z1116 u24 24),Z4667,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1826,Z5519,Z1826,Z1826⟩,⟨Z2522,(R (R Z7077 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z447 65),Z3793,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,Z5016,Z1335,Z1335⟩,⟨Z1969,(R (R Z5681 u39 39) u103 103),Z1969,Z1969⟩,⟨(R Z2760 u56 56),(R (R Z7401 u16 16) u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4160 u39 39) u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1430,Z5185,Z1430,Z1430⟩,⟨Z2222,(R (R Z6310 u16 16) u80 80),Z2222,Z2222⟩,⟨Z2997,Z7515,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3439,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z988,Z4463,Z988,Z988⟩,⟨(R u88 Z1637 88),(R (R Z5392 u39 39) u103 103),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2358 109),Z6921,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3620,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1148,Z4926,Z1148,Z1148⟩,⟨Z1847,Z5549,Z1847,Z1847⟩,⟨(R u113 Z2554 113),Z7160,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z500,Z3868,Z500,Z500⟩,⟨Z1356,Z5064,Z1356,Z1356⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5727 u39 39) u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R Z7421 u16 16) u80 80),(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4207,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1462 u124 124),Z5230,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2244,Z6501,Z2244,Z2244⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7589,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,Z4535,Z1018,Z1018⟩,⟨Z1736,Z5441,Z1736,Z1736⟩,⟨(R u109 Z2421 109),Z6953,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3660,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1193,(R (R Z4958 u39 39) u103 103),Z1193,Z1193⟩,⟨Z1864,Z5599,Z1864,Z1864⟩,⟨(R u113 Z2605 113),Z7239,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z534,Z4079,Z534,Z534⟩,⟨Z1388,Z5103,Z1388,Z1388⟩,⟨Z2162,Z5781,Z2162,Z2162⟩,⟨(R u120 (R u88 Z2882 88) 120),(R (R Z7451 u16 16) u80 80),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R Z721 u80 80),Z4260,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1485 93),Z5261,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2270,Z6743,Z2270,Z2270⟩,⟨Z3158,Z7710,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3531,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1039,Z4599,Z1039,Z1039⟩,⟨Z1789,(R (R Z5473 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2505 49),Z7019,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3724,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),(R (R Z4983 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1938,(R (R Z5630 u39 39) u103 103),Z1938,Z1938⟩,⟨(R Z2678 u124 124),(R (R Z7300 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z562,Z4130,Z562,Z562⟩,⟨Z1414,(R (R Z5140 u39 39) u103 103),Z1414,Z1414⟩,⟨Z2187,Z5990,Z2187,Z2187⟩,⟨Z2953,(R (R Z7472 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4322,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1508 29),Z5298,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2298 45),Z6793,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7748,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3394,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,Z4422,Z934,Z934⟩,⟨(R u93 Z1580 93),Z5358,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2330 45),Z6863,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z165,Z3591,Z165,Z165⟩,⟨(R Z1121 u24 24),Z4904,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1830,(R (R Z5524 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u49 Z2526 49),Z7082,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z472,Z3810,Z472,Z472⟩,⟨Z1342,Z5027,Z1342,Z1342⟩,⟨Z1974,Z5693,Z1974,Z1974⟩,⟨(R u120 Z2771 120),(R (R Z7405 u16 16) u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z599,Z4167,Z599,Z599⟩,⟨Z1440,Z5202,Z1440,Z1440⟩,⟨Z2229,(R (R Z6315 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u127 Z3037 127),Z7519,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3455,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z993,Z4487,Z993,Z993⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5403,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2362 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3637,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1169 u24 24),Z4932,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1851,Z5557,Z1851,Z1851⟩,⟨(R u113 Z2558 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z504,Z3879,Z504,Z504⟩,⟨Z1360,(R (R Z5080 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u109 Z2115 109),Z5736,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7437 u16 16) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4218,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1469 29),(R (R Z5239 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2249,Z6579,Z2249,Z2249⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7689,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z4556,Z1023,Z1023⟩,⟨Z1752,(R (R Z5446 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u64 Z2452 64),Z6963,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z298,Z3675,Z298,Z298⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4964,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1868,Z5606,Z1868,Z1868⟩,⟨(R u113 Z2615 113),Z7243,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z543,Z4088,Z543,Z543⟩,⟨Z1393,Z5110,Z1393,Z1393⟩,⟨Z2173,(R (R Z5794 u39 39) u103 103),Z2173,Z2173⟩,⟨(R u49 Z2902 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z746 u16 16),Z4274,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2277,Z6761,Z2277,Z2277⟩,⟨Z3202,Z7720,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3539,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1057 29),(R (R Z4623 u39 39) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1813 u103 103),(R (R Z5482 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2509 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3737,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1310,(R (R Z4994 u39 39) u103 103),Z1310,Z1310⟩,⟨Z1946,Z5653,Z1946,Z1946⟩,⟨(R u113 Z2713 113),Z7309,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z568,Z4138,Z568,Z568⟩,⟨Z1418,(R (R Z5149 u39 39) u103 103),Z1418,Z1418⟩,⟨Z2198,(R (R Z6041 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u60 Z2961 60),(R (R Z7479 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4334,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1529 93),Z5325,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2303 45),Z6801,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3318,Z7756,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z959,Z4434,Z959,Z959⟩,⟨(R u93 Z1590 93),(R (R Z5374 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2334 45),Z6893,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z182,Z3596,Z182,Z182⟩,⟨Z1131,Z4915,Z1131,Z1131⟩,⟨Z1834,(R (R Z5534 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u49 Z2530 49),Z7096,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z483,Z3818,Z483,Z483⟩,⟨Z1347,(R (R Z5034 u39 39) u103 103),Z1347,Z1347⟩,⟨Z2041,Z5715,Z2041,Z2041⟩,⟨(R u120 Z2775 120),(R (R Z7409 u16 16) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z606,Z4182,Z606,Z606⟩,⟨Z1445,Z5212,Z1445,Z1445⟩,⟨Z2235,(R (R Z6330 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u127 Z3044 127),Z7532,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,Z4515,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5423 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2382,(R (R Z6940 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u8 Z261 8),Z3644,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1173 u24 24),Z4940,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1855,(R (R Z5564 u39 39) u103 103),Z1855,Z1855⟩,⟨(R u49 Z2587 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z509,Z4055,Z509,Z509⟩,⟨Z1374,Z5088,Z1374,Z1374⟩,⟨Z2150,Z5756,Z2150,Z2150⟩,⟨(R u127 Z2831 127),(R (R Z7441 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4224 u39 39) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1473 29),Z5247,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2255,Z6717,Z2255,Z2255⟩,⟨(R u60 Z3067 60),Z7694,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1028 88),Z4571,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1759,(R (R Z5456 u39 39) u103 103),Z1759,Z1759⟩,⟨(R Z2482 u128 128),Z6987,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u8 Z303 8),Z3712,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R Z4971 u39 39) u103 103),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u109 Z1906 109),Z5612,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u60 Z2637 60),Z7269,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z548,Z4099,Z548,Z548⟩,⟨Z1402,Z5122,Z1402,Z1402⟩,⟨Z2177,(R (R Z5821 u39 39) u103 103),Z2177,Z2177⟩,⟨(R u113 Z2928 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z767,(R (R Z4284 u39 39) u103 103),Z767,Z767⟩,⟨Z1500,Z5280,Z1500,Z1500⟩,⟨Z2286,(R (R Z6783 u16 16) u80 80),Z2286,Z2286⟩,⟨(R (R Z3208 u125 125) u128 128),Z7734,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),(R (R Z4631 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,Z5489,Z1818,Z1818⟩,⟨(R u113 Z2513 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3759,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1321,Z5003,Z1321,Z1321⟩,⟨Z1951,Z5663,Z1951,Z1951⟩,⟨(R Z2731 u125 125),Z7314,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z579,Z4147,Z579,Z579⟩,⟨(R u60 Z1422 60),Z5159,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2211,(R (R Z6111 u16 16) u80 80),Z2211,Z2211⟩,⟨Z2979,(R (R Z7486 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z901,(R (R Z4340 u39 39) u103 103),Z901,Z901⟩,⟨(R u93 Z1533 93),Z5331,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2312 45),Z6812,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3328,Z7776,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3432,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z983,Z4443,Z983,Z983⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5380,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2338 45),Z6907,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3616,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1135 88),Z4922,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1838,Z5540,Z1838,Z1838⟩,⟨(R u113 Z2550 113),Z7128,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z492,Z3841,Z492,Z492⟩,⟨Z1351,Z5049,Z1351,Z1351⟩,⟨Z2067,Z5720,Z2067,Z2067⟩,⟨Z2785,(R (R Z7416 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R Z613 u80 80),Z4194,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1453,Z5223,Z1453,Z1453⟩,⟨Z2239,(R (R Z6342 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u60 Z3055 60),Z7550,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1010 u24 24),(R (R Z4523 u39 39) u103 103),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1723,Z5432,Z1723,Z1723⟩,⟨(R u109 Z2409 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z282,Z3651,Z282,Z282⟩,⟨(R u88 Z1179 88),Z4950,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1859,Z5587,Z1859,Z1859⟩,⟨(R u49 Z2591 49),Z7206,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z518,Z4071,Z518,Z518⟩,⟨Z1383,Z5095,Z1383,Z1383⟩,⟨Z2157,(R (R Z5763 u39 39) u103 103),Z2157,Z2157⟩,⟨(R u120 Z2872 120),(R (R Z7446 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z714,Z4247,Z714,Z714⟩,⟨(R u29 Z1478 29),Z5253,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u60 Z2261 60),Z6734,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7699,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3512,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1032 88),(R (R Z4592 u39 39) u103 103),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1763,Z5464,Z1763,Z1763⟩,⟨(R (R Z2486 u80 80) u128 128),Z7010,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z347 u72 72),Z3718,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1281 93),Z4977,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1930,Z5620,Z1930,Z1930⟩,⟨(R u120 Z2661 120),(R (R Z7294 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z557,Z4122,Z557,Z557⟩,⟨Z1409,(R (R Z5130 u39 39) u103 103),Z1409,Z1409⟩,⟨Z2183,Z5838,Z2183,Z2183⟩,⟨Z2946,(R (R Z7466 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z774 u80 80),Z4307,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z5290 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2292 u124 124),(R (R Z6787 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7739,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3570,Z141,Z141⟩,⟨Z1101,(R (R Z4644 u39 39) u103 103),Z1101,Z1101⟩,⟨Z1822,Z5511,Z1822,Z1822⟩,⟨(R u113 Z2517 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3765,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1328,Z5007,Z1328,Z1328⟩,⟨Z1961,Z5670,Z1961,Z1961⟩,⟨Z2754,Z7345,Z2754,Z2754⟩⟩,⟨⟨(R Z586 u16 16),Z4154,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1426 60),(R (R Z5166 u39 39) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2217,(R (R Z6297 u16 16) u80 80),Z2217,Z2217⟩,⟨(R Z2993 u124 124),Z7494,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z920,Z4363,Z920,Z920⟩,⟨Z1552,Z5335,Z1552,Z1552⟩,⟨(R u109 Z2317 109),Z6840,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3339,Z7798,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3359,Z7830,(R u1 Z15 1)⟩,⟨Z931,(R (R Z4390 u39 39) u103 103),Z931,Z931⟩,⟨(R u29 Z1564 29),Z5350,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2326 109),Z6850,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u8 Z158 8),Z3578,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1117 u24 24),Z4675,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1827,Z5521,Z1827,Z1827⟩,⟨(R u49 Z2523 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z459,Z3794,Z459,Z459⟩,⟨Z1336,Z5019,Z1336,Z1336⟩,⟨Z1971,(R (R Z5682 u39 39) u103 103),Z1971,Z1971⟩,⟨(R u120 Z2762 120),(R (R Z7402 u16 16) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z593,Z4162,Z593,Z593⟩,⟨(R u60 Z1431 60),Z5197,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2223,(R (R Z6311 u16 16) u80 80),Z2223,Z2223⟩,⟨(R Z2998 u124 124),Z7516,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3451,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,Z4470,Z989,Z989⟩,⟨(R u88 Z1643 88),(R (R Z5395 u39 39) u103 103),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2359 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3632,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1165,Z4927,Z1165,Z1165⟩,⟨Z1848,(R (R Z5551 u39 39) u103 103),Z1848,Z1848⟩,⟨(R u113 Z2555 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z501,Z3875,Z501,Z501⟩,⟨Z1357,(R (R Z5065 u39 39) u103 103),Z1357,Z1357⟩,⟨(R u45 Z2084 45),(R (R Z5730 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R Z7434 u16 16) u80 80),(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4210,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1463 u124 124),Z5236,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u60 Z2245 60),Z6503,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3060 60),Z7592,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1020 88),Z4546,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1737,Z5443,Z1737,Z1737⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6954,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R Z295 u72 72),Z3671,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4959,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1865,(R (R Z5600 u39 39) u103 103),Z1865,Z1865⟩,⟨(R u113 Z2612 113),Z7240,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z536,Z4083,Z536,Z536⟩,⟨Z1389,Z5104,Z1389,Z1389⟩,⟨Z2164,(R (R Z5789 u39 39) u103 103),Z2164,Z2164⟩,⟨(R u120 (R u88 Z2885 88) 120),(R (R Z7453 u16 16) u80 80),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z722,Z4262,Z722,Z722⟩,⟨(R u93 Z1486 93),Z5263,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2272,Z6745,Z2272,Z2272⟩,⟨(R u64 Z3169 64),Z7712,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3533,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1042,Z4603,Z1042,Z1042⟩,⟨(R Z1791 u39 39),Z5474,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2506 113),Z7022,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3726,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1304,Z4986,Z1304,Z1304⟩,⟨Z1940,Z5632,Z1940,Z1940⟩,⟨Z2681,(R (R Z7303 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z563,Z4131,Z563,Z563⟩,⟨Z1415,Z5141,Z1415,Z1415⟩,⟨Z2188,Z6002,Z2188,Z2188⟩,⟨Z2956,(R (R Z7474 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4326,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),Z5305,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2299 45),Z6795,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7749,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z4426,Z936,Z936⟩,⟨(R u93 Z1581 93),Z5363,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2331 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z176,Z3593,Z176,Z176⟩,⟨(R u88 Z1122 88),Z4906,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1831,Z5527,Z1831,Z1831⟩,⟨(R u49 Z2527 49),Z7084,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z475,Z3811,Z475,Z475⟩,⟨Z1343,(R (R Z5029 u39 39) u103 103),Z1343,Z1343⟩,⟨Z1975,Z5700,Z1975,Z1975⟩,⟨(R u120 Z2772 120),(R (R Z7406 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z600,Z4170,Z600,Z600⟩,⟨Z1441,Z5203,Z1441,Z1441⟩,⟨Z2231,(R (R Z6318 u16 16) u80 80),Z2231,Z2231⟩,⟨(R u127 Z3038 127),Z7520,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z997,Z4491,Z997,Z997⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5410,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2363 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1170 u24 24),Z4935,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1852,(R (R Z5559 u39 39) u103 103),Z1852,Z1852⟩,⟨(R u49 Z2576 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z506,Z3881,Z506,Z506⟩,⟨Z1362,Z5081,Z1362,Z1362⟩,⟨(R u109 Z2116 109),Z5738,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2820 120),(R (R Z7438 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4219,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),Z5240,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2250 60),Z6630,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7690,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,(R (R Z4559 u39 39) u103 103),Z1025,Z1025⟩,⟨Z1753,Z5449,Z1753,Z1753⟩,⟨(R Z2457 u16 16),Z6966,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z299 u72 72),Z3707,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u88 Z1238 88),Z4966,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1869,Z5608,Z1869,Z1869⟩,⟨(R u113 Z2616 113),Z7245,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z544,(R (R Z4091 u39 39) u103 103),Z544,Z544⟩,⟨Z1394,Z5116,Z1394,Z1394⟩,⟨Z2174,Z5797,Z2174,Z2174⟩,⟨Z2916,(R (R Z7458 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨(R Z747 u16 16),Z4275,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1491 93),Z5272,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2279,(R (R Z6779 u16 16) u80 80),Z2279,Z2279⟩,⟨(R (R Z3205 u125 125) u128 128),Z7721,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),(R (R Z4624 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1814 u103 103),(R (R Z5483 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2510 113),Z7057,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3738,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1315,Z4997,Z1315,Z1315⟩,⟨Z1947,Z5654,Z1947,Z1947⟩,⟨(R u113 Z2714 113),Z7310,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z569,Z4139,Z569,Z569⟩,⟨Z1419,Z5152,Z1419,Z1419⟩,⟨Z2199,(R (R Z6042 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u60 Z2962 60),(R (R Z7480 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z883,Z4336,Z883,Z883⟩,⟨(R u93 Z1530 93),Z5327,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2304 45),Z6803,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3319,Z7769,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3422,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,(R (R Z4438 u39 39) u103 103),Z960,Z960⟩,⟨(R u93 Z1591 93),Z5375,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2335 45),Z6896,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z183,Z3613,Z183,Z183⟩,⟨(R u88 Z1132 88),Z4916,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1835,Z5535,Z1835,Z1835⟩,⟨(R u49 Z2531 49),Z7101,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z486,Z3821,Z486,Z486⟩,⟨Z1348,Z5036,Z1348,Z1348⟩,⟨(R u8 Z2043 8),(R (R Z5717 u39 39) u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 Z2776 120),(R (R Z7412 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z607,Z4183,Z607,Z607⟩,⟨Z1447,Z5213,Z1447,Z1447⟩,⟨Z2236,(R (R Z6337 u16 16) u80 80),Z2236,Z2236⟩,⟨(R Z3049 u124 124),Z7533,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,Z4518,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5424,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2383 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3645,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u88 Z1175 88),Z4941,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1856,Z5567,Z1856,Z1856⟩,⟨(R u49 Z2588 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z510,Z4058,Z510,Z510⟩,⟨Z1380,Z5091,Z1380,Z1380⟩,⟨Z2151,Z5759,Z2151,Z2151⟩,⟨(R u120 Z2867 120),(R (R Z7442 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z694 u16 16),Z4227,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1474 29),Z5248,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2256 60),Z6720,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3068 60),Z7695,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3508,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1029,Z4582,Z1029,Z1029⟩,⟨Z1760,Z5457,Z1760,Z1760⟩,⟨(R Z2483 u80 80),Z6994,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u8 Z308 8),Z3713,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z4972,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u109 Z1917 109),Z5615,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u60 Z2648 60),Z7272,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z551,Z4103,Z551,Z551⟩,⟨Z1406,Z5125,Z1406,Z1406⟩,⟨Z2178,(R (R Z5823 u39 39) u103 103),Z2178,Z2178⟩,⟨(R u113 Z2933 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z771 u80 80),Z4294,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5285 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2289 u124 124),(R (R Z6784 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3209 u125 125),Z7735,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),(R (R Z4632 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1819,Z5494,Z1819,Z1819⟩,⟨(R u113 Z2514 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3760,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1322,(R (R Z5004 u39 39) u103 103),Z1322,Z1322⟩,⟨Z1954,(R (R Z5664 u39 39) u103 103),Z1954,Z1954⟩,⟨Z2734,Z7318,Z2734,Z2734⟩⟩,⟨⟨Z580,Z4150,Z580,Z580⟩,⟨(R u60 Z1423 60),Z5160,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2212,Z6117,Z2212,Z2212⟩,⟨Z2989,Z7490,Z2989,Z2989⟩⟩,⟨⟨Z906,Z4350,Z906,Z906⟩,⟨(R u93 Z1534 93),(R (R Z5332 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2313 109),Z6831,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3333,Z7779,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3433,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z984,Z4450,Z984,Z984⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5382 u39 39) u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2339 45),Z6910,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3617,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1137 88),Z4923,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1840,Z5542,Z1840,Z1840⟩,⟨(R u113 Z2551 113),Z7134,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z496,Z3854,Z496,Z496⟩,⟨Z1353,Z5058,Z1353,Z1353⟩,⟨(R u120 Z2068 120),Z5723,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2787,(R (R Z7417 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z614 u80 80),Z4198,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1456,Z5224,Z1456,Z1456⟩,⟨Z2240,(R (R Z6343 u16 16) u80 80),Z2240,Z2240⟩,⟨(R u60 Z3056 60),Z7555,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1011 u24 24),(R (R Z4524 u39 39) u103 103),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1733,Z5434,Z1733,Z1733⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6948,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z290,Z3653,Z290,Z290⟩,⟨(R u88 Z1180 88),Z4952,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1860,Z5588,Z1860,Z1860⟩,⟨(R u113 Z2602 113),Z7208,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z519,Z4074,Z519,Z519⟩,⟨Z1384,Z5096,Z1384,Z1384⟩,⟨Z2158,(R (R Z5766 u39 39) u103 103),Z2158,Z2158⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (R Z7447 u16 16) u80 80),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R Z718 u80 80),Z4254,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1479 29),Z5256,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u60 Z2262 60),Z6735,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3072 60),Z7706,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3527,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1033 88),Z4594,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1765,(R (R Z5465 u39 39) u103 103),Z1765,Z1765⟩,⟨(R (R Z2487 u80 80) u128 128),Z7011,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3719,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),Z4979,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1931,(R (R Z5625 u39 39) u103 103),Z1931,Z1931⟩,⟨(R u120 Z2666 120),(R (R Z7296 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z559,Z4123,Z559,Z559⟩,⟨Z1410,Z5133,Z1410,Z1410⟩,⟨Z2184,Z5845,Z2184,Z2184⟩,⟨(R u60 Z2947 60),(R (R Z7468 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z776,Z4308,Z776,Z776⟩,⟨(R u29 Z1505 29),Z5292,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2293 u124 124),(R (R Z6788 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7741,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3572,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1102,Z4651,Z1102,Z1102⟩,⟨Z1823,Z5512,Z1823,Z1823⟩,⟨(R u113 Z2518 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3767,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1329,Z5010,Z1329,Z1329⟩,⟨Z1962,(R (R Z5672 u39 39) u103 103),Z1962,Z1962⟩,⟨(R Z2755 u56 56),Z7379,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z587 u16 16),Z4155,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1427,(R (R Z5167 u39 39) u103 103),Z1427,Z1427⟩,⟨Z2218,(R (R Z6298 u16 16) u80 80),Z2218,Z2218⟩,⟨(R Z2994 u124 124),Z7495,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z923,Z4370,Z923,Z923⟩,⟨Z1553,Z5341,Z1553,Z1553⟩,⟨(R u109 Z2318 109),Z6841,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3341,Z7805,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3392,Z7840,(R u1 Z18 1)⟩,⟨Z932,(R (R Z4392 u39 39) u103 103),Z932,Z932⟩,⟨(R u29 Z1565 29),Z5352,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6856,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u8 Z159 8),Z3579,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1118 u24 24),Z4687,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1828,Z5522,Z1828,Z1828⟩,⟨(R u49 Z2524 49),(R (R Z7079 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z465,Z3799,Z465,Z465⟩,⟨Z1337,(R (R Z5021 u39 39) u103 103),Z1337,Z1337⟩,⟨Z1972,(R (R Z5685 u39 39) u103 103),Z1972,Z1972⟩,⟨(R u120 Z2763 120),(R (R Z7403 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z594,Z4163,Z594,Z594⟩,⟨(R u60 Z1432 60),Z5198,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2224,(R (R Z6313 u16 16) u80 80),Z2224,Z2224⟩,⟨Z2999,Z7517,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z35,Z3452,Z35,Z35⟩,⟨Z991,Z4471,Z991,Z991⟩,⟨(R (R Z1655 u80 80) u128 128),Z5398,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2360 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3633,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1166,(R (R Z4929 u39 39) u103 103),Z1166,Z1166⟩,⟨Z1849,Z5552,Z1849,Z1849⟩,⟨(R u113 Z2556 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z502,Z3876,Z502,Z502⟩,⟨Z1358,Z5068,Z1358,Z1358⟩,⟨(R u45 Z2089 45),Z5732,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7435 u16 16) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4211,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1464 u124 124),Z5237,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2246,Z6542,Z2246,Z2246⟩,⟨(R u60 Z3061 60),Z7612,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1021 88),Z4547,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1749,Z5444,Z1749,Z1749⟩,⟨Z2435,Z6960,Z2435,Z2435⟩⟩,⟨⟨(R Z296 u72 72),Z3672,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u88 Z1232 88),Z4960,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1866,Z5601,Z1866,Z1866⟩,⟨(R u113 Z2613 113),Z7241,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z539,Z4086,Z539,Z539⟩,⟨Z1390,Z5106,Z1390,Z1390⟩,⟨Z2165,(R (R Z5790 u39 39) u103 103),Z2165,Z2165⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7454 u16 16) u80 80),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z724,Z4266,Z724,Z724⟩,⟨(R u93 Z1487 93),Z5266,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2273,(R (R Z6749 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3183,Z7715,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),Z4615,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1800,Z5475,Z1800,Z1800⟩,⟨(R u113 Z2507 113),Z7024,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3733,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1307,Z4991,Z1307,Z1307⟩,⟨Z1943,Z5633,Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z565,Z4132,Z565,Z565⟩,⟨Z1416,Z5143,Z1416,Z1416⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨(R u60 Z2958 60),(R (R Z7476 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4331,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1510 29),(R (R Z5319 u39 39) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2300 45),Z6799,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3280 64),Z7751,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3397,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z4427,Z941,Z941⟩,⟨(R u93 Z1582 93),(R (R Z5365 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2332 45),Z6887,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z177,Z3594,Z177,Z177⟩,⟨(R u88 Z1124 88),Z4909,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1832,Z5530,Z1832,Z1832⟩,⟨(R u49 Z2528 49),Z7089,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z476,Z3813,Z476,Z476⟩,⟨Z1344,(R (R Z5030 u39 39) u103 103),Z1344,Z1344⟩,⟨Z1976,(R (R Z5709 u39 39) u103 103),Z1976,Z1976⟩,⟨(R u120 Z2773 120),(R (R Z7407 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z601,Z4171,Z601,Z601⟩,⟨Z1442,Z5209,Z1442,Z1442⟩,⟨Z2232,(R (R Z6321 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u127 Z3042 127),Z7525,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z998,Z4495,Z998,Z998⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5421,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2364 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1171 u24 24),Z4937,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1853,(R (R Z5560 u39 39) u103 103),Z1853,Z1853⟩,⟨(R u49 Z2578 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z507,Z4050,Z507,Z507⟩,⟨Z1368,Z5083,Z1368,Z1368⟩,⟨Z2133,Z5745,Z2133,Z2133⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z7439 u16 16) u80 80),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨Z671,(R (R Z4222 u39 39) u103 103),Z671,Z671⟩,⟨(R u29 Z1471 29),Z5242,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2252 60),Z6714,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7691,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1026 88),(R (R Z4560 u39 39) u103 103),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1755,Z5452,Z1755,Z1755⟩,⟨Z2466,Z6982,Z2466,Z2466⟩⟩,⟨⟨Z300,Z3708,Z300,Z300⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4967,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1870,Z5610,Z1870,Z1870⟩,⟨(R u113 Z2617 113),Z7250,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z545,(R (R Z4092 u39 39) u103 103),Z545,Z545⟩,⟨Z1395,Z5118,Z1395,Z1395⟩,⟨Z2175,Z5809,Z2175,Z2175⟩,⟨(R u113 Z2921 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4278,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1493 93),Z5275,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2281,(R (R Z6780 u16 16) u80 80),Z2281,Z2281⟩,⟨(R (R Z3206 u125 125) u128 128),Z7730,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3542,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),(R (R Z4627 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,(R (R Z5486 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2511 113),Z7061,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3756,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1316,Z5000,Z1316,Z1316⟩,⟨Z1948,(R (R Z5655 u39 39) u103 103),Z1948,Z1948⟩,⟨(R u113 Z2719 113),Z7311,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z573,Z4142,Z573,Z573⟩,⟨(R u60 Z1420 60),(R (R Z5157 u39 39) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2209,(R (R Z6043 u16 16) u80 80),Z2209,Z2209⟩,⟨Z2965,(R (R Z7481 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z894,(R (R Z4338 u39 39) u103 103),Z894,Z894⟩,⟨(R u93 Z1531 93),Z5328,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2305 45),Z6807,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3320,Z7770,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3424,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z962,(R (R Z4439 u39 39) u103 103),Z962,Z962⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5376,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2336 45),(R (R Z6902 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z187,Z3614,Z187,Z187⟩,⟨(R u88 Z1133 88),Z4919,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1836,Z5536,Z1836,Z1836⟩,⟨(R u49 Z2532 49),Z7120,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z489,Z3823,Z489,Z489⟩,⟨Z1349,Z5037,Z1349,Z1349⟩,⟨(R u8 Z2045 8),Z5718,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2777,(R (R Z7414 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z611,Z4184,Z611,Z611⟩,⟨Z1450,(R (R Z5214 u39 39) u103 103),Z1450,Z1450⟩,⟨Z2237,(R (R Z6338 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7546,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,Z4519,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5425,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2386 45),(R (R Z6942 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3647,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u88 Z1177 88),Z4942,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1857,Z5572,Z1857,Z1857⟩,⟨(R u49 Z2589 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z511,Z4062,Z511,Z511⟩,⟨Z1381,Z5093,Z1381,Z1381⟩,⟨Z2152,(R (R Z5761 u39 39) u103 103),Z2152,Z2152⟩,⟨(R u120 Z2869 120),(R (R Z7444 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z695 u16 16),Z4231,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1476 29),Z5249,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 Z2258 60),Z6728,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7697,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3509,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1030,Z4583,Z1030,Z1030⟩,⟨Z1761,Z5459,Z1761,Z1761⟩,⟨(R (R Z2484 u80 80) u128 128),Z6995,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z340,Z3715,Z340,Z340⟩,⟨(R u29 Z1255 29),Z4973,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1920 u103 103),(R (R Z5617 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2651 u56 56),Z7273,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z555,Z4114,Z555,Z555⟩,⟨Z1407,Z5127,Z1407,Z1407⟩,⟨Z2181,(R (R Z5826 u39 39) u103 103),Z2181,Z2181⟩,⟨(R u113 Z2934 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z772 u80 80),Z4296,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2290,(R (R Z6785 u16 16) u80 80),Z2290,Z2290⟩,⟨(R u127 Z3255 127),Z7736,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3568,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1091,(R (R Z4642 u39 39) u103 103),Z1091,Z1091⟩,⟨Z1820,Z5501,Z1820,Z1820⟩,⟨(R u113 Z2515 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z406,Z3761,Z406,Z406⟩,⟨Z1323,Z5005,Z1323,Z1323⟩,⟨Z1957,Z5666,Z1957,Z1957⟩,⟨Z2744,Z7325,Z2744,Z2744⟩⟩,⟨⟨Z581,Z4151,Z581,Z581⟩,⟨Z1424,Z5163,Z1424,Z1424⟩,⟨Z2213,(R (R Z6234 u16 16) u80 80),Z2213,Z2213⟩,⟨Z2990,Z7491,Z2990,Z2990⟩⟩,⟨⟨Z907,Z4351,Z907,Z907⟩,⟨(R u93 Z1535 93),Z5333,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2314 109),Z6833,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3335,Z7784,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3434,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z985,Z4451,Z985,Z985⟩,⟨Z1606,Z5385,Z1606,Z1606⟩,⟨(R u109 Z2356 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z191,Z3618,Z191,Z191⟩,⟨Z1140,Z4924,Z1140,Z1140⟩,⟨Z1845,(R (R Z5543 u39 39) u103 103),Z1845,Z1845⟩,⟨(R u113 Z2552 113),Z7152,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z497,Z3861,Z497,Z497⟩,⟨Z1354,Z5061,Z1354,Z1354⟩,⟨(R u120 Z2070 120),(R (R Z5725 u39 39) u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R Z7418 u16 16) u80 80),(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R Z616 u80 80),Z4202,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1460,Z5225,Z1460,Z1460⟩,⟨Z2242,Z6351,Z2242,Z2242⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7578,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1015 u24 24),Z4527,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1734,(R (R Z5435 u39 39) u103 103),Z1734,Z1734⟩,⟨(R u109 Z2412 109),Z6949,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z291,Z3654,Z291,Z291⟩,⟨(R u88 Z1181 88),Z4954,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1862,(R (R Z5590 u39 39) u103 103),Z1862,Z1862⟩,⟨(R u113 Z2603 113),Z7209,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z522,Z4075,Z522,Z522⟩,⟨Z1385,Z5097,Z1385,Z1385⟩,⟨Z2159,Z5769,Z2159,Z2159⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R Z7448 u16 16) u80 80),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R Z719 u80 80),Z4256,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1483 29),Z5259,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2264,Z6737,Z2264,Z2264⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7707,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3528,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1034 88),Z4595,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1787 u39 39),Z5468,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2491 49),Z7013,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3721,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),Z4980,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1936,(R (R Z5626 u39 39) u103 103),Z1936,Z1936⟩,⟨(R u120 Z2667 120),(R (R Z7298 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z560,Z4126,Z560,Z560⟩,⟨Z1411,Z5136,Z1411,Z1411⟩,⟨Z2185,Z5855,Z2185,Z2185⟩,⟨(R u60 Z2950 60),(R (R Z7469 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4314,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),Z5293,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2294 u124 124),(R (R Z6790 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7742,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3574,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1113,Z4655,Z1113,Z1113⟩,⟨Z1824,(R (R Z5513 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u113 Z2519 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3773,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,(R (R Z5013 u39 39) u103 103),Z1330,Z1330⟩,⟨Z1963,Z5675,Z1963,Z1963⟩,⟨(R Z2757 u56 56),(R (R Z7398 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z588 u16 16),Z4156,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1428 60),(R (R Z5170 u39 39) u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2219,(R (R Z6307 u16 16) u80 80),Z2219,Z2219⟩,⟨(R Z2995 u124 124),Z7512,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z924,Z4378,Z924,Z924⟩,⟨(R u29 Z1554 29),Z5342,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2319 109),Z6842,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,Z7815,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29127 ok29127)
