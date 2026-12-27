import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s35205 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 7969732107153134878732) (lf 57349)) (node (lf 59926403964965) (lf 95662746656814) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 1116988375568859164) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 2007269) (lf 1117024663345430614) (lf 2007269) (lf 2007269))) (node (node (lf 5033271307) (lf 3522881) (lf 8560181040999756775438) (lf 5033271307)) (node (lf 31339638579237) (lf 1080976068271767619) (lf 31339638579237) (lf 31339638579237)) (node (lf 131956429430984) (lf 963857187447881758) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057873101) (lf 936826793187565582) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10182836931262867980292) (lf 3342709) (lf 8560036937906308562980) (lf 10182836931262867980292)) (node (lf 12953526453) (lf 100066161770526) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348809) (lf 7896071250339426730030) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443662547) (lf 1130537658029604902) (lf 16443662547) (lf 16443662547))) (node (node (lf 15100797085) (lf 783712101566103580) (lf 8707908156658962727000) (lf 15100797085)) (node (lf 17114341567) (lf 12885540928) (lf 17114341567) (lf 17114341567)) (node (lf 16980353229) (lf 7896125303430559924288) (lf 16980353229) (lf 16980353229)) (node (lf 136905641238745) (lf 5460875831733246869512) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 729663413244969092) (lf 3391773) (lf 9076734909961325903884) (lf 729663413244969092)) (node (lf 103915460010125) (lf 1008905279020490804) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980237) (lf 1008892084881047580) (lf 13758980237) (lf 13758980237)) (node (lf 15638257863) (lf 1130481580922486792) (lf 15638257863) (lf 15638257863))) (node (node (lf 5167751181) (lf 3457359) (lf 8781713106670514438158) (lf 5167751181)) (node (lf 134702859493557) (lf 1080980466318344259) (lf 134702859493557) (lf 134702859493557)) (node (lf 12544308438262509879316) (lf 6715398563727063498796) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9298240007368016167084) (lf 1130504671472320532) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10256632915856606773254) (lf 3473791) (lf 8560262117887677497380) (lf 10256632915856606773254)) (node (lf 1548443) (lf 109962706092076) (lf 1548443) (lf 1548443)) (node (lf 136904298930377) (lf 9371909855430677545006) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104933028069) (lf 1044943975603830854) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1351717) (lf 136350381867036) (lf 1351717) (lf 1351717)) (node (lf 15369609417) (lf 139651399532616) (lf 15369609417) (lf 15369609417)) (node (lf 15101321375) (lf 9371954901322555981888) (lf 15101321375) (lf 15101321375)) (node (lf 2056435) (lf 8559964864919107715080) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1351813) (lf 3211559) (lf 7674521152677973508110) (lf 1351813)) (node (lf 16040452267) (lf 1135007172595253302) (lf 16040452267) (lf 16040452267)) (node (lf 100949364644900102929465414) (lf 6641611579735509680158) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905372803303) (lf 1130537656016338952) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3154370575) (lf 3277145) (lf 8707800032884510294036) (lf 3154370575)) (node (lf 30239992635415) (lf 1144037459110920259) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 7822284272944942678060) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192058031) (lf 1130504671606538262) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 237595) (lf 12215148598) (lf 9076861025044543668262) (lf 237595)) (node (lf 4362575901) (lf 116559910174766) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 8855355988668131672116) (lf 1810643) (lf 1810643)) (node (lf 69826975260727) (lf 1062968269717995608) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10847144912192639614982) (lf 954849988058832926) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768159698950) (lf 117661971955796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 827459) (lf 8265096220299510841420) (lf 827459) (lf 827459)) (node (lf 1148555360443678942) (lf 7969930263337716285448) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10134610055) (lf 3359031) (lf 7305658328797149446158) (lf 10134610055)) (node (lf 1581229) (lf 1135012667535679552) (lf 1581229) (lf 1581229)) (node (lf 7583965263) (lf 7896017198347805163550) (lf 7583965263) (lf 7583965263)) (node (lf 15906726059) (lf 1130537656284774412) (lf 15906726059) (lf 15906726059))) (node (node (lf 149534520999944) (lf 3309923) (lf 7674737329858134196246) (lf 149534520999944)) (node (lf 9076653869361651925158) (lf 98966515908636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 9371954890327439704108) (lf 135804116164807) (lf 135804116164807)) (node (lf 7584194665) (lf 1130517866685792292) (lf 7584194665) (lf 7584194665))) (node (node (lf 12684861581) (lf 15033720928) (lf 8707908146763358076998) (lf 12684861581)) (node (lf 16980091037) (lf 16644472884) (lf 16980091037) (lf 16980091037)) (node (lf 6510321741) (lf 963870381587415094) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421719) (lf 1130538762238869612) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1908901) (lf 918828887084392492) (lf 1908901) (lf 1908901)) (node (lf 57729796874249) (lf 138554572243056) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925283) (lf 1144031961552699470) (lf 1925283) (lf 1925283)) (node (lf 1729451534465237056) (lf 6051171644292049518604) (lf 1729451534465237056) (lf 1729451534465237056))))) (node (node (node (node (lf 548871) (lf 3408145) (lf 9002749775282748817420) (lf 548871)) (node (lf 11068532865973856059428) (lf 1080959575597277230) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13758980235) (lf 8264952078723155656732) (lf 13758980235) (lf 13758980235)) (node (lf 7449944167) (lf 1117024664016519264) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 3260743) (lf 7969930266636251168782) (lf 13624254603)) (node (lf 31339638464533) (lf 1144026466477916236) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839151123) (lf 1134993975838097438) (lf 5839151123) (lf 5839151123)) (node (lf 130307900154029) (lf 1130531059349127182) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339626117) (lf 3309943) (lf 8560118002699601379364) (lf 99516339626117)) (node (lf 1116998273120780468) (lf 10603839518) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1549287205854937160) (lf 8265060175009817395246) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16309182643) (lf 1130522266074546232) (lf 16309182643) (lf 16309182643))) (node (node (lf 15033680028) (lf 864776894858919964) (lf 9076861061328427384936) (lf 15033680028)) (node (lf 12819226783) (lf 131954281152576) (lf 12819226783) (lf 12819226783)) (node (lf 6510338135) (lf 1008911876090347584) (lf 6510338135) (lf 6510338135)) (node (lf 1121531563521933528) (lf 7969633025762309292040) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 8707908114877520871436) (lf 2483101701)) (node (lf 25841409253391) (lf 864791194952532022) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432077) (lf 1117010365801742364) (lf 14027432077) (lf 14027432077)) (node (lf 16040911015) (lf 1130504670667014152) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049477) (lf 3244369) (lf 7305649324896429572116) (lf 95118293049477)) (node (lf 6936804533563976614036) (lf 1135023662652096579) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916693) (lf 7895990184446622285868) (lf 14295916693) (lf 14295916693)) (node (lf 69826572574799) (lf 1130531059751780372) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10256777044239291965446) (lf 3244417) (lf 9076843009546522525732) (lf 10256777044239291965446)) (node (lf 1564827) (lf 117659287601196) (lf 1564827) (lf 1564827)) (node (lf 778333) (lf 9371954891426951331886) (lf 778333) (lf 778333)) (node (lf 136905641205941) (lf 1130533262130511942) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10773348923200854310916) (lf 1144003926019784732) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14295867525) (lf 123158993305676) (lf 14295867525) (lf 14295867525)) (node (lf 1843297) (lf 1135043458425126976) (lf 1843297) (lf 1843297)) (node (lf 8389369917) (lf 8707601867903835865096) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 2617319431) (lf 3375405) (lf 8781325797102559870990) (lf 2617319431)) (node (lf 12819226767) (lf 105564055650368) (lf 12819226767) (lf 12819226767)) (node (lf 100949364644900102929432590) (lf 7822203200455068467230) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905372803301) (lf 1130485979237498892) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 96217938911371) (lf 3473755) (lf 6125057705276382412822) (lf 96217938911371)) (node (lf 93696104730989123407855638) (lf 1135039055815114819) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103366625961301253300994070) (lf 8265060173910305767468) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144046262788374758) (lf 1062934734277804054) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1286299) (lf 12885450816) (lf 8781587028970692018232) (lf 1286299)) (node (lf 8389107765) (lf 16644423726) (lf 8389107765) (lf 8389107765)) (node (lf 1827027) (lf 8855392017465150701620) (lf 1827027) (lf 1827027)) (node (lf 13798732086116386258998) (lf 1062977065811017832) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 15503646887) (lf 1080950779504255006) (lf 15503646887) (lf 15503646887)) (node (lf 126457260597382) (lf 138552693194836) (lf 126457260597382) (lf 126457260597382)) (node (lf 843843) (lf 9371909871923351961676) (lf 843843) (lf 843843)) (node (lf 9408965512754617893054) (lf 9002947931467330224136) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355901063) (lf 3277113) (lf 8781397854696597929998) (lf 13355901063)) (node (lf 131954281660588) (lf 109956397858883) (lf 131954281660588) (lf 131954281660588)) (node (lf 6510223437) (lf 7896026205547059920926) (lf 6510223437) (lf 6510223437)) (node (lf 9224444023324234301610) (lf 698140415144149006) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 3260777) (lf 7969930271034297679894) (lf 1204243)) (node (lf 9076653868811560468630) (lf 112160655638556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 1135043457082949676) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192107241) (lf 1130537657895387172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10551816850382935736334) (lf 16107044931) (lf 9003074066341757288518) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 109963377180726) (lf 4362592303) (lf 4362592303)) (node (lf 8389369941) (lf 9298122883533751631926) (lf 8389369941) (lf 8389369941)) (node (lf 140204310192311) (lf 5239505895649074839560) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1908873) (lf 1080958479508570156) (lf 1908873) (lf 1908873)) (node (lf 15638012103) (lf 139654889193596) (lf 15638012103) (lf 15638012103)) (node (lf 7315726437) (lf 136355548889166) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 9002650696090946486284) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 3358995) (lf 7674674273965792755724) (lf 1204357)) (node (lf 11611234469) (lf 1135002771931029550) (lf 11611234469) (lf 11611234469)) (node (lf 12249052440094493458444) (lf 7896071240443822080028) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7986864231) (lf 1144050659827368032) (lf 7986864231) (lf 7986864231))) (node (node (lf 7453250302387237781643) (lf 3391821) (lf 9002947934765865107470) (lf 7453250302387237781643)) (node (lf 93089501971846011145191444) (lf 123151745400899) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 8855401012569777553438) (lf 16309215443) (lf 16309215443)) (node (lf 139104396091597) (lf 1130534357884059662) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 954848892909928580) (lf 3219847) (lf 8707755005684329529380) (lf 954848892909928580)) (node (lf 1007677) (lf 131951999451166) (lf 1007677) (lf 1007677)) (node (lf 119311441764553) (lf 1080959575597367342) (lf 119311441764553) (lf 119311441764553)) (node (lf 68727329169461) (lf 1130534360702631992) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15033958556) (lf 85767142006812) (lf 15033958556) (lf 15033958556)) (node (lf 1441187619047702584) (lf 112163608428616) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6376054863) (lf 1117009268706017344) (lf 6376054863) (lf 6376054863)) (node (lf 1121531562716496056) (lf 7305577260705321746440) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 6051198666989325418510) (lf 9463472261)) (node (lf 11142112669538808283150) (lf 100060793167926) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15906480269) (lf 9298167905236374257692) (lf 15906480269) (lf 15906480269)) (node (lf 9076870068535266164902) (lf 1130517864806744072) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774704907278172292) (lf 3473749) (lf 7305658332095684329492) (lf 774704907278172292)) (node (lf 9002857884217955877012) (lf 136353803845699) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771093) (lf 9371729710346070769708) (lf 134704738771093) (lf 134704738771093)) (node (lf 61030076637231) (lf 1130534358286712852) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 118208171532423) (lf 10603749406) (lf 7969885243834116915238) (lf 118208171532423)) (node (lf 2056371) (lf 138550008840236) (lf 2056371) (lf 2056371)) (node (lf 778315) (lf 7896026217641687826484) (lf 778315) (lf 778315)) (node (lf 139104664330421) (lf 1130531063778312272) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15369412773) (lf 810734798842003486) (lf 15369412773) (lf 15369412773)) (node (lf 125358017413252) (lf 139651667968076) (lf 125358017413252) (lf 125358017413252)) (node (lf 15101321425) (lf 1008916274136858696) (lf 15101321425) (lf 15101321425)) (node (lf 1139548161054703804) (lf 8707691939896383438856) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4764852231) (lf 3522861) (lf 7305649321597894688782) (lf 4764852231)) (node (lf 131403384938639) (lf 963875879145463872) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412365) (lf 1116988375703076894) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712081641) (lf 936825693675937804) (lf 16712081641) (lf 16712081641))) (node (node (lf 95667109314694) (lf 3408225) (lf 7305658333195195957270) (lf 95667109314694)) (node (lf 101717107859607) (lf 138555109113923) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 136350985207852) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1144046262788341934) (lf 1130538756467507222) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1286173) (lf 13690830915) (lf 8560226107782356140102) (lf 1286173)) (node (lf 12953559221) (lf 105565196386356) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 1117024661063729204) (lf 1728715) (lf 1728715)) (node (lf 136905775538391) (lf 1130538761970434152) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 15637733541) (lf 1134993975838007326) (lf 15637733541) (lf 15637733541)) (node (lf 48933703852103) (lf 16644751446) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892581) (lf 9371954907919625748556) (lf 1892581) (lf 1892581)) (node (lf 8523751521) (lf 8707908112678497615880) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 4899020807) (lf 3473723) (lf 7969822180245194080270) (lf 4899020807)) (node (lf 7717969971) (lf 1135017065582231619) (lf 7717969971) (lf 7717969971)) (node (lf 101553901350691461298487368) (lf 864777995108745246) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129722466349) (lf 738675560569667598) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013707411) (lf 3162479) (lf 9002947939163911618582) (lf 12013707411)) (node (lf 171528109367350) (lf 123155772080156) (lf 171528109367350) (lf 171528109367350)) (node (lf 8191327264458147414166) (lf 7379517380278345973806) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175194321) (lf 1130512369261789222) (lf 16175194321) (lf 16175194321))) (node (node (lf 86441664369572064459407374) (lf 16912449603) (lf 8781623070961850581072) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 117659958689846) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 1117024661197946934) (lf 8389369885) (lf 8389369885)) (node (lf 9372063017957162926262) (lf 6124949611188743929864) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 3154485291) (lf 1144008874291871788) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 1116979579475705884) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693605) (lf 139654620758094) (lf 7315693605) (lf 7315693605)) (node (lf 3449251) (lf 7674512144379207122956) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 7969930265536739541004) (lf 1335431)) (node (lf 11611185293) (lf 98961281540148) (lf 11611185293) (lf 11611185293)) (node (lf 12249124504285802504204) (lf 8265060165114212745244) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 7986798631) (lf 9372081028500401651824) (lf 7986798631) (lf 7986798631))) (node (node (lf 3020005381) (lf 3539277) (lf 8781623034677966864398) (lf 3020005381)) (node (lf 101716973740181) (lf 138546787237955) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610133) (lf 9298167906335885885470) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104127590573) (lf 1130493676355878932) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1237015) (lf 3539325) (lf 8707800041680603316260) (lf 1237015)) (node (lf 94905178124558540946620442) (lf 95669054717996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 136903762043081) (lf 8265096203806836424750) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641320661) (lf 1130538758749208632) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1351843) (lf 1008895937198424092) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 123158724870216) (lf 581699) (lf 581699)) (node (lf 6375989279) (lf 9371909865326282195008) (lf 6375989279) (lf 6375989279)) (node (lf 1007731) (lf 8707529810309797806088) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11074117765) (lf 3195173) (lf 6051207674188580175886) (lf 11074117765)) (node (lf 11142328850567594819598) (lf 1080963977066709046) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 61028331806791) (lf 6420241643651337650206) (lf 61028331806791) (lf 61028331806791)) (node (lf 13282160193960349040712) (lf 1130531058946473992) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918828892453707908) (lf 3424599) (lf 8560181044298291658772) (lf 918828892453707908)) (node (lf 34638441930791) (lf 136354475565152) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406036) (lf 7896026213243641315372) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 110620845065368920025317422) (lf 1130493676490096662) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 963870386419851410) (lf 11678277678) (lf 9076689888258703278118) (lf 963870386419851410)) (node (lf 9224227824150015983770) (lf 105564793733166) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1007699) (lf 1116998272784269364) (lf 1007699) (lf 1007699)) (node (lf 9150688575524852891828) (lf 1130537660848177232) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 30239724199943) (lf 900806791725080606) (lf 30239724199943) (lf 30239724199943)) (node (lf 47834058006599) (lf 16107044942) (lf 47834058006599) (lf 47834058006599)) (node (lf 1013431976714764496) (lf 963882476215320652) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2089087) (lf 8707754990291166740488) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9597689991) (lf 3506479) (lf 8781388847497343172622) (lf 9597689991)) (node (lf 16174669997) (lf 1080969471201927232) (lf 16174669997) (lf 16174669997)) (node (lf 62127843434569) (lf 7084360459103108497438) (lf 62127843434569) (lf 62127843434569)) (node (lf 1925227) (lf 1130531059214909452) (lf 1925227) (lf 1925227))) (node (node (lf 1006739465) (lf 3514795) (lf 8781397859094644441110) (lf 1006739465)) (node (lf 135801968418967) (lf 1144052852273938499) (lf 135801968418967) (lf 135801968418967)) (node (lf 122610110881991) (lf 9371909854331165917228) (lf 122610110881991) (lf 122610110881991)) (node (lf 7584211053) (lf 1130504672546062372) (lf 7584211053) (lf 7584211053))) (node (node (lf 10478164998020038606860) (lf 14227767363) (lf 9076734941847163109446) (lf 10478164998020038606860)) (node (lf 12685058205) (lf 116560312827956) (lf 12685058205) (lf 12685058205)) (node (lf 1663131) (lf 1116998272918487094) (lf 1663131) (lf 1663131)) (node (lf 140204444672183) (lf 1130537662727225452) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12416508041) (lf 864785697394393132) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964745) (lf 16644833376) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925351) (lf 963886874261880910) (lf 1925351) (lf 1925351)) (node (lf 8389533761) (lf 8781713103371979554824) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 109960357789828) (lf 3408193) (lf 9002839848374808018958) (lf 109960357789828)) (node (lf 12282388627) (lf 963882476215304259) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 7896107270340352737310) (lf 132506252353737) (lf 132506252353737)) (node (lf 110016824881924623630434348) (lf 1130494775464869902) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 14161436819) (lf 3457393) (lf 9076861016248450646038) (lf 14161436819)) (node (lf 136901614297269) (lf 139648446742556) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076798001593970114710) (lf 1116992774823395374) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085498367919587536) (lf 1130531060959739942) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12819095695) (lf 711654507528044572) (lf 9076843033735778336848) (lf 12819095695)) (node (lf 8523341855) (lf 138550679928886) (lf 8523341855) (lf 8523341855)) (node (lf 15101304989) (lf 9372080996614564446262) (lf 15101304989) (lf 15101304989)) (node (lf 136905775554745) (lf 7969624018563054534664) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15772016811) (lf 819750794189783086) (lf 15772016811) (lf 15772016811)) (node (lf 14027399305) (lf 1116987276057215004) (lf 14027399305) (lf 14027399305)) (node (lf 1908965) (lf 1135043459767304276) (lf 1908965) (lf 1908965)) (node (lf 3383707) (lf 6125057699778824273932) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 8560027917512914272268) (lf 155653)) (node (lf 33538124849165) (lf 954858784151855150) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 9297942725255005323292) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 9372026971011221946454) (lf 16443547813) (lf 16443547813))) (node (node (lf 80396297311661228071944203) (lf 3547567) (lf 8707754993589701623822) (lf 80396297311661228071944203)) (node (lf 31339638579221) (lf 136353133387852) (lf 31339638579221) (lf 31339638579221)) (node (lf 1080987069898653896) (lf 1008893184392675358) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057873069) (lf 936833944174329870) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10182981059645083369476) (lf 3162487) (lf 9076545771971115532324) (lf 10182981059645083369476)) (node (lf 136902151184565) (lf 105563719991326) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287332425) (lf 8265006131814288850990) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443662515) (lf 1130538757541249062) (lf 16443662515) (lf 16443662515))) (node (node (lf 15101075615) (lf 810737553593761820) (lf 9003074076237361938520) (lf 15101075615)) (node (lf 12819292335) (lf 116561118134336) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 8265060184905422045248) (lf 14832738461) (lf 14832738461)) (node (lf 136905641238713) (lf 6051171642093026263048) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1089541) (lf 3440925) (lf 8560262104693537964044) (lf 1089541)) (node (lf 130303739076749) (lf 1080962874132160564) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 136349911466012) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257831) (lf 1130484879457419272) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 3490127) (lf 9076861011850404134926) (lf 42334217805837)) (node (lf 134702591025301) (lf 136353670258772) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564368595) (lf 7379481350381815316524) (lf 14564368595) (lf 14564368595)) (node (lf 8855504637150434525356) (lf 1130512368053829652) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10256777031044682629126) (lf 3506559) (lf 8707908128071660404772) (lf 10256777031044682629126)) (node (lf 2056381) (lf 112161729380396) (lf 2056381) (lf 2056381)) (node (lf 1008925627905638600) (lf 8855446057362144362542) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139104933028053) (lf 1044943973456347206) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 29140078338053) (lf 136349911375900) (lf 29140078338053) (lf 29140078338053)) (node (lf 13758963845) (lf 13690847308) (lf 13758963845) (lf 13758963845)) (node (lf 17114587351) (lf 1117024661869035584) (lf 17114587351) (lf 17114587351)) (node (lf 2056427) (lf 8707538817509052563464) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1105927) (lf 3260711) (lf 7969669057857863204878) (lf 1105927)) (node (lf 12819226791) (lf 1135007169977540662) (lf 12819226791) (lf 12819226791)) (node (lf 100948774286038799349235726) (lf 7084333437505344225310) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175145191) (lf 1130538755527983112) (lf 16175145191) (lf 16175145191))) (node (node (lf 5301854223) (lf 3342681) (lf 8707836061681529323540) (lf 5301854223)) (node (lf 65424633258023) (lf 136355549306992) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254295) (lf 7896071249239915102252) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203907735727) (lf 1130512368188047382) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 253979) (lf 12214362166) (lf 7674737348549831868472) (lf 253979)) (node (lf 8389140541) (lf 117659421818926) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 954862082686828596) (lf 1810635) (lf 1810635)) (node (lf 69826975031351) (lf 1130533263338471512) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12282355879) (lf 963857187447791646) (lf 12282355879) (lf 12282355879)) (node (lf 127008023060679) (lf 123159530176596) (lf 127008023060679) (lf 127008023060679)) (node (lf 827427) (lf 1117009269511323724) (lf 827427) (lf 827427)) (node (lf 1148555360443678910) (lf 8560226073697495678984) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 7674593210272011567118) (lf 11208351879)) (node (lf 1974445) (lf 1144019869408149568) (lf 1974445) (lf 1974445)) (node (lf 62127843418185) (lf 8855247890182446678046) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943819) (lf 1130538755796418572) (lf 16040943819) (lf 16040943819))) (node (node (lf 149538950201356) (lf 3178857) (lf 8560181045397803286550) (lf 149538950201356)) (node (lf 9076653869361651925142) (lf 100066027552796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 1117024660526858284) (lf 118211661586583) (lf 118211661586583)) (node (lf 7584194641) (lf 1044925283906158628) (lf 7584194641) (lf 7584194641))) (node (node (lf 14832345229) (lf 15033172035) (lf 8781695123058330501190) (lf 14832345229)) (node (lf 9298023808193998979228) (lf 138550545711156) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389402717) (lf 1008906378532208694) (lf 8389402717) (lf 8389402717)) (node (lf 140204310421687) (lf 1130537662861443182) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15637880997) (lf 954857684640227372) (lf 15637880997) (lf 15637880997)) (node (lf 57730333745161) (lf 139654083887216) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990819) (lf 1080987063388209230) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 6789041407241773760524) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 9076536751577721241612) (lf 77978150488493595035746308)) (node (lf 11068532857727317475340) (lf 136351120121902) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128656552321162) (lf 7896026204447548293148) (lf 128656552321162) (lf 128656552321162)) (node (lf 7986815079) (lf 9298240000213807661152) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 3293511) (lf 8560226076996030562318) (lf 11476787339)) (node (lf 64325255864357) (lf 1144026463994478659) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 1144001175227056158) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091621) (lf 1062934733740933134) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136348821) (lf 3342711) (lf 7674737337554715590692) (lf 117110136348821)) (node (lf 499763) (lf 116558836432926) (lf 499763) (lf 499763)) (node (lf 1549291054346977352) (lf 9371864819434403758126) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9224480056519836713138) (lf 1130531062167699512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 123158188507292) (lf 900805692213452828) (lf 9076870070726705397868) (lf 123158188507292)) (node (lf 17114325167) (lf 16644571200) (lf 17114325167) (lf 17114325167)) (node (lf 6510338127) (lf 1080969471202017344) (lf 6510338127) (lf 6510338127)) (node (lf 1121531563521933496) (lf 8707502788712033533960) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 8781695091172493295628) (lf 1409392645)) (node (lf 61026049810471) (lf 864791188510081078) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323533) (lf 9371909845535072895004) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781959) (lf 891797947497889800) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093893) (lf 3375445) (lf 7674584206371291693076) (lf 112710479093893)) (node (lf 9002857885867424759972) (lf 1144030862041055299) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007239381) (lf 8264925065921484406828) (lf 134705007239381) (lf 134705007239381)) (node (lf 69826572574767) (lf 1062934734143586324) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 100615985488019) (lf 10940022812) (lf 9076861023945032040484) (lf 100615985488019)) (node (lf 2056383) (lf 123156845821996) (lf 2056383) (lf 2056383)) (node (lf 761931) (lf 1117024660661076014) (lf 761931) (lf 761931)) (node (lf 136905641074869) (lf 1130534361642156102) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10773348927598900822020) (lf 1144000075715338268) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15369609349) (lf 131955086458956) (lf 15369609349) (lf 15369609349)) (node (lf 6510288977) (lf 1144050657679884352) (lf 6510288977) (lf 6510288977)) (node (lf 114852565098911132447113276) (lf 7305658325498614562824) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764803079) (lf 3391789) (lf 9076473702282449567758) (lf 4764803079)) (node (lf 16040583343) (lf 105558351306816) (lf 16040583343) (lf 16040583343)) (node (lf 100949364644899552838074382) (lf 7895990176750040891422) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175145189) (lf 1130494775330652172) (lf 16175145189) (lf 16175145189))) (node (node (lf 96217938911367) (lf 3539291) (lf 7305649325995941199894) (lf 96217938911367)) (node (lf 101717107957911) (lf 1144046257687216240) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 1117004869317263404) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372026984762366017710) (lf 1130533258909286422) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1302683) (lf 13423108168) (lf 8707836081472738623544) (lf 1302683)) (node (lf 4094009373) (lf 138550143057966) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 8855401024664405458996) (lf 1827019) (lf 1827019)) (node (lf 13798700558169410289718) (lf 1130533264412213352) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 127005875364007) (lf 136350381883422) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575462789254) (lf 139652204838996) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 876611) (lf 8855446073854818779212) (lf 876611) (lf 876611)) (node (lf 8523849841) (lf 9076734907762302648328) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 13356032135) (lf 3309881) (lf 9076545759876487626766) (lf 13356032135)) (node (lf 1466419) (lf 954873077803057219) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 8264961087021922041886) (lf 7583965261) (lf 7583965261)) (node (lf 1941613) (lf 675618017685717006) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 3309929) (lf 8560226081394077073430) (lf 1543675923)) (node (lf 1515577) (lf 10469621788) (lf 1515577) (lf 1515577)) (node (lf 135804653068439) (lf 1144050656337707052) (lf 135804653068439) (lf 135804653068439)) (node (lf 16175194349) (lf 828753601303609382) (lf 16175194349) (lf 16175194349))) (node (node (lf 10551960965571011592206) (lf 2031779) (lf 9076861042636729712710) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 112162400469046) (lf 4362592287) (lf 4362592287)) (node (lf 6241820701) (lf 8855446061760190873654) (lf 6241820701) (lf 6241820701)) (node (lf 9372063017957968363734) (lf 5460866824533992112136) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 15637880969) (lf 1080958476085649452) (lf 15637880969) (lf 15637880969)) (node (lf 13490512009) (lf 6420178592157042720796) (lf 13490512009) (lf 13490512009)) (node (lf 7852597349) (lf 1135039055815114830) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 6051198665889813790732) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 7674737324360576057356) (lf 1335429)) (node (lf 11611234445) (lf 1144009973803499566) (lf 11611234445) (lf 11611234445)) (node (lf 12249124497688531386380) (lf 8265006121918684200988) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927751) (lf 9372081019704308629600) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 3440973) (lf 9076734911060837531662) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 131948912164931) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1117010365935960094) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091565) (lf 1130538755930636302) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 954862087519248530) (lf 3391869) (lf 9002902910864219226148) (lf 954862087519248530)) (node (lf 516139) (lf 16644292638) (lf 516139) (lf 516139)) (node (lf 136903762043093) (lf 136351119425582) (lf 136903762043093) (lf 136903762043093)) (node (lf 13724936101522781798452) (lf 1098979474550980664) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 303139) (lf 954852741669879836) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 13422411848) (lf 1581247) (lf 1581247)) (node (lf 8523604055) (lf 8265105220901695832128) (lf 8523604055) (lf 8523604055)) (node (lf 1121530463204868280) (lf 7674512142180183867400) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 7305577264003856629774) (lf 10000343173)) (node (lf 11142328850567594852390) (lf 954863182198366262) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898132620) (lf 1117024659453116444) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1908841) (lf 972862740790706184) (lf 1908841) (lf 1908841))) (node (node (lf 918820095354028164) (lf 3539285) (lf 9002839851673342902292) (lf 918820095354028164)) (node (lf 9002857885867424645268) (lf 1135024762163740739) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443482325) (lf 7527082324569524437036) (lf 16443482325) (lf 16443482325)) (node (lf 69826438291535) (lf 1130537656821645332) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 118209782210711) (lf 11544059948) (lf 8560181054193896308774) (lf 118209782210711)) (node (lf 1400987) (lf 139649520484396) (lf 1400987) (lf 1400987)) (node (lf 1007711) (lf 8264961099116549947444) (lf 1007711) (lf 1007711)) (node (lf 9298276040563618513108) (lf 1062963871671484496) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 99517413499013) (lf 819741998096760862) (lf 99517413499013) (lf 99517413499013)) (node (lf 125358554284164) (lf 14227767374) (lf 125358554284164) (lf 125358554284164)) (node (lf 15101305049) (lf 1117010368754532424) (lf 15101305049) (lf 15101305049)) (node (lf 1139548161054572732) (lf 7674737322161552801800) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2617434119) (lf 3359023) (lf 7674584203072756809742) (lf 2617434119)) (node (lf 8781505959233624260750) (lf 1008911880586788928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 9297942726354516951070) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175145161) (lf 936833944040112140) (lf 16175145161) (lf 16175145161))) (node (node (lf 95668115988618) (lf 3440993) (lf 7674593214670058078230) (lf 95668115988618)) (node (lf 135802102669479) (lf 139654621061246) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 9298113870836938735660) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144045712696983726) (lf 747687708499165220) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10478020865789331144716) (lf 1335374) (lf 8707800060372300988486) (lf 10478020865789331144716)) (node (lf 12953559197) (lf 109963242962996) (lf 12953559197) (lf 12953559197)) (node (lf 2056403) (lf 9298239976024551850036) (lf 2056403) (lf 2056403)) (node (lf 136905775538359) (lf 1071986464089030764) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1515687) (lf 1144001175226966046) (lf 1515687) (lf 1515687)) (node (lf 57729796874311) (lf 138552827412566) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925349) (lf 1117024662674341964) (lf 1925349) (lf 1925349)) (node (lf 8523751489) (lf 8781695088973470040072) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 1188989884648439812) (lf 3506491) (lf 8560117990604973473806) (lf 1188989884648439812)) (node (lf 12282405043) (lf 1144024264971190339) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 7896071241543333707806) (lf 123709085556937) (lf 123709085556937)) (node (lf 68726792429613) (lf 738668412469018638) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161191059) (lf 3285391) (lf 9076734915458884042774) (lf 14161191059)) (node (lf 171528109367348) (lf 131951865233436) (lf 171528109367348) (lf 171528109367348)) (node (lf 9076798002144061571222) (lf 819750794927980590) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175177961) (lf 936839992360697894) (lf 16175177961) (lf 16175177961))) (node (node (lf 10671546511) (lf 17046986878) (lf 9076770976141740277840) (lf 10671546511)) (node (lf 8523341879) (lf 123157516910646) (lf 8523341879) (lf 8523341879)) (node (lf 15101305045) (lf 9372026953419035902006) (lf 15101305045) (lf 15101305045)) (node (lf 9372058511608756486326) (lf 6789032397843495747592) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 11745468587) (lf 1144008871808360492) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 6420241642551826022428) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852564517) (lf 1144052852273938510) (lf 7852564517) (lf 7852564517)) (node (lf 3482023) (lf 7969660049559096819724) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 3293463) (lf 8560226075896518934540) (lf 1204363)) (node (lf 15906218149) (lf 954862082686738484) (lf 15906218149) (lf 15906218149)) (node (lf 14027432139) (lf 1117004868243521564) (lf 14027432139) (lf 14027432139)) (node (lf 6912794663) (lf 1144052860461236348) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167489029) (lf 3359055) (lf 8707908115977032499214) (lf 5167489029)) (node (lf 99517816152213) (lf 139646433083459) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262711230546) (lf 9371954882630858309662) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 130307497500845) (lf 747682760227078164) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830836371475) (lf 3359103) (lf 8781587017975575740452) (lf 47830836371475)) (node (lf 1564861) (lf 98967589650476) (lf 1564861) (lf 1564861)) (node (lf 123709622493385) (lf 9371900848231422787630) (lf 123709622493385) (lf 123709622493385)) (node (lf 136905641320629) (lf 1130517868967493702) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1368227) (lf 1008892084880957468) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 131954818023496) (lf 614467) (lf 614467)) (node (lf 8523603999) (lf 8855446067257749012544) (lf 8523603999) (lf 8523603999)) (node (lf 1007723) (lf 6124994647185017716744) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1155205) (lf 3260709) (lf 6124994650483552600078) (lf 1155205)) (node (lf 91277957943849737030778894) (lf 1080963973643788342) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523106831) (lf 6641602572536254922782) (lf 44535523106831) (lf 44535523106831)) (node (lf 1621353597059760200) (lf 1062934733338279944) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1171471) (lf 3473751) (lf 8707754996888236507156) (lf 1171471)) (node (lf 31339772698647) (lf 136354475016259) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 8264961094718503436332) (lf 1761367) (lf 1761367)) (node (lf 140203907735787) (lf 747682760361295894) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 963870385950048390) (lf 11677491246) (lf 8707800042780114944038) (lf 963870385950048390)) (node (lf 1548349) (lf 109962840309806) (lf 1548349) (lf 1548349)) (node (lf 614427) (lf 7822338320538517733428) (lf 614427) (lf 614427)) (node (lf 9298262528114529304756) (lf 1130538760359821392) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 56628540203047) (lf 918821190502998046) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 2031694) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843877) (lf 1008918473160114252) (lf 843877) (lf 843877)) (node (lf 8523800687) (lf 8781541966586139164680) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 10134560903) (lf 3522863) (lf 9002749776382260445198) (lf 10134560903)) (node (lf 1581231) (lf 136352328081472) (lf 1581231) (lf 1581231)) (node (lf 5436465225) (lf 7527082316872943042590) (lf 5436465225) (lf 5436465225)) (node (lf 7449976939) (lf 1062934733606715404) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435940877) (lf 3539297) (lf 9076545764274534137878) (lf 5435940877)) (node (lf 105015642742935) (lf 86871887822876) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415303) (lf 8855446056262632734764) (lf 135804250415303) (lf 135804250415303)) (node (lf 7584211049) (lf 891802896575283236) (lf 7584211049) (lf 7584211049))) (node (node (lf 85837127663780156267462668) (lf 14362632278) (lf 8560262136579375169606) (lf 85837127663780156267462668)) (node (lf 16980091061) (lf 117659824472116) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956932425629850) (lf 9298059833138968330294) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775440087) (lf 1108015258624950299) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 15637733513) (lf 864785690951942188) (lf 15637733513) (lf 15637733513)) (node (lf 57729259986953) (lf 138553498501216) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 1008923970718318670) (lf 1990887) (lf 1990887)) (node (lf 8389402689) (lf 9003074032256896827400) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1138699) (lf 3440961) (lf 9076626824669780443150) (lf 1138699)) (node (lf 16308953267) (lf 1008918477656555596) (lf 16308953267) (lf 16308953267)) (node (lf 123159329734856) (lf 7822338308443889827870) (lf 123159329734856) (lf 123159329734856)) (node (lf 110016824868412175078228012) (lf 1130504671069667342) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1220629) (lf 3482023) (lf 7305658340891777351716) (lf 1220629)) (node (lf 12953526455) (lf 94568603549726) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 9297978763947629002798) (lf 1777753) (lf 1777753)) (node (lf 1990771) (lf 1062940781927301158) (lf 1990771) (lf 1990771))) (node (node (lf 14966579343) (lf 774708756574732316) (lf 8781713142954398154832) (lf 14966579343)) (node (lf 12953575607) (lf 139650191573046) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 7896107289032050409536) (lf 14832804045) (lf 14832804045)) (node (lf 136905775456473) (lf 8559919828922833928200) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8633859947400709554314) (lf 864786796906020910) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638143177) (lf 6715398554930970476572) (lf 15638143177) (lf 15638143177)) (node (lf 16443613413) (lf 1144050659022061652) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 6789140486433576091660) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155655) (lf 3358987) (lf 8707601870102859120652) (lf 155655)) (node (lf 59926403915789) (lf 963865983540813870) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 9371729701549977747484) (lf 5302231115) (lf 5302231115)) (node (lf 1876133) (lf 1135043459901522006) (lf 1876133) (lf 1876133))) (node (node (lf 9597722763) (lf 3162439) (lf 8781541969884674048014) (lf 9597722763)) (node (lf 29140480991253) (lf 136353132675139) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 1080950779504345118) (lf 1728595) (lf 1728595)) (node (lf 139104127639757) (lf 936826796073680910) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10182981059645553156100) (lf 3252619) (lf 7305739405685070168100) (lf 10182981059645553156100)) (node (lf 16711622837) (lf 109961766567966) (lf 16711622837) (lf 16711622837)) (node (lf 12691792317210438565960) (lf 7896107279136445759534) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577880275) (lf 1130512370469748792) (lf 16577880275) (lf 16577880275))) (node (node (lf 15101075613) (lf 819740898585133084) (lf 9076861052532334362712) (lf 15101075613)) (node (lf 12819292319) (lf 117660629778496) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 1117004870659440704) (lf 16980353181) (lf 16980353181)) (node (lf 136905641107641) (lf 6789041405042750504968) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 872488965) (lf 3473693) (lf 8707836057283482812428) (lf 872488965)) (node (lf 8707709974640019669132) (lf 136351522775092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832771277) (lf 8265096193911231774748) (lf 14832771277) (lf 14832771277)) (node (lf 16577847527) (lf 1130485978969063432) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049483) (lf 3539279) (lf 6789077440436839301140) (lf 95118293049483)) (node (lf 134702859460773) (lf 136353669611587) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771155) (lf 7527055302971760164908) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298226494919463764140) (lf 1130517865612050452) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10256777044239291965458) (lf 3178881) (lf 8781695104366632828964) (lf 10256777044239291965458)) (node (lf 1564851) (lf 11543363628) (lf 1564851) (lf 1564851)) (node (lf 1117015867454570708) (lf 1117015864567922734) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 139104933028021) (lf 1130531063107223622) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 55528894341157) (lf 1134996726765027356) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369674953) (lf 116561923440716) (lf 15369674953) (lf 15369674953)) (node (lf 14967038111) (lf 9298239982621621616704) (lf 14967038111) (lf 14967038111)) (node (lf 2072701) (lf 7674584199774221926408) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006706695) (lf 3309863) (lf 8559964868217642598414) (lf 1006706695)) (node (lf 11745419407) (lf 918839888039215168) (lf 11745419407) (lf 11745419407)) (node (lf 100949364581849158054887438) (lf 7527055295275178770462) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 136904835915977) (lf 698136016963354636) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5301985295) (lf 3359067) (lf 8707908119275567382548) (lf 5301985295)) (node (lf 65424633159703) (lf 136355548889155) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 8265006130714777223212) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203773485231) (lf 1130517865746268182) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 221203) (lf 12885426211) (lf 8707755016679445807160) (lf 221203)) (node (lf 4094074925) (lf 123156980039726) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 963869282075787316) (lf 2056413) (lf 2056413)) (node (lf 13798732086116386390102) (lf 1130534362850115672) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 15503581351) (lf 1008895937332641822) (lf 15503581351) (lf 15503581351)) (node (lf 126458200129735) (lf 131955623329876) (lf 126458200129735) (lf 126458200129735)) (node (lf 876647) (lf 9371900864724097204300) (lf 876647) (lf 876647)) (node (lf 1148555360443547838) (lf 8707800026287440527368) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13355835527) (lf 3178809) (lf 8560036925811680657422) (lf 13355835527)) (node (lf 16174817453) (lf 1144019866924638272) (lf 16174817453) (lf 16174817453)) (node (lf 5436448841) (lf 1116991674238009374) (lf 5436448841) (lf 5436448841)) (node (lf 16040943787) (lf 698139315632504846) (lf 16040943787) (lf 16040943787))) (node (node (lf 149538950201352) (lf 3211625) (lf 8707754997987748134934) (lf 149538950201352)) (node (lf 9076626847213796245654) (lf 105563585773596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 9298239971626505338924) (lf 135804116164759) (lf 135804116164759)) (node (lf 7584161873) (lf 1130531060825522212) (lf 7584161873) (lf 7584161873))) (node (node (lf 8117414155484147122316) (lf 16107044899) (lf 9003056051943247773766) (lf 8117414155484147122316)) (node (lf 1564735) (lf 139650057355316) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 1080963973643878454) (lf 6510321693) (lf 6510321693)) (node (lf 140204310323415) (lf 1130538762373087342) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1515657) (lf 963864884029186092) (lf 1515657) (lf 1515657)) (node (lf 14027399367) (lf 16913465468) (lf 14027399367) (lf 14027399367)) (node (lf 1089999768121016482) (lf 136354475016270) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3187075) (lf 7969633027961332547596) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 7674593209172499939340) (lf 1106053)) (node (lf 11068532865973856059404) (lf 136351119335470) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1679437) (lf 1116992773615435804) (lf 1679437) (lf 1679437)) (node (lf 7047274567) (lf 9372026976508780085344) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 3342663) (lf 8707800029585975410702) (lf 13624270987)) (node (lf 64325255864341) (lf 116553870327875) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 7896161313535881281566) (lf 16309199059) (lf 16309199059)) (node (lf 132507057823949) (lf 1071934784021946382) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117110136283269) (lf 3449251) (lf 7969885242734605287460) (lf 117110136283269)) (node (lf 499755) (lf 117658348077086) (lf 499755) (lf 499755)) (node (lf 1549291054346960968) (lf 963865983540903982) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2007157) (lf 1062950677531951160) (lf 2007157) (lf 2007157))) (node (node (lf 123158188507292) (lf 918823944650850332) (lf 9076897092324469669996) (lf 123158188507292)) (node (lf 17114325151) (lf 138551351017536) (lf 17114325151) (lf 17114325151)) (node (lf 8523620447) (lf 136352327385152) (lf 8523620447) (lf 8523620447)) (node (lf 1121531563521802424) (lf 9002650693891923230728) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 9076842996352382992396) (lf 2483134469)) (node (lf 61027123585063) (lf 900819985864613942) (lf 61027123585063) (lf 61027123585063)) (node (lf 15906611405) (lf 8855446047466539712540) (lf 15906611405) (lf 15906611405)) (node (lf 16577781927) (lf 1130512367248523272) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835717) (lf 3391829) (lf 8560027921910960783380) (lf 112711552835717)) (node (lf 9002857885867424759956) (lf 1008923970718318659) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443449557) (lf 1116988376642601004) (lf 16443449557) (lf 16443449557)) (node (lf 62129856700463) (lf 1130533258775068692) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118208171532435) (lf 10469531676) (lf 7305739406784581795878) (lf 118208171532435)) (node (lf 1466539) (lf 131952938975276) (lf 1466539) (lf 1466539)) (node (lf 1007709) (lf 1135043457217167406) (lf 1007709) (lf 1007709)) (node (lf 139104664461525) (lf 1130537660177088582) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12148121765) (lf 774706001822973982) (lf 12148121765) (lf 12148121765)) (node (lf 125358554317000) (lf 16644669516) (lf 125358554317000) (lf 125358554317000)) (node (lf 12986944728738600517712) (lf 9372081002112122585152) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139104664527037) (lf 8707610875103090622472) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543626759) (lf 3457325) (lf 6125057700878335901710) (lf 1543626759)) (node (lf 16040452239) (lf 954868679756505152) (lf 16040452239) (lf 16040452239)) (node (lf 1712209) (lf 8264925058224903012382) (lf 1712209) (lf 1712209)) (node (lf 16712016101) (lf 1130504670935449612) (lf 16712016101) (lf 16712016101))) (node (node (lf 783713206178758790) (lf 3318163) (lf 7674584207470803320854) (lf 783713206178758790)) (node (lf 135802102669491) (lf 1144046255204073539) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511405016791359471638) (lf 954857684640317484) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1080995317913796782) (lf 1130534358420930582) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1269907) (lf 13422362691) (lf 9076861034940148318264) (lf 1269907)) (node (lf 8389107757) (lf 139649654702126) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 8855446060660679245876) (lf 2056415) (lf 2056415)) (node (lf 13798732086115580952630) (lf 1130534363923857512) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 8486322024707295297670) (lf 136350045593630) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 126458200121478) (lf 123159664394326) (lf 126458200121478) (lf 126458200121478)) (node (lf 942147) (lf 1117015866581188684) (lf 942147) (lf 942147)) (node (lf 8523849825) (lf 8560262102494514708488) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 7305658333200028598407) (lf 3359035) (lf 7305739393590442262542) (lf 7305658333200028598407)) (node (lf 3691421747) (lf 1080973869248479299) (lf 3691421747) (lf 3691421747)) (node (lf 7583965257) (lf 1116992773749653534) (lf 7583965257) (lf 7583965257)) (node (lf 68727060930637) (lf 1130485979371716622) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82814444134824463330082835) (lf 3342697) (lf 8707800033984021921814) (lf 82814444134824463330082835)) (node (lf 35737953558581) (lf 116558702215196) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 9372080991117006307372) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507192074449) (lf 1130504672680280102) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960982613777399830) (lf 2031683) (lf 8560262142076933308496) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 12214452278) (lf 8523358271) (lf 8523358271)) (node (lf 8389369933) (lf 9298167919530025418806) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957968232630) (lf 5534653800828964536328) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1044936279761125512) (lf 136350985904172) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 119311039013063) (lf 6641539521041959993372) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047258149) (lf 1144046255204073550) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 6789068428839538032652) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 8560181039900245147660) (lf 1138823)) (node (lf 15906218155) (lf 819754092724666420) (lf 15906218155) (lf 15906218155)) (node (lf 100344827939109294114947084) (lf 1116998271173656604) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927719) (lf 1135043461646352496) (lf 7449927719) (lf 7449927719))) (node (node (lf 1946263563) (lf 3457357) (lf 8560262105793049591822) (lf 1946263563)) (node (lf 93091568025198314593337364) (lf 16643637315) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1089988771796639890) (lf 9371909846634584522782) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507057627309) (lf 698140415546802196) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 954862087049461892) (lf 3416479) (lf 7969930278730879074340) (lf 954862087049461892)) (node (lf 1007679) (lf 138549069316126) (lf 1007679) (lf 1007679)) (node (lf 123709622509769) (lf 1135002771931119662) (lf 123709622509769) (lf 123709622509769)) (node (lf 13724904574675183108148) (lf 1130537659237564472) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 319523) (lf 954848888547205148) (lf 319523) (lf 319523)) (node (lf 1581245) (lf 116561655005256) (lf 1581245) (lf 1581245)) (node (lf 6376054815) (lf 8855401031261475225664) (lf 6376054815) (lf 6376054815)) (node (lf 1024123) (lf 7969660047360073564168) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1122437) (lf 3522847) (lf 7674512145478718750734) (lf 1122437)) (node (lf 11142328842320922066958) (lf 963870381587324982) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 61028331806795) (lf 1135043456009207836) (lf 61028331806795) (lf 61028331806795)) (node (lf 13282160193960349040712) (lf 1130522262853320712) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918828891447050372) (lf 3359063) (lf 9076626827968315326484) (lf 918828891447050372)) (node (lf 1499191) (lf 1144031961552699459) (lf 1499191) (lf 1499191)) (node (lf 14832803989) (lf 7822230229749414133804) (lf 14832803989) (lf 14832803989)) (node (lf 69826438094895) (lf 1130538756333289492) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 819742003734659206) (lf 11543273516) (lf 8707755006783841157158) (lf 819742003734659206)) (node (lf 2056363) (lf 98967723868206) (lf 2056363) (lf 2056363)) (node (lf 778267) (lf 7896071253637961613364) (lf 778267) (lf 778267)) (node (lf 9298276040563618513076) (lf 1130533262801600592) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8412526040113556504708) (lf 864780749256523806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125358554316932) (lf 14362001486) (lf 125358554316932) (lf 125358554316932)) (node (lf 15101305041) (lf 8855446071655795523656) (lf 15101305041) (lf 15101305041)) (node (lf 1139548160517701820) (lf 7969885227341442498568) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4764917767) (lf 3408175) (lf 7969732108252646506510) (lf 4764917767)) (node (lf 1433773) (lf 1008911876090257472) (lf 1433773) (lf 1433773)) (node (lf 5436465229) (lf 9371729702649489375262) (lf 5436465229) (lf 5436465229)) (node (lf 16712016073) (lf 1130517865075179532) (lf 16712016073) (lf 16712016073))) (node (node (lf 95668115988614) (lf 3473761) (lf 8560036930209727168534) (lf 95668115988614)) (node (lf 135802102669463) (lf 139654620758083) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415315) (lf 8855401020266358947884) (lf 135804250415315) (lf 135804250415315)) (node (lf 1974385) (lf 1130494776941264932) (lf 1974385) (lf 1974385))) (node (node (lf 10478164980977407000588) (lf 639043) (lf 8781587036667273412678) (lf 10478164980977407000588)) (node (lf 16980123837) (lf 112162266251316) (lf 16980123837) (lf 16980123837)) (node (lf 1728667) (lf 1135043457619820596) (lf 1728667) (lf 1728667)) (node (lf 140204444672231) (lf 1130534364192292972) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1368201) (lf 810742501865848876) (lf 1368201) (lf 1368201)) (node (lf 44535120453641) (lf 139652339056726) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990885) (lf 1135043459230433356) (lf 1990885) (lf 1990885)) (node (lf 8523620417) (lf 9003056017858387312648) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 13490004103) (lf 3350935) (lf 8707691943194918322190) (lf 13490004103)) (node (lf 12148170899) (lf 112155421147203) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579145) (lf 8265006123018195828766) (lf 132505178579145) (lf 132505178579145)) (node (lf 68726792233005) (lf 1130493675953225742) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013723795) (lf 3342703) (lf 8707836062781040951318) (lf 12013723795)) (node (lf 106115288719541) (lf 16644276252) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076770979996205891734) (lf 8264961095818015064110) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16175177937) (lf 1130517866820010022) (lf 16175177937) (lf 16175177937))) (node (node (lf 12819095703) (lf 17046683715) (lf 8707908152260916215888) (lf 12819095703)) (node (lf 4228243487) (lf 131953610063926) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 1135043457754038326) (lf 15101305037) (lf 15101305037)) (node (lf 136905775554793) (lf 7305541231908302716936) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11611234443) (lf 810743594935025710) (lf 11611234443) (lf 11611234443)) (node (lf 14564335817) (lf 7895981168451274506268) (lf 14564335817) (lf 14564335817)) (node (lf 15906709733) (lf 9371954912317672259668) (lf 15906709733) (lf 15906709733)) (node (lf 3514795) (lf 8781316788803793485836) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3326231) (lf 8707800028486463782924) (lf 1335435)) (node (lf 12684992653) (lf 963869282075697204) (lf 12684992653) (lf 12684992653)) (node (lf 130306155323595) (lf 954848888547295260) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040927463) (lf 698134917183275016) (lf 16040927463) (lf 16040927463))) (node (node (lf 3020136461) (lf 3408207) (lf 8781695092272004923406) (lf 3020136461)) (node (lf 134702322573461) (lf 963886874261880899) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544200349672429731860) (lf 1117024659587334174) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 139104127393965) (lf 1130494775867523092) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832446984211) (lf 3383707) (lf 9002947946860493013028) (lf 47832446984211)) (node (lf 1548467) (lf 100067101294636) (lf 1548467) (lf 1548467)) (node (lf 136904298930389) (lf 8855401021365870575662) (lf 136904298930389) (lf 136904298930389)) (node (lf 139104664576213) (lf 972886381565771846) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1400995) (lf 1080953531236483100) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 16644636744) (lf 680003) (lf 680003)) (node (lf 15101321431) (lf 1117015865775882304) (lf 15101321431) (lf 15101321431)) (node (lf 2072827) (lf 7305586267904576503816) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 6789077437138304417806) (lf 11074183301)) (node (lf 11745452199) (lf 136351656992822) (lf 11745452199) (lf 11745452199)) (node (lf 61028331806735) (lf 7895981169550786134046) (lf 61028331806735) (lf 61028331806735)) (node (lf 1621357445551800392) (lf 1130533257969762312) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 3154239499) (lf 3539287) (lf 8781541973183208931348) (lf 3154239499)) (node (lf 65424767508519) (lf 1135030259721961539) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106587207) (lf 8855256905078282829868) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507192090799) (lf 1130494776001740822) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870386419851398) (lf 12080930868) (lf 8707836071577133973542) (lf 963870386419851398)) (node (lf 4362575925) (lf 112161863598126) (lf 4362575925) (lf 4362575925)) (node (lf 104576584825608356753915930) (lf 7896125296833490157620) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040562678857908) (lf 1044953871208480856) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10846928735012479320070) (lf 89620801503262) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 16912449614) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876645) (lf 136353132691532) (lf 876645) (lf 876645)) (node (lf 115457101795695841518534718) (lf 9002902895471056437256) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208302727) (lf 3391797) (lf 9076536752677232869390) (lf 11208302727)) (node (lf 1974447) (lf 136352327295040) (lf 1974447) (lf 1974447)) (node (lf 62128917192783) (lf 810734799580200990) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040960235) (lf 1130533258238197772) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435940873) (lf 3162467) (lf 7305739397988488773654) (lf 5435940873)) (node (lf 135801968320663) (lf 94568469331996) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1117015864433705004) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129856913489) (lf 1130512369127571492) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10537312397) (lf 14362001475) (lf 8707836089169320017990) (lf 10537312397)) (node (lf 12684992669) (lf 123157382692916) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 9371846809433940754486) (lf 1810525) (lf 1810525)) (node (lf 136905775440055) (lf 1108015261108060268) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1515685) (lf 900814494413422636) (lf 1515685) (lf 1515685)) (node (lf 57730333810761) (lf 139653010145376) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892515) (lf 1080981565829988430) (lf 1892515) (lf 1892515)) (node (lf 7584096321) (lf 9076861008551869251592) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1006739467) (lf 3473729) (lf 7674737325460087685134) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 1008918473160097859) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131955422757064) (lf 7896125284738862252062) (lf 131955422757064) (lf 131955422757064)) (node (lf 110016824881924623227781164) (lf 891797947900542990) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 29139004465171) (lf 3195253) (lf 7674593222366639472676) (lf 29139004465171)) (node (lf 136902151184567) (lf 95668115193886) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287348821) (lf 9371765740242601426990) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913395) (lf 1130533259983028262) (lf 7986913395) (lf 7986913395))) (node (node (lf 8191210140077751713934) (lf 774704902311346204) (lf 9003074071839315427408) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 109964048269376) (lf 12953575599) (lf 12953575599)) (node (lf 16980353237) (lf 918839882334961728) (lf 16980353237) (lf 16980353237)) (node (lf 136905775456441) (lf 8707493781512778776584) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1417261) (lf 864786790463569966) (lf 1417261) (lf 1417261)) (node (lf 14564270217) (lf 783712102304301084) (lf 14564270217) (lf 14564270217)) (node (lf 1941733) (lf 8855446079352376918102) (lf 1941733) (lf 1941733)) (node (lf 3211529) (lf 7305649320498383061004) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 286727) (lf 3375377) (lf 8781388846397831544844) (lf 286727)) (node (lf 11068316684945203691532) (lf 1008901984982138926) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15772262603) (lf 7896017197248293535772) (lf 15772262603) (lf 15772262603)) (node (lf 1892455) (lf 1144050659156279382) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3211591) (lf 9076689875064563744782) (lf 11476770955)) (node (lf 33538930286629) (lf 1135019264605519939) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839167571) (lf 136350045683742) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639725) (lf 1130517865209397262) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339626131) (lf 3277175) (lf 7674674287159932289060) (lf 99516339626131)) (node (lf 16711688377) (lf 112160789856286) (lf 16711688377) (lf 16711688377)) (node (lf 1549291054346977364) (lf 7896125293534955274286) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577880243) (lf 1130517868027969592) (lf 16577880243) (lf 16577880243))) (node (node (lf 12886196380) (lf 864780749122306076) (lf 9003074085033454960744) (lf 12886196380)) (node (lf 17114325175) (lf 123158187999296) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 963875879145553984) (lf 1826911) (lf 1826911)) (node (lf 136904835801273) (lf 7674485120582419595272) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 9076770938758344933388) (lf 1409359877)) (node (lf 1433647) (lf 1144013269854871604) (lf 1433647) (lf 1433647)) (node (lf 15906513101) (lf 9298113862040845713436) (lf 15906513101) (lf 15906513101)) (node (lf 16040911047) (lf 1130494775062216712) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093899) (lf 3178833) (lf 7674521155976508391444) (lf 112710479093899)) (node (lf 134702322458773) (lf 1135023665269669972) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416787) (lf 783720898397323308) (lf 16443416787) (lf 16443416787)) (node (lf 1957999) (lf 1130522263658627092) (lf 1957999) (lf 1957999))) (node (node (lf 10256777044238822162438) (lf 3211649) (lf 9003056033251550101540) (lf 10256777044238822162438)) (node (lf 1564843) (lf 116559775957036) (lf 1564843) (lf 1564843)) (node (lf 1117012018962530504) (lf 9298167915131978907694) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 136905641205973) (lf 1062958374113345606) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10773132750418740527108) (lf 1134992876326379548) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15369674957) (lf 117661435084876) (lf 15369674957) (lf 15369674957)) (node (lf 17114587295) (lf 9372026958916594040896) (lf 17114587295) (lf 17114587295)) (node (lf 8389566573) (lf 8560027915313891016712) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1543577607) (lf 3326247) (lf 8707538820807587446798) (lf 1543577607)) (node (lf 16040452263) (lf 918839882200670272) (lf 16040452263) (lf 16040452263)) (node (lf 100949364644900102929465358) (lf 783713201815928862) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712016103) (lf 1130484879725854732) (lf 16712016103) (lf 16712016103))) (node (node (lf 43433863667727) (lf 3391835) (lf 9076861015148939018260) (lf 43433863667727)) (node (lf 93694038668630720082395158) (lf 1135039058432458864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151174) (lf 1116998272247398444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203773452463) (lf 1130531059885998102) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 221195) (lf 12886237248) (lf 8781541992974418231352) (lf 221195)) (node (lf 4094074909) (lf 131953073193006) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 1080962874132250676) (lf 1810587) (lf 1810587)) (node (lf 13798732086116386390070) (lf 1130538760896692312) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 12282290311) (lf 1008893184392585246) (lf 12282290311) (lf 12282290311)) (node (lf 117661167575174) (lf 16644735060) (lf 117661167575174) (lf 117661167575174)) (node (lf 942183) (lf 1117010369022967884) (lf 942183) (lf 942183)) (node (lf 1148555359906676926) (lf 8781587002582412951560) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11208417415) (lf 3211577) (lf 8707610878401625505806) (lf 11208417415)) (node (lf 1974465) (lf 109962102161480) (lf 1974465) (lf 1974465)) (node (lf 62128917192781) (lf 9297969747952281223198) (lf 62128917192781) (lf 62128917192781)) (node (lf 15772246187) (lf 1130484879860072462) (lf 15772246187) (lf 15772246187))) (node (node (lf 149538950184968) (lf 3228009) (lf 8781541974282720559126) (lf 149538950184968)) (node (lf 9076653869361651826838) (lf 109961632350236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 9372026947921477763116) (lf 135804653068487) (lf 135804653068487)) (node (lf 13577312605488510992464) (lf 1062939682415673380) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1302559) (lf 16107462768) (lf 9076843028238220197958) (lf 1302559)) (node (lf 4362592311) (lf 105565330604086) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 136351656296502) (lf 6241820749) (lf 6241820749)) (node (lf 140204310323383) (lf 1130538762775740532) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1908921) (lf 1008900885470511148) (lf 1908921) (lf 1908921)) (node (lf 14564270279) (lf 17047683198) (lf 14564270279) (lf 14564270279)) (node (lf 1876069) (lf 1135030259721961550) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 8707502790911056789516) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 9076545758776975998988) (lf 1138821)) (node (lf 11068532865973856010252) (lf 1135002774548742190) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12249124504285802504266) (lf 9297978754052024352796) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7047274535) (lf 1135043460572610656) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3375437) (lf 8781587005880947834894) (lf 13624500363)) (node (lf 64324987297813) (lf 117653516173379) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 1117009266424315934) (lf 14295916691) (lf 14295916691)) (node (lf 132507057823917) (lf 1071941932995690510) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 810733704834072708) (lf 3187075) (lf 8560181053094384680996) (lf 810733704834072708)) (node (lf 499739) (lf 123155906297886) (lf 499739) (lf 499739)) (node (lf 123709622509781) (lf 1008901980485697582) (lf 123709622509781) (lf 123709622509781)) (node (lf 68727329415221) (lf 1130533261190987832) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15033958558) (lf 918820090991370268) (lf 15033958558) (lf 15033958558)) (node (lf 1581121) (lf 139650862661696) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 7896161332227578953792) (lf 6510338079) (lf 6510338079)) (node (lf 9187586568371679461560) (lf 9076437670186895654920) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 9076861010750892507148) (lf 2483200005)) (node (lf 61026049777679) (lf 918834384642531382) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738445) (lf 1117015863359963164) (lf 14832738445) (lf 14832738445)) (node (lf 15503777959) (lf 936833943771676680) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552966797) (lf 3424597) (lf 6789149498030877360148) (lf 112711552966797)) (node (lf 9002839869819446395028) (lf 1080981565829988419) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564368533) (lf 9297942734051098345516) (lf 14564368533) (lf 14564368533)) (node (lf 69826438324303) (lf 1071941933398343700) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 100615985488007) (lf 10940039198) (lf 7674737338654227218470) (lf 100615985488007)) (node (lf 1466523) (lf 16644407340) (lf 1466523) (lf 1466523)) (node (lf 778323) (lf 9372080992216517935150) (lf 778323) (lf 778323)) (node (lf 139104664461493) (lf 1130538759688732742) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12148056197) (lf 783713201077731358) (lf 12148056197) (lf 12148056197)) (node (lf 116561924391044) (lf 138552156323916) (lf 116561924391044) (lf 116561924391044)) (node (lf 15101321433) (lf 963880277192065096) (lf 15101321433) (lf 15101321433)) (node (lf 1139548161054703836) (lf 7674674271766769500168) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2617368583) (lf 3506477) (lf 6789140487533087719438) (lf 2617368583)) (node (lf 131403384971407) (lf 963875884313002048) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523156041) (lf 8855220868584682405918) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905372803273) (lf 1130512367516958732) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 86871016292486) (lf 3375457) (lf 8560027923010472411158) (lf 86871016292486)) (node (lf 105015777091735) (lf 138555109433468) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215052822) (lf 963864884029276204) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144046262788374702) (lf 1130537656955863062) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1269899) (lf 13691543628) (lf 7969930297422576746566) (lf 1269899)) (node (lf 8389107741) (lf 100067638165556) (lf 8389107741) (lf 8389107741)) (node (lf 1826971) (lf 9371954894725486215220) (lf 1826971) (lf 1826971)) (node (lf 140204444672243) (lf 1130537662458789992) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1368229) (lf 1134996726899245086) (lf 1368229) (lf 1368229)) (node (lf 1646665) (lf 131955757547606) (lf 1646665) (lf 1646665)) (node (lf 106994141370981130044981282) (lf 9298167931624653324364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8523849793) (lf 8707836055084459556872) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1122313) (lf 3391803) (lf 7674674275065304383502) (lf 1122313)) (node (lf 3691405331) (lf 136352864206915) (lf 3691405331) (lf 3691405331)) (node (lf 7584096337) (lf 9297978755151535980574) (lf 7584096337) (lf 7584096337)) (node (lf 68727060930605) (lf 738668406630473742) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10134659219) (lf 3195245) (lf 8781587010278994346006) (lf 10134659219)) (node (lf 171527639580724) (lf 117658213859356) (lf 171527639580724) (lf 171527639580724)) (node (lf 9076798002144061571270) (lf 8264952088618760306734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175194345) (lf 891803996086911014) (lf 16175194345) (lf 16175194345))) (node (node (lf 10551960982613777399822) (lf 16912769148) (lf 8707836094666878156880) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 116560447045686) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 9371954895824997842998) (lf 6241755165) (lf 6241755165)) (node (lf 9150697582724241866934) (lf 6051162634893771505672) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1400875) (lf 1135001675037114412) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 7895918118056491204636) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852630117) (lf 138555109113934) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 7305577262904345001996) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3162391) (lf 8707754992490189996044) (lf 1204359)) (node (lf 130303739125901) (lf 918833285130903604) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124504285601153036) (lf 7822338307344378200092) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986798663) (lf 1144050660901109872) (lf 7986798663) (lf 7986798663))) (node (node (lf 5167489035) (lf 3490125) (lf 8707836058382994440206) (lf 5167489035)) (node (lf 93091568025196665124454420) (lf 138549404860494) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1744981) (lf 8855446048566051340318) (lf 1744981) (lf 1744981)) (node (lf 139104127590605) (lf 1130485979774369812) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954862087519248516) (lf 3473789) (lf 8560226089090658467876) (lf 954862087519248516)) (node (lf 417835) (lf 139648580960286) (lf 417835) (lf 417835)) (node (lf 136904298930391) (lf 1144009971320078382) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104933028083) (lf 1107986673805738040) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 352291) (lf 963856087936163868) (lf 352291) (lf 352291)) (node (lf 1581241) (lf 117661166649416) (lf 1581241) (lf 1581241)) (node (lf 8523604047) (lf 1117010368217661504) (lf 8523604047) (lf 8523604047)) (node (lf 1040507) (lf 8559955857719852957704) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10000375941) (lf 3178789) (lf 8781316789903305113614) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 1008906378532118582) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 52232238784583) (lf 1144050655263965212) (lf 52232238784583) (lf 52232238784583)) (node (lf 1621357445551800420) (lf 1044920334828765192) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 918828892453707914) (lf 3408215) (lf 7674737328758622568468) (lf 918828892453707914)) (node (lf 31339772796967) (lf 1080987066810892384) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416725) (lf 7896017206044386557996) (lf 16443416725) (lf 16443416725)) (node (lf 110621361578709332567834670) (lf 738675561106538518) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 963857191810515078) (lf 11677319203) (lf 8781541983078813581350) (lf 963857191810515078)) (node (lf 2056347) (lf 100067235512366) (lf 2056347) (lf 2056347)) (node (lf 680011) (lf 8855301945472603127860) (lf 680011) (lf 680011)) (node (lf 9298276040563618382004) (lf 1130534362313244752) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1368103) (lf 864777994370547742) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 15033172046) (lf 1630279) (lf 1630279)) (node (lf 15101272273) (lf 9372081006510169096264) (lf 15101272273) (lf 15101272273)) (node (lf 9335178535360133824700) (lf 8560181037701221892104) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 8560027918612425900046) (lf 4765048839)) (node (lf 12953444525) (lf 1080969474624847936) (lf 12953444525) (lf 12953444525)) (node (lf 53331750412361) (lf 6715425577628246376478) (lf 53331750412361) (lf 53331750412361)) (node (lf 9150666052579048063176) (lf 972854491231772684) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 783713206178758790) (lf 3490145) (lf 8707610882799672016918) (lf 783713206178758790)) (node (lf 100617327796375) (lf 1144052854756982908) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 1117010366875484204) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856946281) (lf 828752501791981604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10478164998020038606868) (lf 14228414548) (lf 9002947965552190685254) (lf 10478164998020038606868)) (node (lf 12685058221) (lf 12080234548) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 8265006136212335362102) (lf 2056395) (lf 2056395)) (node (lf 140204444672215) (lf 1099008061853302892) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1908903) (lf 810742495423397932) (lf 1908903) (lf 1908903)) (node (lf 57730333745223) (lf 131956428636256) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876131) (lf 1144050658485190732) (lf 1876131) (lf 1876131)) (node (lf 8389533793) (lf 9076842994153359736840) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 13490004101) (lf 3375425) (lf 8781478919489890746382) (lf 13490004101)) (node (lf 16308936883) (lf 954875276826345539) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353741) (lf 1116998271307874334) (lf 132506252353741) (lf 132506252353741)) (node (lf 110016824881924623630630988) (lf 747682759824424974) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161207443) (lf 3375473) (lf 8707908120375079010326) (lf 14161207443)) (node (lf 12416639157) (lf 138548935098396) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061472918) (lf 8855256906177794457646) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16175145169) (lf 1130522264866586662) (lf 16175145169) (lf 16175145169))) (node (node (lf 14966579351) (lf 734173611149213724) (lf 9003056057440805912656) (lf 14966579351)) (node (lf 8523341871) (lf 16644489270) (lf 8523341871) (lf 8523341871)) (node (lf 16980386013) (lf 1144050657008795702) (lf 16980386013) (lf 16980386013)) (node (lf 136905775554777) (lf 7674476113383164837896) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15772000427) (lf 819750800632234030) (lf 15772000427) (lf 15772000427)) (node (lf 15638077641) (lf 8264916049926136627228) (lf 15638077641) (lf 15638077641)) (node (lf 16443580645) (lf 1117024663211212884) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 9076464693983683182604) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335443) (lf 3375389) (lf 9002947933666353479692) (lf 1335443)) (node (lf 15906218125) (lf 1008905283517022260) (lf 15906218125) (lf 15906218125)) (node (lf 15906480331) (lf 963856087936253980) (lf 15906480331) (lf 15906480331)) (node (lf 16577798375) (lf 698136016694919176) (lf 16577798375) (lf 16577798375))) (node (node (lf 5167620109) (lf 3440975) (lf 9076842997451894620174) (lf 5167620109)) (node (lf 103916265447573) (lf 1008922871206674499) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632852) (lf 1135043456143425566) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298240007368016167116) (lf 828747553519894548) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 47832447049751) (lf 3441023) (lf 9076734923155465437220) (lf 47832447049751)) (node (lf 1548459) (lf 105564659515436) (lf 1548459) (lf 1548459)) (node (lf 136903762026697) (lf 1117010367009701934) (lf 136903762026697) (lf 136903762026697)) (node (lf 139104664576181) (lf 1130522267014070342) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1466531) (lf 1080949679992627228) (lf 1466531) (lf 1466531)) (node (lf 14295867593) (lf 138551887888456) (lf 14295867593) (lf 14295867593)) (node (lf 17114603743) (lf 9298167925027583557696) (lf 17114603743) (lf 17114603743)) (node (lf 2089211) (lf 7674521149379438624776) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1220741) (lf 3162407) (lf 7305586271203111387150) (lf 1220741)) (node (lf 11745452175) (lf 136351656206390) (lf 11745452175) (lf 11745452175)) (node (lf 61028197523471) (lf 1116987276191432734) (lf 61028197523471) (lf 61028197523471)) (node (lf 1621357445551784008) (lf 1130534357481406472) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 3154239495) (lf 3178841) (lf 8560226080294565445652) (lf 3154239495)) (node (lf 65424767508503) (lf 1144037461594194016) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254343) (lf 9297978762848117375020) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203907735783) (lf 828747553654112278) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7896026205551422750854) (lf 12080144436) (lf 8707908129171172032550) (lf 7896026205551422750854)) (node (lf 4362575917) (lf 11677581358) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 8265060178308352278580) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 1130531064315183192) (lf 2023543) (lf 2023543))) (node (node (lf 10847144907794593103878) (lf 86866653634590) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 17046683726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942181) (lf 1144026463994495052) (lf 942181) (lf 942181)) (node (lf 140204310388959) (lf 9076689871766028861448) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 13355786375) (lf 3424565) (lf 6789149494732342476814) (lf 13355786375)) (node (lf 16174817455) (lf 1135012670153392192) (lf 16174817455) (lf 16174817455)) (node (lf 6510223439) (lf 7822230222052832739358) (lf 6510223439) (lf 6510223439)) (node (lf 15906726091) (lf 1130534357749841932) (lf 15906726091) (lf 15906726091))) (node (node (lf 5435924489) (lf 3195235) (lf 7674674279463350894614) (lf 5435924489)) (node (lf 7010591510958326464662) (lf 95667980976156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 9298167914032467279916) (lf 135804250415255) (lf 135804250415255)) (node (lf 7584211025) (lf 936838892849070116) (lf 7584211025) (lf 7584211025))) (node (node (lf 14832345237) (lf 15033172003) (lf 8781623065464292442182) (lf 14832345237)) (node (lf 16980091053) (lf 131953475846196) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 7896125297933001785398) (lf 6510321749) (lf 6510321749)) (node (lf 136905775308983) (lf 1108015258960576620) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1351817) (lf 918828892922937388) (lf 1351817) (lf 1351817)) (node (lf 48933703852041) (lf 16644964464) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990891) (lf 136353803845710) (lf 1990891) (lf 1990891)) (node (lf 1729451534465237088) (lf 5460875833932270125068) (lf 1729451534465237088) (lf 1729451534465237088)))) (node (node (node (lf 2885787659) (lf 3506497) (lf 7969885230639977381902) (lf 2885787659)) (node (lf 1482805) (lf 1080976071694614604) (lf 1482805) (lf 1482805)) (node (lf 131956429430988) (lf 1117004868377739294) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104396091627) (lf 1130512367651176462) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46732801187861) (lf 3277173) (lf 7969741127546529169444) (lf 46732801187861)) (node (lf 16711622839) (lf 98966650126366) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603593) (lf 864786791201767470) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577896691) (lf 1130534359494672422) (lf 16577896691) (lf 16577896691))) (node (node (lf 12953313437) (lf 783715955829489692) (lf 9076861048134287851600) (lf 12953313437)) (node (lf 12953575583) (lf 112163071557696) (lf 12953575583) (lf 12953575583)) (node (lf 14832803997) (lf 7822338327135587500096) (lf 14832803997) (lf 14832803997)) (node (lf 136905775325369) (lf 9076428662987640897544) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 24741897609229) (lf 900815587818102830) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012041) (lf 7895990175650529263644) (lf 15638012041) (lf 15638012041)) (node (lf 15906676901) (lf 9371954913417183887446) (lf 15906676901) (lf 15906676901)) (node (lf 3260681) (lf 7674584201973245181964) (lf 3260681) (lf 3260681)))))))
set_option maxRecDepth 524288 in
private def p35205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bd477984e309d205cc91392130ab6096c73bc18f0af2061a5c8d251009201140488e771cf2010c5c85251812201240218173244e487c8e780cf2426006c09b84e909da138c92992510ab5494e3cf8ef91e06093477f87bb0db609745f1525182e6489c2da818f0312160c12f847ea49f09ec19c524d8c420f2a925c27305c1491e1f383caa48705cc92180cc8123491c0e781d701220b74168923901be01c402280070002489c83790932116414c30585ed0c7623943f48839035609fc1458289212240d40779244a49300fc08a524783860242922c03f096e0452433d22910cd4906146911c812348e40cd800901be01c40498045008647ac1228247047a075c0e781d304ba0954741906f211e422c8298b6916ea2c7436b80a1211a2dac20f83a30122490401080ef2069490e00d8136a47b243c471522f800a000491782eea42307f413451ff829248428c8d191183602845fc503381de04ea3e4c79f0f91090e479886880130ad406f8071008e012402580450086001c00082430012438481f90d1048a066c0e685d10bb2181c31181cf21c6432c2f6863b11ca1fa441c81a903fa081481990e480130ad40238049008a010c00490d3241e47aa004c0470092011402192391d7640ec75e83e5078e252c1e485d10c4e18ac86c90db23e6435c00480d501a205ec007808d23fd39f624583b2801301240238043243e435403882270011090e15a80df0092012c0228043048639f483e912f048a48aa73ec2431cfa48f291fc1990082008291ec0490096011491e9060a447109c37a847ea3ff0ecc833c48b0ab539f612182b500e2012c0228043000e00040cd8e7d039a17442ec86070c46489c84081cf20a217b431d88e50fd220e40d481fd040a420c819c4270dea1a8a73ec243012648f4022804b048e421415a80431cfa04ec077903303a6490c8364e7d808a012c15a9223008a012c1239085047a39f40cd804320ce154407b8091004200fc9219032a0cf010c02580451cfa39fc8ff906703ae42028ffc5b10b4a47fc0c78395242d419e022804b008648fc12390851cfe39f4038855b083609740e7924308fe4144819906723fa03bc01f827f0302043a921c071009601140eb81cf21024144920c28920cd48fe2da842504ba11fa91ec2b52463010c8d3522f820648d44335067800e000430485ed245d090e15a80df00920114021824323d6419c9139062a0cf0ad48f592271cf239dc5c8c3e507920f1c2e885d909d2138c4a5855b0836102c00783b0929716d4212847a84870ad406f80710092011402182431296469c831494b8126469c73c8e7707ca252c12e825524622e6c590809d01422b9c5c8842720ce19bc1028b9f209a0d843028041036a059415387b6a4770fa490e522d8bfa10b41da51f3884e1bd423e424381be01c4022862f2472090c123824503ae073c0e9908f20de422c8f99052a44348b431d51f38bda182412e825b00920114021800700020f241e684e923e618ec47287e9107248840d55239808618bc46e5237971e1f445c452359222204a919c90f11e13a3e7488e8f0ab548c62da8425090548be31d81ab245b48a447248dd87ca0f223a0c60500820ec2004c6110012001c2f486d70cb618ec47187e511ba23c42e787410d6d48ae0b9813500360332914c9111071489e0b980d2a44b09fc184522383a641b2910c2ed171e2e043548b88a43f0fbc90ec6210791486e3e98b3287db13741f683caa43300f41538114a34f05cc8d35217848608f419c521591e62302909c08d019d48462ad832302c9483e820824521a533963e887cd19c947de00d813e905747dc415520d8886482e3f98830a34f033c00d81349143469c45052098f3e1f1a903c65d0d9148163cf81cd0c5218b43e452038c5e0f228f9c79f07ca418c317824723e548060cd81cca3ff03d409a51fd81de04d28fdcb0303022b928fcc1510321226e44d91f7923a233a8facbe30fae2fa28f9c3cd09da1f228f8c62b079947be0c1818515b547b631783cca3d7066c31781cca3ab475458b51e9923a226a40ac8f31029479e37f8732a3cb241449451e38aee47861ad91df8f3a1ed28eec8cf116b247445a51db901a23423f9c7f3114122e6468884b922a212a3fcc7f9113611223f8c7f11171476658b91d7971e47560bf8af8a3a7217c4868822a3a30c1c32a87908f871e7c3e151cf8296053c06751cd8cba1a828e5c61f0cad47262ed85df0d91471e2e885d30d9123e63f988f885d30ba48e2c32d04a5470e0ce819f06711fde295880f088e1fdc45251c18812156a8dfc00f019d46f603080cea3570d9c8d551bb817646e63f9880b01c5208643c880d922a20823fac7f51019217648a885ca36f0d342b891968367121c26540ad815a06cc11251b58c4e46ce03483c8a36319bc10641f383e60d5c19c51af828215c40ab519b8a52466a8d6c357035a0892678c36906ce33c28d5c26d059146a630083b28da3243c41f46cf8d9e176436840d381a6005406a48818fee220242dc7f710b5469e47d8920a34b08dc490885791f6215a429c91d10a5468e24584b8a34306bc0f64913922a244a8cfc877233b2474415483391b220ca48dc91d1235466e2958446a3331fd44135197828202740ac919581c6464e41089151011464604e809f1995463e33483330ab5) (ReplayFast.packedGroup 6 0x18da967c397030d4b3601480251ffd4b2e1cc83bf02464aa444452c989822e5a963c617098a0efa944c17725114b1694d804b258723ac03992c1919a2002173c62b00be0f2a172c2e5064a0b9a03ec04d00fa002a873c19321cd4afe0ca92b2a57b065415e81c124a218f295dc4dd07954ae60068136a56f06540df92b5a4ba01ca959c60f00a60702958c6ff0ef21dba957c19501d60aec0e092ad824e4aae42192a991e62062953c06507910ace3ab8759027104360d7810d055f0acc18e82aea54b136c1e252a387ee4a862fc8656827b151429f83870f8904e609e801702714a7e3ac84b28e7b03bc08747378e7a175439b4917922e213647d884ca53b4a745dc845517554a762358461174521464418850a537183431d5299907e22140df80c524cd4a5e0f88236a52b18140da52938952156a948c08501614a3e338846b01424072946c605036a041c0858021014e0ed2945c38305bd4a260778136a50b118494252878fa22c5a942c0c50d5a423a6ddc46108de11ac6dd5283a2e245b436b916ea503028460c527f90ea23b293ec60d0c1e44ba0d4c193005a08140d4527b82160ab293cc085019949de04280b48ee31bfc39c476d8eda176c3b852758c5a0732939c5730aea0ed2431c90d10c549c60a7814901651236246870aa4df244447e526d810a033a14cc299021d49ae15e81c0a4d300642f252678c3649961cc83bc91ff20ec47988fea4c709cc19c5261807e044292fc19b0c52179292ec6d10ff5135e07b84d70929496e190855aa4a31b4447148a7a26e229a91cc885121e1fea918c01724a148be1f083d31c59487e78a82891d6522be48688aea4270ff4907c035076547c62f287a10e0a156a89ccdfd08be377289bc90f110944ce0c981a8a263016c03c50f18f4243c2896c215067143c6380855aa1cf0a242f6802f03554396177883f121e2192871c7310f65437e07781108f8f10142b084108173169c1c687c6816f02dc00780b8a1bb11a407150db8f3e168c3b487c4a1b3050c1ba80c702dd435e1c0879f0e9e1f1238ec72d0e3a17923dac79f0702167c3e2862506aa15dc3da90d58cba21a220cc59f21a5104e209852b0831434e3cf83810f8d429e26590858fe220ba75dce090f9638426d0cbd717b61f2c5ee4903920636846cd87cb1b3d240e4818e0d0f9e382a481c7d30fb2384a478cbd717b61f645c348a18b021ed2434c79d0f661ed437f85fb0bc9044e0898011022d20e601f83ae8fdb1ff43f4c00b0fd21f9a3f2c66308150246034809082f71e7c3a787c50a921c2a048c4ed23e101c61c587c8801317e41d640078bda06a2000c091008e05ec025804921a2011481f824503ae438c00490e70c52073c86585ed0002001c06f90e10de21b3432e90e5040a06a441c87e911ca01c4370863e80130244023817b0096012486881d721c6182400444b3870e1f0a004c091008e05ec025804921a2011481f824503ae438c06f90e1001201c40038001039e074c86590dd0bda18ec47288e90fd21fb441c886903520bc40fe8205071e09a437a90e482f7024400480df00e2011c024804b008a010c3f2904121a6483c31791eb03ae073c0e990cd11e2035406883cd0792003c00d83e7097641040bd817921be43ac45090f30966182c4819085214d39f6258852491e343ac30485ed21be001c000863b11ca23a43f487ed107221a40d581a905e209fc144828b03fa08141c790a721e243b4134803f096e18041da83b30d220f9c39e873b0ea61e423f2c091008e012402192390fca436431388dc8fcb012491c8091008e010c022903b1d7a3aec3f280d501a205ec007808d07ca252c1e483c70ab6174473e47e5809248e404880470086487c86a860900e2089c1f291f30792435c315865b0dae17a486d863f11c61f9447886b78f761ada450c73f0ebe1da45a48bbb17ce1e5c2cb8377089222843de508585120bba779c6f10d9d12ce17184f304e6122c08a409181be0124025804500860244259907d1de644ba259c0910092012c022908520c212cc89b824d244d3bbe12d818e89670244024804b008a4214830817300863bbc06a44a7894e12cc2ad4eefa4621a9c048804900960114842906102e63bc41c18eef225a0b541cb9139031e16c43e387bb05fe2f9a777c091210a48c400480711ddd42c62d4818c9ddf0124025804520c205cc02180cf2426006c09b84bb22621fb447492572266010c00d8049009601148308173026e003c17583831de23bbc12d81e1031e39dc87d85b10ab648bc272848b21620b841398114a26321a446082f1071e063c2d485b70a1644c2917c00f051248ba918c0910092012c022908524624182842c09100960114021819b24b6497484282470c52075c0e6908105ba421c305925ea4bb0244025804524b649740eb90810c12497e025804503ae42040048071000e00040e781d320a241b42f6863b11ca23a43f487ed107221a40d482f103fa08141c782690dea420a92ec1c30122012c022925b001201c45bb8b690caa097412a908116ea2c7436b80a12106109c5b5525b80863bca917d22f07ee17e492cc4970765495e30486db0c793bce91381c3234d240e43288690fca1fb448188e917231d2c2df863a8123037c0248045008602445c890631de649560b99253826e494600d80ce9de7)) (q (ReplayFast.packedGroup 6 0x179c3ba911d0bde446432a8908a67b10c41da530ba2164c4c1dd490980764d3a46fc4df05aa04e22e1c23f0671035606a910a8777012c21785c30b8216ec03987fd100620043fd891110ea233448787e7111a21141df81d721fa4a640e081bf20a6089c99e807b001604749ad40d5809610bc2e185bb03ae079c87e910701aa000c98991150776433499f911f110f4c1c971926a81ab012c03992b710021fec11388cd121e211494c81c120a60aec9ac80d48c2f3b8405c876c89531dec3c0911f223a1eec37e8746885f12a4985842f220e1e1c3be8783222a447c88e86fd0c2e4d1a32cc03702ba437c0c381910ae605dc2dc461787324c1c25f8617110e222c48888cd11be211448487450f721eec88d861d03ae1bbc87e8195037e173c11386590d954c2e02492f383ae43f2935c19524d510be9a381d721fa012425486550c9a186c979905301b24a647ff890f0ff610bc88f9331108e21d44469335222a4c4c95a442f80923b843ba911d00e6008c1d88431085e44643d787a7173d4bce0eb90fd0c36012498592cd25e6447c3bd911526864d72979c049057a4d1498b90cd108e4bcc929535d8c360e640248073100621d444683bf09824d6e91390cca617075c87e861b073201240ca932d044e06fc4238875111a0efc936935b2616447a9adc77b222a13049acc17321994d5e0ae80b2a6ab03ac09353318c32065499881c0a6a705740c343f18c420fc495d534d82e6033a254c4a9268d4c3e2ee8020a4a705cc30b804b24a512a602584a9223e075c87e9345219a4c3c0118027259a4c4c855911502ba4c1c25f90df110a125c48788bf0a114cf60ca8801119a211499e530f8952447c02581d721fa4d1486681950c2e4c3c7ff80d920a605cc929888b119a211498b81bf056a089c915525387320efc25d9252a68b0e6416292c7262e4b8e971888aa61f12a488f804b00e6185c40187fb10ea243c446929920a64c2e1cc92c7219a1d260b9926c8953075c87e81e7220e12a4885934d0e9112a630f930b0bea1bcc0f3910703ae43f40248657261e4d44001931309524d1488a5351809201ca987c7fd100620044888875119a237c4468845261e499a9a7c43107614d3630f8ee11dbe008c96685f907d20f2c1d884e109ce4d2e21784210ab51d2602480731002233442287490092065430f81c10c2a446c37793258bf24c929a4c4e10ab54c2e9859347a476442a9a2c3bb21994d0e11392b6a683137c09d532182e649e2985c1d721fa012488c81e7220e4c2c990911500e6000c1dd933f21990eee30d80490576130409392cb103223cc1dd533f89522e72990d11903ae43f4024930b262601ca985c8012616233415a9320a67b06fc99dc22701a14ce620f855aa66f1d3c2f2533580964c1a999c70306714cc615e81e7220d44b643a890a8f5b244446f85ce8d3f1a7c35187ad22594cbe25b82a30e714cb604280d0a65700dc0ae8087042602c2994c195009249ae30c926aa64f1974351532587d2195a991c65d0d994c864229316a63f1ba430e86cca61f186c0ca81bf044e0e64987531d89764c6e15a813aa61f187c98785df0df6173c358911b0dd21b323a4c2bb0e9213b4866474d901a20b23a4c6212635171e3a685c70e914c6e1f483caa633065430c82c503810fee01f83faa62f065430d81c0a62b245446885aca627008c01390ab095e17e41fdc3fb07654c460b99052a617187c30d819507321ff440188012616244443a88cd0dde237c446884522364c3c32d86fb0b9d4c3e1cc81950c3607041df82b509761dba985c61b032a0e643fe88031002244443a88cd11be223442283bf037e12ec113930b0edd4c3644592e3037d4c2e2ef86fb0d9a173c32d911aa613057401b90dea60f0e6430b84bf077d4c1613f82eea5e344649788fa500be016c02e81e524fb49f487e90cd220e0aec98292bea60703ac0905299832a4a62978d2f1079e0f6c1f1910b222a01ac034806521fa433482980d91ffe4bfc88e92f721564c04883860f222a4464981877f223e4b4c982c6e125a34b444235303a23a446400680151dc21b843d38bdf17ca098c3d7858101694c0615d828d21ca4afa97fc00d0c024be625683b2a5e3446402192f900d601a403290fd219a414c30780d91ffe4bfc855802725e201ca97fc00d002e00547708edf02ba02cc210842f25fe441c1cb8191030e04442d09292a5ff183c15d92bf24a24ba297cd1190086442c97c80730c1a4bc297ec885121e4bee3fd8072a5ef057497b52f9a21601bc319800d002e009c96690ab02ba4bdc88a840125f2043c1828b9ca5f318341cc863300864a6c471890f110a0efc26090cd00ce07b297bc00d002e12bc08852f1900621d447692f0a5eb08741098338a5e721d444652e3919a211231ac88b25c618d2978c6e10c714bb600680150bd24bb2977d2e925db4464975c21f086202d2974c5e90c754b9e312877325cb177c36952e3919a23aa944d13711c512a601390ab01de4b340118ee11dbe057408884a9096a0e7c05980890ab613ac94452e1a0a605cc09c52df851a040a1ddc39902ce22243ff83bb00e6030c966926d20a513de1f5920e89eb13d42a484f6a5bb01ac90152db891613ca96cc6ff0c02179296bc601095a484a96ac047024e000c03952d3858a4afa968c87511da) (ReplayFast.packedGroup 6 0x4cf4471890f110a4ddc0e69379848a091c829936522354dde06a801525da4bac978537581aa18341cc82b503864cf4471890f102e221409083bd02ce030c0699052a67b0354306929b25d2179c99e9118a60b3e9488390cd01aa18cc0f6804b0732200c4008875119a2234476886b258e447c316929b0bce17ac88e87770dfe12b43b78739056a4c129b9c60f032a07044238875172323b44858b90a6e321d4401881d25a91966023936f0cb24d52922c63b0bd644741519244a6df009c039536789820efa9b0c06907954d6603483c6a693035403592ff21fa4c0488e5315a62a22b2997c5eb25354c962579308a6271bfc300932ea5bf17ac88e52ad873e149293fc06b23d946fe93f8802a22f12bc29346b989ce4d221f8c06907e1035688b81e701a912a603484ed07950fee1e090fc8203014c95740d58202445c31080d5079e0fec02f83c887f74c9487e9107020203541e791171f4a012435c83fb001a01a486682bb237e447c172861909524454261912d255e447485585f9248312dc1d944a9809249ac41f890f10ca0bc44238875121618643c084a9223a446c37e87470dde1f4c5ba51bf87f6006400686b9222e040431080d5079e3b8476f85f907660ec42bd91bf09c2139c3a8855b080e17928dfc101222e03541e7936a91eb0f3c1e446b98d7217e488b46b9a20e3e9408083fb00d2433499290fd057601948298049032a445c31080d5079e195c36a86ef0de6446c88c8615045e196c0e08847108621d447988f510321ae41e284bb018604a2896c0490c3244b21fdc10101aa0f3c90e9116878301ac1e44101a22e46fc7d2810103d6441a080d1bf1f4a04041fd9114820304048df8fa500ba43f402d90cd0576442c30d83c10086445c3bd8781223e447426286fd0e96241c479884326b546fe1e081010086003488580d5079e445c1ec91150f0e1dec3c085f90b8a0ecc883911f223a42ac1578513051a23bc5ad90fd098a019c86643fb8202017487e805b219a003488580d5079e445c2fc83fb0765188e1c7818687834d640808043221603541e7911707b2445497f85c5223a42ac1e086230c3e43f488f88ef237e441a477c28d21c90f0606a91170bf20f3c32b91bf0781141e48888ee878304040069117221603542fc83cf07660ec42bd83d9222a171485592ff223a3b8488382af051a1bcc88c87af0f4e3552080d10b01aa445c08083c10f0e49021e0d10b0a0e040488591170ef61e041e0911d223e441c88b804b0b8a42ac14690e5264a43f2872c2bd21ca49aa080d1bf0201490688a83d903d63e928dfc1e7222d19ee02580eb058a131495693168203442c080850781aa0f3c88a83d926cd0fee24b8057057613049ad8847107e210c43a890f11e6230c43288190252059c28382f10b520e3c0c74101a22e04041e0c1e91f490406885932521fa186c02b9107073203541e791170bf2171408090530cf6195c30e861f2236447c21f926b108e21d444683c109760fec409c4ad0a4d19ee30d8057032a1b5437786f322364464117843f0cb606fc35c884710ea23d22e2c5f925bd0406885932521fa0404866911701aa17e41e7817307f612b48df83b287f742ac33d91068203445c06a85f9220e4c4c30d8057032a0e641e7935b108224443f388130b8a0ecc1fd803b21563ffc95780eb09761314005911f012a187c9b0924102012406423871510ea24029b4c173026d4cfe02b933ea6cf4d3c7d2532583ae445a96fc4af07f521b648e886d063119ee157911d051a2d8232cc81911e61ffa2e2c497095e12b4855911d01d64b7a06ad11701aa19640f3806b21fa0654032905300be3e9403490cd0086003400a910705764c949b385c50b76186488f8775223a4da49b781bd108220fc488890f11de1fec03992cd25d6057405891190bf20fa41d881fd0f4e103433d536f80d2017c03590fd1f4a441c00a800d008601948299325219a4d9c30c911f0c2a446c37782270d9e1d5c9b6c65526d718841e253698caa4d0a9b3c2bb032a18840e0883f1086243c47987fb10324b5425d83e907894c9687e9107219a4d9c30a911b0dde188499253678576065431081c101b220fc7ff890f0ff601cc01390ab0bf20fa40ae865704c602c29aec4af24254bce12083388cb3445c32c80d4a4bb0d5c158465983ce07a4883910b008600347d2925d222a075c87e861b256a4334030905301b24a647ff890f0ff6219403980272156057432c873d071e09fc17952b589824d7292ed10700864c4c92e806700c243f482992f30ef6447c95a926aa5e74c4c30d8399256e01cc113822f1006200488d8875119a1bbc30e888d108a0efc93593170976447c15a86cd0bbe1dba92ed313220e010c866925d25e54d96309843f24c94d8e2ef86cca6bb0e649ae53618bee1bfc39c87330ede09cc9afc35b05514976039925d26b54d7630d934126b70aec98b40d581aa4d667d281e9222d4d3e01a8078a25b49ac37e874b225a211a9a3c03300f1221e02b8886a68742ac883911d055e0a345a95341a5c60efa99fd31724d60ad49a0911ea663174c366530ba4f2414a91dc03100f147de487881681ab035488b442fa3ee033206ad23b01a90eee15d81c081ab442c06a92cd0775035698591152216012c06a911f260e222c466884526624bca06ac0d5085e))) (q (q (ReplayFast.packedGroup 6 0x179c88c89092599045e7d280d505a2045c14c911f0c160b4c07788df00d2074c81990fd056a065402481c1108e21d4476924491bf0b4c06a8299223e182c08b82d1059644547d28633221610040259307097e222c6d988cd05fe23ac819863b265e00342f3924122390b4e1688fa503a643f402481171f4a0b2c88a8299223e42ac169910b00d203549b7880310ea23b41e6862711bd143606a821f086224a435142d380964c1c91c936e8533045c1688fa51dc23b7c16a82d3215603bc8198139002a0034030817520a64de40ae8299077b4bd405842d385a2045c16a8fa501aa0b4c885862b2562074c88e90fd0bd6183c024863b237e4dba169c02701aa012c962936f0bd60ef488e82d321f9045e16591151f4a03548668047259643f408b911f09860b149b9411781aa4334964862b05a24b2c87e860f1f4a0b2c88a8047256a4dbc855807300464b3497788e3121e20fc95f82b511d223cc4608ee11dbe045a14fc8210721045e1cb815d2656061c0c885a90a1a125c088811701e20c1414f876d071a0ce2977c0d525de00745c852c98596445406a86332216100496452b581aa183c401880110ea233447688450c764b4c2f5911f256a4472965c1d305a14ad606a82d321fa183c401880110ea23344468845257e0ad4958862b22164a4e1cc936685a718b416992b0a4ff43c42ad925981ee1252168c0d50c660b440f6522589864892168d27f05a13416079855a896b12d49494b9181aa18ec97485eb2232447496c89298cba237e92b911a85a30b2c88a8fa5220e0354319910b08020b448668929223e237c0f643bd832a035430683991006200443a88cd111a23b442283bd25d218f40df91190daa089c9924929809603543069307097e222c44288cd121e23ac3fd88bf0c7601cc28485e70046496246fd10b01aa0b2c3198401260a237c122911b20a610fc5c942d19f4a442c02582cb01aa18cc2009115256a130487e89291a0a09141239053223610fc6d742cb9f4a035416582d10976136c26e911f219a48948838b9124a70b1447e5225857e2e469b8860b17210b467d2922505a2012447e42d1a44a0b2c7d280d52596433497c9253223e182c168936f21550b4603480d520660ad416890fd032a0704423887511da18ec1f385eb095e44743c28526a4a70b2c965925321994be616592cb219a01a406a880310024c2c43a88cd21fa23b442281950c1e070415a813b002218ec1f385e70bd64be488e52cba44a0b2c06a933d21fa183c965911f25a6211c43a88ed0c760f9c2f5911d10271e1440952cba6420b2c31592caa67b4c84165862f25954c8691282cb01aa200c4008875119a23b4422930b21fa183c96992bf223e0ad431592b1223a4c462f5863aa617074c91252ed8db618e2912d2251f4a012487e8047219a010c0229053048a00049908ffea44b035488392ed223e182c16592250c5e189c87e911b0db64af2976cfa525da0124023804521fa4334829824526094bb6165862b244b4894965c2cb1f4a03540398027259a42ac1f384af10720f2c21892ed25e148961658fa5244a010c02492caa44b0b2c40088cd108a48940349253223e49ac965c3e721fa4a2631783caa4a718ac1f384a8a48f06540e052259002233442282cb01aa43341dd90fd00d618bc92343bb832a183c1dd42cf8dc24462165cfa501aa442c1cc860d00960b2c25d83bf11162214466890f11d61fec94d85eb223a12b416792cd00e524a611380d50c1a0e647d2804b077e221448787fb00e6008c00192cd2596185e9bb816701824c2a165d10b25123e9402580d50c2e447c49490cd24a643f491282b505964c5c3c28847223a21d4476932ea44b3e9409c922511162334475933d26f24c42912cfa500960354306922520a64de499e88e3121e4a6299ec0d5265e447425682cf80764cf2165c0d50c1a0e647708edf056a0b3c1659317108e21d444688ed12160ef4997929b0c7a44742df85e70daa1d1c3dc86a9095a446c36791c904821ccc39c92df86b60ce2929d10b03a64a22912c06124a524a630b911f22164a247d2804b268a23f60e990fc8c2f442c9448fa500960354306877f25be0b543b687b90c2e18943b792b10bbe1bec88e85eb2536239447188e71222243c48288fd107e24a446f90fd032a06fc11386cd0daa1bac88c87a70fc21c4c1c7922491bf091c9824617a512237c3bf82d50c2d4c360ca9365045e4c3296fd10b251243340e990fd25be06547d2804b01aa18340398023004e4b3485584af267a238c487883f25324ddc0df9053044e4cb296fc19525123e9402580d50c1a200c4008875119a23b442292bf037e0ad49ba862525624b7c94d5375a5121dfc3b682271dc2446c11790530172034a992c6ad223618949915289a51212ec06a860d07323e9402583bf110a243c3fd888b119a23ac0398023004e4b3485584af26794a2606a863303da3e94025928926ea21d44019324a6f303647ff5325809601cc01392cd264a42aa9bac067033603543068399111a23b448583bd26f24c1488f929b25d218f42df911926ea073431486db22354dd636a82b503921d1c99186a922354c16033819b05ba49d2944c0d50c6607b47d2804b0732433498280730046000c01392cd215612bc9ba911f258e4a2499e53759f4a066c025862d26ea) (ReplayFast.packedGroup 6 0xc06a910710d643f40ca860f05764acc4238875118623b431d85e707d613dc24b85090976130c173911e90d70b2c317800300be0f24165883f87d6000a0e6c00303ca0732413c6270791073606a80030596209c88f860b07e6073402f910707f6480c87e482787e6136c17348198c1a206491e929a903b17f44844817904e0c6446c88728c2f05cc06641cd800603542f581cc8a0b21d442342cb8006079428280d52216205c88a83d70c1a0e6488382cb219a13049a083ba8597441c8858817222a03541eb8505110e447c00182cb0c1a016c0778819121e219445f88e325364cbc974863d0bce447488c86d5096e492413f861705e612ec3ee850a903306541cc883f110a070498e83be8a0b141487e48178a1a000c165910b10320f3c06a84af242617f4282881d2232205c93e481d806644c240dc4090865206640c90fd10361434883481b902e000c06a860d0c76238c487883f0776433402d80ef267d2066001805d07fa4d1a40bc0030bce4d722e1c2490b85204e01a880180b201e23f3c00f01a11d16928863885970b2c286c1e5000507660ec800289d70e3c17942cba2160b2c88a910721560354306850521fa13ac86684c1255d13ae88a800301aa18341eb91070a0a43f401a8887223e3b8476f850d121e22fc471863b265e18f497485e7223a1b5488c8617097613ac2728509092e237a30bc6ff01aa1834001861705a2414c986911b0c4a197496c86c90eb225aa30bc00300b603543068139027605cc00f9053261a446c2e3c6250cba1792286c00300b603540ca860d073220fc44281bf077e089c25d92432532414a165c2cb2156441c00180d525ae447401a83cf0a0a43f49809131219914160ea800289d30ee45ab43fba4d60b4e928863a85a3016c92a42cb80064b5c1fe9342839b4b5c88e40039f4a035400183cf07b60f8c8859115039a010c024804721fa433431792ba839b3e9406a800307c644541ed910b079e073416584af007e0ecc2e88601223a0f1425d84db09ba447c866860b24a61bf43a5890711e6210c95f88fc859707347d280d500060f8c88a83db22160f3c16584dd00d2074c1e590fd0c0e189c88d82d1108e21d44768813223a17ac36d863685a301a41e586272236065430381c1037e0ad411792e085973e9485581cd01aa000c1f1911507b6442c1e790cd01d60b2c25d84db223e494c093881911e6210c95f92dd21f90b2e06a8fa500060f8c88a83db22160f3c168806525fe414c88e85eb05950b4606a8fa500060f6c88583cf078d0b3e31592a485974bc406c85fd12123ffa0e6cfa501aa000c1f1911507b6442c1e781cd095e00fc1d985d10596433426e936085973e9406a800307c644540e684af079e00fc1d98601223a17441ed910b220e0b2c25d84db223e0afc89683fa85973e9406a800307c644540e684af079e00fc1d985d107b6442c31987450795073600183cf1f4a03541ed910b07c644540e6829989ba4d620e6d1071f4a42ac00180d507b6442c1f19115219a03ac0e684bb09b6447c30582bf024e206440e881b11e621d446688e9121621ac2e3874b05e216fc3e98636839b000c1e780d51f4a0f6c885910721560f8c88a90cd269218cc1e5862f03d9045e468807d922a22b2001cfa5059e43f402480d5059e43f43078299039a045c25d82cb222a3e9403e90ab0006433427184ed09d201a488f9373056a47f449488e911e623041cb817320a64de4984815d092e06442d48504800701f48558fa5039a0b3c87e80d50c1e000c31d863d25d2179c2f586d52232447428692cd00e62004466884525a6447c3bc9312800701f485580d51f4a045c16790fd0c1e00fc0ca84bb11c623ac48788cd102e20fc40081bf00e6089c00192cd0c2e048a03ecfa50596445408b8299059e43f406a860f09764dbc4018875118623b4485850b0c7618f42df807d219a13b4169911e80fb3e9408b8299059e43f406a860f26de200c43a88ed0c76179c31e86d509764ba488c850d1ffe065440088cd108a06fc11385c10ff6243c40b87fd12221f9c01380eb0016048c03e807b02ce414c03280cc859f074c0e6c1171f4a0a6416780430092011c02290fd219a414c0cd862f048a0734099800124f23ffa167c299059644547d280d5022e12ec16882cf09c613b4274911f0c1624a447488eb11e6233446088010a1201cc24b9309259924a601f80d51dc23b7c31d92e90bce17ac88c911d096e237e1da922d26710b3e14c80d50c660b3c3a2c06b03d90b3e08b80d50596445488382991f4a4334912911f0e8a18ac16888df172216ec304860f0c7e446c87e86d5048e07343b486cb0cba0b3a46fc29901aa3e941659115219a489488f862b022e12ec47188e911d6243c47988cd102e20fc46088010776142c03992d521fa16a400192cd056a0734091815d04b6059c0c6474581aa18cc32cc19b03d90b4614c82cb222a3e9406a8117097642ac9b7880310ea230c476890b0a160b44276911f0c1618ec31e85bf05a71f443a242d1822e12ec16591151f4a441c06a90ab26de200c43a88c30a1616a43fd890f102e200446688450532433491283bb0cb203ac88f90fd056a048c0cd806b02ce3bbc93a429985963e9406a8117097618cc88584010732183402583bf11162214466890f11d61fec31d92e900e6)) (q (ReplayFast.packedGroup 6 0x1dc02683cf07d60ff487d90ff087613043069265111244dc90a88e30a1501de0f283cf07d601dc210910480ef01345c883ba8057076c00181632072413482b83eb20a20b440158fe103ca413c1f590510c1e39d4738807500ee0f3c1fe9055110e4174173813b027207ac00d80f501ee238c3689137037e22fc11381771dc100ae0f2904f07d641441cc860f032a39bc7398075079e0ff482a888720ba0b9c09d80e901de40c401582d305720adc0f588e511c6239c3f486d1226e4794040807f037e22fc1df822708723b8421b84bd25ce08dc3dc88550fd6204437285ab0f521f7a169c60f05a50b9e30782b505a7491c81986d111c6118431e416383b60f3c0018163219e43241f590cb11fa44dc47183cf03d5058e16982e703ca076c03a8077079e000c1fe81631dca3b8c88791012212448421d8051110e23f430990a9206644a44469125056a141409d8139037e006c07a80f7044e05de97390d9071a1efc1de855a82c70f3c001816321f610ec028860d02ee49920b1d0a900ea0f3c00184e9056a058c09d44e9809e3fea0b1c077079e000c00d814d01ea03dc9758ffd056a04e40b1842191fa05de89b84e882c73b740ba817725ea02c405a816308423b6a7fec04f0382491c2f488452222222c47e43bd82c60ef27fdd24717231b44274c8e303d50b9e0f281db00060b4c7fd83cf09d201d41fe82e717213fee06d8ffa9723036c80044e981b6400a173c0db1ffa3fe421d8051110e183447e86132066402c89b9007056a1894471813b11b24ba400f9009200a197496c42d387d6076e0ea81e909d2415c16981db000640e482682e720a2183c02981e5209e0eec422888b077e130482a91150da2238c88c90310066118431c85e7079712bc1d942e780a6017c17383cb20ba416436e891d03ca413a494c6e50c7113a688381db05a6000c0f284e9009a24a421d910f21f6441430783bb0da2238c06d8461219a3ff2494c1db172513a600190cb08762e4a0f5c6e50c79076e0018b9103d6413402e928903b6414a0f5c2d3172240e40018929223a43f42e2903125ae416c828861b03d6413c157828d09d2040288ed05320ae017c17383cb0c1e4b5c82e905920b60b1436e85eb25a24afa889c5f907612e460f481e5172142a6307861b221d2e460019107215224a496b9113006a01e406d911d08b64bdc1578b91051a2d5a889d12707a6444a88ed00307a63ff2494c003223607a4494511b806a073288cd30125ae416a285c63d08de142a88ac2bb206544362a485b88c7f20d429e463d8c7e16ec31e510b896e46a2883c05f078d43f602f924ca1c7169c0be50db8b3e16e276dcedb1dba156a174c38305d1436604484210fc9433631c85e9103a4442856c60d24c942ae30781be8797189c1e550a9a2120f4c8825053a0ae0f4c8285033917e4b8c4614fff8f261bfc3c84edf9dbe22fa7d2c5fd07613bbe326877b0f021c2c2f24ee1887610e482c4929925244341e991209dbf22346d9c505037d2e4685683d3215124a61ee83d1221d1a7e2fd869e923b183c95e491580924ada488c3db2589243e0cc928c921b0d2c8cb43fb8c1e0fea309c6132619241e02490e4920b018491548fb80c2469a479c19b240923be3d1918e91c30d348d848d987ae4cba46bc04911dd233602b934491970e6496348c980ae4d6a003c193000d231e3ce90e28f6b1ed420c47c788a21f1a462d1ef23f5055e0a0815682d3050c0b4416f828605ba3d5c7950f55069e0c981a68357064c0d54159828205620adc14102b5054e0a0815282ab05040aa488385da46aa0b8c14302e105b60a1816c82d7050c0b541bd832a06f21dfc399077d06fe0ca81be8f7b1e5c3de4835910620d2414c8831051203e441880e9147236446b489791b2228a43ac8d9112d200e43a88028fdf23343f7488b919a222a44ac8fb1129202e47d880a90bf243442f4811922a20423f5c9150fd5224648a889090df247443740ed923a03b2041c91d0105218648e8860915323cc4834873920a22a23f1c90f0fc5173e47085ce8a7b232c29e4871919214f2437c8c50a792046463853c863321cc18c480590e20c623f5c86f063103b640880ec81072014041400b8fd6002a3f1c7e300151fbe3f7800a9213177c35048fd8c36015c21d926491db189c1e248df80a24d92461c057262d23061ec93348be3066494a448d8f4212320d4c5f1035122fe02b926691431e7445048ad8b3243621f6c06907d91c2e3d0870a83f706740fd47c18f3e1f023e2c79f0f8905960a48164836b06640da46698f4619a23d9c79d0f651ec63ce87b08f5f1e743d7427d833e09f20bec14b02f91ede3ce87b6895318ac2544885870e436a05cc79f017113de03591ea85a3014402b904c859710a41d840d5865a0c9c170400389ee442c165805721fa0144829800301aa016c16891a7107f04cc0e180d285a3000c27b910b0596014482982d101a9143624584ee89ef000c06a883f05a7016c9a741d98dfe1dca0e0c60f032a0b4c0e040d5800613dc02e90cd01aa0154885862f0792433406a8055107e442a06ac1d9000613dc02e82cb01aa18bc47a41d983b213de28684f690d7014c0ca935525564aca423c4bb078d13de00190cd21fa014c06a83cf006a43f400180530596073602f807881ab073488a90cd0596) (q (ReplayFast.packedGroup 6 0x48c81783f12312462c06c90a308f6238c92b447b88f643e48c583f12312182436888fb244e0ad41229247228111ee1f681d51fba048c8178025008e01cc0ea8fdd024640bc23d80df22fd11ee3fd91370da220ec89581d51fba011c1f6918b07e246243048f5d230a1ea48b5847b07ca1ffc90a860500820ecc24b83ed108e14227aed2c111d620ec895905b0daa3d7282dc3ed23160fc48c486090c72179c2f5918d07ea414e2568f6180820eca7aec5b71eb920ee0ea8fdd07da048c817918b07e2462430485ed10764bb27aec3f5090120ee023802525850fb6091902f079e0fc48c481d51fba0f848bf83db22d60f8c1f6918489b3003c205447b87e246248c5806b00ca450486690a287db07547ee8f611eba036485180650b6e0f1c4a5847b09b2134c20d855a82470fc48c481d51fba048c1e783e107b60f8c8bf916b230a00ec21490a90e820ebc2f385d10c0244ac24b84af07da463401490c721f20a3c075862f907606aa091c1d51fba18bc1f89189024644ac2f690cb231618240ea8fdd00e64b0447592ec8c5f010c023804521f21d248514123a19607547ee8123214601140398123219e428a091c0390332432c829916b07e246240ea8fdd010a019401080e924da059c82d80730ff61b448fb862f097604b409190f8a0b707547ee8047009243e48a0812d23d918be03280d1079a089c317905aa19f07547ee804507e246248c587fb0da2073c8a090cd845e42aa865d05322d607547ee80230052009c89590c70c0a42a482b917ea193243c058505783aa3f7406e9057214542a61f282caa0a700ec829505ba1564502829c1d51fba012c8c590532146237c446888b100623ac03990a303aa3f7482d905d81ba45fa82dc3f1231207547ee8029004e44ac863860508520b2c1da83f5096e461446c918ca0a707547ee90530052009c89590c720af057410c9290a0a702140ea8fdd0096462c1f891890c12416c8bf842920ae4d5c8c290c726de1fec89b90530f52450487c80632699416e0ea8fdd0096462c1f891890c1210e497e9264a0af0fd42db842908f518d630486dd087218d282ac061269941462fc83f7059540ce01f910a859700ec1655005890e3ff620a8e6f912a21c230bc28b20a90fc68c581d51fba185c81781e703ae45348a086151ffa0fc406c90a28def01a490e43f1879e07547ee86f722d601949269005097645fc1ef91850b8a0fc473790c68def0f3c0ea8fdd07aa0f648bf91850dee401a7fed18b03ae450430a81e7229a07547ee8617205e009481980d921464bec36881bf1ffa4142802c621200941562f981aaa0a71b4489b81bf0f524146113922721f1413e2038668a09b09cc171486790ce0bba819c1d51fba0124818c1d7228120ee41d81028c2f462c0eb91410c2a07547ee804903c244ac0f3914d0c2e40c40df8ffd044e08bc87c90a300c24cb2818c1d51fba00a442292c100e60f3c76dc03b1db5401e2db84808c2f462c0ea8fdd22fe07840f381d7225645348a080290c2a185c1e783d507be45ac8c2803b0bf217141d983f1218e125c87c80eb05123ff408188151085185e8c581d7228218540ea8fdd00920784895802903ce45348bf80dd2146021480380730ff61b447fe90f900c2185a804d211034d401e0ea8fdd044e245276fc2271dbd40161f792a6a00716a40c847e78fce01e231ac63524c93ff602982bb248d3fee29f84f29dbb17441e44edb8bf20b2a0eac1d51db9204e30792208777001c89541d583ca45341dd81d5218e07a40ef91892256183c1f9d0e70bda48821ddc3bb03be44aa1ddc1d5218e0f3c1f981e5229a4b5c8c6828d1026428c027802f0be606ac41b86d1077607a48c443bba69e0eec02d90f887e70f3c40990a3009e0754863918503d246241eb860f22d6017c0f281df229a44ac87388370da206fc1178827231507560ea916b00be3b6c8c283f3268d075640990a300a23b6c8c2803303aa45047fd934703ca016c0f481df229a43e48c4912b119217b442092291ffa0f4c8bf910b095e46341d7828b085206ac016902e9ffb0aec0e04ffb9db60ff48c24edb8066204c8518edb21f2016c0778ffb22d6014403c83cf03d207540ef9189228244ac2f688189ff7016c7704edb80663b6c8b5805f1dc13b6e0ea81e509f604641db84f5098245048a682e505762dc2737c10121f1204e0ef912b03d246242f68ffb03ca45340ea914100b2204c1e783eb22d63b6c02b81c111c60aec73790f90036206241dc81510753fee3078edc9dcb12c408a4ee380360452770c3eb00f13b760ea9140890710a42414edb83be44ac2f6863a9ceb09349964e7380924dba738c6d11cde230c00d931a9cdf186c02b86d1267606fa5c8c2510fbf18a490047a980aa4a4a285c7170bc9085e10b84e98cc2021a25ec84d100910de13d848c884307e42f243bd89861d2a015c1d500550b9e25b83b485a71994043c08703f50b460c38e7702c907ae2d4846f2271076e2d085b882ef0e1c19c416382a203de2d48188810315dc3d7407f8c4e0f32026c053077500ae0ed83ff03b60f3c00181e50056013482b9101221201fc1f5910e80ff10ec88a407782361fa2026c02b03ca076c1e7804d209a413c029860f07760aec422888b03820f3c2f5905b25ae0fac82a929320a1013601581db0006) (ReplayFast.packedGroup 6 0xf3c03d81d51fba035c039842f800e07547ee802907e3078489543e980f60114091822704a245041ddc61b037d080e39c873304e64b7a06bc7fb226e1b4400383e922d60f3c03d80450246075c12681e72282453430d88c911860efc06b90f8824301ec101411b844e035e15a84bb085d01ee0918007008a07547ee804b22d60fa44944007808a048c0ea8fdd000e010c0238049009643e48a0916b0c52094427b883f0799001e003916b0246011449483e520ba45fa03bc0f104f9001e0ea8fdd00ee008c0138025218e40bc06b91890c1a07547ee83db00ee008c01390c7004a40bc03d8227008a0214003912b11d6415c068917f00c2120c87c40d783aa3f748c483db0c1a001c895860523124c441dd407b808a07547ee8077004a40bc0428027218e008c8c483db0c1a001c8958199024601ec1df8889111a4aa4282880321564504031819700420ad407792d521f101ee02281d51fba01dc012902f024639d40ea8fdd00ee009c863918907b61834003912b008a005c0318061228243e485584c10da2461447184af24324c448c6407783aa3f748c483db0c1a0e64003912b008a048c10187fd0ff64b04368913723ee23ac1df83f10f52461408d90ab2282018c1288197056a4c448c6804500ee059c0904077926e035c57e807b00ed046e0ea8fdd23120f6c10187fb07e21b44022812302360ad40cb91411192453400390fa847711ec19c419780c62e4208dc007225607547ee918907b6080c3fd91370c1a0fc43d491850da20efc93292c111d647dc3fe8399008a048c35388c32282018c988918d023604869818121218e03a425892188237089c05d8167115a046c1ba80d7106201ec42b87e9032e08ea1f8d1890c1a07547ee83db04061fec89b83bf09761b4402290f907e2450446190ab056a089c217c17300c210ba1f8c045024609449138044840707540398fdc800f462402280bb02461a9c0ea8fdd1eb63d7c014820322d6012c1ed83f100c6450403985ed00521ff43fd92290da2001c0d590ab068a07c485143f1a312080c8b5883d205e07547ee83db005243f42f683f0907b011473a812284070114091806520a6048c313804500ca23d40ea8fdd0052080c41e92c121f9080e09180450c4e019447a81d51fba00a4101914121ce1ffc87ec00100e5439e022812300ca2e4415a824d0c4e0f3425d81d51fba20fc06992a921f2059c0238128840746240ea8fdd0052001c0ff820303fa17b40d58123008a09340d080bb0d4e3d6c7af81b70c1e07b485186d111c618e436a839704d1428e30780492156491c136836f100b08dc42b8804a0bb0114032812303aa3f7406f90539cea40ba804c38d0b4e1f1276dc59f0f8924a60328826902705cc09f45bb8fe621c2241c1d51fba4b0444580730f5200948c2902f07df18141fa82ca820b2f7c5f287cb17cd01168518105205e01148c2812303aa3f7406e90fc878321b4424820c808b041481790a303aa3f74022918920a24172022c105205e01141e0914103aa3f7485183e307de03748bf815d085202dc0fe8219225600a4409800687df04148178045007e179c2f685eb22560eee8c682a7096e06d41da80af022506f62ed9362820b428c0ea80d91fb901160ea8fdd214641740de90c703aa3f741dd914d004e428c022910101b240bc082807307de46241f18482820b1ff491481052256439c8289188820b1ff491a81d51fba009c01c8605085217c405b83b504fe054424b8104837b09840ea8fdd2146417449485bb218e07547ee83bb229a0f048a080272146011488081bd00e624543fe8227245209a40fe81a71db644aa0d3c289034d06f68639101125207547ee83bb229a009c851905323120fbc3fe87fb03c248a4368912b037a0a241139008a0a70f3c2f381d51fba17b42f583e32256463482991849253431c0ea8fdd004e428c02290ff22fe44044949189220a01cc06c83e3205e120e8c285b7090544161e091411252462487f917f218e44040ea8fdd0776453485180450ffa1fec91486d121ce42ac895822704d23b6e10c80d9205d24a687f917f218e44040ea8fdd0776453401390a307de1ff43fd92290da224a411381bc87df07547ee804500e603641e78edb205d06f61e0914103aa3f748518045037e06f430d82bb22d643e41f786f6a2031bc409150ff83aa3f7406e90a2925309a40f081fd226644aa1ddc1d51fba431c1e0914103ce462430790ff230a0f8c73992c111d624a40ea8fdd218e009c0f391890782450487f918507c639cc3fe9229214601143fd86d12156089c09186f1072e09a40ee81fd077543fe0ea8fdd2146048c06c80dd205e43f68bf85b70de2120e1fa8482925345fc49485ed21f707748954f618c0a3d82867c6ed25451c0e381827ca1972ee42288bd6a0b722dc2634f5d80760eba1e5c3e70795211e2f58027122120ee302804107691f9604487e48c1307ec19c447b8cca07ea1e0c3c103ae46221e0c1230c52428c0ea8fdd08f618241e783db078245aa304c1d51fba01140e7912b005201ca23dc47b039e44aa23dc1230c5217b41f8916b00d623d496088eb08f6142636a863c88f7048c12386290bda0fc48b584f700d6048c1e688850d9d0fc696088eb03aa3f741ed929a87db177c2e987388247048c81781d51fba00041f681d51fba))))) (q (q (q (ReplayFast.packedGroup 6 0x5ba77dc755266d3b9e1c685a701721f1435f93369dbf0e348714ec986ce07c41c88319056f0adc11842238072088c0da442d883e10b42ad43118bf648920bcc1790716034a187c311061e21c245dc591090e22ec2644eab805217b44884e8b81e21c0a173c03f05cd1b2631386c89d070a3c0d54e5b84ce061a71dc5190f2136ce02b863498f300341e44a6783ba0ab23a2c745037d26f63b085e48c27015c30943f787ee4842446c3e5242118be1f284270e81186e3758629048e4c8a1fcc6f30bea1a8a02fc6250d9901764de8f330c3626f4799805d07f238ec1fa8f4100be3b9c0a7814d247e00941f28f2700960fdc7a4860d079e01cc3fd91370f523b240308e8280bf26f4799805d07f238ec01289bd1e6601741fc8e3b07ee3d242f683e512223c9a02ec9bd1e663b7c006805d00be3a2c032805900c23c9c71d8ec907b60f647a48f4120a217e42e292ff1cb60ecc7558f5703c2009424b80eb1dce07a62f9828f0c5d017e02e8edf137a3ccc7868e5b01b238ec02f91ed03d23c9c7a083d71e91186e7868e5a80bb3b7c02e80630c363a2a02ec05d1c763b7c4de8f331df6186c745806500c23c347938ec91cb6009492191f68c3701745338e3a80bb052c76f8043137a3ccc2a7855500b2017402f805b23da3a2c77d8f271d923d04278861b09821ea463c888d018236ca7a9c14b02924b3a76fcedf1c76473c03c4a679ea6299a8fbcf41137a47da8e7c0351c763b7e76f8f53937a3ccc786c03b085249c276fce5b239e3a0e06c8e8a94cf036472d49bd829a053c7418e5b1dbe3a2c01d8f5324063c9c21d89bd1e1a008453381e924cd3c367a98f0d03d23d22786cf5300b63b2402e8efb1dbe3a2c9018f2708760f4c88a81e51e1926f67a989bd00ea48e24dec3cf1dbe3a2c9018f27087601447a983ff1e921834932888d0a0a052c0cd89bd1df603040df52039d06396c01d8f5307d6017c90183c89ea749b476fd279239e018c77d814b1dbe09340694edf9e4e186c02b91cf00b238ec1ea814b1ea610e476f80d2a4f33a0c72d9275029e052c0328255019949d60a4814f007602c2936ce8b01ba38ea741ce8301be38ea741c0db1d063a2a933c3d31e9149562cd816ea4a717a431c4e8380b2473a729c54f06524822717c8790721387e426887c9c3b387c70e80d901b638ba70ece1d01ba394a70fce1f1c8a037c741524d8292052c0c352458292052c0c45243898201ea920d24118960314640524181822d0a91ec65d263d48e60a6814f006a008291ac7170e1548b60a4814b031548ae38b87b2a31300f48c452278bbe1a9239ec03f0e7943f601290fca44b197492f52219266027449552118bfa484290cc60b0c7548562fe83f52423109c1d852058e461eca901c14d029e4c3a8fdc5d90d4947de79991ed8292052c2db8188a3d717dc3c08656a19f187486751b1808e4d52161c1f10f2e08341e088491236214c3de82c30465231e2be835b118d46ae0518158a34f1a0434685e4a34b11442b080a302b20fa48c2519786c2161489491df0e2e45fa43dc64f0eb60f0c36081c50c61218e431887aa31f1e8c8c6c6630ab504c609681310041462e2c68797028215944085189854e44928c2c561205d45fe345867f0bc945ae38f872f0bc945362c4858d1b3145062ed85d10e7122ee22187f3117544e62b2912c91b7203c46d51338c0240cc1d9820f81560592105c20f061a082a896c34b013a0562895c57f0e4644a61b087b2a0a716148295127867e415a892c603036944861c5911f8eae168c3e2511d83860b9288cc6c32215443e2cf910b87164822884c6b5046d44162bb91dea2031ad48d287bca1ff0d548ef50fb8a8213ca87cc5a321a50fc611b83f1088d439e3828494a1bb1c1c03b50d1a15608da863c7590f8936de3cb87951b6d42ae4198858a147214c11b505d8c0617fc3db505783e20832829c36123bd40c6361929ea05f101420a4fdd8e4a1eca7d5c5fb264d1a3e3f785ce8d071a3c34185e491eb0d7c47a4fa58a9610ca7cec5fd07653e6e2a884329ebf0d7c7adc5770f652e46202840e926f218c41748f58aee20fa464c62510d122ce41488b29113122c2784867880a111a41fc69323bd20f603491fc9007482c22347fd8c560f120b8c599023e0ee490681708fd314c420a44a5894a156a30bc26d10d912c61f4841089070d142b380a3085f03fc0ad43f190b622921f4c89510490ae644a841483ab00fc7d241a78fe6110a091c0a1018205bc86e8121901620c206bc0d70242015c02a8f9a8243035c7d580531f39035e02380490096434203dc04907b2186c0399239077d011630b828b10cd001e0918045000e035c494916b00f6186c818407b80f643e4091804501ae24a48b5800703ae079c0909141229a1fec36888c880f7069c1f8842f0246011406b892922d601ec00380bb0d4e3d6c7af806102421ff43fd92290da244cc0d5834503ae079c73a9141229a40bc46181bf050207fc15c8804834f069c86383f101ae17cc819918c8243120c2178120834f001c0d381e72299069e24183f1085e048c02280d7125245ac03d81d51fba0a2403987fd0ff61ffc91486d10486069c1f481fd05e60e3c13480070dde048a241c123008a035c494916b000e07547ee83d907aa46148bf86ed200d0fc61f8800681af) (ReplayFast.packedGroup 6 0x4ea9c4c2e10e7e1ef2052c35702ba029466282a8a70f00cc1575385871e4e0243ac38b10e94e0e3ac9008a703098c478537f818a379a962c57f25894df6061859923ed4b269648e0e91ff23fc38a40678b4e0e34033537b84ea03bc15453798d56434233ec35b26a919e634991ec8b7b19f42de86789c131f4c70453778d02413a43ac6c70d8a21d29bac759027a1eca9b9c6a7253d4d3639291289b9f19c46e74c998cd60832299cd2719be07c44298533193202e4353934ca6771ca499d51ad8172402477d81f70cba46b2641c4611bcd31366268c83192d4da62309368a6e311546f15369a59a4d9e06186729e9311ac2b38f489c3f489470f9126a6cb1a4c8294533a33a0304160853302dd4d8e061890ca6c3199402f535d8e9a3cca479c4611219019e4798067258d4d6e04f9194a6af118407153558d2222829a7c3411e654d366938cdf1bce07c4955534983860b829a2c36b25994d0e3948792a68306841575325833e331297cc53f1f494aee3d181f706710b060a1919d10a60b0443651b98b364be26c4d3251a451ac605792ba8d1f08e415d83908ce746e441846158fea213a21ac45b04e30ee4221426f84d621b2107c37502dd032e6c480c106e20d5c23085990d5a22b48fb9303106201bc0f7880b10ae23e40718239012606dc0d6822503da19ac31986e68193032c06441098212083a0dcc08d0865020e062836f03e20d343ca81410ae20274486929b103e2094429886d10162134118823704de09c4070820d040e18540dc86b1086a19cc01480830d1d4ac6060837525614cfe04e929b267b449c995c84d10494c1e23a86950df1029e0c7819117ba2d74053931b260e4cac5ec838d0b4e02e4033864f02961e7c1ac91c31dce1ca43c981b12679225e44b887ea67b0ff40f6533b83620aba99cc13b02f93b9e05c86bb1dcd4cde956882ca66b1ccc156532f83e2428c94d532b98262f62083c10702120082609c38704e6193c6c1929f0eb2304c35d925f05c14c9e39982aea4f70d6493d5307a6364c1c5ee52b58ada19d495a53258182325a479d30511e6018c76f4c838d5a320a0cbc5d12661019e0cb88f300ce05f2990c0c51bc54c7e0f893031bc50cce196831f0666108298ecbcd023e2c3a064c0c900414c6e3ec8bd6a61b09dc385530b956e179295ec66f1991360e13b871b02f5331613a802098271ca43c5487586ae07cc8e182770bc9029e5ae8bdd11e2098c0539307257a340c66281f10d4e3624062930318ea052c35f86bb10ea360c1d08c12a60722b41ba90d09827331468181f114a61e7c2d3838d201237346178c131aae4a6c1b790a3a146207a43ac1f1069a15b433a80a12516213c43a9302858308c41608168a6074acc6c440a797ba23c498180a6a577160c0b252ad901a4a6a6e6c3590b06470c2f282770e0a0ce498b855a985f1d9c95d44e1801a00d41e68400814f0d0c5ee8b5d11e2098c175930705ee0c1497e839110f220340538c2f25363372053cdcd08ea0bdc0f283050ca64c3498d858306b24c4c3cf91c3031e169c3e492ad26160ce498b843309c2029c0fd5317880e10240fd530b865a413c98552ad8c561d94956840089c317642ef87c911de1dbc26a84e108014c366e684750b060d64989879f0d761afc986931726370e340c75317a3864c2c19c4dcd86860bac17b92fd072221e442583051b994c4e2a3855924ea10ca210d1c308420ce2987c0c323ed4c3616981fb011e10ca985c27726130e842f24dcd9a4a33746e681f125154bf61b492fca60f480c0c753038dd64af297ec36719e94bee13b8338a5f303040b74dc1823e05a2612cc251e66370297bc5d50ba21dba978c339238607dc2f252efa5de343c0618c4ca5df03040628c82a5db467c1c852eb80760ed2971c01b02754b8638285e4a5bf016476f52cf811607ea966c0c30b3205ba965d00900be02e2964c7d91c114b1e2d3838d0f914b160858164a57f1b1c2f252bd8172063a95dc7630bc94ade062845501c94ad605092b388aa40ba945c67525154ac62ca816ea55f1b1482752ab818a08da952c11f254716540b6529b8ae244b294cc5e5251a072c170529583621792949c29b04494a363a9875d0bc94a2e050820ca51321d4427527d846e214c43b46bd8d7a1b042f2417186e205c2091c3750245432602090c8a4b7160492d4db387a636ca929c60f24a546961a591a48c6b0f4c31a490f807e243a899c601226506ce2c481b2a43317ac90c4e838be63a0a8c2c451230939ce1f18e72a19b01849b44147809243320a2c03b25d503b60a280ec8107051c0415279869646aa8f6c35b23d9473e1a791ce8777015c1dd43cb807e0f2a465c0551195088e2ff82229d170a7474542e78c020b9a882c355220944a62c2912880d701ac94445f1808217c22e3c38121a6171c3e2525b8f3a109c20d925b23bd46ae2b791aa853f15bc14f91aaa4e3070c945526d8ea61d748d352678b3e0e1c3e252398aea11dc2dc5225867e0e42899c3ad0b0644ca908c56b22593cce2b78f32a4071b0c05c50a7a14e05b28fbc16f024203920d9c4fd036547b639287b0a39f15c40ac50e388063c327abc46b01c53d2607188071012467444887e902dd1a7634e88a09e8316a40c74f33813e0562793c38b0d861f0a786c5990f8a1f041b286a71006)) (q (ReplayFast.packedGroup 6 0x2941c680a7a3863792052c301031e14cc6e68149014a0d6c3ce80a719ba09cc1c283390b0a0d6c829912909d24e4266ecd2519ba4b146b783010a6637342c2835b014e0bac82991290cd60a8c0b280931c3e367266ed2c519b937962c290531192197405c4d25814e0c1469243018602029a6cfc58111421a144644d6d813a4a02299c0a705ee37347a4817f24f6379405380a519be367c19f82eb25fa0e446b6887719be0cfc2994de5814e3d24962927b05d62d1466e81f1069a4c6c97e839110ee214c05c86a72556379298dcdcd251e3d228d6d1ad00f14b1618280a6a51f05fc5c34e11a76a384293dcbdb1b9a3d240bf8b87218f1f3c5ee4f49814e0c040c74dcd814e0c040c84d9b8ce2366a398c73124f5366e0508f4881c302847ab40a781c20d640a493b30f3e029c2c29053275a0e3405c91c30cba2322053cbdb2776029c98d4109870e431a053d28f27764ecc3cf87b9014a03841ac814904fe4eb42d3838d0172402435d86bf27524b140338bdb014e366c2c18dcd0c9606c40f691ad021201e2962c0b90d7e1aec0a483590f3e0e348e190090b4e09cc442876306720b4c0fd92c50036023c24a85e50ab6057c9dfc2a90c060ab26cdcb4503e20da435393bf1b3608da9dfc33f10aa212c9458ba8a76703849d993bda2521c945ec53bba51e2e1a9dcc06902754ece5ee93b317b54ede1bb80c50d6a165c22a840507e14ed63e78d9ca7674a3c3e78b86922f0d3410689170f554ec618c91b8a75b063c947c0e102fe2c3c070817f25de0294133928f1689358e6b593a71ac54a3e9478b2aa74b07c49d3537f85560ce40d081ef04114a56085927b055e09dc94a53798b06463a880c0c122014a3e0f88bd7274e2eda880d3792371434670682031bc50c6641983189a33165c8804d0992461ef2655c64f08ea1be2618c6a721a130960f880c1176e1ad498140e195e232ac618835b01c2231c3d887b30cd616046124cab814a32ac9478d23013a30c41ad80e1118e1ec43d98d190cd616049088d09104a11ac990c89508254a3e618835b01c2231c3d893550cd64a3c612d3a9069602740f88c2526174cac106528f81c230c41ad87b30aba1ec43359355118e02946558d09013a309441288952566343a8cdc1b705c1384e0d8864d03d930c65788191168a0d440a080e1014a4a3c66f8c31069607c4990826b23364c2c66f81f106de21b43cb85331c25466e1a5881f1092054c8cd8206a6430d2c15582ad034203ec990528f968a0d44070834f275202740f8929b104a213410381a1055609cc94753418a26468a990cd2702a54a3e0a08795069e4ea404e81f12536207c412884d040e0684155826b10da0dbc5b9519b81f64d02884c5a502f9382e3ac82e2899716448f488b5088e14dc2654de78c9e1e4a070c0e10321320e32886f884070ddc062910881c302941a880e10f3a1c7c3978c830702062492280b92012169c8e1862504062fdc2e3916b11421aec05b8c1908fe4a3c6164203990603840c480b920121894353835107021e7492291c30b4e1cbc38f87310e4a02946f38e0b165607c49d28853176e031402f82370cca0dbc1018b729c17062405c90090c4a1e741a88381248a470c35d916a9bcf1cbc38f873106a202946558d190b8e45ac04e856b2422343c45086bb104a342469188950ce24aca641caf101c21cc40528b451b362cac13381f117862f745eb921106ee1aac85140e195e22d1413393a9013a0384705937f190647a46f384610d5a466c486530b84e635b2070c189168a4eb413393a9013a0d2c0f8814b06a20dfc3cf929b103e209405c900910a6213435386ff0c4a238410381a12642038411b823500de0dbc0db81ed1ad617dc139930b275f199419c53ad84ce36829d5c5a5026605f29d4c0a5165535be1b783771add4e9e3569302a74b212440f834b013a309410693a38cd62282054c375233a214c0b782370b0e02a2612c34b2422309266ec0a519b9320e4038c8301c51fb63f680729a4f4cac10342b7905a20c43f58857056d2466414891898eb31d469353a1813a03829cfc37506ee326a618ccdf013a30c29cec6bf0f854dde35d9376a733037c7c240a5814a4e6489480a5273216140a482610f3a0d5c9cf8687273a063c1c691c311914e7605293a10e4a4e747048e10a743098405287251b394e7e052905327311f2630e87c8a73b02949b29398a737115406280e2a73309840c853978c5a1e2a9cac487214f165485353938d9e18c2464d009119202e29c8c2a302c94e3e392912903114e361ab872f0d321ec29c2c09f02a94e061a78f32a35f0d3c8d740a5814a4e029bdd05f057e40ea052c39301494cc62d1910a814b4e145c3825701494b7e13982dea35b016c96f491992321eaa610c0c518411f2630f87c8814b4e140528397170d366e0628bb69aaf12542ad40e1a39e464c0704c7598ea348a681c6b51bc531d63e58d2881971bbc05c40a584c2063c052938504c2098c48190091b3a1d6403340a5a70a09841318d9b1a06240c6ce80a518ea05740658d5682bb09cc3ac82e0814b4e1413082631b3a240c5299009035a064405281ed0eea1934157815d235902961ab9383035a40243ab80a526f63b7a052d0090eaa02e40d68059014a4cc48d640a98d4e4822052c0a901494dee9bd938b80b6) (q (ReplayFast.packedGroup 6 0x325a970c3052675029e1c681490f3e0d840534de5810605fc970808302fe12f43cf838d0292470c6f288f0a5cb0e349c1911f0275384e6e68d2885b30b6470952e186c223c2431c36710c50bee00782faa51f003c00680cea5034b842ad51f18d3246e639087b09dc702741b593689b3f052c3cf91c31b3d384e07a8d298e0e09f2217c26d05930dc416441b78b2e0314694415b868e15ac21740e1828203840db815a8d630d74358412586e60492706c377237137d69058d0e9ba3169496d4dcf8ebe04da681c26d1a0536ee1aa8d329b430cf414a48838232220a25ec4bd17b9337e7098dcf19bd12f625e87d317ad366e3a8849109dd362638687889ad718ac8f844bd897a099c5c34d4d83e20d143f54d298d6a343a670c5db25c912f66d0928f031e020c13084bd17b1326e30a820c897b096c64d8bdd19c22d145879281097933be0078ee299c302946a68d6b04da362264dc3611a660c1c12d9053225217ec0a480a506f633bc6708e0d1a52326c6fa939f0182366c97e8dd099df0d841bd814922520c1c12d90530bf64c6c351865d19de4bbc069847f1b76423a6c4c797014a336c6918d891a9a325c1a281f1273e36c40a18318a63717ec05292fd8d0a1e748e18d33251a142c32381c90f220b948d580f525f613749c952fb826e148c0068075224a07b2947d28f01054af60f884bc9c27384c33692bc9c27384c66d52f3a6ba4b32915c35f2455481617692eca3a7464c9cd51ab85fe0b82880c40700bd218e1768862919315ec46484329a070d1c6818156a1a31d3495840cd803a00640665057811a102a29ac38d0f3e052c8e1853523bd3fb63818dcd8036005c0684c998eae3262464c39f090114d634388c8846f08dc1f888550a6a1faa30bc36f0c2d35be384849304f90a4e13d82e083b309b414941298f2207643c941258b263732002c129000a04926a7c80d02ad1a761af869c904320840ab40838106064269fc75f0f2134ce2be92049a1f101422a84469a0703fc8e94cef99de348c3548d0e99df1aac6814c998a264b6a041c261010530b634887ae984346748684c1990ee3026176824e92373bec427c581109d020e041819081fb212c64c408384b6020a076c0fd01d923861aa87b2909f1a5c294c7210f5d142e2c088a10f661a1434b850a8107020c0c444bd86ea440223dc6210bc90f0639187ae85f70034068408381060642161c385275506de1448283097a081a070c34511c1020e5958267014a020c1aa81b702961e741bf91c31b3e11ec0708c091a9a33bc9798d3f06960a1682b932b235503865a2834506fe020c0db835502961e748e18d9f08f607c41618c2d18320a14106884f0fea308407042c383e20d141bf835502961e748e18d9f08f62f5c5d48671261646aa0dbcb2b04ce06dc57842858cd619c44508c18836f020c0db82851ade33d41b98d28850b0b0c1cb828485870d540528d4d1a9e33bc69986ab25e607c404e834b02820834161884f0a5246648964285968a0a145ee41b7810606dc5ee8377168906de17d809d069605041aa837f014a3fb46a68d4f19de1aac3cb81f125e608341e08849109e09ac48d8853233208cc89681b70a524e22979c66b0ce2228469f4fed97ba0bec5a282858f2e02741a5814106aa02940f88285242244b42ae87b317861c8c5ec428586aa207c412886d109a0c5c10682070cd60a1445090ff016e15f40898feca1a321dc91240838312020c0c84c75849a09a2127c3672449022e19c824f0115020e0418bda91c3207c412886d109a0c5a041cbd904b62bc41338082862f0c5c14082068107020c595929b104a213440f8853013a4e0c63a81f111c24342041c25b01062bc24afc51f0f25020e5958b7312be258c5a28083176d4b26386878aa58b09ec95fc7190919035611e80d4847319cc966423584720c4c11a48639106218c1c852a58e4e1e4a0abc3470ad603fc0ab493786e24a92148c82310be0a42164c11f0b2a0b2449b816ca55702945ae528183e22caa8e9d1d3052949a639385e4923315c41a78919239d495600e8013016540460e282529f5f40447d780d920dd491619f820894cf299c15852178d8a4afa7a4c33f041902967a493bd01493d267a481909d7700340884dcba112406406c8fc09b7736ec9b88dca9c230aec5b94de3802a003405a4db58b360de40b64db186f249526cecd9d1bc611b46d84d9d88c236d2481c821244902965ed8ebb242e02947088d9d270609744814ebba42e0294708827307060d44934825f248a3aea934c14b0f3e4bcc05c524584be4e0c6d05217831e0294708818917b2052417a8351070609cc922879f242e0572922c25f1b41384e33a8dca9c232f6c7a4818f014a384c6cecd9d1c21384e7a4819106b2063c92280a504ba0c141c489030f3e360c88f900901721d54123824d04821b1476f833904ea4e2c09d8e1324d149ee1b383909e93096c0524d9d9e923672833c5df0bb21dba7a4d203259136d622d8db49c3f19049cb4abf94a61f3c55f4e0f8bfe1a826e6c7430f7935b613987290e364a62692c0c308c219cc66e412b825e04ac0104cdd86e24b32664c7a125f500de01b8039055d2fde1ad8fdc8a674b246ce44e98af6419a23dcd6d17ee027c664408b811611ea180ce111c1d0296299879d06b60c046e68149031e) (ReplayFast.packedGroup 6 0x35c0f081010c4a3d447218ed11e5e0f6c02688450da24b04471822da1fa01cc9888e63004e3d9c10c91891d6904060ef80d703c20cc419582df0c62040415d8e251d8e3b0c76683db0c2639b417888e311d644dc96090ad08723b1402090fd1c92021410c84290169040630381e103be15342a992471086211495492c1111608b425d84f119fa3b0c71681011d464b541e782ee99fb0efc1e78cfb07b63b1c0808f61095e3aa267dc3cf03be38940808e2305df12bc7b0422d8c0e491c36888e31086090c420850703c21e7c3b682ef045a095467b45bd8bd21b5c31b42ef8ba2077c7928f2b05de09fc92b8e2d079e48bc1f18f1b1e3e01042f8921507621ddc0fe8f29081a3cb436b87a70b7908b630392470da2238c421824303c2077c178822d04c633de177827f0be10bc67128ec71d9a0f6c92b422d8f3e1e7411683cf222a33dc1e7879f16f61ad47a6863d0fa60bc2116c79f0f3a33ec1168e3f1e9a0f6c1788d5b0f9e3572116c79f0f3a08bc115822d19fa35e46b987d905e133f63558d191ac933ee3cf879d19ef33dc67d87cb19f93ace15e8d698f3a1e7c6ac8d750f9e35da698ceed1d823c144668f188e1f3ad49808f668c1b18343878ebd1de23a7478082bf098a0a34698470f857a1c3c7678e971d8617ac14686fd1202230a387c04d108622a438784c51e5a4c04751470f857a1e740808d691a621d2c3878eb2a76b18141e54905920a39ea9d9c62b275f1e8c3d081990c0a1792306c60d0c1e3bc29d6c60123454eae44c882924f10a6e448841080ef0a6c03b53a98c1e18ea3a2c60f0e8905a61b5833d04da0e440b488769a13166c1bb88ad0d6a20cc68453a5818e4e9243ac79f10e93f761ad85771fb94e9e1c087c483e70d5c0f992bb0d99139e27387fca73f1d7c09a482190420e429cbcbab165a028c5794ebb802e3aea9c8c47d0b711ade1aa87b08c23184435b53898af205928d1c5730a1e468a9c2c72525dd4de634883c092370f04804868512354dc61aa9354a6c30e2c3e1535d8d0a413a99dc0c710054cd606393a682bb0be40ae53258ade4e12609c2f9182538263ea8e08a3e30d7c8f84dc186e23702957c1f9255d3a0e0178e82805300a40014ec990b23b2240cc057103139c60308e709ddf191c777429f86960a7a98fc34b02b14c761b28338a63717e48e852fd8c020ed297dc4ad0559083e060820ea5e3005400680b09b3b10c46ce52ef86b61eda975c32506360aaa971c01b002202d2934c5850f6d489e28f8400a3f7159448651d180760eca86ec34102b135fe2b0855f1afd00de01b9276a14317e41d95087970613f45c25069979213f45e94c178aca15842af8c16991f323c27e8c92a0cb0d6c8b587b69f8309d47e050638baa489a7e0c33104ee355a7d5c359264a0ab41558199020d19660cc86589f0b0ec400985e4895717448fd44a589561292772c35725e1384603e849a984f158c2b2855f184d37968a7916d07b63f026cfc5fd075936762fe92ea9b230c9418d82b082ef1e7c13981769ac74bdc8f34d2397a213f45e34cf599ea365a031c06100c64b7a662c3590292470c662833899eb13f46c84cdf855a1bfc9df933499b722d42634cbb8b12131a64bc01525c531ae0ab874d126d05a61ba814302d11c6638c9268989b0e346cf43c18afa0f02142c0a30ce20a1216cc14b05b205f25ebd1291f56414a163c5fb0d450a462be871d0f6508a607f829102ad05a68ce886110da05a411482c68fbf4bb496647bfa1ba0ce236fc58510d1020e0418bd88cab03342f244bd8c8e1e4216cc2d90671071e83190912602422a041c0831bca063a041c4bd010637941a9826104b60e0418381c701a6447c09c8655002e1b7c35392ef192e31ac98e903d17ae1efc82582bd0fbe40ea5ebcde525de020c0a484bd0f3e1f143aa805f2646199482990470672337c07c93788dbf195425e8083029237941a9826104b60e040e380d3223e04e43cf87c324121d5429f8bd725de1b7c19c80f102ca024c635931d209231346928bb698d731ac65d8cf503e2358a32ac4bd010605246f2835304c2096c1c08307014a071c069911f02721e7c66d87c50f8614fc97790651dca18cc32a84811b3a348c8208e111f093b960a487910f161c0c19c866505a607ec0b2800f1dc941960eb86290f161b3438193ae99b712f4041814906a6096c1c080a5038e1e7c3aa8d2906722f5c9b086df83de12f46f2826104b60e0418381c701a6447c09c92ef19b61b7c83b906920920aec6b18c6a8dbf379497784bd0702447c09c83070db6313436f8f851ac6419432a84811a460aec8205065a0ca0aec8224d639ac633d27c2d07320de19542404cdb83ae480400a81fb0cc2336c84e86e12141336e36d86d92135071e0418353097a0e0418380a504b609840a4879f0eb24a7c11d81c705ca0b8c0eb81c90c3609ec3c8878b0d9a414c2e984ad0e7508ee00d82790475071e6f2825b097a4bbc1c0830701a61d64052911f04c204dc0068043038e016c0348cdb1a4619548e8851f25f61e2a691c4811b3a418a66dc4bd0f72098418380a5056a1d6412d8de501a64bbc66d838f1f0a348c9354f85a10e230c691c84304860bc266dd07b20be3e1483686191186210c42288a911161d1c46086fd20e241e4892878103d9325e66d8d23263e)))) (q (q (ReplayFast.packedGroup 6 0x44dc46181bf02360efa0a3c60503be18cc08087a30aae0cdc2a6832b0a8a0cc40cc81471c4e38b46b582e11c860af49d786271c7e153430281990a8a1e8c2ab83371ad6390c3cf87bb1aee1e2c3c884ad07ce3d820a3d3af0f3a051c1788f29043608b425586f508623c6c06f8e4e85e3051c080863305e24ebc30287a30aae0cdc2a685450f3a1e7c0cc8d6b0a0e16f410d822d0c5e17c4255826704fe10c43c885b90b7e241c7a38f3b0b560c022dfc8cb01be392a2decefd000e3d0c02483e31239141e2a68605033215143d18557066e35ac1918331276a0f9c7b084ad14ce17c410d8efd0b7e001a0a3c10105e200140a380690d924ebc313854d0c0a06642a287a30aae0cdc6b580690bd2181c283860d0c6e3bdc47583e3258243f472590a91dea03743a48e788a0f17a49d786071e063d947a3804907c64ba43a288eb045e4b047498e7321fa3ad432d8e62828f17a408081df0c660bc49d78607000a3bc4024860d1e5e189479585bd11ca238c47585070da24b049238147056a39fc030863b1e3e0f8c73990fd1d46393c32dc219010a432231dd3af0c4a3cac32d879f09be1db43bb8f2d0f4e19dc206874110760fd491345bda75e181c2f4860d1e5e18942de8f2a8c1b4b4499442f1a75e1b5411682f11de23ca402485e90dae3cac3128f2f07f60f3c1f18f610e1e12bc2568ea311ae3cb2178d3af0c0a1e8c2ab83370a9a15140cc8d6b0c4e0bc47b286d7000d0bc69d7862705e23d5477f85e900920fec1e783e31ec21c3c9da84ad1d62235c7b142f18c0a1b5c36e88cb1e6a4ca485483e5108a39747b092c1004a0bc47a193b5095a16fe75688d71eb10bc61f19350820300140ef832b066206647148eed00924ebc3068f050202188431382e11e163c442df93af0c4e3c443108f0b0c0e0124178863a8d9313741f383c68c774ebc3138f110c423c2c303863d07c23c1c31785bd1e1d183630681e11e1518369d7860703be38a47768049000a0f6c306863b1e0e18f447186d1226e06fc47e82271cf6018499680df1c9918ee1ed87a30f3a18ec9298f0f04361bd4707463b87b601243cf88e30da244dc0df83bf044e12ec7798f110c2639c473d460d8daa08b43708f0e8b7f1b5436b822d1e1d0bc647186d1037e051c113890482031e8c2ab87a1066e15342a2879f095213b43158d6b079e1dcc3b585e70c9a0ad40e08f0a800b00147768ec102023c640ef8e2903c23c2c178860f00921e8c2ab83370a9a15140cc8605275e35ac3128f051e2216fc47188eb226e4b043d490ad1e1210e487e8f0707de39322dfd3af0c4a3c442a681990a8a1e8c2ab83370c0a35ac782804103be38a40f08f0b05e2183c3068f150b7e086c9748f0e8c1b183c2f588d91b6618e47848f070dae485478745bf8be215340cc85450f46155c19b86051ad63c14191879d06624624750802724863c243bb84ad19bd0bc61ed93b31e0904060ef80051c523bb40248ec103c23c2c191833125a6211436892c111c6040417883cf07c60f6c7848f05276a17c497d8f6085e3486478a918926de3a82080c1e1000a3c2c7768ec125a61b44471860f03be38a4131821b1e1e04041ed8f050d9216f478841018bd23bb476092d30da2238c39f860f1a6218e436486d71e2100160f0810105e216fc76381e11df24ca442292c110864aa415e873f275e222c0f0879f04c6086412a8e5921fa0f3c06c8e892726034c0328167078e12ec00245bf82020cc419582df0c1a16fc116863b1d7a3bf415f86d716e918ee2df860b05e24ca442286d12582238c2de890704fe08b42f882191cba43f41e783e107c63cd48038f428b7f182c17886d504c618ec31e863707c20f6c2df85e911960af4994884311521eec3a348cb9dea3bc43178efc8c77238c47486d104864ca475e82bf19ed1836080860b05e21cfc0f0833106560b7c31d860d04c6099c4458ebd1dfe011c15f86f10dd63bd477e83e11ad217a431c878b11d64624960936f1d39222e2f8827f120d183631d822d111617a4765860d1df9222e305863711c61b44445932919f63bfa445c88b00920fea445cebd057e2dd231dc60b0daa08b44458efd1d7a3bfc2f48cfb0c76238c89b88cb119933ee1ed88cd8d923bc2445c6d5045a182c024926b0da2238c3068ecd1d964ba41ed86c91d8508b63d1879d04591836024926b0da2238c42292c10c16241c13f860d07f601cc87e92e90bce008c0da821b04323972306c90704fe0f3c1f183db0e1e18343648f61276a12b475893011ec51b263d1879f0d91183639f854d0aa613e47b08497095e12b4306470f9e3e3d1431393ae85e307840ef8e391c4e389430793af05e20bbc71f86271c5a23342628cfb07ae38d2178d2d30da2238c42188a900a60af430781df123a18dc1e785bf0bd61d2c72084c31ec212b471a42ef8f461e7436a86d71c7a08b610d8e0e820307840ef8101045a4ecc721422d845a4ecc781422d80924ebc303862b1ea23b4402688450da24b04471822d079e0f8c7b08f47095e12b43874101a75e077c06b81e106620cac16f879f0c0e040477c8e271d7a3bc478183db0c4a3bfc17787fb258244dc47583bf0f524c4425d8ef71e021ddc3b642ef87b643f40398e4b004e086474e91891e0217ac988863511c63bd489b83ef0f523bda080c60703be) (ReplayFast.packedGroup 6 0x426421d915e919710e421e907e91870be492548c1895e492245fc035075d22ce00288b31db23ba41468e989167487c145828f1d41222e65380c31871221e443888b1a3a1aa4690488b8d6a1ab470148879bc234343558ddc908b0cb418f82a8907f004495c482b9bae1f546c24819915e224a409c75f0cb51ffe2cf87c08ff70e1c90447a985ea492a3b6c1430f2e0de49d8426f84de0ce23a4c3810f851d1e6fa92cc8e8b1614391811502c91c562c585ac8e1f06d40f646dd8b1e16b2142c34b05091b26339816e8cef19c48d2465b85fe447231dc3710c6b047c9ca462f8ef64022309c89511a9183644891848bd70e3c80145e9871a447a2dfc7f311aa16b22ded19d126d15360628d0e8a8b20ac2d645098d22414a283c35f0d261ec2275c35f107d12c60ab88b3093d022e13e808a88f707c41fdc0c726050fd6229902e87df0e0488f43bf86c20592178c35105e10ede2c08bf6866f09cc1c38e0a85e309cc17a82ac85df0dec16f41ad860a06b415742cb9a1e47a440f415d870e057215ac59d09dd0a9e2bb90da84871cec3c9422d8b3a13c210cc5a30ab507062c087b2837f04049c04147818636c2080c09f096101ee2cf923880e71894375932280c317442ec86a280af00d48d440498aee2382020c75b09dd00de2348dd2804747742d64005839e07741958331000a040401b805703c23be4011804905c23d440308f250082051c03d80731d51051e7a89329108a4b0410c8e59004a051c7b08791095a1e2a0a3c3cf26a101ee07791890f1e13749dc407391ae241c7a7827f224901860f0803700ae00140808ef9004601241db879f275e18c4030807304aa1b3a039c88b1ea101867a88263111501263d1879d0c0a01247a5821b045a1a9421886f51cb2037c79840498a9a18140cc85450f46155c19b8d6b1e4a0c8c3ce833100920f3c1ec8f611e7e12b42578f4f1d52299c14687a716c501269d786251e9a153430281990a8a1e8c2ab83371ad63c943ad928d0092184c74480730c263a2403080ef102501ce754936f1ce21fea011d3af00ae00dc0f08ef9000a1e7c2e880730c5618947928f4d00461db403d8e5901b23a240b9811ba462433203dcf4d1e4a01ec7448613079e0f541658f3080f700e40cc8061010a00840959230804712ec26f8f3f07b201ec3098023004a009c7448e591d52018410c890f252101ce01b81e11df20404195833105c23d4415e807304ce3aca039c79d0f3e35c46bb87cb1ae9015e01b81df03c238e2025c7a30f4211ea01bc101028e015c08d81bf00e60f6c01b804b004a141c2f485eb1eb20a9c9a841bf80e612dc121404b80964ebc3ce85e90bd639847ac8219086212aa025c1010c66051c02b811b00e600dc1ed804b076e4ebc30380050f3e0fec0e093a9056a238c3689137037e0efc45f80c509760bbc3c9876c85df18c47318e9300c239d201bc3db00964ebc77b82ef004a392c10c85f123123c042f588d911c644dc4608f030c4a3bfc46f86351cf23bd4214803685df0bbc488821b0bd64624780407387b6012c0398e9d004e4dbc17782a7a58208b4475850880e70f6c02583b7275e181c31981df0f3e0bc420083ef122201cc48a85e90ff64b04113913711d622fc31e86d50d5a1b3c15343ef87b6009c2de8ea71d4a20744438ead1d6a17a43128db31d610bc61ed93af0c0e010417880270b7a3a9c10c8429110e49dc75a8e670c4a184c75842f187b6012c3cf891100e624542f487fb258244dc47588bf0c7a1ab411386d51de60a9e1168f5484870f6c02583b7275e181c30280410c66077c3d0879d076a3d8439d840108ea09fc0d682a70852109c2de82ef00e624543ff8227048613ac13442ef9dfa17a4488411b828e015c1ed804b0c0a040400287a10f3a046c17883ef1e0212b47b0873b07ea0a9c77a82ef1d390fbe9d786251e06181c30280410aae15143cf85eb26221bf447288e324de44dc93283ef076a3d841fa8ef5087639e41268061265a1b3c375843287df125c2578715051a3a72178c04b076e4ebc30286330c623bfc1788f010bd618d477a83ef1c96141e012891085e31e843ce85068237015c0a393af0c0a00143d0879d0236189426f82f10a0f12b43bb873285e34ebc303832306620bc453385f10436086428385bd07b6012c03989150ff64b0489b88eb117e4c4435692531eb116f601280271c8d141e7b188471d610bc61ed93af0c0e181402080ef095e0ed47b083f505e23cdc79c86130bd63a1c030881885e30f6c17888e326223d8c36e80df24a639842188f5885e31b4489b88c3117e23f415a843902760184748411b828e015c1ed804b076e4ebc3038633020200143cf863102360bc47b3931111c61b4489b81bf077e089c25d8ef31e7623f47388e9285e318143d0879d095a3d8439d83f5054e3cec75a82ef8dca009c961863c82370f6c025879f123a1b5436782551115015e0a3860503be040400287a10f3a389c02b811b05de12b47b08733079e0fd43bb8e311c861b9448e42ef80ae4ebc0ef8323066239042f582f11ec2125c2578e2314ce0a342f88263043638f41778e4324d61bf448042ef8f3a189471f82ef0f4e354a178c057079e0fd41fd8e311c8636cc3128e3e8237015c0ef93af0c0e38d41eb88871c86189471f82ef0c2618f471088e30da2)) (q (ReplayFast.packedGroup 6 0x277a567d0d125350afe15f896a85df0bbc8594ac3833e066492e42bf871e0afc0c34ab98efe1ddc15742bf857e2ae42cf81090032007c71c813b1dbd2ae615f838d0bc60e3c0b4879f0bae17740cf814b1dca02e400c801f25ca2a9e63a8ede9547121c258490386ce240c94d4a41828221dc43c886d101a07fc98f4a2595a61f3c56749f78336067c1c391aa927b052c49e49a98faa26a24f4c5811859279e2ce850f0b71264e3bf900892cf1f3452f49578fba1f54565494f8fb22902158c7db0faa2b5a127c5d70bc6067c0cc873305620d644f6894f101a21e41278a3c929f253c90889a0929f264c94d8aa692832b3c3ec8ac2927b1e7c1c691c2925f377455c42ef85de255a38ac45f0e290efe2c283be89e313c44a047458026007c3a2492b8fae295a241c81709052376251934a916727bc4f387d713d122265678a250e222a8a410c37f06aa470a177c93d01fe24aa170c9a5133a1f2c4d4416982d20bac17082ef06862084497836b072224bc1b589f6904324f417782e10f9e1f6446e896685df20844b742e182d20c1c4a3416982d2253c009801f030a043a0b4c94f0306061449e88210bae006400f85e3072a0e4c17091c311661cec444813705de05a44a0494f904225bc4a78e31128d32660619356929f253c4a342c98e860b224a7c93d129e3264497c92f030224aa64cc3491c5e0dac480894105da0e444fbc877233a4b344a9494f927a1f3c46ec9730b3e240488c88dd06ce0da44fb48dd8692167c48088dd101a21e41c882ed128123769c08157129e326491c42ef8336067c17748898a3a15cc2ce888911ba16e2444c5170b3a006400f8889273e0a9246ec5dd0032237271cc019003a480c0684e318fb2259a717c7cf12e538b62b9851d0b7120864108521002614742eb83b2993314744ab48219042383c89583610aee004c00f81150302059464c892f01260d944b3936912a53266009801d11ea4d5405a4821927a004c00f810f19322084495895712b603fc0b3879d003200740ab881f233a033c4a98e2d01860d7c9108fde9c5b06740cf80c3259a399498e48218aee1c8c25c8821221938a64bd80a11319208663588209933007c009810f1931389e23985b89933175c0098c99076a20862bb85d700261c8c25c88210a920ec4712c4790b7132662bb892f0b4216e42398c6b0bae004c1d94c6b884e0f024adc013003a02c434e9254904317842eb8d3307820d7c351437d8aee48e423b86911f4905a67108169127908ae3f58e2e82d30b84115894702d2470c3cf879d057f25cc3e7896e82d308ac4a3892b057e007c0098e21021e00641be8973071a0e2c09a892f127220844ab8d3312de1e54499895b023e05a2499c5a3193120860cd80ff18d642bc852895b058a1d5c85a437d8456251c1b3892b068e0afc3e7896f1a6620844ab422b92560d1c13682bf003e0064499836506fe0df41c0813512e624bc2cd8939033603343b6820f018220cc82f903d124608ac16287bc92670b848e1879d12de1e7c4b98013125600743e5896704ca02c4499809d1c990afe00f8e2105c2006415f813509e20dfc8e184f10f3a1e7c71244f1927a0bb44a342bf803e004c710810f05c2066c0ce819f057e13c419c893d05da0e4c4a344f19d3a0aec74b42bf9c420b840ce819f03320afc71482bb09e20bb414489471d72389a714c93d033606740cf819905da0a244a38ed51c4f0dfc19c42bf9c42066c0cc8e2905760afc497892b127a047c07f82ed0512256c4ab894722061d5c7134e2985c206740cf819909e20bb4144892b128e3ae407f833912ae0e04713cdbb1c4b099c711c97312de1f2c4b344f19c4224f2170c013003e0524710810f1c4624f400f801902960b8409a854f0aaa066c00981991c4a3bac76b8ebf1d3e0b141478f171e261dd43bb8659125e047c4ad8ee109e138960cd81991c4a0a2475b82bb1da5389674d82bb1d29388e4a082e18652052c0cd8019003e067c1704e218026007c0cf819905560aa439581109c1f05243ce83612385373e2cf911885c30b7c6e782e09c17296c6eec7db159d19a63aa874f22fe0f02217c2ed085d152e33f8ddd241214fc2a591df063e19a26eec31b064e477c2a18668896730bc2594dd78eca33da681c2ed1a05219e22988669af311bc22f8bb89aef16a46bb90cb175535de22e8467174502ce00a800d016535ce3ca856910210b2e1658f329ad70ee422441f983f24d726b4d2cd08be4d9a6aec5f723cd356e48287c49aa71cfc853412d892604b42794d318036005c7d549bd8eca26f267ec58f041d127e04e930b2271045e27e84870b5a045c24f4cfb8b3e4e9a39ec73d097133de2d187c0858f16148299129121e0b1a446c5770b3a16e41e087232346222401f888c94cf167c2bb87c5120a482248ed33b115912c62b580ff096124563d9853f0a8e1f148e18efa914f0f4c23888a7215924462ec82f904e6176c2e89298921f0d7c91591f123be1a1c2f249058c4a43548ef49018eb2499a47ec065078d23a632e86270bc91436290864f0f110cc669983c1063a0c6c0bd87c30d7e45fa191c3310f3a0c8c00282a90e750a962ce850c844300e411082a522491dae3b781770ed5238e01d8d9d076a18043db48df8cbe022420548d98792176420548cd8b461d5c3e048cb9196) (q (ReplayFast.packedGroup 6 0x11842ee813f136a030c08f8e69121a21d44ec45dd8032007c170d2e51dbd067e05a8e2283330664130819f016a251c718896e85b70b6c3ed892a85b7297c3ee8ac68543250452d419f84c6066605a8199033e0a840c2826701060ac62f18ad70fa22b1a150c0b503320e5c1ca819f05620e4c2f085dd00260074058865905c21b2c15091c305b627bc56b8ac7013a1aac72f42db8cb2067c16d80830bc71f5c39a42a1816a175c2f086590d42004c00e80b1033e17742f1814b00ba195415082db1166020c33787358f9a2b2a32cc26703310b6e0cc8397072a067c0c1899d13da1cd499b89a08563283c50987cd140e26a4505419f83320e540cf854f21a617842ee82670d990a8650789ef134a273c04e80c11c89066605a896f04d202d415082b105b6066455f42db944a296a0ccc2db0336004c00c81990ca205a418281ed1c5e276453181f10cb206044c3807925361484412897b109a253c522465983e226d4706883110ae080c52442db93f61f3c50942a1927209a405a8013003200744a982db11be27b44e5893d1332060405c8363149202c44c380d10dde1bac062809d27423f9c03787a70cb20a847f4496b8ae625aa46fc59f0bae066c0098019033219440b4830503da01e423c852124e616e216dc2db11be27143ed89b5071a169c71c898d02f9271600c801f138a0e342d38e39223e4ce24a9c95302ce063c1ba92cd106603040a1859f13aa27b40f883fb0d4e48241c38947069a1e544ad8a3c93ab167c1ba92cd1062202c060819b033219440b4830503da01bc95b80e5089a116c4ea86a707f607c44ef89dd13cf148491c49d582d2167c2f085d703321be490487c10d4a4bac3bb9238935306144cece2102d126660c0810e931b006400f92e492cf05241a9819e925f122c28784f285b7382c4978a5285630ac44b38a62831b15fc0c642d786aa142a0f4c2db05ae0ce20dcc1b901a103ae07581e893071d4c13d82e2891b15f439183c10d1619fc3d98789063a190424685e492ff1934952497ba47225de2d081868bef0d8493445f58bee17d43d7496b8a36389209dc011001a04ea4b0c7d50cd31f345c643318cd21c8c198486385f2218a37ac45f0de90c8e3d0832291bf1d644fb45a58ae6279a152c50f054904b62d2812c8f530044698433786f61ea2199c2f9066d0c9e19383328847108c46f40e18696038215bc36f056d0b061b782c092b721fc764495787064a6211dc14d0475218e1c18d6c865f0cbc7e04317867a218a185c30b062d10d62c88434929f0d34945453586ee346219ac35f0a690cce19a83329113168c03881f9137920862d189bd0f891ede2d1874586aa0e0417743f984f61c2a177cd5b21a5067e0ce819f0f3e0e0419c42bf9472253c51442a386d6481449b424f8e1a340a0aac2ed04da3682066c2ed053d02d6177879d016a0d7c06691c304c248b2066c393019a02d41af82ef033a06641278693044a414c4ad40cd816a0d7c49e82ef019a0e040c740cd816a0d7c49e82ef02a902d61778013003a033405881611c1e0e4c05a893d031d02d6009801d019a02c47078393016a05841779355049f0fe404140cd849e033417782a30e8a020a151c2bf05461edc41083891c1e26a415183891c1e0afc90187dd13392086151824f019a0bbc41087458e8a4d52410c5e10bba1b3405c83f88f6f0bbc12791f8857f0bbc12782bf03211bd606291fa857f0bbc1278a53054603341b080a726aa0fe2151c2ef031e093e17782bf072605567078188819b1e742f085d702aa093c1aa82bf0726470c2a390ff0d461bd412f80cd1c39093e12782a28e8b0d840c844f184ba0342151c2ef031d093e0aa85e1033606642788e0f06c20efc1c2824f03da44a41518745061113c6177819087f3255c53187d114ad093e1fc905282ab0bbc037888901f6093c4b082ef0ac211a441080e71012202c406887d02aa13c40c8897712f513c617785851c1e0d941c9818f070a0e343db8947244a25ac5fb84f08f6f1edc4ec482185de20840508e0f0726063c4ec838d0f6f1f544f8424f85de29ec12788211c1e0e4c522897f031d093e1778a7b00de17842eb89830d46093c0738809101a26342c2836115061edc9c2874493070bbc53d8267032229140c78e0f12ff0e343ea8a889113079403782ef11120efc410897f01ce266453d8983049d2666234846b156e260e133819092ff20841778809101a26344bf8a1f13aa44e44c1498d94f626344ef8565263d25fe404880d05de25cc4bd8191133225de15f825b12ee25fc091c58f024525ce1a38f329113067c0cc935e904330b4714473595a6282c70689ca85df0bbc4b5473388d64d6c9a742ef9fba05a215fc14b0f3a2082127c46908de29fa088ccfd018219ca087c38f057e25cc28b811105de13c4184810e8223175c15f89730a2e178c2878733003e004c088873505d62b0c177824e8e6b175c009801f0bc60664088932685df2214512410f8bae004c00f85e30e6a043c8d1888905dd25ce4b581691bba388418d82bf12de1f3c88f89729c7f43ec2dc4ddd9bba0c140b44ddd857e0e3c512888506120afc51288850b3a250491c82eb0026007c71f8ddd02222b0c1274ddd8bc217742eb85e31bb938fe2ce92390bc217742eb85e30e6637762b989e708f23e12616c09d013e) (ReplayFast.packedGroup 6 0xdac36a840d02b60e741cd859f134227fc8958a010ace103c44988af093613ec9c84a019406283c54649ff86c2268454a8a0f141927c64ff8a0f14d126960ad894c8c47118c0b3862288c728044f889a502b626e42318a0112f21b54206839906c226fc23e87d313a622cc4d0817920a626bc94280c52646189c83e4a1395320e641cd8599141e28441c5910b223e1a9c5598441241624da507c0c7137927760ad89cb88c6114c53449a1871622ca0adc9a113e2272c0ad844d0202056c2398950934b1f644e8415b82b624c42d089a5140e27744b84a0b88aa0402503c5770b712806235810092ef25dc2dc49fb926227c60c0892c93bb26944e587cf13ba27c44e58951020227de22a895493e3056c2ba89efa1b6076c4e949dd93de272c0ad89dd03021f3c4e949dd93de27744d549ef8b3e16e42bc892c93bb1f3c4e549d9912a105a4e5c949030626860ad8930933b165c4df4999828221c231fc183030a25e20adc1430c7e056c4ec844d08e611e44ce819b148e292c2cc8999018627f44de838b062a22cc4ee8361131126764ec8473089a18fc4d0815b028627bc5328a8b13960c54882866b10e226724ecc63f13422694153897482b718fc4d2815b054e113423989d90186030453a8a0102020e2c4c88361116527661b589bd12a904061cd934f0ade04024dec399073616644de415b93422a6c1b58599134218fc4d283990736030c966882d106220343f989d908862a2c2308acd26aa0df41b0835b073e024c4d58a2702b62aaa4f7c9a107320e6c22689cb1536030c4ded20d259926864de895113de18fc34e859b06f20e641cd8955126a030c966882d106220343f99211088624b42308361134127be4f7839f12b127be4de895093db4d544efc361030d27761ce839b0ade027c437881f111e4d3c208846b14b126f64de859b1b6220c43f9895513b30e641cd8455088526f60618954936b39bc2084871873a0e6c2b7809f1ff905b60a1839d073614f441a816c8c7f26f44b8863f136a25642b98795134a050c4ec859f10e220b44a3856d1c4e2542438c63f06d605b4438896c93b325c44c6863e936b0dac0a1839d073626f46b9882d02da25b4438898d8f9e25d2438c901131a250c08f895c8c7f18fc4a489bd02860e741cd8d73105a083c12d893a8c7f25642b989a50c7e26f443889b48c7f0de42cd89490f2a050c1ce839b0c7d21c6239847910e118fe0c2892d12aa15c431f92cc90e321c44ec845508c22a024ecca7508d62a4a438c9510f2a050c1ce839b0ada21bc447840f0cda29640c2887093ab15d471349cf82860e741cd853d106a20a40b780db02b1272e2cc859b153521c643889c58ae215b44c748718f2a050c1ce839b0a7a21c441487f3138a29d49c08990938b0e641cd80c30885069e0d38870937b16644aa498d934a447c1c5893b131a25524dad0db12e926a61ce8399117b047c26488bd106a24da4d2c52112d926869aa8968933b06144d5498d931a16640a1839d07361e5440885710ada26742398479131e2a043ec8185148d26761cd8143131a16641ce8795102215b42ae8d73018e0e642dc859f115a20c43f9844b0d6a2a2c1cf8aaa9333166406383990736113422188a5106a22b24c6c82d1159261e1a8926292f7070c17f838301aa094a4b7c09d0ce249e4990882492af0d6c392937490ff21fc06280c1190921fe68880c3189d111e2c5887710fe47a445184470a5616b2180c30112ae1f6c3ea8e1a92af0c044ab8da8819303240be496788be2ef24abc7cd1b5508ae1b6879703e20cfc115495388363414924494787360e7440849418d0a05a214dc40502de0a6c416493d96c20bb45c54939993a030c6f447718aee24ac8ef87af06360d6c30087711db524ae2138d9e923707c49db49118ade243247fc1f1256a4a244a742ef87020d542c082ee85af0c948e2428f851e0b5a1dec6fd07790b5e47f81aa8027004c16b448d80261232198c01306610bbe00982ee8e8b004c3a247b780261eda410c0131041222600988888967004c25948e9802623a2487c01313792416009890491bf004c48742c780260b1a459c01314cd21a6009891090c7004c48d404b8026012a3dac01320c91cd600993088e3b004c940429180260a42083c013020d1b7e00986de8e33004c38c412b802604aa285c0130a151b2e00988628d7b004c90b46a180264a52064c01301911a0e0098ee68cb3004c617465580263bea2f2c01324d9178e00986828bc3004c4ab45dd80261af22ebc0132519171e00985c68263004c09842db8026465a15fc01322fd0ac600991a68547004c8b542a180263bba0cfc01325b10676009871c8337004c3da4199802621a20b4c0130bc90086009802080a7014c98c413fa6661eca087c0a7031d03ae35a847a819f126401780ea816b0d6c39c401f867a0a8a00ec0a3267a49e200cc59d0a2e48e2009c013003238bc00f40138332004c12f894680330664009819d03361b0c1c582530032007490180ce803f02d44b74013816a004c16d8013016a007c563846f03320e5412b89ef0562259c49e89a5152e273c2b29362803f38c400987d70332096c52b40138332020c0cf825b0332443c126838b0f3e02d42eb8013033a006400f801d054224040b4911f057e3314087898714ae297c5248a4f0ae2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe741cc80a7126224fc1c388bd128524fe1b0810112c61f0c35389550b7e04044b1845d08a225a49aa89508b7f0e641cd85bf088124ee08089630f9a1f5c4ba896920123c9c498893b12aa0dd4062845f137924be9aa8ac491c71f6c3ea8ad8917704040c7489b937626dc9b8846f13911d162be87448ed3169c177459b88ba292a2aec3610b0a238c1df803f05ce0ed42fe85f685e31f5453041bf916a1cfc65d415b87320e6c22f80c50b5a226c22141018aba061408082f1125904060808497037e056c4f8894c85e322ec080856b0282166c2ae81bf073a0e6c3cb853d10de20a44558157093a126c07d870d12ba24fc1788768917722ec4ba459b917606fc497859b0b2a2ad2497c8bb0aba060c0df89c30b26274a45dc55d030a22ea40cc39d073620623b4c7970282224c3a18942820304044a48769030a25d445dc183117624c2449c39d0732224a45dc19b12e206fc4ae87950286167c1ce839b0b2a24b42b8853d106a24dc4a1810912d91da608089490ed215744b689591b76056c0c188bb0ae229c44e88379141522ee0a089310f2e0e741cd859b1022223240cc5670822206424e48718736027c2b784108ed3061449641bf93fe06fa311c375141d069e1ce8399073628e40618599062a069a0dfc1bf0abb04044a441bf8ed216740ad81bf030a188c22685b90aba15dc0c1887108ca26e45388a731b6e166c1bc834f139d21c6232898a8c4706fc3b481830c4518fe1ce839b0282027c4da462390e2103431f88bb0c4626ac4e28ad88c47103445d839d07361e5c3118141013e1044447889910de20a42cd91cf13a118fe882866b125e1e5c4ce89990c4718fc1bc8622925f0e6c4d58acd0ade23d420793ab13e521c64ba892f220a19ac496879702822674438492f881a0e741cd88bb125e269c56c89d10282027c3cb859b136924be3e589c5135506fe3b4815b03360fbc4428183030a06fc4e5840d117624bc4e88a5f06e2290a497c92f139906fe0ad89dd0336103445d81bf159227144cf41bf8336103445d8dcf037e274452f8375142106fe1cd892f037e25e2497c9c5132224bc4c249c5873606fa3b4c76912a121ae162886a934b0d543428198931b0e5c0f647698b3a15d42dc844d0306109c3b4893112aa24be1b88a388ed344142ce9239131a250c3b4892e931b33ec497c96912ea1f2c4b848bb938a269c2b78a868f931f2432b437d8b3a24ba0b6d08509910406080895106fa13ec0b68477134a25b428e89ef12e2056c4a6898d0a2e257428e89590b4213ec0ad8399073624048049119141a255403389430efe24ec22d912f018a22ec15d914293df06041ce86911fba02043868959127e12c449649a592aa269422d8a00911b20b4522473d807646a21bec16d12da056c39e857508ee01ec91c85a1111a4de442791d106f922360ad888d129a0dac4f78a0b94be116c54c49ef93de1f3c52d49ef88b62552446ca6313dd1cf6080895083b72234391873c82db25a40ad816d03b62554500ca571261076e0ad816d02020e741cc839b0fa625444a6897512aa25b42f4895d017240242c886a70e7e110444f87f1098e27c43ec886312e105b6236846114d104060ad840d02da04040ed8a2508fa15e486d44b9878a0f1c2e8800d0761076e509815b0202167c88c816d03b626bc2bc85b9089a12e40ea41db8202167c88c815b03b512e64988955097224ea4f8c95909fe2572231c3c50ffa28020edc9af03b6118c23289790c4728e44c844b9889e283a0edca691416262a0eac9f1137104060ad810114e607540ed89d306d62a6c2278a3883ab04040ad8a6b0302188a080c10103b6293c51e816d081a056c0ea8a6f139a2a542278a6683ab15cc2dc85490e460f040ea84b883b728f42b9816d03b504062268a29030204044964a29889a293c51e815b1452299e1b68a6708c628e44c8836d147244ac54a4a29945225e489589cc94d7113452d499d8b362672531c7cf13a1293e527815b14c6299a522ca451261299e53989b914d20db406184551379298e2328a5b06da1f3c52fc9d114722a6252dc9d31536295e1b58a3894a718ac9534a4f82b6060452787cf0c47188c5394a4f94e2118c4d34a49875e0eb40068edc9427056c0c08a13129928f651e816d071e056c0c08a1314e6262c080844d12ee15dc3e78a70947b25d41b68a3d0f2e0e6c1ce89310286159c2cd8811105a29160a38954947b27040ad8a6b08ca2a3451cc0c3137928a623189b88c47118c4d5416d8c4605b44ba4a25944a24b20b6ca2502d926be1b4836b135d28960ad8463129905b60b6892c943f03141f84a1388c624b2506c2cf2011224e4a3905a88c71194080416d912627fc231816d02b6149c4b8912905b61ddc500c6bf0ffd05b62cf856d0f2a224c4ff815b0a4e04240c0893106d625744a18595023e05b24ffc51712d927ee2bc81490b3a44a482985fb0cfe243c3ff86bf057e0a8c8788423081633bc1df446388c625a249ac3ad1b3e18043d746238c4624d40ad89dd88ca253249ac10113f5188e3cb859b0f9e188c4ac88938a3a25b2311c14309f6118c1ce839b0ace21bc40f88ab09361c344b4897111ea44a449a92791259118e3e9846313ba1f643118ad915a2167c0848a4306d6284a311c9750c46414c33591290e1a0d844ee857908c6) (ReplayFast.packedGroup 6 0x256450e870b092616240df893f20123c9c4d889f5143226a40f88a1526e60fea49fc07d092615941ce83990e7e1d3c3aa8cbb057e22dc49f87ae837f124c2c4807d073a0e6429f85810212285c50a92791352207c0df89b08e171e745fb91ed06b61c942a0853f0d1619fc48a8655064a1c2c3e086bf057d2566458807d153a256450d881f17ee49e42c08a76916322c4249498192ba01f41a084931162124c2c4807d0aca12744ac881f119e056493c85ad012629dc2269355109e1a4418d831f25f24ddc4b1c6550f892566249839d0732467445a8cbb0e7e402479389c1140622b4546449d892601f40ab80ff104622bc24e4417892601f41ce8aab156a13f44b189f3082e2a2c2c0869117ee25643d7496380fa0e74283867912b31c342588a26882f01f424985650736028c93c8825104622544578417093a19ac07f91ed144d252e24987dd0faa1f6c03e85650736256456c8acd0afa0f049bc84eb0cd62a2c4f980a3129649e24acc4930fba2564198896892b3124c3ed89709297276441241bf837e402249dc4931276447c2f4831b071625346998aa11382280c9aa8a8d129629da4a6c981159124ee5558ad9159a12361e08513091a1a2c33f89318eb61d440b4492f80c24c8a496c4912619197e32f91de911b1aec2a544a180fa0e7407f84a0811302240104101812603ec1df407d820201f44b1444ba416112a2dfc11f126e4214268407d925a24ec03e888d126205fc2df488d92b2157c2c6879702ce050c4a3888c916324bc4ac45bf8faa252203ec97500fa22c449d85bf1299261654784fd15190b1e1b088cd0a160b6c32e82c68fbf243c4108cf70716189c36645bf820226142df80a71286063a2bfc3610fbe44cc2bf83be930b16143db8101021d253656c8aa909fa2534568493b916224ea4a6cab312fa26043ee8ac8928725d44ac83ef125f13f44ae48b180fa22c44a148bd871a447c54748b18ac616ac0a181a712a9226e45689fc8b7f2ac427e8aa48a33140453989b914da1a0c53742f1938613f44e0415b94a213f4526407d82b6124c3e6815b0926146417885bf02fe22c403e89c11b76273203ec38f0b1a0e742af91290e1a126c03e88d10b5a11a444d48b191624dc43e88968916325440a1858d0f2e0e741cd856110de233c23485ac8b7f1464178815b092605fc4e8837913090bc60ad849305e2056c24987d50b7d12761ce855f09391f7e01f90331f3a17da2dfc4930a320e741cd85bf148e1584894905314ba1c34335912b116229322dfc15b0926146428487d114b115fe6ce85f682b7056c2bf8101157515fe45e851902b61f7c4c48ad115aa16141b087b70b4629742bf8aa50abe029c4e6858f0fba2b144978a8520a619fc345890f0f822a5435385be8aff14642bf87b713162532458c49b116222544c7c469081d262e82991290cfe0674288c6bf1bad04c62d1848b071a04c4963817d1ba213e42888928931322f40ad8ab08fbf2ac456a84930fbe163c3ca85630286251c4168885147e0dc49668a948fbf1f7c52e817f13991f7e3ed84938202258a0adc519117a040424989750fbe25f40ad8aad07de29520adc7950ac626240ad87d7155d056e1ce839b151e162c22f815b0b5a2814467920310de050c4e149898ac61e541ce83990736168c3ab83ef0fae296488c88cd2012292c4fe86a7136e162c06381430b76112a4becab307de29823efc7df156626044be8ac893031d5c2d18101157a0e641cd9119119a402454c8a11135e1a9c4e8858b018e112c905816e92fb04043ee8abc8b7f11442df47df8fb60d0c0808aad014a28842f489c706d6221451b8a9105da1f7a36ec3990736162c220449392fa0d84080839d20a644a4699870d09262b045458aab0abe1a4424d8acd00fa23444c08a6508de05fc36e89d2930304043ee8ac089270d844be81011312124c5568a7926aa2602249d05306c234cc2c28bf70f3a05242d1855d1b3a10b41df8493249126261b08d3312fa04044ca89971312157c4c58aad132229524c4c3611a662654894870d02020e7424d88ab23d2262446683ef131e1a9c52a858b13312626894870d073a0d846998995093601f446880a702022ab42378988932f25f44cb8aaf0a1229e24cbc3611a660fbc2ae935514b1265653b8a9d149a26462d182ee931f0fbc52549898dba270a4c0c7dd155d25f6206912b0ab925e635f88cc8a3322f4080899b132e264428c89890fb61f543ee89a71356267c4d185a322321d5c88f898120120c6c4bc9355131e252e22886228a3322f44cb851913560fbc4d145198202266c4c8858b117a265c1ce839b0f2e1f343e889a3134e267c6dd835526e2265460b898f08a2267424d870d0f66141c3d8897d016e19ac0508ffd1cae394428c894a933b040498a899a93330e641cd845d0881110e1cc839b0b16110a4c5c10113162a7c2b38a7c9317157c2b08a76930b2a6422f8a5e929b29743ee8ac4927f1c3470848bd925a04044b188bd0abe25642b1893b92e20d8449d48bd8202258c2c4839d07320e6c45e873f197622dc49f89710f2a20440a1894392621f6c0bf8948927f0d84080896307320e7445e873f197622dc03e91290e1a126c4ac893b9a6625b245ec93b12e204044b188bd12ea1f543e8894912da25a49b88dbb0ab922f608089630b12)) (q (ReplayFast.packedGroup 6 0x32521cdcbef189630f437a8c8086cb2f34133836517a50c561a6831487331f2c5e743658fae2f3a18ac1f1056d0c46335801c85e31d543ff42958b320bc2080c70d0cd60a54080912685e31ab406388ad2416219a0eac58d08a2101445680c70d6a200a0dfc0110929069e28e9238812318ac0484131921e04c20cec5a3091615f43ce87af23be1cb418d832110424634904415b8c020eb2011c02312d901f62be819d0f5d008e03e849300461f344b84023804625d203ec15b004601f4249856506aa36ec0d38825104620a444a88af03aa2aac0df82f1151616045fb87b3144e1c3425042f180fa124c2338870837f056c6dd8023034e20a40ea8aab104622bc3d281bf00fa124c2b285cd073a17043f0892724de0bc4389894309350bc65558493128612720eac07d092615940a0839d07361e5c2c6853c834f056c6dd802300fa124c0d38aab0fa22a849b88a7724f2278c33c89731435069e011897500fa055c249856502820e741cd87970b1a1f44437888f034e288c8f68bf70cd616044c78a80834f01f424985650b1a1e5c0ad9371034e16ac31f8950834f4dc403e84930aca0e6c1ce858d02821e5c43788ab231623442d6849b0e1a141c4fb912d13c1056e0df8948804706fc0ea802307de447c20b83650716115c4fe8a0f1495008e24981d50fae06fc03e840f0702008c4be8dbb153a056c49f8bf723da0c0c3928d830a7e16042e385ff14f247c4157846713ca03ec051881882b706fc0ea84930fae008c0ad89c300fa15940a085ab034e2a3a011c1bf03aa124c3eb840f02b601f42b28141004616ac1888dbb05e2069c4c2431180fa124c2b2814113a2069c54c4023881e124c011846708ba2a646dd8a75151a160424e8bf71431008e207815b062a01f42498565073a0e6401185ad0e7e233c3a493a723d222d435385490a7e266426485191532046451888b121fe238417e831105c9103e45d815b862a01f424985650736402439f844314a2298422b802302b615f41e08863066a19ac52389db2756103a22bc59b0925110e804873f062a25742218970804701f42498565073a0e640118cba88871ee403e84930aca0e741cc8dbb128632ec3f888d308de16b218ac3150925105e1f785e9136d07560df849303aa0c562c4858f0b1622f44db83ef138507564b48417037e16fc22b8443062a1e540df84bb07de25f419881d51499110e0df87b9082e25a42df84570f2a1f844929233092614642e48443136e27446dd870b05e2270424e89b08b9301f452885c9156620b46dd870b101a2532221c4930b9626a449b84430b5620c431187f30c221b7228cc49314962a3c4df8a99135236ec4c244578f7201f4249856502820e741cd886f0a7a233c41a889b11261924327807d092615942e489370a3226fc4dc84570b59226e1f7911f136e292c1c5889a912701f40a084930aca251c44e839b073a14f441a886f119e207c2e48937137e117c31f91390b5a1b744dd89ad0a021a9c98389b88b93270c66e8a8e8b7f1ee403e84930aca05041cc839b0bd2402405c86830eaa1a9c32680910b7e251c44e85c9117a117c22045c980fa05042498565128e227405c86a720121cfc44985ab0dba25522dfc5c90b820e643ca87e123ca239c31b8f2281230f3404880651dbd110e2498589073a0e642df4417837e01f4249856502820e741cd84170f2a1e941a7844302124e0c94f85870d4e21bc29e8947103e20d444e8159012625644a58a5913922a4c45686dd08a228242268a8104ae4be42fe91cc929704242c385490eb24a7c44283870d7e1aec4a5495985fa25224a5c07d092615941cd839d0f2a0504437881f128e22dc225893b0c0205a438d894b129b2a740ab8a1c92970e741cc89830232132432884fb0f2124ee3c5864907f205a2225c7190f1619249628168888701f40df84170f2a124c2b2814107320e6c51583ef146a28c42c48947113a112c49d85ab0886110435380b9018626ca49dc07d092615941cd839d02820fbc51a858910de233c2d6845108ae28bc1cf8a2c889701f4249856507360e743ca81410b1221bc4678a3309fa117c2d644178926105c5158a4314760fbc6dd870b146a28cc50a84fd0939105e1cc839b0eb204249c1929f027a161c353841712762b2454c8f27142222b4063844a92771d6409e8885092601f41ce895711c62abc52c8a2311c236ec3868aa109fa12c2471c75902121524458813d253e1afc35d82bf0a5205a2458c27b2469105e4db89d113921bac87f41bf89261f543ee81bf06ce0dac4ba841714764e0c4e4441786ce0da41b584171366480c4fc4417a7061d6479389ae837f124c3ea8975037e105c24987db0faa1f7449d896903ab447c1c5831b0bd21d5c03e84930aca1c2c9aa88b1093a055c27d85ab0a06208c0ea88af0c9e362425048b1892628644d889f5142e1144507441789261f743ed894d11c506fe24987db12e2252c24987dd0faa01f41ce8399037e2abc5508acd0b1213f424e8a2317ee47b44ab858114762a044d489c9201202e439f865d1976195445b91f1101a49e44f541bf9296124c3ea8417037e22c43858493127e16244ac849d13ae13ac8f8853f0d0604244d889a914292566249858913c613ac8f8853f0d0604244e089a9146524fe54e849d143906fe38589811162) (q (ReplayFast.packedGroup 6 0x31841768c68906b35141768d60903332dc1768cb88fdf21dc43c887d233a203440587ef013a484407188351bb11fbe3f78c3c86bb103c5fa835d180e302c8ce8c188d832e14360894a8d871f4c66c46c1873205540b78bd1201202e42bb85a10296213c2e488630e9e19ce32a8615837e463a1cdcb8512960e6c1cc836102de05544d0869d20a61a5c342854b0b37377c6498cd7274a347a2a5c361134219543ff8bb5161a2ca45a186a708f505be5e88bcf02de252c5d38155073205bc2a5859b0aee237c4808fdd034a18545778b5b16e20334594461586260d9c6058cb9269e4cac4a1459b8b3625243e98c2b1a42378406287328b372e9c2cd92410e662ffc60f829517dd166e2bb833515de2d0c1428b288a9705bc1cc815506c2152c4d0894a8a972e9c0aa818116862ed414a8b0c861b0d7c699416f82aa0e646ca8d8102de0c346398d87018611746cc859f1342442c19d83610d4e19cc608445d818616640a386a91be9110e10f83be861b36546c08155073206046088d871b2e15bc04f85771fba34d44b98825112a4acc335867123be0d7c661416f9a0205bc6ca8d810b3631ca0b7cd011b0236540aa839902de36643558d870b2e03149db830d05960604608439b830205520b7c577014e0cd46088285198505565e689250732055434e93550a120cec1ad844302de0e6c3ea845d0a5237846158cd90fc6325404e8d6888bb206466b88af18510e6e6088cc318e6361c2b2845f26c505be1cd92410a960dac2c7816f0faa20b48ce845d10a2203443b9139072230ac60382ed11c6302a221c443240618543ea8bd48c2b110c90193550676160434887af0a121a746088cc3229a361c2b2809d02b2117c4068d9711a2213c9bc87170b5a363c2ee8503195635ea221c5090d3a152c3ea845d109e1a0c221454b9822330c4a88d008a531b0c2a591190a7e3c9c3aa874f0b9e0afc294445d9852117468f4155924a05540c846118b16101450f449ba3e2195222bd1d3269d05561cc858520a613ac335868b0cfe2e143ea86c102aa115c3088dc90fc6325424d8de08c233c9c32c8655081e371c6ef8c93093702846b4445799b2335c32a8f2682ab126c829866b0b0a13ac920845711564d34428861102aa163c36480a11b9105569a682db22521c34829867f0d16195447186bf0f82161c0b786c9105a024c050885d077e34f46af80fb02a9184663e8c4b0142184430a912690a3115c66c8ca9199e30f465b88e3115a0cf49028cb88827158428185ad0c26104a360c399014e372466c8e0708d20cfc05082db1bc2461444c880f10a24e6c071820d1a4202ec0f783890d8240424aac6a70965173e32a9360834b0d0419e8c068347068c0d285ce92a31bd46c3494fa3e202e44a390088843237c1c5836102921e749a6894f2252414c38b872100c21af4210929f1d1609f497183be929f0d84894884f0a161c5c4a748dfa3e2237c915894f8d7a1d549b0494d88c2376a4a5c7d317a925263e98dc8928f1d3c35e4943814219c4106493f8d5a4a5a493c70524b1249649289271b2637f43e98dfe924f249449387dd0faa380a493cd950fa23662492c18f0322029c1cc48678b16031435688668c5b18b43b9429b81860a6a484c0c30fed234e1a38158917b1754484451988d6146245dcc8119fa3432458cc7d19fa341a389c58f1161173e38985ce8a7714ec40248b18b163202457c74d227122ae68f8cd71926048c6e3489b8fae020a1ccc39917a51fde48687f719311d1e35380c30b321d1a449c455018616fa447c807101202a4406830d1e650e661b2879507320d0c4478ba70f9e1f645e88bd5179e24042cf8dcf16e2069c5a18bb506ce2f04062856911362c340a192cd1066256c449489b8b922e5c5da845b1b9e2d0c062818115de2434449c2631651223e1a18795111e2c343e787d917a22f545e789011b9e2dc45a180c104c62ca42e581f105822122447c7cf0fb22f545e78dcf03022ed45a18aef018a115404f85c090e319443c5481999260dac40c48358186323240ccc93259a377a3f7d2cd199d1fb63e98c2a8fd31e84927435d97de4b3460f407782920d7405786b1067201dc11247e386da0dac64a440f86d6103a3f0d29b018a428a3d6c46d08c236ba0dfc1bf0765008e01187ec8017008c005476b80461f8a2e7c0230b9d1cb601187ac8e27008c3f745c788f2171a22bc36b06d2312a1cccb8504b62e141b2839917a22d0c22b8183161a03040c28aef0ae21c4c5ea8db1105a203494d826516511c4e5a18183161a03042e48bb5172e099422d890d1651115e5a1818515de2e9c389834f06ea4bcc5da439986ca2e145e88bcf0e5a2d0c0c28aef0ae2060c58680c107322f542e48b9708da243422b472d968606145778571174e19b423586dd0e27060c58646dd813e1462339c599059518fe33592b28c4714846f3461198964e6c64045ff8b32030c16545cd871205f22e5c1f1129d17262ba84730b8f148486d45c1a32a473a2dfc6731b6116ae34a80af25f1166e14a8d868a33030407188071012467444887e9041d0d965e6836517a61f6c5c244a186d207c493e9224893b162c5da449b88be11a46dc449399921daa22ecddf0dea335a22bc2611651110e6908c2b19b21bd46f0441799b21f4466a440f86ce31a21cecc910fa2) (ReplayFast.packedGroup 6 0x8663cf8218927315842af8dc292672f9c492c7d117bd071e83781c720691f9e06087e6861b2494060830c924b322c0628c5489e713bc27946f79bd61f346f6469992621c643c644ef8dee13ba2aac5550d311f9e0618d1480b301643f344bd860e12f2470c261006d22ae06080c5161120862c7854519f9090e7ff82428d33154c6b783388cd32c443eb8b14861b030c68b4301968e2d3457e8b3f08ba2cf201bc30d17160c3401b869d084500de1868b8b06020c3401b87d50846141c9c6871f17ce17de446890f02d21afc67b44238fb62f92180c03708460c0220bc0c50182321a180c30d0b520c0444280370b4644645c587db1aea37546aa8d2d06ce0bb419e84170722327c43b80b923d237bc353858b0a990c3601b84231e820c3480144f992c22e3a186c94b061a19a40a891d6861b00dc1868423a6ca400a20bc36b12490c363ea87db12962fa20ccc719115501c620280c71e1900de01b869d00e2252c0c6c93d0fba1f6c70a407192661f743ea87db1c3100de2d48071006e0634494893d0afa0cd40c7418d806e01c424585a90a260c3449985a30bd21d5c88f88cd09de0c941948627257e06640b4818d231d0666393864d0f1100de038848b0fba1f543ed8199006e385c70a879f0b4615f40ce83350d0e1a6464e8821121e0ca41c5855b10fe438c6f441998fb61f543ee8071061a252c70c40718b5206644708417032224f49c689290b4635dc0a480a720a61a1c038890f113236346c2894318ed105e0cc88e1125224f42d48191082e0d7c44285a30f3e0524053858520a617dc2ad86990fbe243c205842309f200548fe816491c306644a592368c7f1f445c741999aee16a43ee87d50fb625346f48df71ba6385c70a84050abe06640c88e15271a385c2d18de911c2414c49c8c9d0d0e243c7864199910a35c41af85a31bd210146fb8d51082e0664619934f013e340c412870d112a18fc3d841998f3e37a40a480a70b0a44a449c8c9d0ab645040cc8f0c929b1f543ee8be3129716a44a4c5e9031d250e2028f0c927b368c3eb8da8926724cc3e687d11b4924ce6d387d71b5924a66d587d11b45238647085e9269a3862492d2ed19f9238670a80a71c2d2266470889918e1238606180c5188521d62d19118815b0d5c05640718b461a1c34c8875121e01c245dc7290c921e4a458c62b0c3e1002455c5130eae1e2432788aa8f6b16043da465f8d7a22220ccc65f033122be3538d0e9157144c24585a30eae24cc67b91b509dd22660608cfe882f0d7c2a084910f66105c8ef481989b62062443c693078121465d88b6512e62be2112cf611f3a089241ad0211f9603648494819a58e24a476f46d79f863f1c36b8fc48bef1a1c1f685f68fdf198c82b403788de00da3f6c93d16ed1f8e68a80c318a51efe2a08ffa8d370cb494946898d361a240b447ad8bda36ca39ccb7b05da2d9234fc45f08d236fa064c3890191182624884f28c0f0e9c498403380660efa2cdc27905bd12de0078115077d10862378d40882f1a6439c429d8abe0a721f9c45f08d235f21cec55f0ac231ea14ec5611b89088e22f84691b7908868fa82178f9a1f445f0416f84c20552078c6591e4d02ae00b800d0229006e0aa8267073205542c290ff00360efc10f818501060e4c111814906aa1e7412d8217067209ac05580f1077e024c9a68417073a0a7408881f108de380c6a583450ed902ae0aa825b0732006c1df858521fe087c335818501060e4c1cb8093044605bc92080d301c6201c404919d112222ec8c288b10d0a1824055842b206a166c83786070b0a43fc89485fb1b764d3432386550442422c3c8800307e60f3c291401b82aa096c00d439b8b0a108200dc155030a006c1c0808303d72f3c3e88bd480370e6c00d8155030a0e642c288e1096e07aa2cdc59b1c0107ae73e839902aa161487f822301a649040b781eb24464222304d0ff134a4c8c3e1401b84460e642c2814902aa0d543ce8dbb269a43fc009884f0d3a44a4342801b022a003c41f81fb06721c0c17e85d703920b921cdc22301a649040aa818502de0e6423f860907362f7c6e38c931a3e0a546ef4609910e1b3c847439ba2521c842c290ff269a05241aa879d04c2018435193230cc21d2494f87be81e338043e88e068037006c0788608853b34743e88d20827f16140a483550f3a43fc89485fb0d0e085434f813f053a1ce2111c17f02a9088689282230bed07ae6918bcc82df07ac4a68dfc82ab0e640b7839b13da0e640aa816f07362f4423b85770b4216e447a86910a121ebc9aa831b26261e7442793790a421c5c3c287810df217743d692f1044248ec99681ed02fa497c203927e8f5b10cc2038f6125ae1b0e92f81ec873705541cd816f073223d45d38b2917aa2ed448d825d16850e6e0b7839b030e0e640aa80b90de20a9c5e886c1a0121a0c3bb868b0101152e06186c887372f440aa839b02dd103e3bc863087370e640c090530cfe1a2c47a854b17aa2e9c5948bb5161a028444941a58d0a175a0b7cbcf170a05bc1cc839b0d82069434e87e30fda1b0c04e87d31bc24da464a41a58d820e6c5c2816f02aa0e6434e81a51852377c6498ee319ad0d7604e9368834b1a742cf8fdd109e172448081a50f5a103c1ae881907221fbc69983c106361a144b14819881e206404e883526d2)))) (q (q (ReplayFast.packedGroup 6 0x4e0c233849b129e4c8c0fb92bb0d6e3fb416c44b78dee1f443eb8df285a716a401e41fb81721aec9019009071a052c3cf86ff0e0e141c19c81fb259e1842083c10702c90a4625986bf04760a4415f87e905a612dc0fd444b8e32147c3c4410f8eb24a7c60982f90d761afc2258523021d1b3639291ed05f21a2c33f85d710e10496419892302491a7e395895e81e32234078868b23bd18fe38b87c10d7e05a2308cc971dbd0cde02f86cd0c520cda249c27305ee1cc20bbd1290e5e414c0a4835102ee198430886eb09650846108884488cf0d5c3cf872523da47c434389148827189424941d59a9236ec6a8410f8ca21e4201bc037021e07545bf84130faa44845d84451867e0cf465944139056168c88c83f392c636120eac9a3021e2eac0ea83ef0fa22ec20eacbad021f043c20983f3006e11442338de92242119c22881d50faa37b21f9c413021e00dc43a869f07e5104e08789a31aed043e4cb84130f8e120c2f4810e8907120c3ee863e89072f8c3ea8b88821f043c241887b8fba2f7a3e3c413132e23840bf887b07de26940b387c70fa219c48ea91a5177d1f1e5dc93970f8e26724d2cb2d0fa22cca43dcb2f17be19c45dd91a515e9123627684dd0f11104e470803710ea265c2d489a3134a269c5df8b330b1602845f3848d1796064482982db0cd6104c43d8ba0934f268c3ea8997006e21d44d28b8b091a2e0c4708b1f014216342d4819120a60b6c335841310f62df24d2c94b12c206d45c747c7904a22543e348138266204a4cbc0370b52269c2d1838b134a448499887c5132e250a4d3c037134e26a45f187dd04b62e3a4d4c5a904ce063a4d3c0370faa1f444d2825b171126962d4818f1347097c01b499f965e49e457a499d965a49e4579499b892248d24ccd2b3177d265e36286c70dbe06224c8c5a919ca2662494cceb0fa2338a308c58520a60184221410f8b5224a470487dd1c2d00de01b810f07de1842087c10f13221ede5a687d1168d18465a4810f806e238408783ef0b46434c3538611199607c46de83fb0dea306c0bf8c7e8c2300dc0878611132e1edc2c283ef15ea1bd45dd499791c20fbc5974611806e043c1f788e1165e048c0f884690b46434c353888507de265c4cd817f18da0dbc3088c86933711a4606836f0c22308a4cbc1f10dea127c33a8bbc821f043c5d8810f006e265c091899b23a9236e234858b11b5266e4cb86f5177d2666676889b19cd265e4708b32932b49e4051930a924b33a43eb8ce2821f1f4408789911755205e0b380f6842f050440b912c821f0ddc3e88797006e26444708217132a05fc4928dbb1aee2f145968af303e247ec24f80bb0cd60b0c8f68b75021e2d7a4cac99111c21f445888123165926461338036931f246c5dd49898b0a1eda333c6670815261e33686711661261657592791649260e1bb8afc93032efc5a688ad162d199e3338338822f162408b481989ba20621cdc52907351a6e1ab869a8a670dec4c3418d831a14ca44dc6d5113505be470816e87d70fac88d497d8eea3572434c38310d125ce1a58a4092b70cfc4ad41178abe045a24fc34b093d25c62b285ac8dbf0d8436f49638fba374a01bc9631746117c01b4761911a1d824b1c469006d1d861ad8443054615043d8868b057e243c986469f8faa1a7a306c36906da342a0ccc1991199110e1ad82a30f65075622884671b1500de01b81d50fb62d2c0ea87d5006e2d340ea87dd006e110c2d487610c1a2d1a3b0c0371691075659c8037888607543ea87db006e2fa401b87db033b168c58a8baf17ca1d5c0388bbc806f1f743ea819d162e1f543ee8be317622efc456882d10622034405803726ca25c201bc7d5006e2be493c8b328a071f545f3419d92c6067488f831b1a661d5c2c788850b461d844bc870b05b6305c4b985ad0a062e940388bb28a0713ec281897d16da2d5c5758b931a06193c6c4497d915a01c44168ae91a9e2d524b9c8cf11a2467440688ad17662d5c0ab8aea8ec31d5c2d18bab00e22ee20cec9630b462eb45ef888d177622b4038882d0eca1d84487880d057e067482984f9178e2bd40ab8b6092c716a4589860d1621075622181d4833325e435d819883ab2dfc58181d512c22e3c2d18b8b0eae258a0eacb0316fe25cc5c781d5170125ce58190b12252414c2fd8973171225d614a8b8092e7168c446890f12c701c45c0418ba6ca062a306c97905b6062a221c4430c1a1f543ed89631a5e17a4696496388861f6c3ea860d17d2110c1b487db0c1a17a405c8def1baa1a9c2c58405006e33a40f88a1e8c1b110c4b187d5169a110c3ea89631762110c3ea8963200600dc829866b177e2ccc4b880a10c1a202246dc5ad11b625624b8c959166525b658c927915bd25a6053819092c7029c801495d89be3b7a4acc0a12735083610688b9917216b227cc35b0e5e1ec2221c4f9088605445c08b3916fe059c05391d911c2246c58f44f9971617a427c444395ca2e042218b38890717a45c5444391c21bd458f41cd96da0bb45ab41b58faa1f6c2f48be8821f0d2c0a0826d090500f60878190807300c40e64033836a00f401c83be806300c4019413f8d3a0e4c829813f0885191601a83b487870f0c32289518eb618c220bc4171a26030c628494d8c9605a24a5cbe70f9a2f924a1cbe50fae2f7a49ec6a9167d) (ReplayFast.packedGroup 6 0x642070c8e317ba2cac48d8bb6813715bc05180e1053d025e0008bd9170e2ea4587809716e6026c0c5cb2b0cf24d94443850716ba2bc41278bc28137050c04d8bdd0316082e5ae934d23da0c44578418b85da09b4115409b8e162edc5ae88ad05da147a04bcbd900022c3c0c588e317ba30945954061a59a2eda011c56f0ce2028c93c83e907e90006041800100c2026c12b818500462eac5798b4703362f8c2b791050cd6060c5888e0d013e20b444885548047061404d82570336025c7ee8dbb00462cf45d88ae916aa2e940ab881f233a383421a4023812e36ec0c28fdd0226026c12b91050336060c36780d3060210444558023206e086c1cb9059051241da04bcbad0136095c0c180968137026c5968bab220a19ac050818515e626742b7866c8137441402485fb0d46198432e819b06aa1e7404d8fdd1b76096c0c2811304162c8c59e8bb115d22d545d281f10d560ddc3cb81410696055c07f881f1d5e0e4c137420b9fba36ec089819b016e12241058b1916662b7458d8b270d5603fc7fa420b84160a140f88aeb266a47ba10ac6ab1279026e5d6818508a50186000821501362eac5c48b2d05722f7c7ee890116be2dd41b382ed00c20a7c579406197be24045ba8fdd16be06048298b1100c20b1c00f8bce882b028489342b981362cb45c48bab17c61e5c1b684151fba2d7c15c8af3133a4e5c2b7881f104a203444a887908a22d1c0f880e106fd11468ce856f02823f745af836d0f2e15dc91282eb01c20bb40f78b7508a22c444098bcf0b262ee420292b310de19ac24383c1178911460e183831b6a36c408c80bb0cb649c4129831d12090ae65968bab03022c4405082b8882b026c5ef42b991262ee204dc09b04d1082e3388b3f15be0ae44b641cd8fa62be204dc1cd16fe2c7c33880a104162b942b7809b24f1082e0e68b7f06c206044d08b03171e11745c041cd8d0e3f740e68b2316aa11441058ae9013a1f4c5d8890107163b6c5b5929d0e7e0d9c1768317030e0e4414ac11910fa46ec76f420b87360a520e6c6871fba1bdc24487d3039a2b7458d8b330dba1ccc480838b1db6207c05d8b1d09261cfc43088831dbd07362448fdd0ce20cfc38c8901221e448423586a702aa082c398856f24f226544128313112a0e4420a840503991cc65708c0915c5082e2358671091221dc43c887d23d22034425880b11f2261410586e7080a16440738eab08811c6633887d309122be42b79279104a22544cc46f786c206044d087d30a322ccc1b580a126d22efa343c68705cd1b762b790dc8d0f2eb44d0836108a72cbc4cf8af5177619c415cc8250ade028c20284530571159e4568ba286bf060457e421580020d7c2bb821517562e245ef8f5f0e46477c5e2866b0d0e2bcc0c08b111756159c5dc929d268a20b44488b908d0f159c04f934f0cdb209444a8555a5662ee214ac7d31761087e1d8800f001a236210ac21f000208541af829505cd146658187d3162d0f96208893d16990856000835f0aee477c34387b30bf61e7428c8fdd1a6648ac0c3814b0b42095410a83ad076a1484007801105f625dc20583e50ab6125449882c309ea05d42aa455d95ca2e0c07f8b508a33087c17344118d5a1aac5df42e797161f4c5f3421f80020d7c2bb91df0f66087c20882e7077d10462bb8335030d0a56699855c812f2d2458982951775008e57f829516ad000604180010046098404b8bab16461f2c5d88bad030a24041f78ae916d62e9c94d8183103e16f45834097800209840118411165a06144ce8825112a025a208c7cb030a10445998af908d625ba208c66d030a12240c1856d071e096c20886dd0a32231236ec2850db910460c2818308222bf236ecafb163211ac36e4493964a2bec6928b1c8913028404f8adc886b060c583441195be2d249c0890107de207c59b85bd1685008e0118be917c22ebc0c18b1508ba2ef2011cbe1175e061457b856f00462cc44c3912d0696265440f8313030646743988b1480472ebc0c28af70702095c5a5802303062c52011c0c1013e223c7ab4001892623c43a3800116fe2e242b6866d00462c0c0c08ae52702027c04dc825112a4acc5c0402388d62e2c4808b670dee443c5c086a7080a33742cc80c3100500063ec8bdf0002008c5884097a56a2ee2011c18115e62eac9a78825112a06045798bab013e15b45dc929d080a1042000c90116ea0d9c5d5856d0f2a167c38c8b470182050c1b3896517562ee494e8405268a166403886c9105a20c48fb87570136025c40887f300022f3c21a848900451d1e4788baf17c22e343a38b1503022bdc2b787c71662261c93c80a3104a22549598bbc8f8f060457b8be1175e1ccc12a8b4b018a2ef23a3cb8d092623c45f08baf177a0a549a2859901862d2c418910f0fe622ba398d2cd17791c66887874717711bde4ba8b388be71d5c3ff44b383022c1a249c29108872e3c5f182f58fb22fa2148c2910f961f4c5c6429197121f3c5f040f1a0a61a2c9b28585111a0d840a4879f070e05dc078829083f740240fd876e851f17cc1474177911a110c2e884b2827f124c09f817681ab0bd43ac929f01aa199419b44f98ec6196415f84f889671afc259463f911a13ac28391f1093614fc31f461190a64a5a28fd19f06ff0cfc1b4839083ef02e480486250b4e0d543ce837f0296)) (q (ReplayFast.packedGroup 6 0x11a404f8b31263e0d2c0f88217101a025c13588d1034225c4155872b20d111ae5d88b8f17d2099459986750369119e5df87d108ce0d6c2c0869d11424d545fb8ce30cd606d2233cbbf0f9a2ef2232c2651661116627e87d11789115e27e8bca82630ea41d3813088ab2d0427e8b4288a70d6c1c6872508ce1ec405c8c4d125d04f6385813c88071f743ed8be08623162424e423988be351a00ec239003a17ac3ea80a717cd08e600e8422836b07c424f403d8ea64b1200ec7dd0fb60e3c01e8b5f168e2f841ad8725090647b4894838d189a119c3358af317560074596403d871e16a43ea81b5047200f45b242398e164d3433c83b723da2d345998af906222ec20dac7d50b522d8c5a581b517d20da41b2838d0172360c5de86a708062ebc11c81f108a5100e5de845f071e16a40c880b90d4e1a0c39485d30ba20d942c485a70f3e052c2c1840308a7098c5984403818a0da40f884a107e20bac20187a90d42355a228c6af0d661cb2227d3230ba24732225c6eb017110d67e18de507ae3eca217c03f07610b2627092fc81df03bc93041fb8a8e153c1648e52827b04f41ad80b902ee1afc0fd44158b021a443d7871726aa0c6c427888d0caa4e740b443f58d2222349aa807d06361afc3e1861f0df10fa68a0831b07274be40cf87c4857f19fc34582bf1262266a1bfc31d0a150d7e323850a8317062c0b443438c8e05a2185c4591ad50c0618086850d2e197c487871f12590c062c092ef255e1ed439786c711110bc6855929682f70e2c42782f10a160c740bd86bd03f205a20bdc71702f50bc62ec86c70b9d0b6e34286970cb10b2648287c480670d842c2905d00650b1e28f88ac82ef14443b0413d911a05dc09e876709f10b069058dc0857313d43df88e923bd0a7e1c588df0a7e442c3e286c509350a6e5dc88ff16590a4e4558b3f01862bf2140c379130509c656d811f15c509be3dc824f85ce2f7a115c35b1165080e59b8743168506765b687431769028e3a6820e8003028c000418b8706070c17f85d705250496092893680c31c4425840018002098c030417183022be2078c6a70ff5038606285c081531964933406180020974030409b97ce1f3c5f2407184da0b22030c061000201c404d8b7f1762038404d8b2316fe2cf40388bb10c1a02a4574809d02821e5c19f81f11746031435a82030942201442a8bad10963f741858b54815302a4070c7cf175d02a6829866b09661e5c591833f03e2050c0608e0d0eda20b48ce8833109621dc4ad924506fe2dac5d682810d9a2d5204dc07101362ce458c8b4d0f2e0db405087cf169602a44b68adf104a20a40a0856f053e22545a48fdd166a0bb459b8b3f080a165c22a8893256614f44888afd0cd602ec16183c102aa121c5a040a981422d3459f889306bd026e038809b171e2c7c48d8b80813701c404d80e10f9e23fc5df409b81e209c4078807103e202a40f8836900e205c47ee818b0f2e246c575809b16ad062e5df826f10a105c64c78be681e3060403880f116662bec70688310fe606dc59240f180e207c40788b17276e2c22078c0a103e202a4829866b224e21248ce8e0d130102a65f493b7177901c60388b7f16462cf41b481f101e202a458380b903022e8c35387e115d102a63ca833f03e2050c06080a910ee0dfc5d6890116d60adc2b340a9858202a41c38b6a81e32dfc5d780f1030e02e437882b9175903c65d780a701e208ac5838b6b0036007c5aa8fdd175901c60c5856d00e22c6433a80a1169205c44b68825112a4acc59f41719672240459b83670ada15e40c085c715fa2cec2328b3f0b320a6a038c18b00e22c7c47f8b8080e3062c03882710cea007447f8aea80e3062c2cf85790302067457d80c1165e24042e38b1d16421194592840500e205c43ab8154833b0d0c3ca81f1033a240447f85cb109222ac58482c116d9067647f8bba8317062c58f8b39033a2b9493c8825101625645c0419d971a029c5818375033a2e2a0c5c18b1696093c0c380b90de20ae45a4424f814e03c41158afd166e006c00f8b351fba2d220c5c369031602e435381810de209c40f8824f0bd2055415c823917790ae636082a684e31224592845715b909be8c98958849f0da45dd8959018a18444034239880a031422a859107e1062e0c5820b04722cc416d81868473062c1b48187033b082c2bc85c705b62c545cf80a101821194364819d0b2a006a105c6bf05e1062e597818706d22c4c0c5844d08f2082c0aa822b177a028406082388457262c4fd420ba56220c43f9859517762e7420280c704e1062e589818b0b4a27ec5f2418b80364ac4416884b17ca414c080c66b082903863e78b32819b1d0c217406180c2028e1338000812f028c693927880c3018412e800080c32f645c38ba900022d1404b8bdb0686018406690c716e64aac2f48bcd176e164405c86a706d20bb42a68897072103365c39383218d01865c38b45019a4aac1a18b7305da2c3c1b4839110ee467403040cd961e15b43ca8b87168a431c0a1929f110a1d6408486a70d7e1aec5e68bb70b0e1014456891d105a113c4088b99090e193c2258bc2812f2f645c38ba90002025c0708b7303160da40668bdd0f2e082c0f8833f06d20bb4136809b06fe2bc443c90532252212c42e8100819b029c3858af1019a2d72070c0e126ca) (q (ReplayFast.packedGroup 6 0xb4c03b41ef89fa236a03bc3370f3e16a47a085e924061a0c9c1900901720e340c883990e7e1a9c19e8399171a0d243ca85d516722e045b380c506de117c13683a516fe1a342238b1f00ee07bc11b4447818a07c411bc53b046d0e962b185890a9a1fcc46a87150a02421c1d28b7c867b1f6c19e8589177a259c5bc8b4b06ce0bb40628391062e21dc22384c10ff1122619e927a88ab2f143e88bca8573447c192845506361d5c46682b90f7e1c843d942bf92f2447c192831b08aa0afc8dc85f6890301cc5af42ef8cd22cc41778b4a88f34a7c35393830cd22d1c596847b177111ae61993a517f1119e5af87d716c50b8e27e8aa283930b8c172831d0392142a232c93716da22b459b44598a062e2a030c48700c10246048900888af4a1c588444196962ef423d8b30864314dc220430b86e20dac6ac42c185820c2a114c34704510c2e2c8830a83f70c840fd44558ea2266a0f4c27f03d109d607c8274884b10944a9428f8a261a62017c02f051d114e1458289022d108e1368b7488430274660431984da0c6449b41a58b021ddc42781a50f5d100e879917309824562045c1bd0115088e111937e87e30d9c6374327894610b2139c5dd04e60be443485e105620c9c82743b788ae2f521b2cb0b09fa2c3219bc42317150b6e3ee8b7f163e2b9433b8b8085570dac1b88b66821f0d2c985931e80e716a4087818f04fe096c039429b8b121c4a10cc4d504310a1614d897084470014155410f821e09fc0398285269a05fc11142858b52096c0c8421b92c2086a111c961036e480c10dcbe90fb62e3a0e3c8690e521c6c36583270562177482741af87aa456a0d0c5411f3504fe0d79386821f09fc039810f2406140c12f8b8a826343a4262914e821f09fc039825b0509042e245814b0af60864203813081ab1074450407383d20b2c00e810f00e6099c06a85a9271e0882039c10f04ce0074165810f03d216a406a938f0cd212ec03981390606062409f872b02160abc0f0869f039e35e406988ab0902071c820413f8976086c67e919d119e162409f85631af216b209fcbc905b604fa06ac0d5162624cc4a588c726e2088c25d8d230b1233f449c854481ab099c06a413f8abe208206ac5a90312250c46380d5034204fa06acd79162612ec69185a90a4a04e406a811f1042157c5b743338baa17443b942db88de2f8206ac0d30182410a039c3510f3e01cc06a41a187021e7c1a8858103f643fc0d082db0e910a1643d8b8a836f100c0db420f993a1f7463b41e982de083c0f4810f059600741cc9371174e0ccc586420f82de0b2c00e810f03d2083c142833382462ca2142c01d0596043c0f4820f07322e9c1db8cd7179e4e946ef420f86a2324400d839917de05bc61e8285036a4e8c63e41e9841e07a2177cbe1274a2ef2107c10f0596099c10788e105de264425b93a501d62f8a177c037041e0edc499420f806e168c17783ef11c20dd42c7892521f2083c06081f118610c3e827816883d3043c00e81e9061e1f341f78b16861f00dc1db8b1483d30074589415d85f234fa06ac3330212057406a854f03d10b2e59a801d1692043c57e82cb05c3099c5a342cb8fae1f445a58b4d17ee36ec1f789570a7e2d0422a8b43166e4e9c2438371023e354a087c01d1e8101ce442810e803b01cc59a801d00e61edc039801d16922d1c3eb845316950a6e8ed9138803b099c039801d167109d6384827c847311a42104073847201cc00e826116a108e600e807304722c6c57086f516ad08e60bf8b50842f11bc11c415f96ca1f445af409795e61f5c57b4073812e057c130817f00e62eec59786f515e906ce1b7821683430cdc332853280e70984039410d81c22f82039c5a7274e02e403991ed02fe043413385a90342226c14d8baa83432cc457b86f5177904362d483ef0b4e4e9c05c838d00e647b4353873f02120c0c0bf83510f3e052c133805f0cca198c19c8275021a309c2d483650b1206cc08c8edf017606841b78d79043616b44678853252e2cb444d8b30834316a40d082cb0dea06d448686e31ac90b2e65f889b197906ce61385a906ca16246bc821b036616b210dc5a909fa41a444d8bc48367233c46888b5101a06cc10d8c1d22723332086c72b11920434978929105c1086e22f80c50995057e00e815f1715085e0f8858b018a117c94b83f110b214ac451871482bf025c00e815f08a606de5c687d71711057e2d493830322019c1ac86830e5219242e985d1270617a42d3830525c206c435088bb0f520aac0af81ed0a464e2c19783a120ae3b7a0d0cc0f0fae2dd204bc097034205fc57c87d104ce2bca0d0c01d012e2b945c78961269a2e2a04bc01d042e086c04b88c7006e162c2b281410dea117c0d084590f2e06dc33c91ed16462ca4593866b013e101480241b78d6a03145d68bd1178e10140db82cb090e1fcc18744598dea2e3c1308b3284371bd422c87cd043608842328b8c88b31bd410d8221166609945c7421b86b61a741db93551251085e00e8467012e06845dd867923da19ac0da8b248343231c01b85651aee24cc241872523da0c0c33581b5042e16343e88bab179e2cb422c81a0842f00dc2b28bb117aa2ccc2c484570343086c2d682af11a203ec4069324812f00dc1cc85891296088401b856508d61e5c1bb87cd12c22ebc1a882650606) (ReplayFast.packedGroup 6 0x385a080cda30f9636aa076ce151c361f4c6d440a58036029205ec7cf1bf5029e1b492ed2561020e00d8082814307c429a409f8c0607b2045c75f269101de3548b8080e7169c0a5879f09d21024085403786d60fc200ec7e3018a0304644401b80ee006c241801d0fba01dc01b8480803b058c00d8037003a01cc05080a7269a3162039c07702c6006c2d4818d014e083a00ec0730142027c03b8163003600dc69b8c5901160072050c077003606da04fc07702c6006c01b85a9031a045c10780ed06b6231c00e80b9189a1b1436383f30546027c3d8866b0142469410d815f11c233d2050c01b1b1901de0398077006e02843ea8b64814300dc00d8b5080ef058c01b807702de02f488c88750a5214fc6328c8709d619f41ad88c7187e31fc8ef8c8f014219ac10d40bd82d600dc0b1807702de0b2c05e870b0cfa05dc46381e918fe0e74647858908d216b409188d1269e212c5f8936520a6040461f40bd806e058c03b816f0036319431f8331082a0afc61d8c5d18be02f462d81ef02a905be0b587db00ee058c01b807318cd05ae00d807702c600dc0398c5882c7059c00d8f4082bf006c66341179aa21f7469c411199061d3c15840bd8ac2157c69d401b80e6099c01b815f006e099c05e816f0d3a08e4470801b0b5205ac6dd829f03ee0e7416580d318ba0a6c23f8c6318be318462d80c5080a219c2438e811d0a16ea05ec267017a00dc0af40bd82de05ac6dd8267006e0fbc088839b042e2c6c5ac8b5b017a2b82088c16b07de05bc6dd801b04ce00dc00e82cb18c6317c61d8c6108de13f405e8bed0066065462e816318ad006e13080370222006c0b7816b02ce16a41cd8188803700dc00d81118222099c01b8b5e82231f445b2401b82de205c894870d006e0b2c67e883110ae099c060837502d636ec1f7801b042e044404983bf01f6045c0ea8cb5127e350a0b7c267006e119a0b5c03716c101de01b9203003900de03b816b090605bc0da81bb046208cc34e817f006e095c11b416f836a08c40bf825b046e05bc01bc55f02d601dc01b929d08ae081c0f5416f834606ec12d8237036a05fc1839053225217ec0b580770d0a05bc3e88b17082207fa0b7cbe316223834855816e836b06ec1aa825b04c205ac03b8221046208cc11b81b50cd61adc450870d006e0b8c0f5423782d601dc3db423382d601dc4d24231834606ec6dd816b00ee1152110c16b00ee2bcc3e88af8837705ac03b8220834705ac03b893282df03041bb834503e21db4135826d16ea08c41bd85d7233505ae03b816b02de06ec12c81a2837705bc0dd807704661424829866b08b244ac01b82850faa2efc5d883b7046d0a1601b8b8116fe421c11bc0a1043508ce0b79002843715848c286130e2905be12f816b82d605bc03b821b0faa06ec283869309d61c34829857d15f20b8c5e5421b82d605bc13381bb0a0e1a4c275870d20a615f457282e31705081e27e882082d701dc10387d502d62d32106c2ed091102f62c480bc840f05ac1338b3882d7099c03b816b03472c7c3ea8b3282d7068c0b5826700ee07c410387d5037644ac2849053053a00dc5d8866b02aa0edc23480a10b1222e47a4420783e20d140d1816b04ce01dc0dd912b0a12414c6bf803716fe19ac8a6908708d2028410641bb84ce01dc10d41a384ce400a0b5c07704ce1162091c81f101a46744688cfd191e16b207bd2f1247502fe28493710321022e14f839b02f60b6a03bc07701160b4a04bce1305b101de0458077036d022e130825b01ee02fc9c1838100ee09fc04b8355011502f627e8284811702e480485a702961e7c965866505b23734045409781ee02e435380bf270605fc03b85a90246226c5bc8b4b012e02f4598412396ea2d1c04b80bd165903de13080bf07de03dc00d816b027206ec6dd839b034611bc183812316022bec57e8b0906ca058a091c27f0066081c08f837101a60a4c81c8e6b207a114c1438123168207c45934207966e2c749d28b6c834702fc07b839b07de04e400d807703462dd20ddc25b037507fe67e80c106ea0bc20ddc5a90376226c03b82ee837705ac05f807701ee0fbc00d8b7507de04e40d1c0d310fe2c4408f8e6b168e068c596416b81ee02fc03b827f02d60e6c019819482d716a403b816b1136096c177416b817e01dc12d84788243038c090816a8367465446941a399fa20b41ba8143084635320cad05306a60fbc1c0879f05fa4a7c3ac823b0c362f5c91e81c903da016e02d81368247050c18c40bf80ee02fc2d4818d12d202fc7a040ed98661f7460a40bf8246169c0bf8077067a1da43a28d77006e2bd46918311017e0a140b78b28817f16244b888d11a9e2f1a05ec36f04da0d1c0a09139013a07c440f88250c2e214c42685390f321e6c94b8233040e02ec05e80bf032a06ec76f81a3023203b2091c26104b6048c58941638d5a06ca091c12302c60cf403b827f02860e941a480331312034c00d813903fe359c6898cd104da0dc449b811f018208dc41641ff965e030c0a18345274a33e41368371126e047c692882d1cd640e40ff87ea8247096c09143a580ee2f7a091cb1302c60cf403b8123165e2eec9d28b488693308c2358c00824737a46718d2b186607c4091912920a6374c1fd85fb0d0a255219ec07712850cde0499368846f39ac6a6407784ce))))) (q (q (q (ReplayFast.packedGroup 6 0x412c15d907a841b0af410642fda6f641aa178d11f06520c6c19285170b4600042ba85c90b720c1400282a8816b477c05a87ae85df055487f839885c706bc28a850f07590b863a88608829b05342ba855b0b4248c2169c6670ab509967d7826527323f8a159d1410791001600287411ec2106c27440c7a0a6031a139c3b90159071e2a4848f267104060e382f9059622ec080827284cb037406d8f72844b06ec17681e8835f10040d780ac84231bf4017408d8296156c046817c817f02fc04141e1899e14bc266419587de2522083d1ad03d903ee1ac8106818f478408940ad818e02b4169819505662b9c5a980fb1742066c5cf929b04c22c8207dc2b315ce0b4c0ab8b950002065407d8b9b26e211dc5cf91cf2536024c5908695173a4be471640fb81f61f2c5cf40fb9b762e72056c1e105a602b41598ae700022e5434e9211164102b60f08b9f015a0acc57382d3172a484459087cb04ca2e6a056c1e1173a0c0c0ca82b315ce0b4c5cf91cf012646bc07d835100022e845ca859f19f6435c3aa92111642084434480ad044907861598ae705a6078407d91af118e2e7a0f0c195173a1cac181851d0f26078415742d3903e46741708b9d05c6059c0ca8b97126e2da448082d285c706540c18b0485c32e741f78195103e46740c182d385a62c1216dc2fd0ebe13cc3c842d39742051c5c942b3818e06140ca40c7818e2df2078c3610a15031e15980f1018d0ace06382b30daa0e3c000869d04d1031e5ce80c705c22e6c57382b3032a2404678838f030e02e4353819105662cec5c98b9f018a4cbc16940c797260acc59d82e1032a167c5cd8191173e06043ca8b05018e0b4e1318b2085670b4c5d081951b9e2e7416d82b285c30b4c5d042db82f60002169c2d30f9e2e7a169c2d30fa62e6a169c19117390b2e2a0910c8583167471f42bf9efe130c7b64231916213820c8c1910d2200020c8d053046200049b882bf0df211dc0c842bf8c82192411889e926aa1c5c18f830e84631e9411886eb0aee441482982bf12ee0b04374878101010b0616089e900010b0628e8521057e3f7439087170f0a15dc37588f50be24b5c8d483ad007610cc33186c2857f1e94118847700010ae682986b70102064209ac6f1119903ce2bc90db03020524480859f0f3e3f74894912b20a61c5c23e841d0856156c1df80f30156125409a82b885672e6c078c7d9173d031e4568833018e050c4ad847b01e22da214ac3b1275a0eba026d2d1009901fe3ca831480cb019403f423796c22f1c3888be48467386c4428d748463020c0da80bf817e0002106c2c5207904ae1068295062d00e601c81ec811f023c19c4097812e0ce2010c12b0b3600820d7c231046606bc11b8fb485470a741d8429f8f12079c3c6429d807e468a11ec1ed047a4c1214dc643129904fe09f91a0850f1a5c4a042858b3a145c503426b9c0a16946fc425797161f645f2423995ca46bc5c6423784660f4c7e64233846206bc1ee83d11f6d06be1f083df035d08c621a8de507c60f648a84229a31e1f7a077c4af01dd088e16788ed0ffd076e7ee85170aee122c0ed4221878a1ff431387fe82d70bfc2f0415985da09b4114856b12e608320a9c74302d5043e182879081f314842398a0681cf09d42ad405f81ce464c0a9402384ce020c12d818315fa008c118826104b603e402f81851a5e0de411093691a29017e12d802301f2017c1188261083206143538221180634543f384610b321fda024d1050d0a01242fd83550a16145c49884bc81f3096c02f823101f2061456f40f9a20a19ac0cd834b013a03e468b9369021332641898c9a81f302741bc9369167d017e011823104c2099c12d8caf033644146588ca70d9e118435481831872222c069805f211e329423991f280bf066c22e8cb08047008c130825b030a2fcc1a787a504621f2c65884190b3e1a9c656810907de32841cc8183194e30e444585ff058232942e48ca28047060c11887cb04c2099c12d81850046017c1868d17180a11848db405f8ae6034c33787a508320e0476d859f089e017c02e918f09160e6457e859f0cde03e45fe8c01018604245fd82b3023e411a07cc34d0cde02742b88159021e207c189919d26d224dc689810919e5008e12d82310f961e940c282330832099c1c08edb00be198c3378261089e01742cf834d01f2311c6248beb18a2027494d8023060e0fbc48c8825188a1c34388884d0aea31041a8832f044503e612d82310f961e940c282330832099c1c08edb00be098422781bd0b3e034c07c8bfd1a264a6c08483ef103e33cc2de839881f31064332866f00ba167c1c0879f08c2030c84685b5072a463c19c80f9092a447c8db8c008467346c1868d17180a15a4479423184b60b82110cc03013a32ba10dc37501820bc49584217813a16fa107c78f086e19341a1420787fe483a00dc01b114d07fe00d8b0e83ef006c59541ef80362d120f5c01b170d07a600d8b5c83ab006c5e641bb80362dca0dbc01b17b906d600d8bda8347006c5ec419580362e620c6c01b08e1062600d8bb682df05bc60a4177825646f20b7cc370f9e30d20b5c5910f7a247c49087f10fe60c8426341638f421e8c0b44001803600020afc01b0b92000208bc11702470e2c76d4117928e443a085c4291eb904063a983f881db03b408087d90f9e) (ReplayFast.packedGroup 6 0x2c5c2d080010132279c5f3409980020204134869d0102110a011c09900462f8a04cc1b700622c5c2d08081171e02145f4879503022be40a080a302fa0e141c48b7b169a098c599929b233202644ad40a3836e0004051801901fa04649ac8001036e00c458b80a308ee060457c808517d2168491c84fb034e2f2c00c8bd5090e03f45df80ad0b2209cc264907d116e03144068b4d2536096459940a3810a028a07ec085036e00040188b170b42279c05140e78cfa026a011c081171e06dc3ec8be900462f9a04cc0c5177d00c60188b3301022e3c000869d17d21f641318be2808b000434e82f4806302045c7803117d201143ec8be2808b00c45f4879501022e3c19f814302ce06dc0008477008a09745a681f10182026c2d286510a3a2f544c080a704360bac15b86a71ffe1e445bd86f90eba0ac2022c04504ba2d32022c081000206dc0188be9171e2f2c5f3801902aa19442b48477067e050c0f880c10436029c958807f0d4e0bac4168b7b0df2212c489866b06d208243d580990089028e040809a8063059c0db808517c600c45f3408583222f9a040c001177e09845998081162e028c5f49371010a2f8a051cbbf01ce020458b8599169a098459981b7030a2be42b880a32259039e1308b33177e097c5f18081162e02160db818515f20d2c23080c3013a17049b48c9917d20c4c40480fd220902060c181b680a31f3c5de4023800200c42d080f903021a74009884f053e008c08b838902fa0d5404080510a2e14742db81130be2484c1d98003007604ec17f81c3034a0454132900d106a3fc41888f7680a300c401185a1071205f400080f90b0216e4028935909c6496a040d21b163d01460008581006216842dc80230d3a004c4278117071205f407c818102960a7c3ce85f1084e496c214841b01020f0406382bd24fe1c341d98133006a021408d811501ce01441a1833d03ae3dea073c0e71fdd046e08a80e71fe501461a1833d00a204547b74051822a3dec7b58f7f1ed23dc43c180511ee60a248724115811602740e640f598d638b2073c55d0fa60a0c5b2408b813a2b92042cb1b163e2b745938d03163901c62d0814b0b02064405c900910c64b2c76f82bd231d00c6000869d002606444278031022e09a2018c01313be00c201ccb5100e22d9a018c013000200c4918928f010a055414f80230072039c6998115030e14649c482ab066d021614f828503b6061c08a836120a610ac9c44039a51e0a7c17f81c3070600cc08d81770116076c0428cef063a4e240c3403385be0b9418e875d0a1500c6000801304f2008c000884f0bb617640e2803105ae05ac14f80010d3a004c0c380332252008c0e2864700721d6c3bc815503da039c037859108c21464155930e8073004c0c3829f00021a7401990532256008c01881c50c8e18c401c879103ca15fc23983c302aa04e421880e708c2372c41a84c321d61b6c87740e7977e2e045ab8b09019a2db201cd1290a421e1401c4031838a191c2ed80130002213c34e829f0f3a092c12086250c4e039c290851700b6061c0a4912906c200cc3c2833903da09f4018801700f1016e0e286470bb2176c32d82ff0bc203d441f805b0e1d039e009829f00021e4417f81e5035e16043ce81870b6205241b0905306721074073427993be142a011c0010d3a004c0c882688027000434e829f0322004c6dd818303360c1c024825b0c8e1b3c0c2802304f22f8c5968b1101d62ee213cc0d30526104484e86e5211e00042398113206e09e414182810b6e2ca4593835121310a0e5e580ff15f10a060f883450f2e0a043558e8d206e2014141907684f32c6c57f92bd16c9072e2ed85e10eba072c19682790f220b9430e90cd04a50f7621c843b20ed0f6e342808087b311d4000409b81362e2a1eac3d5211104c62018131098612fc87043d7815e00021ead07d098241021e9d0191eee0c9480d43d187a20f4c845832921010f4e18c833d20f90f46844907f065e42521e7c343064a42021dcc0a90d761fea165c59d09d108b6165822c86b746fc1ad43b78c1e0b1437e874b1216141402943a5801a0eca1cecfd522ee0cc48b2416d8b320d44243811f04e605b46e0439b84e640fa138c11f04e22de459b8acf1639021e98b808708650e56056890c8703036c06f8f8286ef14844ea437584e602b483e43698cd61bcc2f292c9122d0d96209920886b70f3c31c4359879e18f20c6c3cf031902b622d80ac86ab11b4056435387be02b21a8c4ff01590d261ed80ac86870f64056433d87ae02b2198c3d501590cbe1e980ac86530f44056432587c602b2190c3e101590c661ee80ac809b183c0264021870a0082045c38301150886079822083b744ac0ed42bd89ca249a103c5f9040d07ee19481fa845708ac052429f9fba0292114c1630e3906666f887cf1bdd06562fc842e826b05540cd839881e71d5c15e81950a2e17cc8908229026a01ec2e48199037a065c079873b053d0c562208b14826b0c540ca85a30a2e08a42bc81350b710c560ca831502be02b218ac1950b46145c11485790b720f3c23e43118512241a114c5e907de061a0ccc195223e0ca489085f30b461d5c0cc8573054a122c0cb8228861f1124298844485fb064404142bd857a0292178d2db091613ba15ec75705e2057c28b830520661e32106c2fd041a)) (q (ReplayFast.packedGroup 6 0x60c041406380162f7a030c59f0f3e15d40a580b9201244042ad84d50e0a37342518494808b000434e802304c20a4201bc41b096900c612b8bde804f1c149a5400b8046002c013803104aa00dc0c28031022e00042e48dcf02f603cc4808135074e018403187d916ea2c445dc80451789018e5bc8b15177a01145e4406196ce2c0c5c08b83008b030c0b64037830e00c408b80370a3a0c1c4bf403781e6000401b8135089a1724480804506a22c2c5938bb316de2bb42ca811f018602740904045871e03cc00081350062048c39f81170c9a05ec480804500c20c0c9a140458b6e00de01881230e7e00046e7817b0b3e24042ba80f321b638b427d804504b600da030c06500c623145858b1500c22bfa031c371023e018a032cae316de2de40308b4e80c74a8c9ca882d164e2bb49568bc8806f00dc5c28b67160618ec5c140378fb200da022cb7516222f3c31d8bc4806f2de458a803717a618d45e44031800200c434e80f3026a240409c85c901a60a4c1108045030a018c81f8273177a2e043ec82631771018e000806316062c5458480ad04e641f43ec84771621018e000811f16ce2db45bc87d9015a09cc5ba847720f90116018804384c2061a018c0f3026a240409c80010b9200c40cd81850832099c02180d305260884227804504e240fc8238273177219bc5de404596222c54584866f04e6420a021c0f3026a240458e8afb023e2c640608139000217240698b2504420e6a018c0f3026a167c00085c9120200c458e8b1915f62c7c060801f16360a7c59887d9165a069c593816d164900c607981350b3e00042e4890100622bf459c8b37003e2cd414f8b4b0fb22d1c0d38b41052605b459f403184d203cc09a80010b9211dc23180d3052600c4353821b06ea2c22018c20b08ee04443ff40278016008c07981ff03aa009c0fb803103de0bf40da834d007a07ac05280a704364dcc112403d84ce020a018c25b01e607540ff81eb014a07a400f81bb2062020a013c00b04c2063a005c02300160954018400b80c6020c00080310d3a169c1c6814b01e61e7c2ba89010b9202e40c08edb0d4e04d439f874f0eaa060c34480271dbe046403192cb032e463c2428045057a113424b81c70086002c0f9872b0e7e06b434d809300ca00f43ec8ae5167203845c0403d977a2d2c062803c80cb2bcc5dc810d168d002e0058b8d16f20c5c5b1400b80ca01c418b8b3900162e02038cb6d00162cda032cb57166a002e062800a80c7098c01840278062098c07980b90002172447681731202019c02c80d71b9a02ec1c68edb00621d3c0c1873f026a1a9c0c085750d3a169c0a592cb032e463c242804521ce113424b803d00c6002e2c88273061e227444f88a523d2203442e87f11102203c42d88f709a2131c0058af316ea2d1c5c4834106ce1a3a005c7d9128a2b945b38b3904720d3c8e780e5023a08d40138095064a002c3b582bb0dce205441b87a7020606a40ec403d971a2de457b8bbd16960d9c1a0859104e60c3c44f88a50fe2220442d868f09a100c6000803103ee00f40bd806500e100f601881f700022cc401e8b2d03061f6458f4065871a3b6c05c85750b4e052c079817b0322218c9658dcd21ce463a018c38d01e6000401885c901723b6c040806509523b7a040c081071a00c476d874f01e6000409a80b90b9215d42d3814b0f3e021423b84270852106c2ad81830302025c04385f90d7a09a204bc38d1db61d3c2e480f310c6213c0df408795ee2f845de809d04e640543709016810b00c4000857521b613ec2d38e2d030202041c68edb0e9e1cfc0798135017217240a586730002213c5e48af7090e48445de881f0b2209cc66d4081806200041c68edb017217242ba85a70f3e1e9401e8081022e193404290db030238b40c18993075618148d68c751dbe437c55c8363047a0b62042c0310172000404081170f4a00f41c68edb0aea169c0a5879f074e106c2ad82bd03062a9a040c0010f4a00f40c1826880c72e043ec8bb8808b38b40df403d871a3b6c3aa874f0172172448085750b4e1e7c6e78477030648e434186bb056206040338087132618bc3bb803d027e06c4083403d82960d8c04b40318002029417e81e9036a0d143ca8083270602e434192030376062435381ef06de09b422383a10159008e5f38045004602ec0db8031162e1684000806317d2060407c869d15f20bfc0428b33121a15ac5e5851d007a0f04391878d0eba0a1a031c06316ca2f9c0db8031162e16840408b8f00021f645f180192472069c0c08bd509f62f2c0308af880c72f9c0188b17008a0e1401181b70b4202045c780010aea0a7c17c8be900c61f645f18477247205cc96f904d0bca1dec37c8e7504a206e2042c0ad177d011604c8be3008a02145f4404581fa2be404c8be3004600c458b8045177e020405d81b70b4200043d2857104b22ccc04d8377072902660188b17036e05c40408b8f05ea02045c7834116f60d9c04c83910e720a7c5f3409980462efc23080bb000221f440580e3013a1a74599404596f6008c05d8081171e2d3404c80a317c60d5407e8af9022a2ccc0408045171d04560a0809d121a038c29687f512b503f60188b17030206da051c031162e06dc0b8808517d21e545a68b7b004602ec0408b8f0282098c599929b2332256a04cc1b70062) (q (ReplayFast.packedGroup 6 0x136c00384d3035206dc25d8e3d00ba4d2c7be92dd005a3eb40298841245206ac13f83b71fb64bfc159406b80d63eb408c82971f8a06c447e8f8b05320b3c4768fa3000e3f64162822f087a359c04c8d12808f035c41c402986420c94014916f008e12e447e8429212e03648124047864a0c84014916f1e8601740db8047034a122c2ad841b0126087a023ca4925ba44f40859025036e12ec7a1805d02d6106c2ad86b909c6001c87a82c500a6210c95491b101b2430c84b803f023e4a9a014c32102320a7425d81b509b613747b0800721da000c01492dd008e17b489d82c500a621044219229255206ac8d8812704fe430407488c0853b0464035913b052e06c447e8299059e23b484690ed000e45ec11782c5169202645bb4297878e0f142e883a4818303047c941998332363208ec11d1f7e0c848ac4295852a45e41928fca852b0c641a98fd685231c5c15c420f86920cbc7c9412581360bfc09287cf162a083c5e9412596062e140928b66841f04945bc40bd817a083a091c123239106f63ce84a70f5d03b607e80ec824707e409181bc850f0a140ac84b8850b00241d688bf075e174463c81ae850710ec00d4281836e061213ec1b709ca25f4157883b247e053e0b5814f238109e60db816b030909c684583251f0d09ae7f4909101be3e3212fd16306863f4a041c1b7094d0206041808081cb0394040405b80b6020212cd1e30101095e1bb8080845b08b4040401380260202128c3b90101092e4f3808084830f6c040423d85960202030c061010104060808080829b053404040198032020211ccf5b010102a60548080846b2754040422b85c6020209ac1350101089614e808084470a5404042218546020210bc2c10101083e13580808417088c04042099c5a02020edc1db01010806142808080930124040415f82be02020ffca070101048e091808083fb188c04041f98ffe02020fbc463010107ce4d0808083e31dc404041efa1b602020f5c37d010107a64b5808083c33b6c04041d9a21e02020eacdcf010101ee03d8080839b143404041cb99f602020e4c2a50101071e1538080838b48e404041c3a4ce02020ddd105010106e69398080836f167404041b58a1e02020d8c51d010106b628d80808353145c04041a78a2a02020d2c5730101068e29080808337167c04041978b4202020c1c1830101063e23b8080831311cc04041858b7202020c0c5b5010105fe2d9808082ef16c404041718af202020b6c577010105ae2ba80808147020400086d50062028c34b86850152008a0b3c5af010100c6148800b006105662d280808293020436a80a305221f4c28b851d053e2e145c0855d26d6044c13990bc828f002c07e413f864e3e72090c2b50101047e2e883b2823b0cbc1a48fca82370e7c00041198b6e020208bc185010104563af8e3a8223102c252410d84020a5a05fc185017d041e75d934681fb041c2fc838b239603f43e041078bf21f22081c38d0455020e47a8191232102060418267010103f630e81970cad023e04782d281f31e7c2d3855a81eb06040bf8081817e07ac0da80810f9e008a075c41b007e12d485040e58aea206a071c7a717c9016e02d801e81c31ae43fe40d7885e12d4049c5d1012600541e440cd8f4e334a060cf97065e3e42053cfcf06624572052c67d07ea4d544f48691111a0fa2051c7d3171502663fe88ed26b20ba204bd15d093242ea04ac095012e0cf41a48fce812f3ee4192915c812b3f448c0834322c1023e047855a8127174c1d3840a81170d943e240878ebe230a042c22921e21e2a038c08b163d018e3dc800b17c9010e3dc800b162500f61338043007a002c5dd403d807a010c00f80138f962eec0098bbc80b71a9c20c83e4808700f40c1801f030a0214031804308c22cc4009819b00b6008a031c1fd007a060c042801f030a01c4230859100c611840c2819b08322bdc58a86a7013a2422042c01f030a1f2c0058af51626010c2b880c308c2243459740818f72002c0d14071830a04d41cc80230026060c230805a80c7008c038801300c501c6230818500b5018e00f87cb15ee2cc458a809d06f2152a02dcb1315ea2cbc061821680672bdc5e48b31162a15ac9b1401f80c6020c00f85a100e22e24000879706da00cc5ba82910d3a2f7c596829f03022d7c579815901ea2f12019c01f070a020c2d0807100020a440c08bdf15e603e44278033179e016c1ed85d701063d6c18e82ff0f16075c8d5405b853e2d7c3868723178a0d44551403385fe0e14099875f0391007e03880830002007c019805b17be145c3af818705fe0d841af879080b7018c038829080672ee4588806300e22dd45ef829100c601c45c4836b00021a7414f8b2d16be0bb46108146803f018c5e78bb917be007c1398bcf162201c45c480010522213c34e829f165a2d7c0668b7500661cfc3dd847b168e0e0c0e1805b06fe46aa019c07105222e2414f8b5f019a2dd417f8001109e16641b58d09168e0e0c0e18033023236d441788330fe2248c26881e10f7a121c27d86a7178a07e439185d7041d007e5ef80711772020c2908291053e2d7c000869d165a213c5e78b1100e22e240c3801f20a60d840758b750d0a142c5a3838305fe072a038c06301060614579807116222ee40218147165a20b404e880d239e2f840098bde80e3) (ReplayFast.packedGroup 6 0xf402e8191001e06c427d830505fe049407a806480ef065c0be405d801e0bfc0d4803d0016055400f81a309f600b45c08b6704e602b4354837302a5003e0008077001e04640d8805d242617442e985fd04ba1be404986d280bb01dc007817f02ce046408e81a303623d840d4800b0f7207b402e80950df1017603b800f02fe059c08e81a3035206c47ce805d0bfa00fc04285db1c3e06fc191842c810b1a0404282b0812b091c31486d319c2174c30a4077836201dc909884f0352026203bc1a900ee0a7c04c4077834606c40d48077022615fc04c4077834603b40d481b100ee02642bf818680ef04640d180fd001e02540d880ed01ea1574016c00b0fa6007a007c167034606c407681a90f024284007800d023e03d4328802d01a20e240be824d0016007c3e9807702910346068817d0636070404c402d8ca2047c0b981a9034606c4850813b0c5e03d42fc877b02fe059c08e80ed0016007c323802d0d9e08540a4402d836225ec0c5802d231d047e0d181b1214200ec2e280ed023e154420382a1063a0b4208fc119034606c4850803b02fe10cc2e285f902ce03b40d481870afe1ac48ff81bf0ca222f208ec0ed249903f60d481b103460a5a076c1a9007903ae0bf855a81d33e547cb833d1f2103060db81a70309029e0f0809a812f02b40cc40958182025485c8331217d0256060820f064242da049c7b90015020e08e91791fae0cc48b3405d883e367a025c19b011500960b685f480271e7c3fd855b231e1fbc1d080a8800f020c003802500960174850803b06620252003c04b004a004c02e800902d6428401d8433080e00fc7b0808322a6000c80e90c101b242340eb928f05f644ec0b98227077643b4420867b2452001c741861f033e45f202ec01301060174198834322de06c40d281b505de09cc5dd405d804a004c025808322a60d4c0538f2900ba059c049809581be405a049c03b222623748504083800205ac012801300963ee47e28329014e17141aa8083035206c43c387810ef60bbc7b090a11f620abc7ed8007098a3ea401d828b1f4606842198b5f0276101c320893a810700040128fb900263f1419480a70096020c15c825925fe12b439e91411efa03948f580db09e23e2a041c0131f8a0004012804b1f720ca40538e3d00ba020c01d90a10946059c9a5408380263f140568001004a012c7dc8329014e3df497c80db1f16020c85081b5007a03b40cc86ef02f24822041d28f05f6060c12681d90331012e009802500963ee47e2832f1fa1012e025832106624582025d1750692454a009c0250026046404a4013802601740c081770002063c02580fd03760412025c5f9031e106c95080ed0bb606f405a40138232020c3ba82b90bf2187c0b1877d00ba05dc02580132296460c861828d0002002c070818f007a007c00287cb055e2d8a009c05d0bf20464041861f02c605dc0258013004a1dd415c877d068642ec8a29169051a025c04980e18002063c018409382ee060401e800526820abc5ac40838026009404181770002060482890251e864574003805d0836156c07081c9091e0bbc26290f5219a024a070c18120a24094850800f01d20bbc07084f481d342840079051204a457400384c521ea038682a809381b2425a041c083012640cc0f1878c8127004c1a180250106001c04981d1226a1d0420d81e321763ca402e914511ae03a48b44083804a004c1a19111000e024c794805d0ca20384889841b0106125c85d80eb042245a2075cf2900ba03a60bb84a681c30ea423e409386863d848509111007e42ec04991690f064514144890703ae44d2049d0bb012e0842009c0250232004c0f380948027009408c809501263f640bb8001031e007c07086a90fa6004c5c040e1828e008a049c02502320254376847d00ba38f40128119012a05dc0258f990302433c376841b012613a40de8099807a00c2049cfb1004a02547dc8f611f520a2400f800b0f721f4c36782f3044e219436883bb03ae3eb2041c177009703ac0ca402d89ae0af4091402982d60002012c0010052012c016808325ba44fc02e809305320b3c87b8007058a014c420884324524aa404c84bb036e134c0da91b126963d84862902922460f2c01285e70ba206ac1e4827f01550266049811922ea23f406e909a81274b7489f816b00ba46041a9917508360264003809326b20bbc26190f68127186402e84bb036e156c27190f7058a014c42192a9115246c41de90c52066461a041c0010052012c02e936b243a0034850823d08360562035c1a9036e0b84203864d02d1011e25c81b7008e088c007800d079223642e883ad094e0882025cf4b0bf2012a016c0291fa217e4310802d18f20ec2016c16b0bf238f402e936b243a06dc00683b3036a08f420d8184805301740148e3d005a3f3c18c8fc500d63f6c8198f99010605ac20d809925ba001c7d68093097606dc2ad84e310d63e8a041c60102b60ec4007800d09722364041406b805a3f3c18c8fc51c7a0174035800701af139c04c862b0ffa011c1e4800d044502660b5841b01c101ae0168fcf06323f1471e805d0dfa01ac0b5841b25ba3eb404984bb036e156c27183b71f45024e177935909863e8a035ce3d00ba1d047d48a49092e00bc7cc84b9036e011a016c06b036a292403581b51ec23ea42f684dd1f46)))) (q (q (ReplayFast.packedGroup 6 0x302009c0130dd607e40cd87fb04c6010c00d802103d20064833818700a607540174053a252450436f404f887a41b2026c439087e41ba021c44b0025006e00d80130032010c09e80f5004219ac0ea8063165e2bd45c5933f1691006e0cd80130032010c80480b90d7e1aec00d81a7071a052c34a83570bc6022c38281f5004d010e00d81a70042004c0cd81d50032000434686950d220944017c13500860a4c2328143233a21dc017804b965e2ddc5a4807f17c900be1558b2f244a2e2a010c001007a069c03d40138ca60f6437c81d500261a9c00c804304c60152009c3d90036069c37c86bf0d4e066c0f481d50032052c07a9009071a00840be801301761dbc37f82b904c6018c5978af516ee2d241b7932e8043098c01040278296066c3cf840b01d500861ec81d520124c140cd81e9057a1be400d81a7012203d40a586bb003205fc07c8021002a01d475d812f081601346b1840d00950086000900900360e341ec81d5260a1be40d3809101ea00bc01386bf0d76006420680e5014a0e4c1d1802107fa03bc025c04b005e0f6400c86d5009e014c06c8fc901c63f12029d01f20363ddc7f888472025013e06d80dd1ef63dc47ba804f0505012e1ec826703aa03d437c86a70032018c57a8b2f16ee2e2c5a48367265d00be1ec86f9033607a43cf802f0096396c97880b7201239d41d18edf01620af40a7404b87b2099c0ea802f0df249d4013801b034e1afc35d86a7033607a400c817120a603d4069935302c2012c39a85d5015204e4029827719be0aa40e78417041a04d40218b3704362c72029c0d30e6e1fb420b823720f1012e0ea80d30d7e066c3cf86d50fca378c971855b026e439c24a81c321e21c2490082ad0fda105c83a907320be40f483c907b0bde014a017c3d704ce061c1ec8213043a006c0d386f90d7e1aec0cd879f0032052c804838d25ea012c38382d902d239d41d080b2804f0f6437c86bf0d76066c3cf802f00da052c07a900904c602dc013873480db0f6437c81d5005e099c35380190002010c0c380af00ab2eec597847b1691004e1c381a7033605f40bf8dcd21ce004a017c3d90036099c37c86bb03aa00640e981e5005e03d4069800101ea05c40d380e507ce0e840548309027201b407d402f87b2098c17582670df21aec35381d50032013401783a10152018c02a80831715015602a8c01018a308a041cb2f12062dda02acadd182a1284600404d87b2099c37c86bf0d760ae40c3819f201100be1ec82630036069c13386f90d7e1aec0cd81e903aa1e7c017838703860bdc16683630476439c0c3814b02fe023a017c1a704ce066c0f4801902fe061c7a9900925ee08a426c83b4803701ec000401982be099c08d801b0c9e003c1ec801905fe07f43c881150eba00bc0cb81c5059100be0c8864f05fe003c3c8875d03fa0f64017826304ba179437c86a700161f3c18a402f8c9e003c1ec8e7701820b2200cc01b0c9e064400783d9003200041d0802f05fe090a017c00f02e206142d580f505f204043c888990e7e002c58f8b8101422ce200cc0010032092c014c03d032e061a00dc25d0c9e064400783d900520734300801b009a00640ac802f0e76098c67090630df100be007810e80370f640078029039a18040178217003500be06982fb005d013609d8139005f06e40cb81848037006c1d180008037003c1ec8029039a18040dc8185032e06441cc864f003607940d784f70daa099c0ee8305009a0d6401788eb00060e049608001073e1cec2ed8ce1079a1be40558d9d1fd640047fc8e7301a10136026805509863f348b680dd21290156041909e809b3e8482280dd21d500be0c88399001e193c1ec801b005207940d784f7039a180436a85ed06b223944738873000210341cf873b0bb61bec67083cd0df202ac6ce802f012a130c00582930406067435a9048805f064c00783d90daa372c0c6800b0526114484c4029805200ae00c80008053193c00783d9066600a40cb81c50412191411883b480534b9c1ec864f0df2099c00783330322006c3bc813901a6020c0f281af11621dcc1e685df0df6005400b814504d600a41cf830503ba492401590892082000c0679034805700ac01783811fc100be01784991f12037c7f2402b9f02037c7ef402984c61a9200dc64f0322003c1ec86d50f223ffc01480c1030a0e6409492e70c5a065c458862b04ce1be409c80d303be00ac13184ab081a020c1ea811d023e006c84090610bda013200dc0550982232c00d9094823f41c4260906c823b40fc82490450f5a40ea08cc343064a0f3c06c901482270f4c41a8dcb04e2130c06c8f9e81fb05ac21940ed873a03b41a4832f1f9103b67de832122ad034615f8f78812b025441a80db01be3e3a04ad00f1efe40b47fb900b204e183c73985ed06b5024e18d81e0810b003c0ff405d801e00d489883eb00ba08b401e405d80020fac007803500ba07140cb88010ca20f4412e82928107007418687cf1131017602e806586aa007a02ec035001e44c4116800f02aa04c402e862500c901760078155000205ac0f7803500ca471c903805d07650196007806522aa45c426090ee80cb007c00586a9005a2e0202ec3c10061014e305863724a2014a007c1a3001e1e1c08c805d03ca06443bf81a9001603f404187bb07321d0c00587b90352) (ReplayFast.packedGroup 6 0x1b4c67085d100ba026a032c62700aa1b4a02ec16d01690136036804c80b7003c03d402d809200b202ac1a71031013e0b68904809705b419a402b8032004c4428251005601d41d38000809300640274045895a01d2020c00f0f1900be0078790803b006408b80010116142404d8019000201b4045850901ea075414980d3005200744428263015a3a04017804b162633745bb402f8032000413181d50116045c07a8b8b16262cbc1638b48803b00a4056801902e201b40c280190002142404581170136024c00780f500da07540fb80d3082e41f200dc019001e006c05880048037006400d802f034a08240c1806d04b6034c00e807f01e6122c3678001003e0a4c1f2841b1d1d007600c800f016200f400c802f00821c9c104806d08fa096c0c180d31b760694079848b03d624c4367801d080e016c7474041803200bc104806d08fa096c0d2800f0f1a1e4c4bf861f007a03cc245828f044a01ac36783f711dd00ce00c800f0aa601040b1402f8032003c08b803d0002012400580f3046a07140c18065003e0114019401b8032003c01e875f0f221e343268001009208d404382db05e21c0439d4019836e00f40178019032e066c000801b030d00be00c819b049d00660bb800f0a7e00bc00c8651000a017402a402f805e066c0118197003e14641bc800f030e06dc04481af005a01bc0418b808113000432380f1013100be0cb800f030e00040db8089013200bc1b087910c56142a044c1b726d901ee002879280eb003c2934053838a014a034d35911fa01da02ac791011a06ba01cc06d0df100de2e8861d0c4e08aa017c2ff005e080401e802f010a065c14f8201000a00641758155001600b401c8b02805f001400c8099000a023c0004005801e079c017800500ba06ba002c1e500da00dc002802f03ce002c00f87b9042a3bcc12f833d064a3eea01bc397001e00bc0f38005006e01ec21380e1053e414c34e817b05720f0481985f1018100de036847d005e079c213816b00da0914126823f209e015401b8601057200c201bc00f01560ecc9478197006e00840704037801e01d2002c1e5006e00bc0f3806901120e5c00780af015606040bb8187071201dc03d84270836156c07083c100420af40024089822e01ec213905301c101a601781e703ca00dc0368089022e0c1417f847d001e02bc055841b00d2092411f833906c20382044c02f03ce079401b830505fe01ec2138089063e0c14183802f03ce091412a824d06c6413c42782910572103c0b44089801e02ac057807b0836170c034c00f04ea05343818d290f1101561e080e0806f01b401781e7001e079405580af00f601540bb839704d2061c18280370d610156036818300f60284134402f860e0154036802f03ce003c1e283c70ffa1744006878907661c8c0184055801e079c02a802f00d202a49ac88ed11fa1ff4044843101a2019408940d1801e00a405681128113003c37c801f00ca4a0c36b829509860c948754069801e079c0298055a20e00be1f5800f005e079c029800f005e09e2021c5570ab215449a592e300760222017c06d08fa0bfc0db804301ea00bc245806903d620f4214841b00a901a6017830700da11f492686070f46035a017c043060e01b40178779225200c2017c00f03ce06dc021802f060a0c1c079878901b240cc036847d02d601a4215816123be00c2034c06d08fa05ac96e8165077e0c6c18f873b0ba2471c953825280870fac0368307030e0bfc0f38043091a01a427188fb02ea209c1e485d101a2076c01840d1860e06dc036847d02d6003c92692dd005e0c1406c873b04a61e7418f80d50ab5010e00781e700da11f40db8307030e034409680d901920034413804300da109c2148007003e00b436c86e100e240aa06cc06d060e09a4021c06d08fa0c1c02140d180da11f40b58307249a294c20d86b9030e0cac884404f801e0142019c7cb00662ef2024c04900010136014804f228601348a4404f87ba013c8a340cf801e445a063d21d26d600340ac90a0816700d48d640b1846a000201bc037084900863ce892b126a0ae420d80b2800b06bc0c081c9024224ac24880050f22008415c86010169008600281af0f2201b407081cb0209001600281af072e0382002c1af039224ac003810b015605dc00284f5030201b40dd80c70afe24d412c80210d3a061c0b980c10162408c7e680d9212903060d7892b000e042c0608119035e24ac003810b00da3e9c7bd80e9040a157490d801e818306bc03680b0816743c4300855b094e06fa058c6e1003d02be79f8e3506923c7a055c0af01560cf41a48e32815f3cf471b83431e4102ae78e83251c5502a601e815481431a740704095801e093a049c001012609cc014408f8312023a049c15526e20e62048c6910135023e0b580c0811b1ff416782808117003c0e2408786f605740eb8086810711849be401d861a00743e5887e804f02340134051838a0002015c06d030a07140d2828480532eec028815100560064007806d01060a1401481c481072eec0288151005601b4014820880a32eec0418191001601445c04083822e2baa03fc183027101ee036847c80eb366c4a8816880db063c000405582e247fa029c287035d010e34e8030805f176c8d982e0804305b404991de8037142404d401380420f6402180131cee)) (q (ReplayFast.packedGroup 5 0xe00180130092099c12e80010136006400181e90ca6004c02489e90cfa0fb400b4007870a01da001c267000600740c340038032099c001924d001201d40068007078a082c1e388ed00d2176400a803906360cac0088691022208e2008c2670075001e00c800304ce0024049825d009201b40678045000e07940ef8059016600d4157913102fa0c6c1c282390fda025c8a140078006099c04980f500da001c40e844b005600ec80986910101001e001826700120034022806d01da001c15c87a700c600ea006c0190006099c004807502fe493432586430de6032c0b180010946156c203807d0075000e00c80f504c6000c05b92f101ee0714036815904ce493412e931b0086367401b8038800701b40ac80028013006402840038032000c0048067097600a407a8267249a0974006806d018e0714269805500ca004401c80ad1caa10b2004c267249a09740368047050e00246cf87a300ca00e2001c00104ba099c024806d00061bbc0f380cb02b2428417d82c3009a039c3f64003805212ec07a8267001a01240368027036a3d8405680032036404c1a48f77020e015c0f280b31fe227a415780bd0ab9009e00c81c4800700a40568067097603d4131800d009201b40da8f6100060044804844b014a02cc3b2819f000e03b410280cc80230974008801780921a444f4867d00724504369401184ce098c024806d02de02f4210400d8032005c24b8009001a01d40e2400d802e079c24b801700120074850802704ce061c09980530cfa190c325816302ea00fc0068011009209f4053405384ce012418487ed00a5009e1338497002e002498d802700cf01b4203868101f9009e00c801d030e125c00b90a1007e3d8414d806704ee01ac154831b004e05f2035c1e7002d019e00b829b03ce006400e8187092e005c850804900a61fb41c2827b02fa49c417d4053892e005c850931b040e01b4132802784ba0bea00bc019003a125c0248027020e3d8402b83eb006a44c41d98079100217442e98267002e061c05980c900ee1b4c1c28d9106121fb4026403b8092026a015c04900021a4404b4027803a125c024802704ce00e40c38d9f01720242013c01d0076198c013862904ce097436981870056019a01dc6eb04ba00ec00e849704ce493401b8186807700640368052806f0064036817f00ea01ac01b86d30ba6463c1d683b30076068201bc5d1006e0ecc01d80fc80d705fc10c9008804f006424b8f610dd6097400e898d030e01b42a885430aae198c86c818500ea0194035838d20121afc26f802700da0e3400380490726029407687a700c501ae24b8f61131a097433186eb0092) (q (ReplayFast.packedGroup 4 0x52004c02900021a74010800d003605540ed802b170600b4002884f0062113414f816d249a061c2ae801f16a22e045728b1f00e2002c0a0834702ae15ac3cb86a90366207c41288230176031447c885f05862ce45b3800906e609b400e886d005e0104319870d021a1b9a00ec4ed09ca0072016c021000200340028029109e006c0aa905306c21a1428589310c8e00ba015c02d004100a6010801b0055008601083990052007c01c8183162500e61308b2f1776045c01c8c3506ba0de41b882328073118408b80c3236e2bd2014c02b004300840aa8001003e00a4173808f007205b401d8014805300fc01c803701720934014403f807200fc01b895d201100fe0b680150072007c04782e7007701cc0f84039803e00040018bbb16262214185869d259a467443b8b8b165e48949d287ed06022d22019c16d002a004c0f840038006008a010c01f00021a7405f8183037619ac57a8b2f17762c4c1a5809d02120d7200ec00f024200cc49884070039000e001826e8033006401040378006025201ac003013100c600c80848057000c018401f8006007a014c00300c1009e00c8228803b00642ad4017800609a200ac0190309004e00c816b03f6071c213841b0379004600c81ad036a1e740a583a9008a04fc15c400d8032095a004c0190b99) (ReplayFast.packedGroup 3 0x2425d803d0016000400781868003000400280030022004a002c005001e2bd400f8003009602e4804804f06760034002873f02062eec5978b61178e118404e80ff0ad604ac02f81b316ee01bc05d87630146001c15c805d05ba0b54012809e80070014001400f801212ec01a800f002a045c000836103e61a7400b4015822e00da007c01f022e05c400a800d0fa6000400280090976062401a8033004500365c5800580020014005c009097600d2002c00d000a003c0b580150036213c926800b0e460f04120805b0082107430f80268017006c007816b249a002425d800d0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35205 : (runProg 6 (evenMask 217) (s35205,get4 s35205 0) p35205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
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
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h60 h64 h72 h76 h80 h84 h88 h98 h103
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35205 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,Z6952,(R u1 Z3 1)⟩,⟨Z1102,(R Z4391 u103 103),Z1102,Z1102⟩,⟨Z1869,(R Z5112 u60 60),Z1869,Z1869⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z5857 u60 60),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3619,Z7139,(R u1 Z201 1)⟩,⟨Z1309,Z4607,Z1309,Z1309⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5286 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2763,Z6137,Z2763,Z2763⟩⟩,⟨⟨(R Z480 u12 12),Z3849,Z7495,(R Z480 u12 12)⟩,⟨(R u84 Z1450 84),(R (R Z4925 u12 12) u76 76),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2247,Z5536,Z2247,Z2247⟩,⟨(R u113 Z2927 113),Z6440,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z807 80),Z4135,Z7818,(R u80 Z807 80)⟩,⟨(R u93 Z1583 93),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2363 109),Z5719,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3092,Z6731,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3452,Z7014,(R (R u65 Z34 65) u97 97)⟩,⟨Z1138,Z4451,Z1138,Z1138⟩,⟨(R u98 Z1957 98),(R Z5167 u103 103),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2604 113),Z5960,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3684,Z7163,(R u8 Z263 8)⟩,⟨Z1346,Z4659,Z1346,Z1346⟩,⟨(R Z2161 u34 34),Z5419,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2782,Z6192,Z2782,Z2782⟩⟩,⟨⟨(R Z533 u12 12),Z3884,Z7546,(R Z533 u12 12)⟩,⟨(R u93 Z1487 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2285,Z5576,Z2285,Z2285⟩,⟨Z2983,Z6578,Z2983,Z2983⟩⟩,⟨⟨Z883,(R Z4178 u60 60),Z883,Z883⟩,⟨(R u98 Z1750 98),(R (R Z5020 u12 12) u76 76),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u109 Z2412 109),Z5746,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6773,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3500,Z7060,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u88 Z1178 88),Z4506,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1998,Z5222,Z1998,Z1998⟩,⟨Z2659,Z6020,Z2659,Z2659⟩⟩,⟨⟨(R u8 Z308 8),Z3729,Z7267,(R u8 Z308 8)⟩,⟨Z1374,Z4707,Z1374,Z1374⟩,⟨Z2198,Z5457,Z2198,Z2198⟩,⟨Z2820,Z6252,Z2820,Z2820⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4074 u12 12) u76 76),Z7625,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),(R (R Z4972 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),Z5621,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3012,Z6634,Z3012,Z3012⟩⟩,⟨⟨(R Z960 u20 20),Z4227,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1791,(R (R Z5036 u12 12) u76 76),Z1791,Z1791⟩,⟨(R u49 Z2493 49),Z5797,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3258 u128 128),Z6856,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,Z7098,(R u65 Z125 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4547,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u8 Z2040 8),Z5241,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u113 Z2714 113),Z6092,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3773,Z7362,(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1408,(R (R Z4908 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2229,Z5502,Z2229,Z2229⟩,⟨(R u64 Z2851 64),Z6372,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4102 u12 12) u76 76),Z7782,(R u80 Z711 80)⟩,⟨(R u93 Z1536 93),(R (R (R Z4988 u12 12) u60 60) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2331 45),(R Z5681 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3037,Z6684,Z3037,Z3037⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z4335,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1837,(R (R Z5052 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u113 Z2517 113),(R Z5827 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u64 (R Z3286 u60 60) 64),Z6887,(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3393,Z6956,(R u1 Z11 1)⟩,⟨(R Z1117 u24 24),Z4407,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1906 109),Z5122,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2576 49),(R Z5863 u60 60),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3647,Z7145,(R u65 Z227 65)⟩,⟨Z1321,Z4618,Z1321,Z1321⟩,⟨(R u45 Z2096 45),(R Z5290 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2770,Z6148,Z2770,Z2770⟩⟩,⟨⟨Z502,Z3856,Z7516,Z502⟩,⟨(R Z1462 u76 76),(R (R (R Z4929 u12 12) u76 76) u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5554,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u113 Z2939 113),Z6508,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4147,Z7835,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1593 93),(R (R Z5008 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2383 45),(R Z5727 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3099 u128 128),Z6741,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,Z7022,(R u1 Z38 1)⟩,⟨Z1160,Z4470,Z1160,Z1160⟩,⟨(R u98 Z1963 98),(R Z5180 u60 60),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2614 113),Z5988,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z290,Z3691,Z7206,Z290⟩,⟨Z1354,Z4667,Z1354,Z1354⟩,⟨(R u98 Z2171 98),Z5425,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2795,Z6212,Z2795,Z2795⟩⟩,⟨⟨(R Z537 u12 12),Z3889,Z7555,(R Z537 u12 12)⟩,⟨(R u93 Z1491 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2297 45),Z5580,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2987,Z6584,Z2987,Z2987⟩⟩,⟨⟨(R Z906 u20 20),Z4186,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u98 Z1756 98),(R (R Z5024 u12 12) u76 76),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2435,(R Z5750 u60 60),Z2435,Z2435⟩,⟨(R u64 Z3174 64),Z6801,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3527,Z7064,(R u1 Z91 1)⟩,⟨(R u88 Z1182 88),(R Z4522 u103 103),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2002,Z5228,Z2002,Z2002⟩,⟨Z2665,Z6040,Z2665,Z2665⟩⟩,⟨⟨Z340,Z3738,Z7307,Z340⟩,⟨Z1383,Z4715,Z1383,Z1383⟩,⟨Z2211,Z5476,Z2211,Z2211⟩,⟨(R Z2834 u103 103),Z6274,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4079 u12 12) u76 76),Z7708,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),(R (R (R Z4976 u12 12) u60 60) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2318 109),Z5634,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3022 u60 60),Z6654,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u84 Z971 84),Z4239,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5040 u12 12) u76 76),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2497 49),Z5806,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3263,Z6860,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3585,Z7103,(R u65 Z129 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z4559 u103 103),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u8 Z2045 8),Z5252,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2731,Z6106,Z2731,Z2731⟩⟩,⟨⟨Z406,Z3797,Z7370,Z406⟩,⟨Z1412,(R (R Z4912 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2233,(R Z5506 u60 60),Z2233,Z2233⟩,⟨Z2867,Z6392,Z2867,Z2867⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4107 u12 12) u76 76),Z7788,(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z4992 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2335 45),Z5696,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3044,Z6713,Z3044,Z3044⟩⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z4354,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u98 Z1847 98),(R (R Z5056 u12 12) u76 76),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2523 49),(R (R Z5832 u60 60) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3320,Z6898,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3401,Z6984,(R u65 Z21 65)⟩,⟨(R u88 Z1122 88),Z4415,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1946 u34 34),Z5142,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u49 Z2586 49),(R Z5867 u60 60),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z244,Z3672,Z7149,Z244⟩,⟨Z1328,(R Z4631 u103 103),Z1328,Z1328⟩,⟨(R u109 Z2121 109),Z5299,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2774,Z6156,Z2774,Z2774⟩⟩,⟨⟨(R Z507 u76 76),Z3868,Z7534,(R Z507 u76 76)⟩,⟨(R u29 Z1472 29),(R (R Z4933 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2270,(R Z5562 u103 103),Z2270,Z2270⟩,⟨Z2965,Z6520,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4159 u103 103),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5012 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2393 45),(R Z5735 u60 60),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3103 u128 128),Z6755,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,Z7039,(R u65 Z62 65)⟩,⟨(R Z1169 u24 24),(R Z4483 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u98 Z1969 98),Z5185,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2626,Z6000,Z2626,Z2626⟩⟩,⟨⟨(R Z294 u72 72),Z3712,Z7218,(R Z294 u72 72)⟩,⟨Z1358,(R Z4683 u60 60),Z1358,Z1358⟩,⟨Z2178,Z5430,Z2178,Z2178⟩,⟨Z2803,Z6220,Z2803,Z2803⟩⟩,⟨⟨Z556,(R (R Z4055 u12 12) u76 76),Z7598,Z556⟩,⟨(R u93 Z1495 93),(R (R Z4964 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2303 45),Z5592,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2991,Z6608,Z2991,Z2991⟩⟩,⟨⟨(R u84 Z924 84),Z4203,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5028 u12 12) u76 76),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u80 Z2470 80),(R Z5763 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3206 u128 128),Z6834,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3534,Z7086,(R u1 Z101 1)⟩,⟨Z1193,Z4531,Z1193,Z1193⟩,⟨Z2032,(R Z5232 u60 60),Z2032,Z2032⟩,⟨(R u84 Z2672 84),Z6069,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3759,Z7323,(R (R Z349 u72 72) u103 103)⟩,⟨Z1394,(R Z4723 u60 60),Z1394,Z1394⟩,⟨Z2215,(R (R Z5485 u60 60) u103 103),Z2215,Z2215⟩,⟨(R Z2838 u103 103),Z6288,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z671,(R (R Z4087 u12 12) u76 76),Z7770,Z671⟩,⟨(R u93 Z1527 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),(R Z5647 u60 60),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3028,Z6668,Z3028,Z3028⟩⟩,⟨⟨(R u84 Z1019 84),Z4247,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1823,(R (R (R Z5044 u12 12) u60 60) u76 76),Z1823,Z1823⟩,⟨(R u113 Z2506 113),Z5810,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3272 64),Z6869,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3594,Z7121,(R u8 Z148 8)⟩,⟨(R u29 Z1267 29),Z4583,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2051,(R Z5260 u103 103),Z2051,Z2051⟩,⟨Z2750,Z6114,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z440 65),Z3818,Z7374,(R u65 Z440 65)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R Z4916 u12 12) u76 76),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2237,Z5522,Z2237,Z2237⟩,⟨(R u88 Z2876 88),Z6416,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z750,(R (R Z4115 u12 12) u76 76),Z7799,Z750⟩,⟨(R u29 Z1565 29),(R (R Z4996 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2339 45),(R Z5702 u60 60),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3050,Z6718,Z3050,Z3050⟩⟩,⟨⟨(R u29 Z1044 29),Z4366,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,(R Z5070 u60 60),Z1852,Z1852⟩,⟨(R u49 Z2529 49),(R (R Z5836 u60 60) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3333,Z6909,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,Z7009,(R u65 Z26 65)⟩,⟨(R u88 Z1133 88),(R Z4439 u103 103),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1950 u34 34),Z5160,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u49 Z2590 49),Z5871,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z259 8),Z3679,Z7154,(R u8 Z259 8)⟩,⟨Z1336,(R Z4643 u103 103),Z1336,Z1336⟩,⟨Z2152,Z5305,Z2152,Z2152⟩,⟨Z2778,Z6180,Z2778,Z2778⟩⟩,⟨⟨Z512,Z3879,Z7541,Z512⟩,⟨(R u29 Z1483 29),(R (R Z4952 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2276,Z5567,Z2276,Z2276⟩,⟨Z2975,Z6528,Z2975,Z2975⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4170,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5016 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2397 45),Z5742,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6759,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3489,Z7054,(R u65 Z67 65)⟩,⟨(R Z1173 u24 24),Z4498,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1983,Z5208,Z1983,Z1983⟩,⟨(R Z2651 u20 20),Z6008,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z299 u72 72),Z3719,Z7259,(R Z299 u72 72)⟩,⟨Z1365,(R Z4698 u60 60),Z1365,Z1365⟩,⟨Z2185,Z5448,Z2185,Z2185⟩,⟨Z2810,Z6240,Z2810,Z2810⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4066 u12 12) u76 76),Z7603,(R Z561 u76 76)⟩,⟨(R u93 Z1499 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2307 45),(R Z5605 u60 60),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2996,Z6620,Z2996,Z2996⟩⟩,⟨⟨Z953,Z4215,Z953,Z953⟩,⟨Z1770,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1770,Z1770⟩,⟨(R Z2482 u128 128),(R Z5790 u103 103),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3211,Z6851,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3542,Z7091,(R u65 Z115 65)⟩,⟨(R u88 Z1231 88),Z4539,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2036,Z5236,Z2036,Z2036⟩,⟨Z2681,Z6080,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z354 8),Z3763,Z7328,(R u8 Z354 8)⟩,⟨Z1402,Z4731,Z1402,Z1402⟩,⟨Z2220,Z5498,Z2220,Z2220⟩,⟨(R u64 Z2842 64),Z6360,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4095 u12 12) u76 76),Z7774,(R Z695 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2326 109),(R Z5660 u60 60),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3032,Z6680,Z3032,Z3032⟩⟩,⟨⟨(R u84 Z1023 84),Z4326,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1827,(R (R (R Z5048 u12 12) u60 60) u76 76),Z1827,Z1827⟩,⟨(R u113 Z2511 113),(R Z5817 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3279 64),Z6874,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3615,Z7125,(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1292 93),Z4599,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2073,Z5271,Z2073,Z2073⟩,⟨Z2758,Z6120,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z452 65),Z3829,Z7390,(R u65 Z452 65)⟩,⟨Z1443,(R (R Z4920 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2241,(R Z5529 u60 60),Z2241,Z2241⟩,⟨(R Z2887 u128 128),Z6428,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 Z758 80),Z4123,Z7806,(R u80 Z758 80)⟩,⟨(R u29 Z1569 29),(R (R Z5000 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2359 109),Z5707,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3082,Z6724,Z3082,Z3082⟩⟩,⟨⟨(R u93 Z1083 93),Z4375,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 Z1857 98),(R Z5099 u60 60),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z5850 u60 60),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3341,Z6946,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,Z6953,(R u1 Z5 1)⟩,⟨Z1112,Z4395,Z1112,Z1112⟩,⟨Z1871,Z5113,Z1871,Z1871⟩,⟨(R u113 Z2557 113),Z5859,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z218,Z3620,Z7140,Z218⟩,⟨Z1310,(R Z4610 u60 60),Z1310,Z1310⟩,⟨(R Z2082 u72 72),(R Z5287 u103 103),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2764,Z6138,Z2764,Z2764⟩⟩,⟨⟨(R Z483 u12 12),Z3850,Z7499,(R Z483 u12 12)⟩,⟨Z1452,(R (R Z4926 u12 12) u76 76),Z1452,Z1452⟩,⟨Z2253,Z5537,Z2253,Z2253⟩,⟨(R u113 Z2928 113),Z6444,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z813 80),Z4138,Z7824,(R u80 Z813 80)⟩,⟨(R u93 Z1590 93),(R (R Z5005 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2364 109),Z5720,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3093,Z6734,Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z35,Z3454,Z7016,Z35⟩,⟨Z1140,Z4455,Z1140,Z1140⟩,⟨Z1960,(R (R Z5169 u60 60) u103 103),Z1960,Z1960⟩,⟨(R u113 Z2605 113),Z5964,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,Z3686,Z7165,Z267⟩,⟨Z1349,(R Z4662 u60 60),Z1349,Z1349⟩,⟨(R u98 Z2164 98),Z5421,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2783,Z6200,Z2783,Z2783⟩⟩,⟨⟨(R Z534 u12 12),Z3885,Z7552,(R Z534 u12 12)⟩,⟨(R u93 Z1488 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2290 u76 76),Z5577,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2984,Z6579,Z2984,Z2984⟩⟩,⟨⟨Z900,(R Z4179 u60 60),Z900,Z900⟩,⟨(R u98 Z1751 98),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u109 Z2420 109),(R Z5747 u60 60),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6774,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3503,Z7061,Z88⟩,⟨(R u88 Z1179 88),Z4507,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1999,Z5224,Z1999,Z1999⟩,⟨(R u84 Z2661 84),Z6024,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u8 Z309 8),Z3732,Z7273,(R u8 Z309 8)⟩,⟨Z1375,(R Z4710 u60 60),Z1375,Z1375⟩,⟨Z2199,Z5458,Z2199,Z2199⟩,⟨Z2822,Z6260,Z2822,Z2822⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4075 u12 12) u76 76),Z7697,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1504 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2315 109),(R Z5625 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3018,Z6636,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z967 84),Z4231,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1799,(R (R Z5037 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u49 Z2494 49),(R Z5799 u60 60),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3259 u128 128),Z6857,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,Z7099,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z4550,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2042,Z5243,Z2042,Z2042⟩,⟨(R u113 Z2719 113),Z6096,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3793,Z7364,(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1409,(R (R Z4909 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2230,(R Z5503 u60 60),Z2230,Z2230⟩,⟨(R u64 Z2854 64),Z6378,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4103 u12 12) u76 76),Z7783,(R u80 Z712 80)⟩,⟨Z1552,(R (R Z4989 u12 12) u76 76),Z1552,Z1552⟩,⟨(R u45 Z2332 45),(R Z5682 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3038,Z6692,Z3038,Z3038⟩⟩,⟨⟨(R u84 Z1030 84),Z4343,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1838,(R (R Z5053 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u113 Z2519 113),(R Z5828 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3317,Z6890,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,Z6957,(R u1 Z18 1)⟩,⟨(R Z1118 u24 24),(R Z4410 u60 60),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R Z1920 u97 97) u103 103),Z5132,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u49 Z2577 49),Z5864,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,Z7146,(R u65 Z232 65)⟩,⟨Z1322,Z4619,Z1322,Z1322⟩,⟨(R u109 Z2110 109),(R Z5291 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2771,Z6150,Z2771,Z2771⟩⟩,⟨⟨Z504,Z3857,Z7531,Z504⟩,⟨(R u29 Z1469 29),(R (R Z4930 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5558,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2942,Z6512,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4151,Z7844,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1594 93),(R (R (R Z5009 u12 12) u60 60) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2384 45),(R Z5728 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3100 u128 128),Z6743,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,Z7023,(R u1 Z40 1)⟩,⟨Z1161,Z4471,Z1161,Z1161⟩,⟨Z1966,Z5182,Z1966,Z1966⟩,⟨(R u113 Z2615 113),Z5994,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z291,Z3707,Z7207,Z291⟩,⟨Z1355,Z4671,Z1355,Z1355⟩,⟨Z2174,Z5426,Z2174,Z2174⟩,⟨Z2796,Z6214,Z2796,Z2796⟩⟩,⟨⟨Z550,(R (R Z4050 u12 12) u76 76),Z7559,Z550⟩,⟨(R u93 Z1492 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2299 45),(R Z5581 u60 60),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2988,Z6588,Z2988,Z2988⟩⟩,⟨⟨(R Z907 u20 20),Z4187,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u98 Z1757 98),(R (R Z5025 u12 12) u76 76),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u64 Z2452 64),(R Z5751 u60 60),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3183,Z6809,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3528,Z7066,(R u1 Z92 1)⟩,⟨(R u88 Z1183 88),(R Z4523 u103 103),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2003,Z5229,Z2003,Z2003⟩,⟨(R u84 Z2667 84),Z6052,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z343,Z3741,Z7311,Z343⟩,⟨Z1389,Z4718,Z1389,Z1389⟩,⟨Z2212,(R Z5478 u60 60),Z2212,Z2212⟩,⟨Z2835,Z6276,Z2835,Z2835⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4082 u12 12) u76 76),Z7713,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z4977 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2319 109),Z5639,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3023 u60 60),Z6656,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z980,(R Z4242 u60 60),Z980,Z980⟩,⟨(R Z1815 u97 97),(R (R Z5041 u12 12) u76 76),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2500 49),Z5807,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u64 Z3266 64),Z6861,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3586,Z7105,(R u65 Z130 65)⟩,⟨Z1254,Z4563,Z1254,Z1254⟩,⟨(R u8 Z2046 8),Z5253,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2734,Z6107,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),Z3799,Z7371,(R u1 Z408 1)⟩,⟨Z1413,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1413,Z1413⟩,⟨Z2234,(R Z5507 u60 60),Z2234,Z2234⟩,⟨(R u88 Z2870 88),Z6406,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4110 u12 12) u60 60) u76 76),Z7789,(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2336 45),Z5698,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3046,Z6714,Z3046,Z3046⟩⟩,⟨⟨(R u84 Z1035 84),Z4355,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u98 Z1848 98),Z5059,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2524 49),(R Z5833 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,Z6903,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,Z7001,(R u65 Z22 65)⟩,⟨(R u88 Z1124 88),Z4418,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1947 u34 34),Z5143,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u49 Z2587 49),Z5868,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,Z3674,Z7150,Z247⟩,⟨Z1329,(R Z4635 u103 103),Z1329,Z1329⟩,⟨(R u109 Z2122 109),(R Z5300 u60 60),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2775,Z6164,Z2775,Z2775⟩⟩,⟨⟨(R Z508 u76 76),Z3874,Z7536,(R Z508 u76 76)⟩,⟨(R u29 Z1474 29),(R (R (R Z4934 u12 12) u60 60) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2271,(R (R Z5563 u60 60) u103 103),Z2271,Z2271⟩,⟨(R Z2968 u60 60),Z6522,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4162,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u45 Z2394 45),Z5738,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3104 u128 128),Z6756,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,Z7044,(R u65 Z63 65)⟩,⟨(R Z1170 u24 24),Z4487,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1974,(R Z5187 u60 60),Z1974,Z1974⟩,⟨Z2628,Z6002,Z2628,Z2628⟩⟩,⟨⟨(R Z295 u72 72),Z3715,Z7245,(R Z295 u72 72)⟩,⟨Z1359,Z4687,Z1359,Z1359⟩,⟨(R u98 Z2179 98),Z5434,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2804,Z6224,Z2804,Z2804⟩⟩,⟨⟨Z557,(R (R Z4062 u12 12) u76 76),Z7599,Z557⟩,⟨(R u93 Z1496 93),(R (R Z4965 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2304 45),Z5593,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2993,Z6610,Z2993,Z2993⟩⟩,⟨⟨Z926,Z4207,Z926,Z926⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u80 Z2474 80),(R Z5776 u60 60),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3207 u128 128),Z6848,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3536,Z7087,(R u1 Z102 1)⟩,⟨Z1200,Z4534,Z1200,Z1200⟩,⟨Z2033,Z5233,Z2033,Z2033⟩,⟨(R u84 Z2673 84),Z6070,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3760,Z7324,(R (R Z350 u72 72) u103 103)⟩,⟨Z1395,(R Z4726 u60 60),Z1395,Z1395⟩,⟨Z2217,Z5492,Z2217,Z2217⟩,⟨(R Z2839 u103 103),Z6350,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4090 u12 12) u76 76) u103 103),Z7771,(R Z692 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2323 109),Z5648,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3029,Z6674,Z3029,Z3029⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z4251,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1824,(R (R Z5045 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u113 Z2507 113),(R Z5811 u60 60),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3273 64),Z6870,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3595,Z7122,(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1281 93),Z4587,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2067,Z5262,Z2067,Z2067⟩,⟨Z2752,Z6115,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z441 65),Z3823,Z7375,(R u65 Z441 65)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R Z4917 u12 12) u76 76),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2238,(R Z5524 u103 103),Z2238,Z2238⟩,⟨(R u88 Z2879 88),Z6418,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4118 u12 12) u76 76),Z7801,(R u80 Z755 80)⟩,⟨(R u29 Z1566 29),(R (R Z4997 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2356 109),Z5704,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3051,Z6720,Z3051,Z3051⟩⟩,⟨⟨(R u93 Z1070 93),Z4367,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1853,Z5088,Z1853,Z1853⟩,⟨(R u49 Z2531 49),(R Z5837 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3335,Z6910,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3428,Z7010,(R u65 Z28 65)⟩,⟨(R u88 Z1134 88),Z4443,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u98 Z1951 98),(R Z5162 u60 60),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u49 Z2591 49),(R Z5872 u60 60),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z260 8),Z3680,Z7158,(R u8 Z260 8)⟩,⟨Z1341,(R Z4647 u103 103),Z1341,Z1341⟩,⟨(R Z2157 u34 34),Z5306,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2779,Z6182,Z2779,Z2779⟩⟩,⟨⟨Z525,Z3880,Z7542,Z525⟩,⟨(R u93 Z1484 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2279,Z5571,Z2279,Z2279⟩,⟨Z2976,Z6572,Z2976,Z2976⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4171,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5017 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2398 45),Z5743,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6766,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3493,Z7055,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1174,Z4499,Z1174,Z1174⟩,⟨Z1984,Z5209,Z1984,Z1984⟩,⟨(R (R Z2652 u20 20) u60 60),Z6010,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z300,Z3721,Z7260,Z300⟩,⟨Z1368,(R Z4699 u60 60),Z1368,Z1368⟩,⟨Z2189,Z5449,Z2189,Z2189⟩,⟨Z2815,Z6242,Z2815,Z2815⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4067 u12 12) u76 76),Z7607,(R Z562 u76 76)⟩,⟨Z1500,(R (R Z4969 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u45 Z2310 45),Z5618,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2997,Z6624,Z2997,Z2997⟩⟩,⟨⟨Z954,Z4219,Z954,Z954⟩,⟨Z1787,(R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103),Z1787,Z1787⟩,⟨(R u49 Z2490 49),(R Z5791 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3216 64),Z6852,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3543,Z7092,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R Z4542 u60 60),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u8 Z2037 8),Z5238,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u49 Z2682 49),Z6082,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3764,Z7330,(R u8 Z357 8)⟩,⟨Z1403,(R (R Z4904 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2223,Z5499,Z2223,Z2223⟩,⟨(R u64 Z2845 64),Z6366,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z696,(R (R Z4098 u12 12) u76 76),Z7776,Z696⟩,⟨(R u93 Z1533 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2328 109),Z5670,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3033,Z6681,Z3033,Z3033⟩⟩,⟨⟨(R u84 Z1025 84),Z4327,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1828,(R (R Z5049 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u113 Z2512 113),(R Z5823 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 Z3280 64),Z6875,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨Z194,Z3616,Z7126,Z194⟩,⟨(R u93 Z1293 93),Z4602,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5278,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2759,Z6128,Z2759,Z2759⟩⟩,⟨⟨Z459,Z3830,Z7492,Z459⟩,⟨(R u84 Z1444 84),(R (R Z4922 u12 12) u76 76),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2242,Z5530,Z2242,Z2242⟩,⟨Z2893,Z6430,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z759 80),Z4130,Z7808,(R u80 Z759 80)⟩,⟨(R u93 Z1580 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2360 109),Z5711,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3086,Z6725,Z3086,Z3086⟩⟩,⟨⟨Z1091,Z4378,Z1091,Z1091⟩,⟨(R u98 Z1858 98),Z5103,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2553 113),(R Z5851 u60 60),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3351,Z6948,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3361,Z6954,(R u1 Z9 1)⟩,⟨Z1114,Z4399,Z1114,Z1114⟩,⟨(R u45 Z1873 45),Z5114,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z5860 u60 60),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,Z7141,(R u65 Z221 65)⟩,⟨Z1315,(R Z4611 u60 60),Z1315,Z1315⟩,⟨Z2083,(R Z5288 u103 103),Z2083,Z2083⟩,⟨Z2768,Z6139,Z2768,Z2768⟩⟩,⟨⟨(R Z485 u12 12),Z3854,Z7513,(R Z485 u12 12)⟩,⟨(R u84 Z1454 84),(R (R Z4927 u12 12) u76 76),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2263 u60 60),Z5545,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u113 Z2933 113),Z6500,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z819 80),Z4143,Z7825,(R u80 Z819 80)⟩,⟨(R u93 Z1591 93),(R (R Z5006 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2365 109),(R Z5722 u60 60),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3094,Z6737,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,Z7017,(R u1 Z36 1)⟩,⟨Z1146,(R Z4458 u60 60),Z1146,Z1146⟩,⟨(R u98 Z1961 98),Z5173,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u113 Z2612 113),Z5968,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z281,Z3688,Z7177,Z281⟩,⟨Z1351,(R Z4663 u60 60),Z1351,Z1351⟩,⟨Z2165,Z5422,Z2165,Z2165⟩,⟨Z2785,Z6204,Z2785,Z2785⟩⟩,⟨⟨(R Z535 u12 12),Z3887,Z7553,(R Z535 u12 12)⟩,⟨(R u93 Z1489 93),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2291 u76 76),(R Z5578 u60 60),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2985,Z6580,Z2985,Z2985⟩⟩,⟨⟨Z901,Z4182,Z901,Z901⟩,⟨(R u98 Z1752 98),(R (R Z5022 u12 12) u76 76),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u109 Z2421 109),Z5748,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3158,Z6798,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3505,Z7062,(R u1 Z89 1)⟩,⟨(R u88 Z1180 88),Z4518,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2000,Z5226,Z2000,Z2000⟩,⟨Z2662,Z6030,Z2662,Z2662⟩⟩,⟨⟨(R u8 Z310 8),Z3733,Z7278,(R u8 Z310 8)⟩,⟨Z1380,(R Z4711 u60 60),Z1380,Z1380⟩,⟨Z2209,Z5459,Z2209,Z2209⟩,⟨Z2828,Z6264,Z2828,Z2828⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4077 u12 12) u76 76),Z7700,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z4974 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),(R Z5626 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3020 u60 60),Z6640,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u84 Z969 84),Z4234,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5038 u12 12) u76 76),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2495 49),Z5801,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3260 u128 128),Z6858,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3581,Z7101,(R u65 Z127 65)⟩,⟨(R u88 Z1242 88),Z4551,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u8 Z2043 8),(R Z5244 u60 60),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2720 113),Z6102,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3794,Z7365,(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1410,(R (R Z4910 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2231,Z5504,Z2231,Z2231⟩,⟨(R u64 Z2857 64),Z6380,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z722,(R (R Z4105 u12 12) u76 76),Z7784,Z722⟩,⟨Z1553,(R (R Z4990 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u45 Z2333 45),(R Z5683 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3042,Z6696,Z3042,Z3042⟩⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z4347,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u98 Z1845 98),(R (R (R Z5054 u12 12) u60 60) u76 76),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z5829 u60 60) u103 103),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3318,Z6894,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,Z6963,(R u65 Z19 65)⟩,⟨(R Z1119 u24 24),(R Z4411 u60 60),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1924,(R Z5135 u60 60),Z1924,Z1924⟩,⟨(R u49 Z2578 49),Z5865,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3651,Z7147,(R u65 Z233 65)⟩,⟨Z1323,(R Z4623 u103 103),Z1323,Z1323⟩,⟨(R u109 Z2115 109),Z5292,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2772,Z6153,Z2772,Z2772⟩⟩,⟨⟨Z505,Z3861,Z7532,Z505⟩,⟨(R u29 Z1470 29),(R (R Z4931 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z5560 u103 103),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z2946,Z6514,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4154,Z7846,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1595 93),(R (R Z5010 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2385 45),(R (R Z5729 u60 60) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3101 u128 128),Z6745,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,Z7025,(R u1 Z41 1)⟩,⟨Z1166,Z4475,Z1166,Z1166⟩,⟨(R u98 Z1967 98),Z5183,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u113 Z2616 113),Z5996,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z292,Z3708,Z7209,Z292⟩,⟨Z1356,Z4675,Z1356,Z1356⟩,⟨(R u98 Z2176 98),(R Z5428 u60 60),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2797,Z6216,Z2797,Z2797⟩⟩,⟨⟨Z551,(R (R Z4051 u12 12) u76 76),Z7579,Z551⟩,⟨(R u93 Z1493 93),(R (R Z4962 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2300 45),(R Z5584 u60 60),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2989,Z6592,Z2989,Z2989⟩⟩,⟨⟨(R u84 Z920 84),Z4195,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R (R Z5026 u12 12) u60 60) u76 76),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R Z2457 u16 16),Z5752,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3202,Z6813,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3531,Z7082,(R u1 Z99 1)⟩,⟨(R u88 Z1184 88),Z4527,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2030,Z5230,Z2030,Z2030⟩,⟨(R u84 Z2669 84),Z6060,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R Z347 u72 72),Z3756,Z7312,(R Z347 u72 72)⟩,⟨Z1390,Z4719,Z1390,Z1390⟩,⟨Z2213,(R Z5481 u103 103),Z2213,Z2213⟩,⟨(R Z2836 u103 103),Z6280,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4083 u12 12) u76 76),Z7725,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z4978 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2320 109),Z5643,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3024 u60 60),Z6660,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z988,(R Z4243 u60 60),Z988,Z988⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z5042 u12 12) u76 76),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2502 49),(R Z5808 u60 60),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u64 Z3267 64),Z6863,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨Z139,Z3589,Z7119,Z139⟩,⟨(R u29 Z1255 29),Z4575,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2049 8),(R Z5255 u60 60),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2748,Z6108,Z2748,Z2748⟩⟩,⟨⟨Z429,Z3800,Z7372,Z429⟩,⟨Z1414,(R (R Z4914 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2235,Z5508,Z2235,Z2235⟩,⟨Z2872,Z6408,Z2872,Z2872⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4111 u12 12) u60 60) u76 76),Z7797,(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2337 45),Z5700,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3048,Z6715,Z3048,Z3048⟩⟩,⟨⟨(R u84 Z1039 84),(R Z4358 u60 60),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1849,Z5060,Z1849,Z1849⟩,⟨(R u49 Z2526 49),(R Z5834 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3324,Z6906,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,Z7003,(R u65 Z24 65)⟩,⟨(R u88 Z1125 88),Z4423,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1948,(R Z5145 u60 60),Z1948,Z1948⟩,⟨(R u49 Z2588 49),(R Z5869 u60 60),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3675,Z7152,(R u8 Z249 8)⟩,⟨Z1330,(R (R Z4639 u60 60) u103 103),Z1330,Z1330⟩,⟨(R Z2133 u97 97),Z5302,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2776,Z6170,Z2776,Z2776⟩⟩,⟨⟨(R Z509 u76 76),Z3875,Z7539,(R Z509 u76 76)⟩,⟨(R u29 Z1476 29),(R (R Z4935 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2273,(R Z5564 u103 103),Z2273,Z2273⟩,⟨(R Z2970 u60 60),Z6524,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4163,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z5014 u12 12) u76 76),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u45 Z2395 45),Z5739,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6757,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3467,Z7045,(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1171 u24 24),Z4491,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1980,(R Z5190 u60 60),Z1980,Z1980⟩,⟨(R Z2649 u60 60),Z6004,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z296 u72 72),Z3716,Z7246,(R Z296 u72 72)⟩,⟨Z1360,Z4691,Z1360,Z1360⟩,⟨(R u98 Z2180 98),Z5436,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2807,Z6228,Z2807,Z2807⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4063 u12 12) u76 76),Z7600,(R Z559 u76 76)⟩,⟨(R u93 Z1497 93),(R (R Z4966 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2305 45),Z5602,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2994,Z6612,Z2994,Z2994⟩⟩,⟨⟨Z934,Z4210,Z934,Z934⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u80 Z2476 80),Z5779,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3208 u128 128),Z6849,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3538,Z7088,(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4535,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u8 Z2034 8),Z5234,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u84 Z2674 84),Z6072,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3761,Z7326,(R (R Z351 u72 72) u103 103)⟩,⟨Z1396,(R Z4727 u60 60),Z1396,Z1396⟩,⟨Z2218,Z5495,Z2218,Z2218⟩,⟨Z2840,Z6352,Z2840,Z2840⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4091 u12 12) u76 76) u103 103),Z7772,(R Z693 u16 16)⟩,⟨(R u93 Z1530 93),(R (R Z4982 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2324 109),(R Z5650 u60 60),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3030,Z6676,Z3030,Z3030⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z4318,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1825,(R (R Z5046 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u113 Z2508 113),(R Z5814 u60 60),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3274 64),Z6871,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3613,Z7123,(R u84 Z177 84)⟩,⟨(R u93 Z1286 93),(R Z4591 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2068,Z5263,Z2068,Z2068⟩,⟨Z2754,Z6116,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z446 65),Z3825,Z7378,(R u65 Z446 65)⟩,⟨Z1440,(R (R (R Z4918 u12 12) u60 60) u76 76),Z1440,Z1440⟩,⟨Z2239,Z5527,Z2239,Z2239⟩,⟨(R u88 Z2882 88),Z6420,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4119 u12 12) u76 76),Z7803,(R u80 Z756 80)⟩,⟨(R u29 Z1567 29),(R (R Z4998 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2357 109),(R Z5705 u60 60),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3080,Z6722,Z3080,Z3080⟩⟩,⟨⟨(R u93 Z1076 93),Z4371,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1855 98),Z5096,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u113 Z2549 113),Z5846,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3337,Z6913,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3430,Z7011,(R u65 Z29 65)⟩,⟨(R u88 Z1135 88),Z4447,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1953,(R Z5165 u103 103),Z1953,Z1953⟩,⟨(R u113 Z2602 113),Z5954,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3682,Z7159,(R u8 Z261 8)⟩,⟨Z1343,Z4651,Z1343,Z1343⟩,⟨(R Z2158 u34 34),(R Z5307 u60 60),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2780,Z6184,Z2780,Z2780⟩⟩,⟨⟨Z528,Z3881,Z7543,Z528⟩,⟨(R u93 Z1485 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2280,Z5573,Z2280,Z2280⟩,⟨Z2978,Z6574,Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4174,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5018 u12 12) u60 60) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2409 109),(R Z5744 u60 60),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6770,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,Z7057,(R u65 Z69 65)⟩,⟨(R u88 Z1175 88),(R Z4502 u60 60),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1987,Z5216,Z1987,Z1987⟩,⟨(R (R Z2653 u20 20) u60 60),Z6012,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z303 8),Z3724,Z7261,(R u8 Z303 8)⟩,⟨Z1369,Z4703,Z1369,Z1369⟩,⟨Z2191,Z5450,Z2191,Z2191⟩,⟨Z2817,Z6244,Z2817,Z2817⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4070 u12 12) u76 76),Z7613,(R Z563 u76 76)⟩,⟨(R u29 Z1501 29),(R (R Z4970 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2312 45),Z5619,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2998,Z6630,Z2998,Z2998⟩⟩,⟨⟨(R Z957 u20 20),(R Z4222 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1788,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1788,Z1788⟩,⟨(R u49 Z2491 49),(R (R Z5793 u60 60) u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3237,Z6853,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,Z7093,(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R Z4543 u60 60),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z2038,(R Z5239 u103 103),Z2038,Z2038⟩,⟨(R u113 Z2708 113),Z6084,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3765,Z7344,(R u8 Z360 8)⟩,⟨Z1406,(R (R Z4906 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2224,(R Z5500 u60 60),Z2224,Z2224⟩,⟨Z2846,Z6368,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4099 u12 12) u76 76),Z7777,(R u80 Z708 80)⟩,⟨(R u93 Z1534 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2329,Z5671,Z2329,Z2329⟩,⟨Z3034,Z6682,Z3034,Z3034⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z4330,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1835,(R (R Z5050 u12 12) u76 76),Z1835,Z1835⟩,⟨(R u113 Z2514 113),(R Z5824 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 Z3284 64),Z6876,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3617,Z7137,(R u1 Z195 1)⟩,⟨Z1304,Z4603,Z1304,Z1304⟩,⟨(R (R Z2079 u72 72) u103 103),Z5279,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2760,Z6134,Z2760,Z2760⟩⟩,⟨⟨Z465,Z3843,Z7493,Z465⟩,⟨Z1446,(R (R Z4923 u12 12) u76 76),Z1446,Z1446⟩,⟨Z2243,Z5531,Z2243,Z2243⟩,⟨(R u49 Z2895 49),Z6432,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z776,Z4131,Z7809,Z776⟩,⟨(R u93 Z1581 93),(R (R Z5002 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2361 109),(R Z5717 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3087,Z6726,Z3087,Z3087⟩⟩,⟨⟨Z1095,Z4379,Z1095,Z1095⟩,⟨(R u98 Z1859 98),(R Z5107 u103 103),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z5853,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3352,Z6950,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3392,Z6955,(R u1 Z10 1)⟩,⟨(R Z1116 u24 24),Z4402,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1905 109),Z5121,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2575,(R Z5861 u60 60),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),Z3644,Z7143,(R u65 Z226 65)⟩,⟨Z1318,Z4615,Z1318,Z1318⟩,⟨(R u45 Z2084 45),(R (R Z5289 u60 60) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2769,Z6140,Z2769,Z2769⟩⟩,⟨⟨Z491,Z3855,Z7514,Z491⟩,⟨(R u84 Z1457 84),(R (R Z4928 u12 12) u76 76),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R (R Z2265 u12 12) u60 60),Z5553,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u113 Z2934 113),Z6504,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4146,Z7834,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1592 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2382,(R Z5726 u103 103),Z2382,Z2382⟩,⟨Z3098,Z6740,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,Z7020,(R u1 Z37 1)⟩,⟨Z1148,Z4467,Z1148,Z1148⟩,⟨(R u98 Z1962 98),Z5176,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u113 Z2613 113),Z5980,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z282,Z3689,Z7180,Z282⟩,⟨Z1353,Z4666,Z1353,Z1353⟩,⟨(R u98 Z2170 98),(R Z5423 u103 103),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2787,Z6208,Z2787,Z2787⟩⟩,⟨⟨(R Z536 u12 12),Z3888,Z7554,(R Z536 u12 12)⟩,⟨(R u93 Z1490 93),(R (R Z4959 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2292 u76 76),Z5579,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2986,Z6582,Z2986,Z2986⟩⟩,⟨⟨(R Z904 u20 20),Z4183,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u98 Z1755 98),(R (R Z5023 u12 12) u76 76),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u109 Z2424 109),Z5749,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3169 64),Z6800,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3506,Z7063,(R u1 Z90 1)⟩,⟨(R u88 Z1181 88),Z4519,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2001,(R Z5227 u103 103),Z2001,Z2001⟩,⟨(R u84 Z2663 84),Z6036,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z320,Z3735,Z7285,Z320⟩,⟨Z1381,Z4714,Z1381,Z1381⟩,⟨Z2210,(R Z5461 u60 60),Z2210,Z2210⟩,⟨Z2831,Z6272,Z2831,Z2831⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4078 u12 12) u76 76),Z7701,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z4975 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),(R Z5628 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3021 u60 60),Z6648,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u84 Z970 84),Z4235,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R (R Z5039 u12 12) u60 60) u76 76),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2496 49),(R Z5804 u60 60),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3261 u128 128),Z6859,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3582,Z7102,(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R Z4558 u103 103),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2044,Z5245,Z2044,Z2044⟩,⟨(R u113 Z2726 113),Z6104,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3795,Z7366,(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1411,(R (R Z4911 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2232,Z5505,Z2232,Z2232⟩,⟨(R Z2863 u24 24),Z6382,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z724,(R (R Z4106 u12 12) u76 76),Z7785,Z724⟩,⟨(R u29 Z1554 29),(R (R Z4991 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),(R (R Z5684 u60 60) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3043,Z6704,Z3043,Z3043⟩⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z4350,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u98 Z1846 98),(R (R (R Z5055 u12 12) u60 60) u76 76),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2522,(R Z5830 u103 103),Z2522,Z2522⟩,⟨Z3319,Z6896,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,Z6969,(R u65 Z20 65)⟩,⟨(R Z1121 u24 24),Z4414,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1945 u34 34),Z5136,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u49 Z2579 49),(R Z5866 u60 60),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3671,Z7148,(R u65 Z239 65)⟩,⟨Z1327,(R Z4627 u103 103),Z1327,Z1327⟩,⟨(R u109 Z2116 109),(R Z5295 u60 60),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2773,Z6154,Z2773,Z2773⟩⟩,⟨⟨(R Z506 u76 76),Z3866,Z7533,(R Z506 u76 76)⟩,⟨(R u29 Z1471 29),(R (R Z4932 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2269,(R Z5561 u103 103),Z2269,Z2269⟩,⟨Z2953,Z6516,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4155,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1606,(R (R Z5011 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u45 Z2386 45),Z5732,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3102,Z6746,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,Z7029,(R u1 Z43 1)⟩,⟨Z1167,Z4479,Z1167,Z1167⟩,⟨(R u98 Z1968 98),(R Z5184 u60 60),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2617 113),Z5998,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z293,Z3710,Z7216,Z293⟩,⟨Z1357,Z4679,Z1357,Z1357⟩,⟨(R u98 Z2177 98),Z5429,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2801,Z6218,Z2801,Z2801⟩⟩,⟨⟨Z555,(R (R Z4054 u12 12) u76 76),Z7597,Z555⟩,⟨(R u93 Z1494 93),(R (R (R Z4963 u12 12) u60 60) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2302 45),Z5586,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2990,Z6596,Z2990,Z2990⟩⟩,⟨⟨(R u84 Z923 84),Z4199,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R Z5027 u12 12) u76 76),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u80 Z2468 80),(R Z5762 u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3205 u128 128),Z6831,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3533,Z7084,(R u1 Z100 1)⟩,⟨Z1190,Z4530,Z1190,Z1190⟩,⟨Z2031,Z5231,Z2031,Z2031⟩,⟨Z2671,Z6068,Z2671,Z2671⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3758,Z7314,(R (R Z348 u72 72) u103 103)⟩,⟨Z1392,(R Z4722 u60 60),Z1392,Z1392⟩,⟨Z2214,(R Z5482 u103 103),Z2214,Z2214⟩,⟨(R Z2837 u103 103),Z6284,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4086 u12 12) u76 76),Z7769,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z4979 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2321 109),Z5646,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3026,Z6664,Z3026,Z3026⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z4246,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1818,(R (R Z5043 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u49 Z2505 49),Z5809,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3268 64),Z6864,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨Z141,Z3591,Z7120,Z141⟩,⟨(R u29 Z1266 29),(R Z4579 u60 60),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u8 Z2050 8),Z5256,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2749,Z6113,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z434 65),Z3811,Z7373,(R u65 Z434 65)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R Z4915 u12 12) u76 76),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2236,Z5516,Z2236,Z2236⟩,⟨(R u88 Z2873 88),Z6414,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4114 u12 12) u76 76),Z7798,(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z4995 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2338 45),Z5701,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3049,Z6717,Z3049,Z3049⟩⟩,⟨⟨Z1042,Z4362,Z1042,Z1042⟩,⟨Z1850,Z5067,Z1850,Z1850⟩,⟨(R u49 Z2527 49),(R (R Z5835 u60 60) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3325,Z6908,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3422,Z7004,(R u65 Z25 65)⟩,⟨Z1131,Z4435,Z1131,Z1131⟩,⟨(R Z1949 u34 34),Z5158,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u49 Z2589 49),(R Z5870 u60 60),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3677,Z7153,(R u8 Z251 8)⟩,⟨Z1332,(R Z4642 u103 103),Z1332,Z1332⟩,⟨Z2136,Z5303,Z2136,Z2136⟩,⟨Z2777,Z6172,Z2777,Z2777⟩⟩,⟨⟨(R Z511 u76 76),Z3877,Z7540,(R Z511 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z4936 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2274,(R Z5565 u103 103),Z2274,Z2274⟩,⟨Z2973,Z6526,Z2973,Z2973⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4167,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z5015 u12 12) u76 76),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u45 Z2396 45),(R Z5740 u60 60),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6758,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3488,Z7049,(R u65 Z66 65)⟩,⟨(R Z1172 u24 24),Z4495,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1982,(R Z5191 u60 60),Z1982,Z1982⟩,⟨(R (R Z2650 u20 20) u60 60),Z6006,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z297 u72 72),Z3718,Z7257,(R Z297 u72 72)⟩,⟨Z1362,Z4694,Z1362,Z1362⟩,⟨(R u98 Z2182 98),Z5437,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2809,Z6238,Z2809,Z2809⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4065 u12 12) u76 76),Z7601,(R Z560 u76 76)⟩,⟨(R u93 Z1498 93),(R (R Z4967 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2306 45),Z5604,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2995,Z6616,Z2995,Z2995⟩⟩,⟨⟨Z936,Z4211,Z936,Z936⟩,⟨Z1765,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1765,Z1765⟩,⟨(R u80 Z2479 80),Z5788,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3209,Z6850,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,Z7089,(R u1 Z104 1)⟩,⟨(R u88 Z1229 88),Z4538,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2035,Z5235,Z2035,Z2035⟩,⟨Z2675,Z6073,Z2675,Z2675⟩⟩,⟨⟨(R Z352 u103 103),Z3762,Z7327,(R Z352 u103 103)⟩,⟨Z1400,Z4730,Z1400,Z1400⟩,⟨Z2219,(R Z5496 u60 60),Z2219,Z2219⟩,⟨Z2841,Z6358,Z2841,Z2841⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4094 u12 12) u76 76),Z7773,(R Z694 u16 16)⟩,⟨(R u93 Z1531 93),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2325 109),Z5658,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3031,Z6678,Z3031,Z3031⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z4319,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1826,(R (R Z5047 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u113 Z2510 113),(R Z5815 u60 60),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 Z3278 64),Z6872,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3614,Z7124,(R u84 Z183 84)⟩,⟨(R u93 Z1287 93),Z4595,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2070,(R Z5265 u60 60),Z2070,Z2070⟩,⟨Z2755,Z6118,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z447 65),Z3826,Z7383,(R u65 Z447 65)⟩,⟨(R u84 Z1441 84),(R (R Z4919 u12 12) u76 76),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2240,Z5528,Z2240,Z2240⟩,⟨(R u88 Z2885 88),Z6424,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u80 Z757 80),Z4122,Z7805,(R u80 Z757 80)⟩,⟨(R u29 Z1568 29),(R (R (R Z4999 u12 12) u60 60) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2358 109),(R Z5706 u60 60),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3081,Z6723,Z3081,Z3081⟩⟩,⟨⟨(R u93 Z1077 93),Z4374,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1856 98),Z5097,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2550 113),(R Z5847 u60 60),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3339,Z6915,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3451,Z7013,(R u65 Z31 65)⟩,⟨(R u88 Z1137 88),Z4450,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u98 Z1956 98),(R Z5166 u103 103),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u113 Z2603 113),Z5958,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3683,Z7161,(R u8 Z262 8)⟩,⟨Z1345,Z4655,Z1345,Z1345⟩,⟨Z2159,(R Z5310 u60 60),Z2159,Z2159⟩,⟨Z2781,Z6190,Z2781,Z2781⟩⟩,⟨⟨Z531,Z3883,Z7544,Z531⟩,⟨(R u93 Z1486 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2282,(R Z5574 u60 60),Z2282,Z2282⟩,⟨Z2979,Z6576,Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4175,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u98 Z1749 98),(R (R Z5019 u12 12) u76 76),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u109 Z2411 109),Z5745,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6771,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3498,Z7059,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u88 Z1177 88),(R Z4503 u60 60),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1996,(R Z5219 u60 60),Z1996,Z1996⟩,⟨(R (R Z2654 u20 20) u60 60),Z6016,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z306 8),Z3725,Z7266,(R u8 Z306 8)⟩,⟨Z1370,Z4706,Z1370,Z1370⟩,⟨Z2197,Z5452,Z2197,Z2197⟩,⟨Z2818,Z6250,Z2818,Z2818⟩⟩,⟨⟨Z564,(R (R Z4071 u12 12) u76 76),Z7618,Z564⟩,⟨(R u29 Z1502 29),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),Z5620,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,Z6632,Z2999,Z2999⟩⟩,⟨⟨(R Z959 u20 20),(R Z4223 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1789,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2492 49),(R Z5795 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3254,Z6854,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,Z7096,(R u65 Z118 65)⟩,⟨(R u88 Z1236 88),Z4546,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u8 Z2039 8),Z5240,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u113 Z2713 113),Z6088,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3767,Z7345,(R u8 Z366 8)⟩,⟨Z1407,(R (R Z4907 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2225,Z5501,Z2225,Z2225⟩,⟨(R u64 Z2848 64),Z6370,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4101 u12 12) u76 76),Z7778,(R u80 Z710 80)⟩,⟨(R u93 Z1535 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2330 45),Z5674,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3035,Z6683,Z3035,Z3035⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z4334,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1836,(R (R (R Z5051 u12 12) u60 60) u76 76),Z1836,Z1836⟩,⟨(R u113 Z2515 113),(R (R Z5825 u60 60) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 (R Z3285 u60 60) 64),Z6884,(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3618,Z7138,(R u1 Z200 1)⟩,⟨Z1307,Z4606,Z1307,Z1307⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5282 u60 60),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2762,Z6136,Z2762,Z2762⟩⟩,⟨⟨Z478,Z3847,Z7494,Z478⟩,⟨(R u84 Z1448 84),(R (R Z4924 u12 12) u76 76),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2244,(R Z5534 u103 103),Z2244,Z2244⟩,⟨(R u113 Z2921 113),Z6436,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z806 80),Z4134,Z7810,(R u80 Z806 80)⟩,⟨(R u93 Z1582 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2362 109),Z5718,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3088,Z6729,Z3088,Z3088⟩⟩,⟨⟨Z1101,Z4383,Z1101,Z1101⟩,⟨(R u98 Z1860 98),Z5109,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2555 113),Z5856,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3355,Z6951,Z3355,Z3355⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35205 ok35205)
