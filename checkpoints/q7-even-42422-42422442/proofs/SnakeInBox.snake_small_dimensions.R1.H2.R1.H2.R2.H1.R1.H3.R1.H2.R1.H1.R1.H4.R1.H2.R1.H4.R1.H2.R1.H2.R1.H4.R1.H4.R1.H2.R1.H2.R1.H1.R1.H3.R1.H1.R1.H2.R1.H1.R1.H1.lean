import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s14573 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 107763280150566) (lf 1106053) (lf 1106053)) (lf 9002839869819446395028) (lf 16443547813) (lf 8855247890182446678046)) (node (lf 96217938911367) (lf 4362592287) (lf 132507192107217) (lf 131955757547606)) (node (lf 101715094462613) (lf 1044949476249731208) (lf 925761) (lf 131955086458956)) (node (lf 8707709976289488486564) (lf 761939) (lf 3539325) (lf 90169483231246))) (node (node (node (lf 10000375941) (lf 134152767569976) (lf 10000375941) (lf 10000375941)) (lf 105015642742935) (lf 16577781927) (lf 8855355976573503766558)) (node (lf 12013707411) (lf 4362543153) (lf 16577880243) (lf 7822338316140471222316)) (node (lf 1302559) (lf 121509793800333) (lf 3490079) (lf 107761266884616)) (node (lf 131403384971407) (lf 761885) (lf 98966247473176) (lf 101165002326036))) (node (node (node (lf 13355901063) (lf 134156257230956) (lf 13355901063) (lf 13355901063)) (lf 12953526455) (lf 7315497005) (lf 123156980039726)) (node (lf 6641530511650192507012) (lf 1026932878649892996) (lf 17114783959) (lf 105565196386356)) (node (lf 1324114368627269638) (lf 132506252353737) (lf 3211577) (lf 135249057988616)) (node (lf 132503030849709) (lf 17114587351) (lf 7084324429206577840156) (lf 130851950936086))) (node (node (lf 3020136461) (lf 104466222563498) (lf 140203907735783) (lf 112163608428616)) (node (lf 118209782161559) (lf 57729259986953) (lf 958573) (lf 123157516910646)) (node (lf 59926403964965) (lf 134704470319253) (lf 3318163) (lf 8707610877302113878028)) (node (lf 64325255864357) (lf 1990887) (lf 131951865233436) (lf 1622086)))) (node (node (node (node (lf 1204359) (lf 101166881374256) (lf 1204359) (lf 1204359)) (lf 31339772796951) (lf 7047274567) (lf 100066161770526)) (node (lf 95668115988618) (lf 8523341871) (lf 132507191877809) (lf 95669054717996)) (node (lf 101165338640532) (lf 59928551710789) (lf 3408145) (lf 131955623329876)) (node (lf 8707709976289488437388) (lf 1810635) (lf 85772107743256) (lf 1163278))) (node (node (node (lf 13221666949) (lf 129755526299716) (lf 13221666949) (lf 13221666949)) (lf 9076653869361651925142) (lf 16175145191) (lf 139648580960286)) (node (lf 1220629) (lf 106115624304824) (lf 16443662549) (lf 8855392013067104190508)) (node (lf 10551960982613777367054) (lf 8707854107422429315212) (lf 3260709) (lf 129751499767816)) (node (lf 8781442908838841073806) (lf 14832804045) (lf 7084261378811794538524) (lf 96767089967126))) (node (node (lf 110511187370119) (lf 12416622745) (lf 132507057823949) (lf 116560312827956)) (node (lf 7822230220957885309060) (lf 1468229558448218118) (lf 16577650871) (lf 8855355988668131672116)) (node (lf 100067236438150) (lf 131956429430984) (lf 3408193) (lf 78074720927756)) (node (lf 131953275027628) (lf 6510321745) (lf 95667980976156) (lf 129753378816036))) (node (node (lf 95118293049483) (lf 4094074909) (lf 140203773452463) (lf 1671244)) (node (lf 7895918115861830975622) (lf 57729796874249) (lf 14093884494345342271550) (lf 109964048269376)) (node (lf 59926403915789) (lf 1098999269653364884) (lf 3178857) (lf 108861046964236)) (node (lf 99517816152213) (lf 7047258181) (lf 112160789856286) (lf 1933420)))) (node (node (node (node (lf 4630585349) (lf 129754184122416) (lf 4630585349) (lf 4630585349)) (lf 65424633159703) (lf 16040927463) (lf 7527136360068471586846)) (node (lf 3288457225) (lf 12953575583) (lf 132506789224625) (lf 7822230229749414133804)) (node (lf 1279072875734867988) (lf 59928820162573) (lf 3391773) (lf 139654083887216)) (node (lf 61026184060943) (lf 122060556353738) (lf 98966247473176) (lf 101164599672846))) (node (node (node (lf 9597689991) (lf 127556637229126) (lf 9597689991) (lf 9597689991)) (lf 35737953558581) (lf 16175145161) (lf 95669054717996)) (node (lf 46732801187861) (lf 46734412161093) (lf 16443416757) (lf 105564793733166)) (node (lf 122058542669966) (lf 6510223437) (lf 3457325) (lf 101164197019656)) (node (lf 1450033) (lf 6510338135) (lf 94568469331996) (lf 130851950936086))) (node (node (lf 109960357789828) (lf 417835) (lf 1080994218402152652) (lf 112162400469046)) (node (lf 47832447000599) (lf 1035945575462789254) (lf 16577896633) (lf 7896071254737473241142)) (node (lf 1035927981531652230) (lf 16309199059) (lf 3375445) (lf 82472767504396)) (node (lf 12282405043) (lf 15101313244) (lf 7527136358968959959068) (lf 1441840))) (node (node (lf 774704907278172292) (lf 499741) (lf 1144046262788341934) (lf 139651667968076)) (node (lf 7896026205551422750854) (lf 114912455614601) (lf 140204243140798) (lf 123158187999296)) (node (lf 97318390292621) (lf 12618104422856248672278) (lf 3252619) (lf 129751768203276)) (node (lf 134702591025317) (lf 15906709733) (lf 139648580960286) (lf 130857453863016)))) (node (node (node (node (lf 9463472261) (lf 108863999754296) (lf 9463472261) (lf 9463472261)) (lf 135802102669479) (lf 16577847527) (lf 7896107270340352737310)) (node (lf 5436219401) (lf 17114325175) (lf 1085498367650955440) (lf 105564659515436)) (node (lf 120956816359564) (lf 112713566560397) (lf 3359007) (lf 81372987424776)) (node (lf 91277957943850287122169870) (lf 761941) (lf 131951596797976) (lf 127552879132686))) (node (node (node (lf 10134610055) (lf 127557308317776) (lf 10134610055) (lf 10134610055)) (lf 106115288719541) (lf 16040943787) (lf 131952938975276)) (node (lf 117108525703317) (lf 125908377247941) (lf 17114783987) (lf 116559910174766)) (node (lf 125906229502117) (lf 7584096337) (lf 3375413) (lf 127552476479496)) (node (lf 4362477613) (lf 8523603999) (lf 1277980) (lf 108861718052886))) (node (node (lf 9597722763) (lf 1548459) (lf 1957999) (lf 1572928)) (node (lf 100615985504407) (lf 57729259987013) (lf 135256306679992) (lf 112162400469046)) (node (lf 11745452171) (lf 64327135043605) (lf 3408215) (lf 114358605185036)) (node (lf 16308953267) (lf 1892581) (lf 112160655638556) (lf 1507384))) (node (node (lf 918828892453707908) (lf 12685058221) (lf 7584210993) (lf 1966192)) (node (lf 31337759301641) (lf 128106595131529) (lf 1040481) (lf 9371900858127027437632)) (node (lf 103915728511117) (lf 999917328870719638) (lf 3391869) (lf 82472901722126)) (node (lf 134702322458773) (lf 16443613413) (lf 8855211861385427648542) (lf 129753378816036))))) (node (node (node (node (node (lf 1138821) (lf 129753513033766) (lf 1138821) (lf 1138821)) (lf 9002857884217955877012) (lf 15369543845) (lf 7084369466302363254814)) (node (lf 783713206178758790) (lf 4228309039) (lf 132507192107185) (lf 131956428636256)) (node (lf 101715094462601) (lf 15772262603) (lf 794689) (lf 139651667968076)) (node (lf 8707655931444491223180) (lf 1558297154291384394) (lf 3383707) (lf 91268994875406))) (node (node (node (lf 11074117765) (lf 108864805060676) (lf 11074117765) (lf 11074117765)) (lf 135801968320663) (lf 15503777959) (lf 116558836432926)) (node (lf 14161191059) (lf 11806208975238779568176) (lf 1108019665060905138) (lf 9371864818334892130348)) (node (lf 1288081172555022350) (lf 130305886822541) (lf 3178789) (lf 108860778528776)) (node (lf 131404458745999) (lf 15101305045) (lf 105563317338136) (lf 1212436))) (node (node (node (lf 13356032135) (lf 134156391448686) (lf 13356032135) (lf 13356032135)) (lf 12416639129) (lf 110016382146554406048989228) (lf 131953073193006)) (node (lf 7822122132367603810436) (lf 1026937276696404100) (lf 17114783927) (lf 109963242962996)) (node (lf 1324114369164140550) (lf 1080987069898653896) (lf 3277113) (lf 5534662810227242549260)) (node (lf 132504104607919) (lf 14967038111) (lf 7527046286976412385308) (lf 134150485868566))) (node (node (lf 5167620109) (lf 4362575925) (lf 132507192058031) (lf 1638472)) (node (lf 118209782210711) (lf 57729796874309) (lf 892989) (lf 131953610063926)) (node (lf 26941055082509) (lf 134704470204565) (lf 3375457) (lf 96766418878476)) (node (lf 93091568025198314593337364) (lf 1990891) (lf 139648446742556) (lf 127556637229126)))) (node (node (node (node (lf 1204363) (lf 107763951239216) (lf 1204363) (lf 1204363)) (lf 34638441930775) (lf 7449927751) (lf 8855256897381701435422)) (node (lf 95668115988614) (lf 8523341855) (lf 132507057856721) (lf 8855220876281263800364)) (node (lf 828746454143238280) (lf 59928820162629) (lf 3457297) (lf 139652204838996)) (node (lf 1433647) (lf 1827027) (lf 6715317487938654404632) (lf 129751902421006))) (node (node (node (lf 13221798021) (lf 130855037943876) (lf 13221798021) (lf 13221798021)) (lf 9076626847213796245654) (lf 15638257865) (lf 8855392005370522796062)) (node (lf 29139004497941) (lf 106115624304816) (lf 16443662517) (lf 9371900847131911159852)) (node (lf 104464276177038) (lf 1712209) (lf 3309861) (lf 90169080578056)) (node (lf 8781505959783715651726) (lf 14832803997) (lf 7379409283991684235292) (lf 101165136543766))) (node (node (lf 110511187370117) (lf 12953526425) (lf 132507057823917) (lf 123157382692916)) (node (lf 1237015) (lf 126458200129735) (lf 135805995245751) (lf 131953475846196)) (node (lf 126456052433063) (lf 1080987069898653896) (lf 3547567) (lf 8707502790911056789516)) (node (lf 131954281685166) (lf 1585320401457348688) (lf 7527082315773431414812) (lf 96768163708966))) (node (node (lf 95118293049477) (lf 499765) (lf 1144046262788374758) (lf 116561923440716)) (node (lf 7896026205551489900690) (lf 114912455614661) (lf 140204310388927) (lf 112163071557696)) (node (lf 90673421238059478307651596) (lf 9003002017000365523092) (lf 3244397) (lf 8707754992490189996044)) (node (lf 134702322573461) (lf 7047258149) (lf 1294366) (lf 1949806)))) (node (node (node (node (lf 2483200005) (lf 134152230699056) (lf 2483200005) (lf 2483200005)) (lf 93696104730989123407855638) (lf 16577798375) (lf 105563719991326)) (node (lf 5436219407) (lf 17114341567) (lf 1085498367919587536) (lf 8855247897879028072492)) (node (lf 1279072875734867980) (lf 59928551661581) (lf 3440925) (lf 76974940848136)) (node (lf 61026049810471) (lf 6510321741) (lf 100065759117336) (lf 107761669537806))) (node (node (node (lf 10134560903) (lf 129755660517446) (lf 10134560903) (lf 10134560903)) (lf 31339772813337) (lf 1080992019110461640) (lf 105564659515436)) (node (lf 86321931657363) (lf 46734143692805) (lf 1103514964915290292) (lf 8855301942174068244526)) (node (lf 1315106070263595045) (lf 7583965261) (lf 3359023) (lf 107761266884616)) (node (lf 3288719405) (lf 8523620447) (lf 95667980976156) (lf 96767089967126))) (node (node (lf 900803497552822404) (lf 1414164371881738282) (lf 1080994218402152620) (lf 1490998)) (node (lf 47832447049751) (lf 126458200121478) (lf 16577798329) (lf 9371810780636921724982)) (node (lf 3154485291) (lf 14295916691) (lf 3391829) (lf 8781325796003048243212)) (node (lf 12148170899) (lf 123709958095056) (lf 105563585773596) (lf 127555160834096))) (node (node (lf 918820095354028164) (lf 12953559221) (lf 62129856946281) (lf 1736788)) (node (lf 1253401) (lf 128106595147913) (lf 140203706269886) (lf 131954281152576)) (node (lf 103915728511141) (lf 135804653068487) (lf 3449251) (lf 135249326424076)) (node (lf 134702591025301) (lf 16443580645) (lf 7084324430306089467934) (lf 91270471270436)))) (node (node (node (node (lf 10000343173) (lf 114361557975096) (lf 10000343173) (lf 10000343173)) (lf 135802102669463) (lf 16040911047) (lf 112160789856286)) (node (lf 1225023082331226124) (lf 12819226783) (lf 1085497268139327664) (lf 9371810775139363586092)) (node (lf 120958896808084) (lf 130306155323589) (lf 3408159) (lf 82472499068936)) (node (lf 97318524510375) (lf 6241820701) (lf 139648178307096) (lf 130851414065166))) (node (node (node (lf 11208351879) (lf 129756331606096) (lf 11208351879) (lf 11208351879)) (lf 101717107974297) (lf 1071986469458493610) (lf 105564793733166)) (node (lf 117108257235077) (lf 117111747289221) (lf 16577880279) (lf 117659421818926)) (node (lf 98967590576260) (lf 123709085556937) (lf 3391797) (lf 129751499767816)) (node (lf 7583703085) (lf 15101321431) (lf 116558702215196) (lf 114359276273686))) (node (node (lf 11476787339) (lf 1564851) (lf 69826572574767) (lf 123158187999296)) (node (lf 118208171548823) (lf 40136939708425) (lf 16510779576) (lf 7896125297933001785398)) (node (lf 15772016811) (lf 12544308438262509879364) (lf 3424599) (lf 1146892)) (node (lf 1089971177462849682) (lf 1925349) (lf 7822338307344378200092) (lf 108864805060676))) (node (node (lf 1171471) (lf 12685058205) (lf 7584194609) (lf 2080894)) (node (lf 31337759285257) (lf 128107132035209) (lf 1040449) (lf 9371909865326282195008)) (node (lf 130304007577741) (lf 1108007568553951382) (lf 3416479) (lf 82472901722126)) (node (lf 6936804533563976614036) (lf 15906676933) (lf 9371720695450234617886) (lf 130852890460196))))) (node (node (node (node (node (lf 1204357) (lf 130853024677926) (lf 1204357) (lf 1204357)) (lf 9002857885867424645268) (lf 9003074085041038983332) (lf 7379517371482252951582)) (node (lf 86871016292486) (lf 4228309023) (lf 132507192074449) (lf 139653010145376)) (node (lf 101715094446217) (lf 13758980235) (lf 3449251) (lf 8855392030659290234956)) (node (lf 8707709976289488486540) (lf 1827037) (lf 3506559) (lf 96766553096206))) (node (node (node (lf 13221601413) (lf 114362363281476) (lf 13221601413) (lf 13221601413)) (lf 7010591510958326464662) (lf 1621357445551800420) (lf 117658348077086)) (node (lf 12013723795) (lf 869299194305118384) (lf 2007157) (lf 131952938975276)) (node (lf 1288081174635470870) (lf 8707854109071898132676) (lf 3195173) (lf 1114120)) (node (lf 7010555477762724118670) (lf 15101305037) (lf 8855301930079440338968) (lf 130851816718356))) (node (node (lf 1122313) (lf 106115288703129) (lf 132507057873101) (lf 139649654702126)) (node (lf 7822230220957885309074) (lf 1026937276964839556) (lf 16577781975) (lf 112162266251316)) (node (lf 100617059360903) (lf 131955422757064) (lf 3359035) (lf 78074720927756)) (node (lf 132504104607917) (lf 17114587295) (lf 94568469331996) (lf 96768029491236))) (node (node (lf 5167751181) (lf 4362575901) (lf 140203907735727) (lf 131954818023496)) (node (lf 118209782145159) (lf 44535120437257) (lf 1711431637323710524) (lf 9371900852629469298742)) (node (lf 59926672416805) (lf 1098999269653364932) (lf 3408225) (lf 107761535320076)) (node (lf 93091568025196665124454420) (lf 133056612319460) (lf 8855392004271011168284) (lf 129756331606096)))) (node (node (node (node (lf 80273610948740) (lf 108863462883376) (lf 80273610948740) (lf 80273610948740)) (lf 31339772698647) (lf 7986798631) (lf 9371765731446508404766)) (node (lf 1006739465) (lf 12953575607) (lf 132507057856689) (lf 9371729710346070769708)) (node (lf 101165338640520) (lf 44535388872717) (lf 3424537) (lf 131955757547606)) (node (lf 26941189316623) (lf 1827019) (lf 86871619387416) (lf 130851414065166))) (node (node (node (lf 2617434119) (lf 134153572876356) (lf 2617434119) (lf 2617434119)) (lf 9076653869361651826838) (lf 16175145189) (lf 8855401012569777553438)) (node (lf 46731190542357) (lf 106115624272048) (lf 16443547861) (lf 9372026947921477763116)) (node (lf 122056462221454) (lf 53331750395977) (lf 3162407) (lf 91268592222216)) (node (lf 8781505959783715618958) (lf 14832738461) (lf 7822131141761518780444) (lf 1228822))) (node (node (lf 83572078723204) (lf 864792845495992472) (lf 132507057627309) (lf 131953475846196)) (node (lf 30238650343447) (lf 117661167575174) (lf 9372058511608756486326) (lf 139650057355316)) (node (lf 126455515504774) (lf 5839167571) (lf 3293509) (lf 5534689831825006821388)) (node (lf 131954281685164) (lf 123709958095056) (lf 98966515908636) (lf 1359910))) (node (node (lf 112711552835717) (lf 4094009373) (lf 1080995317913796782) (lf 123158993305676)) (node (lf 7896026202252887867526) (lf 128106595147973) (lf 140204243271902) (lf 9371864829330008408128)) (node (lf 90673421238057828838834188) (lf 1761367) (lf 3285391) (lf 114358605185036)) (node (lf 103916265447573) (lf 7852564517) (lf 123155906297886) (lf 1998964)))) (node (node (node (node (lf 4630683653) (lf 135251742343216) (lf 4630683653) (lf 4630683653)) (lf 93696104730988573316399126) (lf 15638257863) (lf 7822284265248361283614)) (node (lf 3288440841) (lf 12819292335) (lf 1085498367919587504) (lf 9371765739143089799212)) (node (lf 103914386137229) (lf 114912724082885) (lf 3473693) (lf 78074452492296)) (node (lf 61026049777679) (lf 794717) (lf 1245208) (lf 108861181181966))) (node (node (node (lf 11208302727) (lf 130855172161606) (lf 11208302727) (lf 11208302727)) (lf 1405154423445291032) (lf 7315742795) (lf 112161729380396)) (node (lf 117108257235091) (lf 11953940561512800755716) (lf 2023543) (lf 9371810776238875213870)) (node (lf 1315106069726666756) (lf 6510223433) (lf 3457327) (lf 108860778528776)) (node (lf 4362477615) (lf 6510338079) (lf 98966515908636) (lf 101165136543766))) (node (node (lf 109961364447366) (lf 1564861) (lf 1080994218401956012) (lf 131953610063926)) (node (lf 87421443301523) (lf 1646665) (lf 16443580601) (lf 7896107283534492270646)) (node (lf 11745468587) (lf 16309215443) (lf 3424597) (lf 90169349013516)) (node (lf 16308936883) (lf 15101313232) (lf 7896071240443822080028) (lf 129754184122416))) (node (node (lf 918828891447050372) (lf 12953559213) (lf 7584211053) (lf 1753174)) (node (lf 13745439023113) (lf 128107132035269) (lf 1148553160883421374) (lf 139650862661696)) (node (lf 97318390243469) (lf 135804116066455) (lf 3187075) (lf 8707908114877520871436)) (node (lf 103915996881045) (lf 15638241477) (lf 7527046288075924013086) (lf 96768029491236)))) (node (node (node (node (lf 11074084997) (lf 129754720993336) (lf 11074084997) (lf 11074084997)) (lf 100617327796375) (lf 16040911015) (lf 7822338308443889827870)) (node (lf 1225023082331209736) (lf 17114325167) (lf 16577896691) (lf 9371846803936382615596)) (node (lf 120958896808076) (lf 114912724033677) (lf 3440927) (lf 82472499068936)) (node (lf 131403519221927) (lf 761933) (lf 95667712540696) (lf 135249460641806))) (node (node (node (lf 13355835527) (lf 130855843250256) (lf 13355835527) (lf 13355835527)) (lf 12416639157) (lf 7584194637) (lf 112161863598126)) (node (lf 117110136316053) (lf 1026937276964864197) (lf 16577880247) (lf 131953073193006)) (node (lf 125355869642884) (lf 132505178579145) (lf 3424565) (lf 130851011411976)) (node (lf 7583834161) (lf 17114603743) (lf 131951865233436) (lf 127553416003606))) (node (node (lf 909820592747806859) (lf 1564843) (lf 140203907735787) (lf 131954281152576)) (node (lf 100615582834823) (lf 57729796874311) (lf 16510681272) (lf 8855355989767643299894)) (node (lf 1053937981860438154) (lf 12544308438262509879316) (lf 3359067) (lf 129751768203276)) (node (lf 1482805) (lf 1990885) (lf 8855355975473992138780) (lf 1605700))) (node (node (lf 3154370575) (lf 12684992669) (lf 7584161841) (lf 131955623329876)) (node (lf 1261038683667218452) (lf 1044945627757707400) (lf 8523751489) (lf 9372026958916594040896)) (node (lf 103915460010125) (lf 1108003719927611542) (lf 3441021) (lf 8707538820807587446798)) (node (lf 9002857885867424759972) (lf 15906676901) (lf 95668115193886) (lf 134151425392676))))) (node (node (node (node (node (lf 1138823) (lf 134151559610406) (lf 1138823) (lf 1138823)) (lf 1499191) (lf 7986815079) (lf 7527091324072197799966)) (node (lf 95667109314694) (lf 4228243487) (lf 132507192074417) (lf 139654083887216)) (node (lf 84122707067016) (lf 1679437) (lf 3482023) (lf 9372026965513663807564)) (node (lf 8707709974640019669132) (lf 1810643) (lf 5829873772398985314328) (lf 114358739402766))) (node (node (node (lf 11074183301) (lf 127556503011396) (lf 11074183301) (lf 11074183301)) (lf 9076653869361651925158) (lf 1621353597059760200) (lf 131951999451166)) (node (lf 945853788350218387) (lf 869299194305118384) (lf 7852433461) (lf 139649520484396)) (node (lf 1288081174635470862) (lf 8707854109071898132620) (lf 3227941) (lf 127552476479496)) (node (lf 8781505959783715651750) (lf 15101304989) (lf 131951596797976) (lf 114359142055956))) (node (node (lf 4899151881) (lf 12953526453) (lf 132507057873069) (lf 1474612)) (node (lf 7822230220957683957892) (lf 1630279) (lf 16577781943) (lf 7822338320538517733428)) (node (lf 127005875364007) (lf 131956429430988) (lf 3391803) (lf 7674485122781442850828)) (node (lf 105564995961004) (lf 1843297) (lf 9371720694350722990108) (lf 1343524))) (node (node (lf 42334217805837) (lf 4094074925) (lf 140203773485231) (lf 139651399532616)) (node (lf 6715326495144419672198) (lf 57729259970569) (lf 8523800687) (lf 8855401025763917086774)) (node (lf 59926672416781) (lf 990909030104334484) (lf 3514795) (lf 8707745985290935238668)) (node (lf 101716973740181) (lf 1876069) (lf 105563719991326) (lf 1900648)))) (node (node (node (node (lf 2483101701) (lf 127555160834096) (lf 2483101701) (lf 2483101701)) (lf 65424767508519) (lf 6912794663) (lf 7379562407478526738462)) (node (lf 3288457229) (lf 12953575599) (lf 132507057660081) (lf 98967589650476)) (node (lf 101165338624136) (lf 59929625501773) (lf 3375389) (lf 139652339056726)) (node (lf 61026184060967) (lf 1728715) (lf 94568200896536) (lf 96766553096206))) (node (node (node (lf 4765048839) (lf 114362497499206) (lf 4765048839) (lf 4765048839)) (lf 1515577) (lf 15638241481) (lf 9371909846634584522782)) (node (lf 46732801155093) (lf 106115490054320) (lf 16443547829) (lf 100067235512366)) (node (lf 122058542669974) (lf 62128917192781) (lf 3309863) (lf 96766150443016)) (node (lf 8781505959233624260750) (lf 1826911) (lf 8855148809891132719132) (lf 129752439291926))) (node (node (lf 900803497552822404) (lf 516139) (lf 130307497500845) (lf 139650057355316)) (node (lf 47830836387863) (lf 126457260597382) (lf 16577896681) (lf 105565330604086)) (node (lf 126456052375686) (lf 14430150867) (lf 3293511) (lf 81373255860236)) (node (lf 3691421747) (lf 123709958095056) (lf 100066027552796) (lf 130853024677926))) (node (node (lf 112711552966797) (lf 499757) (lf 1144046262788374702) (lf 131955086458956)) (node (lf 7896026205551489900678) (lf 128107132035271) (lf 140204243271870) (lf 116561118134336)) (node (lf 97318390292645) (lf 65426780905495) (lf 3482023) (lf 127552744914956)) (node (lf 101716973625493) (lf 6778560549) (lf 131951999451166) (lf 2015350)))) (node (node (node (node (lf 4630814725) (lf 107764488110136) (lf 4630814725) (lf 4630814725)) (lf 101717107957911) (lf 15638257831) (lf 9371810767442782191646)) (node (lf 5436219405) (lf 12819292319) (lf 1085498367919390896) (lf 7527136367765052981292)) (node (lf 103364630315148) (lf 114912724082829) (lf 3522845) (lf 78074452492296)) (node (lf 91276186993368266130636814) (lf 6510321693) (lf 116558433779736) (lf 114358739402766))) (node (node (node (lf 13355786375) (lf 134153707094086) (lf 13355786375) (lf 13355786375)) (lf 1405158271937314840) (lf 16040960235) (lf 1409068)) (node (lf 99516339658901) (lf 125907571875973) (lf 69826975031351) (lf 112161863598126)) (node (lf 1315106070263537668) (lf 7583965257) (lf 3506479) (lf 114358336749576)) (node (lf 7583703087) (lf 6376054815) (lf 112160655638556) (lf 107762206408726))) (node (node (lf 109961364447364) (lf 1548467) (lf 1080994217999302828) (lf 139650191573046)) (node (lf 100615582834835) (lf 44535120453701) (lf 16510779624) (lf 9371846809433940754486)) (node (lf 15772000427) (lf 1089988771796639890) (lf 3359063) (lf 96766418878476)) (node (lf 12282388627) (lf 15101296848) (lf 9371810766343270563868) (lf 130853695766576))) (node (node (lf 918828892453707914) (lf 12953559197) (lf 7584211049) (lf 1835104)) (node (lf 31337759301653) (lf 114912455598217) (lf 1040497) (lf 7896161332227578953792)) (node (lf 130304007577765) (lf 1108007568553951430) (lf 3219847) (lf 81373390077966)) (node (lf 134702859460757) (lf 15638241445) (lf 94568603549726) (lf 107763145932836)))) (node (node (node (node (lf 13221568645) (lf 130854232637496) (lf 13221568645) (lf 13221568645)) (lf 135801968418967) (lf 16577781959) (lf 7896125284738862252062)) (node (lf 10134659219) (lf 17114325151) (lf 16577880275) (lf 112161729380396)) (node (lf 990895282651824268) (lf 130306155323533) (lf 3473695) (lf 101164197019656)) (node (lf 131403519221903) (lf 6241755165) (lf 7527082313574408159256) (lf 82473304375316))) (node (node (node (lf 11208417415) (lf 134154378182736) (lf 11208417415) (lf 11208417415)) (lf 106115288719513) (lf 7584194605) (lf 1425454)) (node (lf 117110136283269) (lf 954875284611965060) (lf 17114783975) (lf 139649654702126)) (node (lf 125356406513796) (lf 132506252353741) (lf 3424567) (lf 134149546344456)) (node (lf 106114751783085) (lf 15101321375) (lf 139648446742556) (lf 129752439291926))) (node (node (lf 1155085) (lf 1466539) (lf 132507192090799) (lf 139650862661696)) (node (lf 118207768879239) (lf 44535120453641) (lf 16376463544) (lf 9371864823832450269238)) (node (lf 1417261) (lf 102762974726246480931749908) (lf 3391835) (lf 130851279847436)) (node (lf 31339638464533) (lf 1925351) (lf 9371864809538799108124) (lf 127556503011396))) (node (node (lf 96217938911371) (lf 4362592311) (lf 132507192107241) (lf 139652204838996)) (node (lf 84122774184073) (lf 1044949476249747592) (lf 925793) (lf 9371864833728054919240)) (node (lf 6936768500368374268044) (lf 1108007568553853078) (lf 3473789) (lf 9002686725987477143566)) (node (lf 9002857885867424759956) (lf 16443547845) (lf 98966650126366) (lf 101166210285606))))))
set_option maxRecDepth 524288 in
private def p14573 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x24be22086a4925b0a3c1554889874e2222495c3bb07a124a61d183d090df21bc48c414b882e052a493c41f118d24960bf815708a1248e1f1845090a30a3411c88508277009c09d454d874e153244fc3a70239215e02082cc847f0a3411f82a88a17019403e81b3024e227c182c50b0a3d0bce17983048a4b0fb40f08524881f00e442b4141881e0502050c0a103b524861de84f091870f84461491f804604f248cc41108650bb61fa82ec8807100c48c4115804204520fcc027080207e248ec025057d246e201802b0589057621c815c923300ac161491787ea0bd446f452d805214b246fc02511bd0fb60f083ec922b010444243ed87da04da181c3030875244e20a84329223074411445258a4a08d2487c59909ee166a00ac01503be04da486c1d1052a08a2485c38506f5242613c8868920f0fdc09e490587160f3a481c0330099240607f804c91ff100c09f418584ba061247ec2fb092210ca47dc403027923e600e813a8adb00dc2b648f7816e09ec1d6811a884310840a648f582b60f921b1c363058923ce1ef845091e30a4415548ef89620d92476c38b06cd23ae43884cc842f085c07648e988360b4a36ac3a306cd186614f83c5026118163028619019a1b52302c0d1019e1812473c01f11cb0fd4160488984ee046a430c03500a1102e01a840a825b0efc096452d86c614b22c1c03705990c1601b888880bb0c1402e447f88fe10ca2bdc03300a1127626f849d09b915ce1fd82c08adf0efc0984119874e04622afc38b06d1102e0ce841d0299088e20582228abb0064026454b8536218228bc54b0a2d142e2b7850a8a7b15cc29e45478af6151a129c57b04a50e0e2c1855d0705151e2af838284a7151c12948e387c6114a470c41b059521b6147886c919b107c46648df863a0b0246ec34f06ed07ae24e84cc831307ac1304183830609640c448db801601c246cc03711af106c16748d5886e11420f6c3fb03d9217614a885c91a700d410c48d181da002c04344f5878213d243bc419086e0f92431c04d0006021a2a9c57b0aa50dfe43182a28593010c43b4223859206541bf4151807e088c0a848cf807a0b4a10cc42104312336020837505a1232e1d4836891931054463c037059d0f4e1de83d28a8b160c2a28252918b0a4c15548c387c611b22b6c41505e60b3a115c4c90455014e07f80528ac3006c026454f87560462190c3db08d907b6012832083cf07b40f3826086430c8c160431986420c641c842c988160b22297c4b907c90bb61768432843308640a7440d820215b2108c5110a35045608a80c682871034108814286ff153c1bf814082f30a7c1e2812e82e305e40b8826086ff1584297437d86fa0e2c1bf48838086220a116c34f06f508ae115825b04592306002800101cd22fe00080e8840b130426180ea8403081412b8200917b0e8c45dc3bb079d21d60218874917302e41d58368916f140c27d8684916b0064026800700e903be3ec80fb0f4503ae077800901d5223e261888e9167008c09d48b18f461f6407b87ac8aff027c060445786820f5222ac45707b61152298c57f084f15bc29844098812109a0ccc153033122be02c8070907b027c0744473907a20e4239883a915b0164041489980b201d2250c4a103b50546210815087af0a3c44c43d587ae0e141ea453f8ae614fa455c05900e50d461a884a29153016404248a7851e0a92452c1d104c11e1e20e83e48eb311bc2b4474582aa06922bec57d0aab15cc2aa449f87ca127c1c8404f8066013a04bc46d02aa0982009c1df07d6004c09b40938126025c047878681271d1404987589147027c06148a1825e0a7c14d808a80f30f1414f84f280ef01dc0018078913f0cc404d40d9852e036244ec285019a049224dc431067a126a44dc3bd092922660aa81bf0355125614984f2855f0dc4282851c8193070c24a40c5818a001406442ad803a10040f8813e80af0abc12a82ac80ab015c0008054912f00a415f4879808221e244ac4b909e20e2c251486d837e21b2286c5730a1921e61ba887889eb0a7427a489387ea0af2448c3f70865108e211814c83f307e409f488f853213ba446c4890115222e20b814c91131054168454183a2089a292c5250a8115b604f80ec8a8715b42a14577880600ac16045258aee1492443c2ef110b1054167487d8836108c0d3451990fa1462441c423059d220604f80e690ff0cec1e7484b874e212a43ec5830ac502ee05a80bb001921ee0aa81aa908f0eac4234879883e0b4a43bc42305a515c61a7836a8ad715c42b548758846053a2abc5830aad156e28885648a0b14142ad454d84ee0472295c54d0ac214aa426c3ad109921ce0aa81a690e30f841f1846a90df0f641ed846a90db09d4152486b84be06ba434c1550309219e12c81ae90cb00c402880030109141e283850b0135218e2a485118af61442430c081026114ee2bd853a90bf0d341b8485d83a2216e0aa827904c121661d081108aeb09ec05b811a81b30364097452d87fe0b0a238c52308df15d4296408b88de0f7c23840898112001c04545358ade14d2299c5830a65215e04f800c90ab0d3c1b445798af615e2429c031010916162c185188acf1614290c5670a41214613982a4909f09e40c0484d80de212e13e811c9093026c284c5110af61422423c0b9023521161cb82650221) (q (ReplayFast.packedGroup 6 0x12c405e409d80c602744c8496992d20aa20f1c26303c5284e05789748427147429f821284cf054c133825291e309dc4784213839e08cc10944e584d61392508c4c909b51f4e23b87d2941f002c0048086941b09d449b4a0b80420302504c1d9044d07ae26e81eb09bd281e005800500e5281600580729407132426e4a01803201ca07ec0cf01f9236e12b82288f97008446d811483431f2c289415d834205724ffc3f7027d0d460ec84a906a127f61fb8182873712b426f411184d20e6c058811093570a144d549fb814a076a4fcc02b11fd27de0e188a68a7b14f428e49f5800a002402643b9895a0f921d0c3a104e20ee40a0475f88ea1d7a4f0c9ef13c201d24f9c001018527c63cb876d011a1cda013c1ff004e07f24f7c007000201d24f6c61905360aac0cf807892b709ec05b853112b508061fb83f3040105ae21f816a93d7074425784ab028d10760d581a5083a053a4f4c001010d269e001804c82bb016c0ae491f8a3a1f2e28680fc8a6309bc48f81fa84df07ec20081fe82d709bc0b5853109c916061db87ca873b0e7421e84e48a1306cc0a985088a2f10c426f432587520c92284c26f129e14c44d343b98a2e1602104c2090a890a2628782890b0a0ee2157c3b7055d0276284809c93cf0e6c4f349db8aba00644ed49e7815a04424f2c031006a0692238c4710cb5271e14882a890b309c44c844bb84e221621aac355097612ac4e347cb869a0aba2c0c58109c904c6097803902611e161c5812e832b1f2c3c281950fad020e018804d0006020a481c8c1120507a60f4826090c700c443149e3803205fa4f0c00501d9277e01a842093bb00d40a7478f8ec61cbc046878e93b7001c03949c3853a270a231c4c3132d112e22584628427033410949d9883213321bfc51b136109fe13f837f1321275e12e818693ab09944c849d3870e0de24e6c29d078a01e40cf8130939311a423383e4938711a423389c2936f096c0fd485b838227322bdc279027212bc0fe43b9877226da283c03100a10946283851e842b043c2bd8108824f0a1c09341d383a6216a0cbc19704a20852040c081139126c603e82871361274625783e4931b01e422e898c915b22b40008898939f04c402c89b48a6714cc28749cd931e12fc232888f053a05544e0432187b20c820a6c03f029923464cb84c311a1272e04281ae939301fc00649c783aa128a09ec1fd03fe009c09e489583aa12ac44a44f5898213d24e2c4af09b1270e42d81d507c927060d389c30355086608d89c10239008e0118906807700ec10c49c38076053a4e0c02100e926fe08e811b004222624dec431092526ee21884989373075413049b780fa049a0abc26102ae0f924dac12f026200e404348d1878a0a7c4cb812f0262130401c88d09367002c0764471836a1902099c4710265269e22089a693630edc09349af88ce0c0a4d6c157087526ae06983b70249051e1f289a9028e089a4d4c4bd098e0f924d3c06502d5118e13c81c1027205540c0445f88be118c1f2450b850e142a4cac3b110bd25f61db897c926709a44994217814a085a4bdc26d12f505061388994805f00bc0a042ed882a0bb24a7c26f129d23ee148856e908f09dc423436387fe0d8a473c02b11f50be617c88e690ef0a4c24a887709e1269614880da92f70e7c4bd49a3877e0f420f6c57703da05fa4d0c4bd098e11124cfc3bd053213c24cec3a5067e0f324c8c39f1321212e13e884a9337119403c42af855e04924ccc3b7019e04924cbc3c5053e13c249fc1a70356016449f49958742044a4c9c4c109b526460318112931f0a7423284ee8a5f12fc297498d853e0f1403c84f108c214ba1b1c02906c525fe273867a88d7000416743ef88d6130449a42b587de005c15a4223805e088a09ac01707de04d216bc2d70cc514ae1f8897e856b0ad42958134802b0fbc00a498b863615da4c4c4d106f5261e20c846c88a70f7c229498589220d12211c01900a1010e021842288ff0fc4208847e93070fec00f82f713051e1e014857e886f10dc3c3498386360b024c0c417086525fe245843292fb033c091497b80ce044a222c44508920f921e1c3fb07f20d9214bc3971265038e14b83c301c604ba4bcc39712ed036e1e180db025d25de1368061022525d61a6835c87c70f8c2594973853a06b626083c109e106a60d6825d0351153e05c854e92b709ec4ad497187fe135a279c46509e525be1de84f3853a13ca2bac3a70ae925b6149895e92d703c408642a585260a924b4c28f0391259e00d805092cb0a3c4b1c24b12a525860d8893c89d30e1c1bd428b87720a2c25b84e892bf09cc12282a892bb0a4c154495b816e045a2b3c273055113a606984e90ace04a24acc28f0a6f091c15445218a4214da4abc277126d25561d1892a92a709dc1544951851e070c155453983c6151429c494f88820e74272494d88ca223a223c44b088e0f924a5c1c5118925261fd82c290970e9c4254947877a0f42425c84b0236008403480b300190d4e1ff82c0814f0d4c053494584960aa2496c275037e24b24a1c34f06f125060e2893c817b02f40ff493f80760032491c3dd124524f6125805692770d141ea41ef83de009c09f488180822202475c41911d524e61468241054903661df80d8926f0a3412082a8926b107c165493381560442498c34f06c9) (ReplayFast.packedGroup 6 0x3ec3cf4269872e09a2157c381055d15a614989628aa30a742a8455b853e06b2029c0af00a509a61e5855b04d1146628c83ca8acf26dc153455188ca06aa29bc2730a6d151616d87268a6f074411c81fe8a4f074411c828d0449149614885368a4709cc123895c89e30eec1bb44e78966137a1f6c3ed1019138e1dd837888f70a3c3a2446f877e11b61d383d088870dbc3a8443584ea252a206c80b05b62032204c1c11211081e139820687df09cc15543ed902a0dbc3d943e9815e02ac2dd43e78c9216d40568590879f09dc4a843738fa21c940488788855b0e8c1e741ef855a07ba1aec4e70e2107be0f788ca869700cc4804343916e197c27c865a833b11bc2b4819c860f100c19d891a85430cfc11bc0770eb500d601a89b2841b0ffc5164207848e27da0cec3e905b2102208bc277022d05d613a81c5055504de2098432826b0a4c2784133877e0a440974053819a2274119891e804700cc00d8052802f0dcc49a401582ea008a008c00f06ba004426783f10819004620984cf09a60f9c1ed842f07ee10b41f883f5002a0d0c00780110266148c294846f0a8604d40ce8017026e20744208055039603cc0c58525005e081c4ee8802826f133c269842f07ee0fc400a8343001e10b4099852308de14a42a18135026e11d440f81cb0816062c01787fe826f133c269842f07ee0fc400a8343001e10b4099852308de14a42a18135039604dc0c5802f08ea201c2058842826f0fdc21683f1002a0d0c0078413099e134c1f383db085e0fd400881330a4611bc2948543026a067400b8055039603cc0c58525005e081c09b419d860e102c0e587f3031600ba09ac13509c211ec40941358ff22074420881103c20a8411b80f300a904ce20984cf09a60f9c1ed842f07ee10b41f883f5002a0d0c0088133026a1fe440e8841002e0fb209ac13508f61fd209ac017026a059440483ed102504ce20984cf09a60f9c1ed842f07ee10b41f883f5002a0d0c00881cd02be04d43e34011902e1fdc414882d08ea11ec0f0882b10160fbc41181cb039a06740af8132801f0d2c1a183f507e210b41fb842f07b6134c2678413086a004439987f7105220b423a847b001e20ac40583ed07de148c411846f08da06760c5819d005e2002008c41309a60f6c217842d07e20fd41a1834b086a0fdc26780110ff21cec420800f05b620cc46687bf01f21494103820d10ea200a008c3f1099e1cfc20984d307b610bc21683f107ea0d0c1a5843507ee133c16d840d002223341f7830708ea1f0442180f90a4a081c1068875100910d640e88170e6211d416d881f07de2062206c83309c220da1c7c501070713dc37a435d885e23221a5c42f002a0d0c28086e886930e94495413793ba04da1a1c42d0cf10c961d283d0860f1fe423a87fa856709dc20642098d5211043824201938e015c13a81c882c30eec4a1413789c2201a00ac3f507e210b41fb842f07b60f7426984cf08260d0c00a83a502c204dc02a820109ee082451a873f05b60acc21f883312560b2a159c0470b1d082e00489f28413251c333420180aa082439f4137874a24f40e48a2f146624ac1e8828f026e0e344b183290f1e1f2c211810e82c30d0c1d2827502c2080415442098b321992100c28d1461058613a829311360a9c0df846c826f251c49b84cc802b28dc26784d3085e0fdc21683f107ea0d0c34183250cfa133c1f883f5085a134c21783f70686199451a82b3060e12d427c86870526130c26086550d02005425385670c9900561a683b1072a0fc41fb83e710821ff441084e3002a149c2b5820106ba15441c18137086a058422142018152077c100864c826f155c4ca820b041100561a68015026e04d41ae81cf02c215442ab854504162652192c3a906ca0e3c1a48324868724ec325866d0cca1a0c196834309c20d2c41f4343868620ea325c66d087a21043fc881d09ee13fc0f086850c960a4c2b34a3789fe19da336c66f09fe19b203ac27300ea0aa251ac82d09c220a22ccc0470b311cfe39d84e10e7d28ce03a895e945f0e8c5174a3192561332517c36507160f42516c3a310a9145e1258516824b12ec1088124945724cc1088998817b074411d80bc81ab04bc06a808094530a742774a27882a0b2a1fcc28507f1289613b89c6935f056c4d742978746268a134c269052d18be264837685c71ccc1718738822709b408943b387660ed41d8862e807f00fc41e412780fa049a511c8590b8d0b4602082d08f1f001c00080708e2f0094160408f8f1e023c38b80950e9128862578139080901d612d825503f9002e005800500e9028e05180c2914f09cc4534a1f85ce209250ec2e105ce208a330c3350cc1286e1f983f703f928661fa82c282af09e40ab4a17905e20e4170873687f70fec15e408f8122023c3894a15806e26ce00e80508f9f14640924631803a141a2e0c0630b81064631889b2831b06440c687ce936718ec0d986328cc30cc43304631837206d431844a9800e26ca228c0090002031a1fcc3b701a604a21dcc4a90771029605288f087c70fe41f1845084270a14109440d8756047210dc00b02e30a7c23181ad01d902964cb8277138e0a7c1e2812f043604c430c8079014a09840ae8171022e06b420649a78062269c04249e9800627a2250c00300020212026c01d0099029605284a09323))) (q (ReplayFast.packedGroup 6 0x1c3627f870c845313741148227085205320f4c15903d1175e28185d68d3713e4281869a918313fc3714211842225da404c4f9101117e622085f88c2f140c30b45d789f2175a029c3b500a5208644e86e28b2f0cbc3134591865e1782196c32d0acd1626410859c816316242cb80b10b2105460a883768e7f17e44bd85ae8d67018c03285c48d170eec39f41f58d161aca0f4c1f503d1112e122844a90070f7c40147bf851a1efa45fc7e30ce9197e14a865e8abf0e8c2af431381e60c4a45dc32d0dd11be627c86f88a73129c11981cf015e14e2356c43d0d591ace34c81b303761aca45bc45b0de5229e1aa89d08d1706f40da81b90d15132e2658a0883db15dc0f68180914b0c74202414593d222aa035c1bf0702051403547bb81f21eea44fc3f113f921661c3838506f119be2de88590cdd225e00f801b06cd05460a8837890ff230438f887e8d7f18a403e86be86f721541bd48818772135a43fca0501cd21ae27f84f90d0d21a626280110865215648a83768e3303e438c40ef81de1c92424c3d911e5210e1f08432908305544f28051003a278a41fc91306f920ee3d187ed106f0d643ee4833924a060a3f1c7e3032a13e433d482d89f217c228cc3b50a321d12273c49d09cd199e27c86668b3713e42cd47a78f4e1cdc07a87ba90530e1c2bd888106ed208644e86ae8fc71f8c40fc503103b13e437a46fd8a061bf23f1c55b12e6140c3f146fd89f213fc37e4819869e23ba3f1c0890f1207fe3f1861281c307442648295047a038448881ff004e228a40bc8c1114520560da863e8d7b06f40da86bc8fc701f435847df86f60ddc06f88d68fb710a424289c08e47100c0c147218966135a2a2c7210e460b642a247238fc60b9c39147218fb61f7c170872083b7076c3c443db880625240c341db811a1d6a04bc3d907ba0f6c0ed8096901701f435c46ff876a186a33ec1db07c2053a115c67d110608aa2bdc38712150ce619c83310e01055e2bd815683e7135c0f984dc84770cd419886fe81c3038411d480986621c0a0bfc155038205fa403c3310dd5185e27c8616900b119427a48038a5e11841cb480188be125a3ffc52f14511fe625c89c88e4f0f7447146fb803e043a312c4db09be050c007456b8e3e22a22a8c9ef084625aa272c24b13ed126e1da8624889b049c0b9c21112f105be0b7817304c1112e05b81088283018c0a0415d838a0572204c2750ff10f4e1cc84a709c90a960e282a480db0a6c226827902aa07042258409137201b422f81d30e4d049614280cd015a049210dc3a506760f4a0a0c8490281046648e88970231084e14f83c5026205e4279821b1369069e27c85030df500ee1478465038628a4462805704b2154401d81a682bb113424d403f8ad600fc2da40d5853603542b740bb84262272052c2770c320f1414f8435092a289405289ed02ba079c05d47fd885a124a3fdc1bf048e229a3fcc1c512711fde1ff82bc8a6f12c429b47f583be1f623f9c1c511e115f623084ec89df092c277435b86b615f44a747d58a4a029205dc29f078a273c08b400d8176003415d83668f9f0e944d147cb85960b341ec800105811f2628888588f8b0d0445d47c1874a21fa3dfc27311491ece35e807d0c4d0946031812700fa06dc12847ab8042281406147a186360fea3c7c4130fdd1e3612d886a8d070e3c34141438826004447e402d805a050a110c3bb13390876110821d04c1076625e81d904510e6e008839a8f0f0cfc1ea40ed800a00040764757847a1d5a292c2730a49142e1da850a8457090c115434b80360d2a2dac28d0b691e0e1d189308f030bc446c41978506065a0a3c295028d1db625489e08eaf0a544f54755849226420cac2930359063e0d98754831b06340ca878d031e1e0a0f1c231039e078a247c481091e06a23aac74500fa0942274c0ab0975059e27483cc82cb0ef4279416382c61d740b3875502ca1d5a3b2c3b511391d161da81268e7f0e8c1a7898910a91cee3f087ef06de1eb2115c0e104551cc619d83d48623033c3bc41698f0205a43c5416382ce1f240b187d482cf05a40b387c4844b0954112406b852a05540d5827d04c2075c0ec831100d201ac0064081810218622e3c06500c6171a393c08103551c7e003800100e512ee0d084ba8a8f0e642a3456f853615ba387c4bf08d228a2382c277074e227c08d840f8266103c47d431182aa0694434831102fd04d61de813486cb0da43c383648a970efc2a546bb874e24aa354c3a7128d160606785808d07197427d86868d030ef4045404980960124006467d899203841be440f80b20084207466d8a06199627f865c8cbf0f7c11e81d107c20f640a3465b8986267a325c03d059919261dd88dc8abf157c4944567876a1f3c1e5454184e6159a276c3c1098213b221bc23d0a81108600f82be82931084114814887fb105c4ee43e98e1e1aec22d870c83f7097c12c81fa805700ac473890911fd003e209800f08650f9e3d5871f01ea1e82189c3e907cd0c461fe8436861b001445f430b861a0c443b6830b0ec90c46188831310490c3641d8771061a20a211dc23b121916ee1de84ec831b01ec0c6456b851a15aa2dac2390a8106360c681948b3309b44f3456b84722442111c7eb0fc21e2411187cc89df10c426e447b92d2015a1cbc29309dd0e060df847a81f7) (q (ReplayFast.packedGroup 6 0x1bdc2ea81a7024a078436840e1840e201434d8503040e20142eb835506da0e541da86f90b32143c28885850aca1d941e5832b033e08f432f83030992111407084d904b210b42468800833f13e40cf41d380da05b40ee8521040e185c1ca829d08ca13d4279898f112a02041c58385097e11144d787ff085a12bc249832b067a005c02a83cb0aca14440e982b906d61514054860f108a16aa0e9c5030a29067e36988050da105b60ee85210cda09cc4ac40818762126a036c1dd0a42067c040899b00da05b42cd4081833e0774290831905361fec37e81d302aa09e44dc858710ba1f8c15382bb01010c660ee8521033e1fec03384fe854f0a6c0aa827913721fec37e83c500f2270c4cb81d3089e04e4008835714420c640c34213840e207a0cfc19f103e084c336419f83ba14841f7829b040e09cc12382a7033e01e443543ef87de07742908525039a266c40f43ef83ba148414d83ef078e18641a143038cbe12bc255875711ea111422f830285770ea415d80bf0ae20dac07687848b0f12bc4e480788b0321f4467457d85be20c22acc1b90c71149e07b87188a43149c2cd85230a4114c61ee83d90999149e2908273126e0e8429088bf0a4e033c291836d01d602243bc84f90d7d149e291882c81f703ec38e45218a06168c33688bf0742140c30980cf06da13e437a829983c20a62252c9990a3a143428d85530b0203f625a80fd12ea08bc25284da89ff140c27f85a48a2b17cc30a85990b5111362ef83b5089a1a8a0ccc1b3033112362148487091a0c0c1f244c38c52116c31344bb8a06196224cc23d140511761aa84c10afa13b422e88a707ca10b426b4335866a0f2a23ec273049202dc4b1811704b614c223cc2490afa264c276845d114d05260a4852688c30f1c51b864c87430e84323442789f21b321fbc3350d8501ae03589e6877310e43df4171941e05c21d9c4b70ca90e8628185250cb10d4600c88ae83ab12f41a840bd849212c43aa80bd09b6137c0ea842909990e4e261888f09b2117423083b886e3119424c400d875200321b4c005000203c2171c2e30e6d095e01482c0844b230c19084b283af03b42bf40b584ae0892053c1d7016a029a1a3c34f06c90ce62908198866307444ad432f8b0e034c2c5432d88ca263c25f89c084330e8c1b4415984b2056410c426d84da11e43e9426d8fae11f43f8423387ee080a0d0c4c10b75019e13481a102da019c196833104661f5413687650b0a158c1da8339072a0f2a196c0670466255c0d0426d89fe1882134c0670466019c0b681a1014a1f8c33a826d0a460e5436282b30dfe1b6430d82850176014c2b384b5072e118422e86610862220433541a180ce0684119c5030dd50686196816d0342019c3f1867508c60e5411986d8834305b4291832f0fc619d4033826905660e541a381a10bb10d1e03386c4865f019c328826980ce05b41e387e30cea0ec4506822706720d1c22a832f04d21f942e1843f0bb90cc627f86dc846703442ec86c5034308cc0d0432f89fe1b220d0c1a112650cb6291816c85670344067860684db089c0b6424f849e172c05785da849f02ac05686c682db019c27c867080d701ac28740678a0613fc0b680670de501ee2878557132901ae2ab885e80cf019c0b6806b0faa21aa035c4ff02da0ce43f18675076205b41c983cb0aca1444337406789fe05b403386f309fe189c27f87e300d6115433a80cf12ae03ac35284410f5d01ae1c987e30cea0ce406783b50796159c2b182850b0a1b8c4be807b00d61eca033c2b302da199419687e30e1a0ec41c98067049e14442b285970795093e27f873e80cf1c341b88523065e033c1c9859106621a94365826d0a2a28ac213824f00cd0dc627f85230762232c1c983cb0aca1444134897b0d250cb63f1870d07620e4c5068523065a0dc4288856507960cbc2d7860109d2182a1b8c4ff11910cb61c980cf065a0ec419788210a361444198c32f0726164449986ca865b159c14288c0856705b443542a58ab20dc20d0c0ab03410816139893682db05b41098204849b09d415242058fc60cb433a816d049a11944c7888f040a08a43d6424d8fc60cb433a816d049a07840758229011207fc3bc424d8cea0acc126432d82da1f8c33a832d044e0a6607587ac844f0a4c261888f126e090414c898f08c2095c0a68226865b032c06880cf0c120a6614984c3126e090446d424d8452184c1d883930d821b3c14c80bb117612d4218824d09b90ace261888f08ba118430980cf07261ac4360828713320cb428d86e90aa610c440488810ddd0a661e585670ac60a1c2c2858884530344067860283c3074414c84c3047a263c114416d82da07843f9881d0fc609dc29289370cea0acc27c833107620e4c1e585650aa619fc404864e856709dc14883ab056626fc3b6812a83c31fcc0b6881d0fc619d41d984f903c20cc41c986570795078613b824113ee0cc41c983cb0ac616140f08065105a063c32241e18bf61a3403e897c82db1f8c3e4406780ce11041d0816d0156078425d4809894e284a3f9c7e3101220743f987c98cea13e42df83310f9113a606884e88f930ec41c987c90795202627c881d0fc60ecc1c984090cae20241e546578be2158c2c2889d0cad13a611984e8919713fc2f048c98b5e24cc30043c3878623d23e4c7c90ac9) (ReplayFast.packedGroup 6 0x15e42a3835f06120f4a05ec28704d6034c0e784b707f20a2c28d851f0a3a094c29a853f0326065a034c63f00da01a435480bd08da1a0404487b309861e6a05ec6a9016f13dc314406980da01f414380b704ee211c2a686a900be24f412581b1047e01a405e86e3039e0fe428d82670d4902f627b870b094e0e6405e86a680d309dc11f8889016602a42a686a9108e0a1c03e83b702be2134034893b05aa012408680cb0252146c2bc80c90dc61c240e785790aa614ec135834d094e0e642a383d306be079418482b4819313dc385826b094e0e7433840bd82a605aa05bc06d0d520e0c37940a585621e4a037c0170c8101b600b867680cf005c3424053802e1bc201dc1bd0d0d005e2818269002e00ec30940178a06005c01d8664802f00ec40f803b00ce263c38784b9002e0cac02984450571014e279838d131e12e423287fd029d005e033898f096a2534029801708f219d401d80a50575019e31f807d024202243c440538a0600ec02986c0807700ec43585230076014c230403b8076014c1d0882d00ce005c036894108f901b60368067002e09cc12289f70c7e0a9c03781c50812019c00b87e30076084409384ef0a2e12ac4ec406f80ce09cc00b824513ee18fc3a285850ac622fc01d8395034e0574333406d80ce09cc00b824513ee18fc3a285850ac622fc3f1803b017a0e540d3806d0a3a141411384ef096a01bc08880d3132a13e4355406f80ce005c01d8273048a27dc31f87450b0a158c45f8395034e01b41138517095e10c4277816d02760cf44d083b9092501b60338273002e09144fb863f0fc622fc090803b02be045c05b827a80cf00ec02984268077019c01d896d079e06e2033c0c900a61a3c033885b0c7d019e02980c900da1a3c0c5806704d20224037803a819309a402985ff00da00ec13b829300a6074c08f863f131e11940e1894d023a27dc25c89c1053223d4064844900cf019c2d0411f80da014c285811f00ce167a08fc03b04ee057c0d9812308b212541c2811f072e12e4134818b011201f40e98053088a05a40c7832b137a0fda0b4c44502d101b62b4803b80a601b421a80170d1e01b4134801700a6065433a803b0c7e17fc029828280db148c149817500a61a3c02982690bfe014c036863f032a0a0c33a406d8526070c272894d00d90a0e08b85cc84d3014c1d0424d8b821a5a11dc4e70a621372113c4f90d39084619589bb024d04ee27c87450a361444511844c823f22cc09d811e80a713e4029867a834f0ec419a416d848626a426e412789f208ea029c3c7146e014c33c41238e8a01f41438338814b0a1406982af0acd026e04d8305024501ee01980e880a712ec02980a50b7212ec0ca867500a6118c03d859509d2194a03dc053132e12d425d816d02f2032c03d867280db0964196405380a6089c25d40538976074c149805308ca070c13488c480a712ec0ca867500a601b407585eb097610d4044863f00fa1de4067832f022e163a036c4bb049601b2040c4dd09be1004297406d8bd612ec12681950cea014c03686890d5e17241ca8211135501b60ca8081024e146c143824d0c6e045c13381cf0b9d014e25d82770526074c02983ab00da069c4c7846509e6070c4fb84b909a603241c583c30659069e25d8569032a09dc029806d01d619d431f80890bd601f4188859480db223c1208939090e0e4a029c4bb032a020433a829304ee15a40e98053131e11944a681c313ee12e426980c9023a111419583950796019c2b1858500da17aa029c4bb0ad209dc0d384bb126e17f435786b900a616720d3c3030976065433a82770ad224dc18c83c9034e0a1c3398595015e12920d3c6090b1a188c2fb828302a6069a18cc2a70bd50c0e25d80890ad20c0c037c1c502ba01bc02a808e8607019c2ca42518562094215dc5030d9d0ae62818806854f0e5428c414f8e1e053c3ff415b8f8e1fd43d1411189f21a5203dc07b022104764a6815b02390a6624284d3072d09ee27c85be82570b3442b803d025509a612c89c082b7056c19641e383c614f44d54251894e0d6a05cc0b90a9d08c627388430965084e1188652840f22dc37a41f7916e1ac20f4c4c10fbe13b20f0c33304a1019e079806683a70f6440141b983ba14820d3c26b0a71067e1c288288313092c0864173827623e408740d7898617f2053c0d7014d04762328371023a0fc43ff416d932e092c1cd898c817302e41d588b906ce12b438b414f91ea10ea08bc173136102de12480b7022e23dc4f7800b066203c422541258d5a1a8a08ec465092d03f60dc863681c3053c0d4407183ee0622036c9ab0b25005e03683c7002e0774290816d10b60d0a036c01703ba24b429040178a06005c0b6826903ba148410385a2802f05b40ee8521002e166c14e8895131e12fc22289af0a5e12bc3f684e10fd1005e0b6807103ba14840368213075a09ec14e846503c213b4279898f112a03ac25f8445135e14bc2168493067a005c02a811d0f5a1c943f3831d143a1812038c16d03ba148407080fd09620ea414e84f3131e22541c5838d097e11144d7852f085a0ae41b58329080a02fc0f4807081fb05b40ee82130a41038628181dd0a4205b40e980e100da081c09280cf0532033c1ca83b50bae1a6c37c80ad0b32143c28985570a1a155407e885e824b0ed40ee8521040e)))) (q (q (ReplayFast.packedGroup 6 0x19e413281bd013a13f438141f38cb208bc03680cb03e60ef43e081f5040306f433c41f584ca0a0415185490a222754280870083e7174c28085e083e30eec1ea83d105e2274a0f4c3bb06f20e1c1e841d7835206420e9c389043906de32e81b70c7506b6081806d077e04bc14d89e902590696173866283430cdc331419f85ca198a0cac2e10cc5064e16f8662831f0b6c331418585b2198a0bbc87d0349052611c814882b305540ac4175923a05d20b7c041032505762c18a2701a5054e1fa8256827b0c342bf409f8cc6063c4498184808301b44b981a1013e13044aa892b07aa069c2bd804111ae221c26b84570449027e04f806c826f09a440d40e79436271204fc3c10982196c2ad809f03e6046407383cd039e07a40cf40e78982027c0f9845d02320d241a2409f869213040ca897308ba06b412d8255039609740d080e7026e135c26e84af013e235442781f4826f04642088433095e08ca073c1ad04ba095412d845d0342039c10184af11aa213c0af881081cf06b412a825b08ba0684260809f04de074c26e409f83e2135c08c8411112102360aa8275051e098203ac3a503060c1c1934015802a0d2c03a808d05fa078419d8362811b027c43c804109ba092c12082470446039c14b80c480eb137c1258241048e088c0eb4015886204641a58731026e04f41ea82f502d2133c517893d09a605bc00a8201081e2694436815304f9005626784d3069609ec139895f00ea11ec1478177002a0224045815d0e4a1e243d9808d0ebd09ee269809f018e0084250828310da087e03e878882df027c11f820504ea0454141413d885e134c2678223050e132410f813d04f60c3209ec28d013e0304139885103fa05bc09e42878446075c29280eb102e0e8c45e82f51031088e09186bb12ae03aa09bc2230496090412384d503ae048c35d813683af03140eb83a3068d088e398843104460a3c4368953050904de186813680fb17ac03e863e844710ac0a6811908620b541ea805705de22340e4827505520a440448222850b01dc141c45504fb057c032875c84f7149414b816c826f027c0758957007e0302023c0470cc504a609b8128829f1acc0a786a281f70f9c29380fa844f041c11342698f761cda133c0d7019e0fa2069c0d30602198a0d2c2c9119e0692055c0ab015a1a420f0c2ff03c2198a129c04111d109462a28662849b0dec26e4245940e282a11dc45502be1d720a9c1530e4e13320b3c3bb02cd018635985db00c21a82113c0f50b2908761c683d0841b0b0410682be829307441468148843705e401c8618842303740d24209838221ea0f1c9e90a0d05b60b6859483c3285c0f081e30e69081e06780d10c1106ce0d982b30db507fe1d188ed125107de49480c482db0314077415f82be10fc0b6415f925e1c020a7c15f029d0796359824d00c21742057c6cb015602ba0f1c2dd0e710786174857c83bb066438041d3823224620e7c387120906e612a89d683670acc066861e8357136c00784de81eb1e8c39280f50f59069e1dd8377070e24aa0cdc885122a0024000810d020e092406341998e06116c35b419783ee081c35a4193859624d420d85ba815f1b2c05785e4831f103439741858e5e2034170880e82eb0fec391416d887a1a7a0b5c19b04390276199809c82d3014c35d867482bb1ca43ae808d0f15054e1ec845281f703ec3da414f8b8e01842ef4125824a10fc2208706827710fc2e14137887a10fc2fa41298bf21882093c0cf01a2182a058c3130161048e382806c82430bec4c2411f80fa0a1c4bb85330331005e00b847080b30164500411d8e3e108a08dc45f11ea06aa08cc119085e0444218811b132e134c10086588237046c21781110c7d046e21886790bd61aa408c821b0cb2065433a83b70cd207842dc41198a020462032c11b0b6201942db411b80c2018c31a4119886219e2088c111022f0a7449041118ff225ba06ec2550309035642b82cd0b06114408340d385c6034c41c82e5104d034e1748a1e8197014c33a80c98d7601b205cc92b00d902964d683e480a7005c02985750ced014e029896500da1aa405280b909f61b3205cc6c1014b014c4b280a500da1aa4054c4fb0cf50296054806d014a115c236838b07aa0cfc05c86ef069a1a6437486eb07320942054c06d014a115c236838b07aa0cfc05c8119075e0e9c4d186a900a609f442581c1023602a406580c909f6034c2f881e3094e19fa069c6d70dbe1b9415887dc81931bd436784b70c26034c37786eb069a032415240cb852a090c06e8841021902f61df80d48167004409b40a580da1aa434140a184c2028433e88710f1901be18f88a480a701b42ba805306da029438282770a9a22244a283d5049602cc146806f017a115c4a0833f0aa102f627b86ca814b01bc036805309f615d4360406f80da1aa42ba80530d9901a6104843f087a1a82029c05300cf11bc036405380a601b4354808909f61afc3c4405383ba0db4034805300ce09dc42386a9047e24f41ea824b092208ea033c05300d2115c23683d507160ebc19f80b900ce1bbc25386b10dd6142434c4067867e046403783a704fa046c054806680df022430786110c2a07fc05240678d621bbc375834d01920dfa029c01700a609dc49e8569126e06c403385ed00de005c03e80bd0dc103261cc84a70aa6) (q (ReplayFast.packedGroup 6 0x5640f380a0812301b404881690b29024635d83d512ae03cc09180eb008e1aa413b803b01d20aac236828f0d0202243f582670ef202443d440e9808e0cec01d80e9125a057c22a87e881d306c401d832b0246153402f86a9111a11b43f583af01ae099c04d80db8f6613dc35f40bf8fb203e43d640b5847e218405a406f88a20b3a01fc1d504820a3414b82730962074429b806f017e00fc26f81fd098e055c4834097848e226c1de84b1055a137c08c80968157052c445800113fe08f40e8848b082e03740a681d902ad02a606380568087010c0a840a58e3e281c0744097890a0d12049c411086621bc0088092812b209439b818f105d024e2dd81170641023e05585c480ff132421b406f847a12c45084049870a0e1c126403d888e029201dc34100d900e61dd862e804b02a432c400f8132003c012806c806b1e74015c77b06de1e52007c029001e065c2ca4029801e0152013c06d12c2003c22b8094804b0d0404a400f804e0094007801710ca024a012c025004f003c024402592c202540368961019600ec036833f002e21944b080cb001e009c0128481005201bc03e80390e9100a62458865142a00d4247807d011d009600b88650362060c01a8025043d009e0158019005200f419f81b10306009c2b9406f82fe0954104403d836205cc1a2831b030500a60d888e70aee27e44c5833f121200a2015c1b1130600ec0c1857700560cfc014403b82e60cfc03282a0807319640da863d00c616ca012c48f02aa084200cc0fd0cb1003e065801700fe15ac03f8017094201fc00b806d003222a4004803d011200ec06588af00720264012831f01b611a423383bd034606c418b833f02aa0e9408b800f0722127c04b827902fa01bc268810b06c2045204bc1810272025a06dc33f10de094201dc961002e01b40658099067e01fc45788a9001202240aa81b1127e0a7432c84fb007502661ea806c80330064283407f80da2584065807f0032014438f87870129023e3c98795030a1e6203fc08f00fd02561008658811f0244392407f80da25840658715013201fc3cb833f0e3e023c3c981a5031e1e644428794811f245c46f83d9059e1e640ca879480ff02640d8817300521e5c03f8793034a063c3cc879510ea003c0d4811710dd01fe0aa831d03da1c7c12a841c80a7014c33a4025804a0c7445540278942023a00bc09500fe005c01380db023e23ea06dc027102a196204ac07f002e0efc065802703622674024814506e501fe01389610051012639280950eb500a635e81b6802f06c449e8017004f01b42b7807f05360efc06d80bd0a9603640658027036224f433a8049025600a40b1863107fa00640b2817382e606ec0de863282e7156432e416590e611fc0c14163801e1fbc08b8659037a0ecc01d4029836224f4014807503c20d141d289470d0501260d887c102c6012416985811092055403b827c8093001402481b1127a0bf415b81110d05058e0d8893d02321a0a014c21d00521bea013c06d02ca0a6c06d80bd01b2032c0d884570f0e268c1ea838702ea04ac14b807702ee10a4216852b0fb6097c12c88f502e6134c267802702c505ce03b81b109461354255816382e6058a0bbc21d057a14c44b8417587aa1e1c22b829b01b603640aa8177052e05d43ed821c810f022404380390265044e27b860c818f031c3c3806c818f01b41ea8113068219a40e281ef00ee1acc0e0859511f6070c4f48a0f052e0a444af80c70682092c10a411f87aa0d040f14113838a07bc03b86690386044c044811f03e3226c036411f80fa1acc22c848309121d2c3a3830f0c7e16e42f5811f0c6d044e0e2866903de070c359863f0b7219ec2f58637073e0a2408941ef80da048c0e1807d02d216540e2854d13de002c0e18123115a0e9c0f780470bd61f1433a80e9062107be2a688b50e2907060798055008e1c4a0d6c055032f011c39241058382037410440d584ea08fa04ec24b00da040c08280750f0e115c119407580da040c04e8075025a06b42834075813a01b4081824300ea007c06a82bf05860e941ee83d9128e231c0f484cd04f503560368103020a1a2c2c1867503ea1cea03ac06d020a07fc03a806d0206041406a81971076134433a81af8af624aa0cbc1f30c29035604e81af043a0924065836d01a9027603a80cb00da040c0828045009607c433a81970e620f5417b82f103fe1cec26887ed03de08e42d6862b0c3a09940de809c847320dc3d141f38a0218aa0f7c1790d05065e2f383bf02f202f445081cb036e065c3eb41af80da06bc17d83d4835f01b408184d3035e0f442bd82f304f506be1dd8a2704f501d603683d503e6095c1378583003e08e403681031306141c1a288610cea0a0418e83150e760e2c1de825b050e06bc0e5818300ea27e409c81ee835f007c0aa81af04aa0a540dc83db0a6207ba143c24311d5096e473825a850307cc11c806d064a0d12137c26f04ae040c17984d304f71cec33a426f84ae07cc134c5830439096e0e6816382c618da10ec21d0fcd095e081806d03e6080a11cc1f300da040c08287870467080c2c186750e761344269855f0fce108410e420d803e083210ec7e1030a1f72101c92b070e15ec49384e283eb13442af41f380da115c06581f50ba6032c0f981f50bc213f42f141f5808a01b40f986590e62) (ReplayFast.packedGroup 6 0x1402ec0db0f110036015806f01fa001c060802f013a05fc43281eb022e081406f838b09ce225c05380b5006603fc00681d311be017206fc25d04b22512055c007013a1372015c93d000e027406082f3002200ac47e406f800a0d12017c93d0182001c029809d000a07c409a80d712ba102c3c0814301fa09d41a28077000a115417b81c90316057c03287750ed61d9c3b0819d005d001e12580ab000e030403740ab849602aa003c0df000a092c49e8011021e043400a8007086503860b5888a81bf037c177809881bf105406082d103110306002801d01920a14060809d134a21b406ec089043d030612580c0818f0bac07440c1803a04340878005013200541a2401b80361782055c10f002a0432028c14d007605740284095829a00ec00280f90386165404a81cd00a202ac02a802c815700ec00288850ada24540c94051829a00ec002805500a102a601d8098813f27d4060408588aa1dc4047874e80db00ec1a24045808a026c42b87b7034a1ef202fc5bf00c619c2024c56b07ae01da01ec1470fcd00ee01d8005035a1652016c0d302420782014c88310ae1cf4395872d0e721c743a083eb08ee00b2013c1f30e01008e3b984430ed100160a680048033071c0c88762800b008c33a80990092048c00c88e50006224c0ac8001010a12442458577122e060c00282f902a60fd40118a27004e00a40788243021d00a608584d307d9009e2488485013e009c01480e1032100a60ea8191052a046a00cc0990092027c06f802901320124242848b0046014c09180c7023a005c00c8865020900a604c8049037a1244242848b0152031c04e806d01be00a40c8889f0306037421480ab00be00f206fc099009212443e840c78046055402440a9804602640248a2700a6048c08e8090813f124449e406d813a02a2024c023009201b4037c4dd09be24d40fb809a80db008c04c80530246090c124824b045e196432386690ca616e4135800f04fd012604e80990246137c024801f06a501260118268804f105c0eb4023829a08ac01380b902960544011806d01be0534037809f059e23341f083d900920924390409f8046052c0a681510386010404f80c7004901be04c814b02a206d40e1814d0336124404f402380da070c0a6822b0026040c01182c7013202a40f381a7001e01bc0a1848b099e204c270881080df0b1c10e406d829a01b4086814d0492052c0da815103c606bc08384c500dd07361958098834306842d3402d880e10943ac802c824f081c33a40cd824e1b9c066862c811f02bc21f808e83830c840f885308373202c3114021819e00820cfc6f50a021c420cac2f30e75028e1a780a28327082c3d34155944e024206ac83501aa20aa00dc01b0bc5013e186804e828f1c940ca87e08243025407c87ca812b224c15e8421057e0f6423581e080a302540c9873305ae1cd2003c19f01320d1407e802b082e104420983df07b20f840e581cd034e045c0bf867507161cec003809102aa07f408084d50381001e003809d10a601443c6814681ab063c39e402b8372067c04c824b0826069c3c78417082204840e7886503da24b406a867500560146019836900a100ae03e802a837302440cf8099049606e40fec1ab03ef14b408741b9803e027410a852d0c4905560aa8917082e10443d08a190806000c00081b9139507b60e4847b051e219a0cfc4910131064e04a8193033e208a0efc0fd022d007607e80b88037116c2e440138036004c04c401b829600cc01b81d9070e045a009c09d0fb202740fb801b0212012c115801d01e61f8443a83750ada1f1c3d187e703be004c29485430f9a07b43f741f780a20bc43f041f590d2004441f40078006001c02841f38a0213dc37641ef869e074a0f6c20f046900461f9801109b507a61ff84de80db080c036403f807e01b204bc09700d9024e049806c83cf083403641e383d201b20b0c16100d906be0d7806c83b3138c03641d38daa01b201cc03900d9073e3e7806c810f021c0364015802a01b20e2c22300d9070e110806c8383086403641bd83a601b20d3c1a700d906ee0fb806c82cf059c036416f82de01b20dbc1cf00d9046608c806c8223044403640bd817a01b20dac46d00d906a6156806c834716ec03641858f8201b20c0c96f00d905fe4d1806c82fb196c0364135826a01b20bdc64900d905de2af806c82eb1a0403641738f0601b20b4c88900d904ce099806c82cb23ec0364163933a01b20acc29700d9055e2a6806c82a324a403640d981b201b2096c12d00d9053622b806c82970eec0364145874601b209cc3bd00d904ae1df806c82470cfc036411f867601b208bc3d100d904561e6806c82270e9c03640fd874a01b207cc8bd00d903a6278806c81af251c03640d18f6e1f0c1ac879e81431aa4036409b85fa0942048c7250fc2063c3ee405f897a2822005c09100da032c2ca800b019219d402f80cf00aa088c38d405f801601b406580c9018e165433a86a90122048c02a895704461c74010c0d10226049a005c05f00da002c0df86a9018e048c010405f80da1534005817b037e032c2ca805f0d52031c0d881230d76088c1ea846d011619d419583af019e026c3d787b108ea1eca005c9570015008604580d70fd5002e06381c9051e01b4444854d00420e9c354827712a61cc444c800b13de))) (q (q (ReplayFast.packedGroup 6 0x3140c2879b00360774031874913b600ec0f1800b0022001400381b5048e0054062859505e203d200ac00b002200140d48015045a058426882eb02e50056005834f035205140088247000a06d4003801506ca07bc26880c68023002c0a8800b0032137426f801d030a05340da800700220054062820b0f560d8c0fc813304e612bc2b080d301360cac20f82d3005e0104141886d106601f4044808b03621e6c0a0801a80230184077802b0022001c018890310c60592018c01909be00c42578007003a00ac0a680610266020c019822503e2036a018c00b0062001c00e8185036a276c0158019093a0534030801109ce09cc292854103f6240c04181c9030e21dc06d80338ef61ddc07b87908063001c026803311620182015c00b10da00740c2814d036a0a1200cc01d00c200ac00c80ee8057002c00e8061036a001c00a820b0ac2073401582ef026d00ae005801d002a04cc0158185000e06d4017814d02321eac03584a1050621b402380db0e9100ae005801d002a018400381b5041615840a681190266004433a80210e36007400a80bf00c10076015800b036a058c00e402b80520d1404c40298016077a008c0290992137400884db015200c40158433082a05ec1184031801600a426484dd00620394054801109b6038c146817d036a061402281a9036e00e401f82ed09660f8c2658871005e010c024830a808b00a426484dd05de069a01fc27310a203842da403181520df40b382ef03e900a6005817d000e01840188029007e03f40c28163022a014c0d580fb0a5a19d402780cf0e3a01745138044809f02dc2f7403f809e02a401f404f801600c40148061036a001c03b871f10da05242ae824501f500fe506803e808f018c02f84f70b7900fe0058031005201840da867508aa01943b88129019e1d42018c00b00c20a340be81b5000e05940e781590a4a0aa4054816d037609d41a88085029e1acc27b87008053018401880ef000e00a2018c00b000e0c340da813d007e228a016c0db0f35009e0a8800b829619d4054802d00c2001c0d68099005a018400383850716013c02b800b004e00c445880bf0e4a0bdc44b88ef013d00c60168061000e00540184027805a026402780570016047c0a58061000e04ac02380eb002a029449b8205004e09d43598084808f00b402b800b00c2001c45880c5040a011a028c477015d013e0168241008f04ac0168007029603ac030813900421eb201ec0a90e2100ee2ca81cd0f4d00b604c803b005900c60a5812b0716074c07782f7009d00b609c8682803b053404a801d00a100a64fa807a803b001444987f709bd00160338005006200f2002c00500760164016801d0062091c02a806105962384166893507b2000409f8047005100b6002803b000e0162002c02d000e001402cc16f0d0500b6018805901a60074016806f11c2192c0388323015206844f840718926169c0d0847280df01640cb402d806200b402cc583003b007404c403189a600c4002800700b2289c176807100de0d1202cc4d3034e19d439d84d30062069c002809d04861354080809902ee0d1407e817f06d22864048403180aa134c0548099068a024c0d1890f008e1fbc02c803112fe035202cc7ef0126068c1a2831b00b101c60db814b10aa059a00ec01d00d901be0ef813902960144341406b81460762034c0a90de5019e04e805480c3001c2ca405d8f721c740c787b680b31fa439e847506b9014e08f805480630074513402f8132009e013803b0e0214043754027804e00ec38084f70e0500ae1398247051a0744264849900fe039c4c04027800e1654013817d008200ac0d985e90b6e010433a83b7026a12d40be80070b2a09c4035802f012e19aa017c651026a12d4003859501761b12015c0070266059410d802b125a05c2013c03b005e0284013402f80ce00ec06585950e0206d400580a104ee07144ab80c900a60aaa015c02f0226032c2ca802b022d00be03b803100761c0428084f703ca053c01780d6805703cc01d8701027204ac0a580270056002c0b4815704ee27bc155883d051a014e14781b302ea06643d8402b827200ec3808077005600c601d823a805f00ec22a8701000e16541c28113028a01dc01787e9027602b427b87a3024a148c0dd402f88aa0184034875c805713dc0a7401f845e001c12482430196197436586550b7a098c13f401985f60262009c0ff001b004c006809905f602743ec84df000e0014341811102fa12bc32382130cb1004e00980fd022e04e400c8007000a067a00cc007000a13dc27d86f2802701bc04c400d80320514003800500ea004c33a8099021200343c0873b003e00140458321130e13ac21c84df00e2139a00cc005022e05d4006c01300320224003800500ea02640e58675001a277c0c6801f04da190a00fc2fb016500660bf812d006204ac097825501b205e40038005039601d40098675019603f402c80990212259c17882fb0e7614c426f81f91066019400c4013802602e41638858801b065426e400781320304029800d023e001c13a8065046d001e0178007013a271c49e800508f606fc044805c801b00ac00680c1000e160c10e8007005602740f4400d801a0304003802b00de160c10e81cf000e24f400f8861005600bc04e800510ca029c0df80ab083207b2053c00710ca) (ReplayFast.packedGroup 4 0x4c40dd84a901da085c0438073003a02340184019801605440058007036a004412380c5002a0904075859501ea005400380110b2a0904093800b0032006c25c8011048200140a680150046070443b84d101320bdc00389a7036a091c06280eb01a206e43bf84e10ef9006e0058023003200440028185005e005433a8007134e06d44ed824101d616540a688eb0042036c016874300c6006a011c00b0022006446984d1002a19d404c800505ee0bec00389a7030a06d44ed8247018a09040758595029a0e0422a88f9080a0444475802100ca1d4c3a680510edd006600580150cea0264008800505e2001c4d38185036a276c12080eb029a04d401a802301b624b403240158016001c0da8011048e00540628005030a0064015892d00ee00c6032874e8057002c00381b50022091c00a80b0803b002c0038011048e06d400281850b2a05344968455011e1fa200cc00b000e06d40088247002a00140c28595029a090400c816502660a444da805b003a093c057843d0fd2248c22a89fb04ea098200ec00b000e004400c8291139e00140a68041036a091c00a80c5030a022c3d2874f008e077200cc07d001602240088005029a01040458007036a0614120801910fe1e6c00d81dd00c61d2200cc00b002200140a680410116001c0da8247002a)) (q (ReplayFast.packedGroup 3 0x4404d400d803606042338111003e046404e801309be0204257815b0c8d002e0be80050f5a00340058594801b007c08c8011001a026a008c00502fa007c001811107fe003c08c84df005200bc00c85010cb1002e00e836d0452140400b4003804e007c08c80290022026c06e8079053e005416280030015004606e801f000a0044468401f805201b404c401d803a19d4020801f000a01a200fc4fb00790076002867500820e3a00dc04102fa03aa00cc0a9003d005e05480cc802b02a4190400b801626d2008c01700961f4405e80078152072a002c00b000e06d400880050482091c0c2801500320594099829102b2) (ReplayFast.packedGroup 2 0x2001401240018006000400e836d04a621e40d14001800a05f400780010222001c3e84001800600741b683d9119e0b4c01b80290002032c38f81db0e49000600e836d07b20b4c01b80010012009c05080c3044d000e001800b02fa2734002800f0fa1002e001800b001a002c00d801f0232)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14573 : (runProg 6 (evenMask 217) (s14573,get4 s14573 0) p14573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h62 h72 h80 h84 h103 h108 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have u8 := (R (R (R (R (R Z4791 u20 20) u39 39) u72 72) u84 84) u103 103)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u64 := (R (R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108) u128 128)
  have good : Claims4 f s14573 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7590 u44 44) u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1357,(R u113 Z2557 113),Z5243⟩,⟨Z343,(R u29 Z1556 29),Z2869,(R (R Z5404 u20 20) u84 84)⟩,⟨Z594,(R Z1870 u108 108),(R u64 (R u62 Z3279 62) 64),(R (R Z5792 u39 39) u103 103)⟩,⟨Z1143,(R u45 Z2298 45),Z3879,(R (R Z7068 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7715 u44 44) u108 108),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1403,(R u113 Z2616 113),Z5281⟩,⟨(R u65 Z440 65),(R u64 Z1624 64),(R u113 Z2934 113),Z5474⟩,⟨Z724,Z1968,Z3465,(R (R Z6783 u16 16) u80 80)⟩,⟨Z1190,(R u62 (R u45 Z2339 45) 62),(R (R Z4983 u39 39) u103 103),(R (R Z7191 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7824 u44 44) u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u124 Z1446 124),(R u62 Z2754 62),(R (R Z5335 u20 20) u84 84)⟩,⟨Z506,(R Z1761 u97 97),(R u124 Z3031 124),(R (R Z5600 u39 39) u103 103)⟩,⟨(R (R Z959 u17 17) u20 20),Z2073,Z3582,(R (R Z6867 u44 44) u108 108)⟩,⟨Z1231,(R u109 Z2420 109),Z5091,(R (R Z7379 u44 44) u108 108)⟩⟩,⟨⟨(R u8 Z261 8),(R (R u93 (R Z1499 u77 77) 93) u125 125),Z2818,(R (R Z5373 u20 20) u84 84)⟩,⟨Z548,Z1828,(R u64 (R u62 Z3169 62) 64),(R (R Z5682 u39 39) u103 103)⟩,⟨Z1102,Z2172,Z3756,Z6966⟩,⟨Z1322,(R u113 Z2512 113),(R (R Z5168 u39 39) u103 103),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7636 u44 44) u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1363,(R u49 Z2578 49),(R (R Z5250 u39 39) u103 103)⟩,⟨(R (R Z350 u72 72) u103 103),(R u29 Z1568 29),Z2876,(R (R Z5423 u39 39) u103 103)⟩,⟨(R (R Z614 u80 80) u108 108),Z1930,Z3393,(R (R Z5819 u39 39) u103 103)⟩,⟨Z1147,(R u109 Z2315 109),(R (R Z4905 u20 20) u84 84),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7749 u44 44) u108 108),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1409,(R u124 Z2659 124),(R (R Z5291 u39 39) u103 103)⟩,⟨Z459,(R (R Z1655 u80 80) u128 128),(R u124 Z2975 124),Z5490⟩,⟨(R Z750 u13 13),Z1975,Z3493,(R (R Z6788 u16 16) u80 80)⟩,⟨Z1197,(R u109 Z2360 109),Z5062,(R (R Z7295 u16 16) u80 80)⟩⟩,⟨⟨Z176,(R u124 Z1455 124),Z2772,(R (R Z5345 u20 20) u84 84)⟩,⟨Z511,(R (R Z1788 u33 33) u39 39),(R u124 Z3035 124),Z5621⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z2081 u72 72) u103 103),Z3615,(R (R Z6894 u44 44) u108 108)⟩,⟨(R (R Z1250 u72 72) u84 84),(R u64 Z2449 64),(R (R Z5107 u39 39) u103 103),(R (R Z7406 u16 16) u80 80)⟩⟩,⟨⟨Z281,(R u29 Z1506 29),Z2831,(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103)⟩,⟨Z560,Z1837,(R Z3237 u61 61),(R (R Z5709 u39 39) u103 103)⟩,⟨Z1114,(R Z2185 u108 108),Z3793,(R (R Z7002 u44 44) u108 108)⟩,⟨Z1341,(R u49 Z2525 49),(R (R Z5199 u20 20) u84 84),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7668 u44 44) u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1380,(R u113 Z2602 113),Z5259⟩,⟨(R u8 Z359 8),(R u93 Z1582 93),Z2885,Z5436⟩,⟨(R (R Z694 u13 13) u16 16),Z1940,Z3452,(R (R Z5834 u39 39) u103 103)⟩,⟨Z1158,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z4939 u20 20) u84 84),(R (R Z7121 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7776 u44 44) u108 108),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1414,(R u124 Z2671 124),(R (R Z5313 u20 20) u84 84)⟩,⟨Z478,Z1723,(R u124 Z2988 124),(R (R Z5534 u39 39) u103 103)⟩,⟨(R (R Z774 u77 77) u80 80),(R u8 Z2045 8),Z3531,(R (R Z6832 u44 44) u108 108)⟩,⟨Z1201,(R u45 Z2383 45),(R (R Z5073 u20 20) u84 84),(R (R Z7303 u16 16) u80 80)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R u29 Z1477 29),(R Z2781 u126 126),(R (R Z5354 u20 20) u84 84)⟩,⟨Z522,(R Z1815 u97 97),(R u124 Z3082 124),Z5657⟩,⟨(R Z988 u81 81),(R u109 Z2115 109),Z3707,(R (R Z6925 u44 44) u108 108)⟩,⟨(R u93 Z1281 93),(R (R (R Z2484 u80 80) u108 108) u128 128),Z5139,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108)⟩⟩,⟨⟨(R Z294 u72 72),(R u62 (R u29 Z1510 29) 62),(R Z2838 u103 103),(R (R Z5389 u20 20) u84 84)⟩,⟨Z564,Z1851,(R (R Z3260 u125 125) u128 128),(R (R Z5727 u39 39) u103 103)⟩,⟨Z1124,(R Z2212 u44 44),Z3854,(R (R Z7017 u44 44) u108 108)⟩,⟨Z1348,(R u113 Z2549 113),(R (R Z5207 u20 20) u84 84),(R (R Z7475 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z7698 u44 44) u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1395,(R u113 Z2612 113),Z5271⟩,⟨(R u8 Z372 8),(R u93 Z1592 93),(R Z2891 u128 128),(R (R Z5456 u39 39) u103 103)⟩,⟨(R (R Z719 u77 77) u80 80),Z1957,Z3460,(R (R Z6749 u16 16) u80 80)⟩,⟨Z1172,(R u62 (R u45 Z2335 45) 62),(R (R Z4948 u20 20) u84 84),(R (R Z7152 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7797 u44 44) u108 108),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1440,(R u113 Z2720 113),(R (R Z5323 u20 20) u84 84)⟩,⟨Z498,Z1755,(R u124 Z3026 124),(R (R Z5559 u39 39) u103 103)⟩,⟨Z927,(R u8 Z2050 8),Z3563,(R (R Z6863 u44 44) u108 108)⟩,⟨(R u8 Z1215 8),(R u45 Z2398 45),(R (R (R (R Z5080 u20 20) u39 39) u84 84) u103 103),(R (R Z7363 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z221 65),(R u93 Z1486 93),Z2787,(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103)⟩,⟨Z544,Z1821,(R (R u124 Z3100 124) u128 128),(R (R Z5672 u39 39) u103 103)⟩,⟨(R u93 Z1082 93),Z2156,Z3718,(R (R Z6938 u16 16) u80 80)⟩,⟨(R u93 Z1293 93),(R u113 Z2506 113),(R (R Z5157 u39 39) u103 103),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108)⟩⟩,⟨⟨(R Z299 u72 72),(R u93 Z1531 93),(R u64 Z2849 64),(R (R (R (R Z5393 u20 20) u39 39) u84 84) u103 103)⟩,⟨Z573,Z1860,(R u64 (R u62 Z3267 62) 64),Z5737⟩,⟨Z1135,(R Z2237 u108 108),Z3874,(R (R Z7053 u16 16) u80 80)⟩,⟨Z1353,(R u113 Z2553 113),Z5218,(R (R Z7547 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7613 u44 44) u108 108),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1358,(R u113 Z2558 113),Z5247⟩,⟨(R Z347 u72 72),(R u29 Z1564 29),Z2870,(R (R Z5408 u20 20) u84 84)⟩,⟨Z599,(R u109 Z1905 109),(R u64 (R u62 Z3280 62) 64),(R (R Z5795 u39 39) u103 103)⟩,⟨Z1144,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3881,(R (R Z7069 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7734 u44 44) u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1406,(R u113 Z2617 113),(R (R Z5285 u39 39) u103 103)⟩,⟨(R u65 Z441 65),(R Z1627 u16 16),(R Z2942 u125 125),Z5480⟩,⟨(R (R Z746 u13 13) u16 16),Z1969,Z3488,(R (R Z6784 u16 16) u80 80)⟩,⟨Z1194,(R u109 Z2356 109),(R (R Z5004 u39 39) u103 103),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7827 u44 44) u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u124 Z1449 124),Z2757,(R (R Z5336 u20 20) u84 84)⟩,⟨Z507,(R Z1762 u97 97),(R u124 Z3032 124),(R (R Z5609 u39 39) u103 103)⟩,⟨(R (R Z960 u17 17) u20 20),(R Z2077 u103 103),Z3585,Z6885⟩,⟨Z1236,(R u109 Z2421 109),Z5093,(R (R Z7380 u44 44) u108 108)⟩⟩,⟨⟨(R u8 Z262 8),(R u29 Z1501 29),Z2820,(R (R (R (R Z5374 u20 20) u39 39) u84 84) u103 103)⟩,⟨Z557,Z1830,(R u64 (R u62 Z3173 62) 64),(R (R Z5683 u39 39) u103 103)⟩,⟨Z1107,Z2182,Z3758,(R (R Z6975 u44 44) u108 108)⟩,⟨Z1330,(R u113 Z2515 113),(R (R Z5171 u39 39) u103 103),(R (R Z7455 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7645 u44 44) u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1366,(R u49 Z2587 49),Z5254⟩,⟨(R (R Z351 u72 72) u103 103),(R u29 Z1569 29),Z2878,Z5427⟩,⟨(R Z615 u108 108),Z1936,Z3395,(R (R Z5822 u39 39) u103 103)⟩,⟨Z1148,(R u109 Z2318 109),Z4909,(R (R Z7077 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7750 u44 44) u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1410,(R u124 Z2662 124),Z5294⟩,⟨Z471,(R (R Z1656 u80 80) u128 128),(R u124 Z2976 124),Z5493⟩,⟨(R (R Z771 u77 77) u80 80),Z2030,Z3495,(R (R Z6799 u44 44) u108 108)⟩,⟨Z1198,(R u109 Z2362 109),Z5063,(R (R Z7296 u16 16) u80 80)⟩⟩,⟨⟨Z182,(R u124 Z1458 124),Z2773,(R (R Z5347 u20 20) u84 84)⟩,⟨Z512,(R (R Z1812 u97 97) u103 103),Z3041,(R (R Z5628 u39 39) u103 103)⟩,⟨(R (R Z984 u81 81) u84 84),(R Z2082 u72 72),Z3620,Z6896⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z2457 u16 16) u44 44),Z5118,(R (R Z7411 u16 16) u80 80)⟩⟩,⟨⟨Z290,(R u62 (R u29 Z1507 29) 62),(R Z2834 u103 103),(R (R Z5383 u20 20) u84 84)⟩,⟨Z561,Z1845,Z3255,(R (R Z5717 u39 39) u103 103)⟩,⟨Z1119,Z2187,Z3813,Z7004⟩,⟨Z1343,(R u49 Z2526 49),(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z7670 u44 44) u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1383,(R u113 Z2603 113),(R (R Z5260 u39 39) u103 103)⟩,⟨(R u8 Z363 8),(R u93 Z1583 93),(R Z2887 u128 128),Z5439⟩,⟨(R (R Z695 u13 13) u16 16),Z1943,Z3454,(R (R Z6716 u16 16) u80 80)⟩,⟨Z1161,(R u45 Z2331 45),(R (R Z4940 u20 20) u84 84),(R (R Z7130 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7777 u44 44) u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1416,(R Z2677 u84 84),(R (R Z5316 u20 20) u84 84)⟩,⟨Z486,Z1727,(R Z2997 u126 126),Z5538⟩,⟨(R (R Z905 u17 17) u20 20),(R u8 Z2046 8),Z3536,(R (R Z6841 u44 44) u108 108)⟩,⟨(R u8 Z1204 8),(R u45 Z2385 45),(R (R Z5074 u20 20) u84 84),(R (R Z7336 u44 44) u108 108)⟩⟩,⟨⟨(R Z191 u84 84),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z2782 u126 126),(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103)⟩,⟨Z531,(R (R Z1817 u97 97) u103 103),(R u124 Z3087 124),Z5662⟩,⟨(R u29 Z1044 29),(R u109 Z2116 109),Z3708,Z6928⟩,⟨(R u93 Z1286 93),(R (R Z2485 u80 80) u128 128),(R (R Z5140 u39 39) u103 103),(R (R Z7428 u16 16) u80 80)⟩⟩,⟨⟨(R Z295 u72 72),(R u93 Z1527 93),Z2841,(R (R (R (R Z5390 u20 20) u39 39) u84 84) u103 103)⟩,⟨Z565,Z1854,(R (R Z3261 u125 125) u128 128),(R (R Z5728 u39 39) u103 103)⟩,⟨Z1132,Z2232,Z3861,(R (R Z7020 u44 44) u108 108)⟩,⟨Z1349,(R u113 Z2550 113),Z5211,(R (R Z7494 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z7705 u44 44) u108 108),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1396,(R u113 Z2613 113),(R (R Z5277 u39 39) u103 103)⟩,⟨(R (R u8 Z377 8) u16 16),(R u93 Z1593 93),(R Z2892 u128 128),Z5463⟩,⟨(R (R Z720 u77 77) u80 80),Z1962,Z3462,(R (R Z6764 u16 16) u80 80)⟩,⟨Z1175,(R u45 Z2336 45),(R (R Z4951 u20 20) u84 84),(R (R Z7154 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7798 u44 44) u108 108),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1442,(R Z2731 u125 125),(R (R Z5329 u20 20) u84 84)⟩,⟨Z500,Z1756,(R u124 Z3028 124),(R (R Z5560 u39 39) u103 103)⟩,⟨(R (R Z930 u81 81) u84 84),Z2067,Z3564,(R (R Z6864 u44 44) u108 108)⟩,⟨(R u8 Z1217 8),(R u109 Z2409 109),(R (R Z5081 u20 20) u84 84),(R (R Z7370 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z232 65),(R u93 Z1489 93),Z2796,(R (R Z5368 u20 20) u84 84)⟩,⟨Z545,Z1822,(R (R u124 (R Z3101 u108 108) 124) u128 128),Z5674⟩,⟨(R u93 Z1083 93),(R Z2157 u44 44),Z3719,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108)⟩,⟨(R Z1304 u81 81),(R u113 Z2507 113),Z5158,(R (R Z7444 u16 16) u80 80)⟩⟩,⟨⟨Z300,(R u93 Z1532 93),(R u64 Z2855 64),(R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103)⟩,⟨Z579,Z1863,(R u64 (R u62 Z3268 62) 64),Z5742⟩,⟨Z1137,(R Z2238 u108 108),Z3875,(R (R Z7061 u44 44) u108 108)⟩,⟨Z1354,(R u113 Z2554 113),Z5221,(R (R Z7548 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7614 u44 44) u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1359,Z2574,Z5248⟩,⟨(R (R Z348 u72 72) u103 103),(R u29 Z1565 29),Z2872,(R (R Z5411 u20 20) u84 84)⟩,⟨Z605,(R u109 Z1906 109),Z3333,Z5798⟩,⟨Z1145,(R u109 Z2313 109),Z3885,(R (R Z7070 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7741 u44 44) u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1407,(R (R Z2650 u20 20) u60 60),(R (R Z5286 u39 39) u103 103)⟩,⟨(R u65 Z446 65),(R Z1653 u80 80),Z2946,(R (R Z5484 u39 39) u103 103)⟩,⟨(R (R Z747 u13 13) u16 16),Z1971,Z3489,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108)⟩,⟨Z1195,(R u109 Z2357 109),Z5008,(R (R Z7198 u16 16) u80 80)⟩⟩,⟨⟨Z141,Z1451,Z2763,(R (R Z5339 u20 20) u84 84)⟩,⟨Z508,(R Z1763 u97 97),(R u124 Z3033 124),(R (R Z5617 u39 39) u103 103)⟩,⟨Z979,(R (R Z2079 u72 72) u103 103),Z3589,(R (R Z6886 u16 16) u80 80)⟩,⟨Z1242,(R u109 Z2424 109),(R (R Z5094 u39 39) u103 103),(R (R Z7399 u16 16) u80 80)⟩⟩,⟨⟨(R u8 Z263 8),(R u29 Z1503 29),Z2822,(R (R Z5378 u20 20) u84 84)⟩,⟨Z558,Z1831,(R u62 (R Z3183 u61 61) 62),Z5692⟩,⟨Z1108,(R Z2183 u108 108),Z3759,(R (R Z6994 u44 44) u108 108)⟩,⟨Z1332,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z5174,(R (R Z7463 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z7653 u44 44) u108 108),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1368,(R u49 Z2590 49),Z5257⟩,⟨(R u8 Z354 8),(R u93 Z1580 93),Z2879,Z5430⟩,⟨(R (R Z616 u80 80) u108 108),Z1937,Z3434,(R (R Z5824 u39 39) u103 103)⟩,⟨Z1154,(R u109 Z2319 109),(R (R Z4929 u39 39) u103 103),(R (R Z7078 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z7751 u44 44) u108 108),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1411,(R u124 Z2665 124),Z5299⟩,⟨Z472,(R (R Z1657 u80 80) u128 128),(R u124 Z2986 124),Z5505⟩,⟨(R (R Z772 u77 77) u80 80),Z2041,Z3498,(R (R Z6811 u44 44) u108 108)⟩,⟨Z1199,(R u109 Z2364 109),Z5066,(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R Z1460 u84 84),Z2776,(R (R Z5348 u20 20) u84 84)⟩,⟨Z518,(R (R Z1813 u97 97) u103 103),Z3051,(R (R Z5631 u39 39) u103 103)⟩,⟨(R (R Z985 u81 81) u84 84),(R u45 Z2084 45),Z3639,Z6901⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z2482 u108 108) u128 128),(R (R Z5119 u39 39) u103 103),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108)⟩⟩,⟨⟨Z292,(R u29 Z1508 29),(R Z2836 u103 103),(R (R Z5385 u20 20) u84 84)⟩,⟨Z562,Z1847,(R (R Z3258 u125 125) u128 128),Z5724⟩,⟨Z1120,Z2189,Z3823,(R (R Z7009 u44 44) u108 108)⟩,⟨Z1345,(R u49 Z2531 49),(R (R Z5203 u20 20) u84 84),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z7671 u44 44) u108 108),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1386,(R u113 Z2604 113),Z5261⟩,⟨(R u8 Z365 8),(R u93 Z1590 93),(R Z2888 u128 128),Z5453⟩,⟨Z714,Z1951,Z3455,(R (R Z6733 u16 16) u80 80)⟩,⟨Z1167,(R u62 (R u45 Z2332 45) 62),(R (R (R (R Z4944 u20 20) u39 39) u84 84) u103 103),(R (R Z7138 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7778 u44 44) u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1437 u20 20) u60 60),(R u49 Z2687 49),(R (R Z5318 u20 20) u84 84)⟩,⟨Z489,(R Z1735 u33 33),Z2999,Z5541⟩,⟨(R (R Z906 u17 17) u20 20),(R u8 Z2048 8),Z3540,(R (R Z6849 u44 44) u108 108)⟩,⟨(R u8 Z1209 8),(R u45 Z2386 45),(R (R Z5075 u20 20) u84 84),(R (R Z7346 u44 44) u108 108)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R u93 Z1484 93),(R Z2784 u126 126),(R (R Z5359 u20 20) u84 84)⟩,⟨Z539,Z1818,(R u124 Z3093 124),Z5666⟩,⟨(R u93 Z1070 93),(R u109 Z2121 109),Z3710,(R (R Z6932 u16 16) u80 80)⟩,⟨(R u93 Z1287 93),(R (R (R Z2486 u80 80) u108 108) u128 128),Z5142,(R (R Z7429 u16 16) u80 80)⟩⟩,⟨⟨(R Z296 u72 72),(R u93 Z1528 93),(R u64 Z2842 64),(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103)⟩,⟨Z567,Z1856,(R Z3263 u125 125),(R (R Z5731 u39 39) u103 103)⟩,⟨Z1133,Z2235,Z3866,Z7022⟩,⟨Z1350,(R u113 Z2551 113),Z5213,(R (R Z7505 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z7713 u44 44) u108 108),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1400,(R u113 Z2614 113),Z5278⟩,⟨(R (R u8 Z379 8) u16 16),(R u93 Z1594 93),(R u113 Z2921 113),Z5472⟩,⟨(R (R Z721 u77 77) u80 80),Z1963,Z3463,(R (R Z6772 u44 44) u108 108)⟩,⟨Z1181,(R u62 (R u45 Z2337 45) 62),(R (R Z4971 u39 39) u103 103),(R (R Z7156 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7799 u44 44) u108 108),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u124 Z1443 124),(R u62 Z2748 62),(R (R Z5331 u20 20) u84 84)⟩,⟨Z501,(R Z1759 u97 97),(R u124 Z3029 124),(R (R Z5562 u39 39) u103 103)⟩,⟨(R (R Z932 u81 81) u84 84),Z2068,Z3566,(R (R Z6865 u44 44) u108 108)⟩,⟨(R u8 Z1221 8),(R u109 Z2411 109),(R (R Z5084 u20 20) u84 84),(R (R Z7377 u44 44) u108 108)⟩⟩,⟨⟨(R Z244 u77 77),(R u93 Z1490 93),Z2815,(R (R Z5369 u20 20) u84 84)⟩,⟨Z546,Z1824,(R (R u124 (R Z3103 u108 108) 124) u128 128),Z5676⟩,⟨(R Z1091 u81 81),(R Z2159 u44 44),Z3733,(R (R Z6941 u16 16) u80 80)⟩,⟨Z1307,(R u113 Z2508 113),Z5161,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108)⟩⟩,⟨⟨(R u8 Z308 8),(R u93 Z1534 93),(R u64 Z2858 64),(R (R Z5399 u20 20) u84 84)⟩,⟨(R (R Z588 u16 16) u44 44),(R Z1868 u108 108),(R u64 Z3273 64),Z5749⟩,⟨Z1138,(R Z2239 u108 108),Z3876,Z7063⟩,⟨Z1355,(R u113 Z2555 113),(R (R Z5227 u39 39) u103 103),(R (R Z7549 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7615 u44 44) u108 108),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1360,(R u49 Z2577 49),Z5249⟩,⟨(R (R Z349 u72 72) u103 103),(R u29 Z1567 29),Z2873,(R (R Z5414 u20 20) u84 84)⟩,⟨(R (R Z613 u80 80) u108 108),Z1924,Z3335,Z5813⟩,⟨Z1146,(R u109 Z2314 109),Z4904,(R (R Z7074 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7748 u44 44) u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1408,(R (R Z2652 u20 20) u60 60),(R (R Z5288 u39 39) u103 103)⟩,⟨(R Z455 u77 77),(R Z1654 u128 128),(R u62 Z2965 62),(R (R Z5487 u39 39) u103 103)⟩,⟨(R (R Z748 u13 13) u16 16),Z1974,Z3491,(R (R Z6787 u16 16) u80 80)⟩,⟨Z1196,(R u109 Z2359 109),(R (R Z5032 u39 39) u103 103),(R (R Z7265 u44 44) u108 108)⟩⟩,⟨⟨(R u8 Z159 8),(R u124 Z1452 124),Z2764,(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103)⟩,⟨Z510,Z1765,(R u124 Z3034 124),Z5618⟩,⟨Z980,(R (R Z2080 u72 72) u103 103),Z3591,Z6893⟩,⟨(R (R Z1248 u72 72) u84 84),Z2435,Z5101,(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108)⟩⟩,⟨⟨Z267,(R u29 Z1505 29),Z2828,(R (R Z5381 u20 20) u84 84)⟩,⟨Z559,Z1834,(R u64 Z3216 64),Z5694⟩,⟨Z1111,(R Z2184 u108 108),Z3763,Z6996⟩,⟨Z1336,Z2522,(R (R Z5197 u20 20) u84 84),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7667 u44 44) u108 108),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1369,(R u49 Z2591 49),Z5258⟩,⟨(R u8 Z356 8),(R u93 Z1581 93),Z2882,(R (R Z5435 u39 39) u103 103)⟩,⟨(R (R Z617 u80 80) u108 108),Z1938,Z3451,(R (R Z5827 u39 39) u103 103)⟩,⟨Z1155,(R u109 Z2322 109),(R (R Z4937 u20 20) u84 84),(R (R Z7111 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7769 u44 44) u108 108),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1413,(R u124 Z2668 124),Z5302⟩,⟨Z475,(R (R Z1658 u80 80) u128 128),(R u124 Z2987 124),(R (R Z5524 u39 39) u103 103)⟩,⟨(R (R Z773 u77 77) u80 80),Z2044,Z3505,(R (R Z6822 u44 44) u108 108)⟩,⟨Z1200,Z2382,Z5069,(R (R Z7302 u16 16) u80 80)⟩⟩,⟨⟨(R Z189 u72 72),(R u29 Z1474 29),Z2779,(R (R Z5351 u20 20) u84 84)⟩,⟨Z519,(R (R Z1814 u97 97) u103 103),(R u124 Z3080 124),(R (R Z5655 u39 39) u103 103)⟩,⟨(R (R Z986 u81 81) u84 84),(R u109 Z2110 109),Z3649,(R (R Z6902 u16 16) u80 80)⟩,⟨(R u29 Z1255 29),(R (R Z2483 u80 80) u108 108),(R (R Z5130 u39 39) u103 103),(R (R Z7419 u16 16) u80 80)⟩⟩,⟨⟨Z293,(R u62 (R u29 Z1509 29) 62),(R Z2837 u103 103),(R (R Z5386 u20 20) u84 84)⟩,⟨Z563,Z1850,(R (R Z3259 u125 125) u128 128),(R (R Z5725 u39 39) u103 103)⟩,⟨Z1122,Z2209,Z3830,(R (R Z7016 u44 44) u108 108)⟩,⟨Z1347,(R u49 Z2532 49),(R (R Z5204 u20 20) u84 84),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z7690 u44 44) u108 108),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1389,(R u113 Z2605 113),Z5267⟩,⟨(R u8 Z369 8),(R u93 Z1591 93),(R Z2890 u128 128),Z5455⟩,⟨(R (R Z718 u77 77) u80 80),Z1954,Z3458,(R (R Z6741 u44 44) u108 108)⟩,⟨Z1169,(R u45 Z2333 45),(R (R Z4945 u20 20) u84 84),(R (R Z7145 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7779 u44 44) u108 108),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1439 u20 20) u60 60),(R u113 Z2708 113),(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103)⟩,⟨Z497,Z1754,Z3018,(R (R Z5551 u39 39) u103 103)⟩,⟨(R (R Z907 u17 17) u20 20),(R u8 Z2049 8),Z3542,(R (R Z6856 u44 44) u108 108)⟩,⟨(R u8 Z1211 8),(R u45 Z2395 45),(R (R Z5079 u20 20) u84 84),(R (R Z7355 u44 44) u108 108)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R u93 Z1485 93),(R Z2786 u126 126),(R (R Z5362 u20 20) u84 84)⟩,⟨Z541,Z1819,(R (R u124 (R Z3099 u108 108) 124) u128 128),Z5671⟩,⟨(R u93 Z1077 93),(R Z2133 u97 97),Z3716,(R (R Z6934 u16 16) u80 80)⟩,⟨(R u93 Z1292 93),(R (R (R Z2487 u80 80) u108 108) u128 128),Z5147,(R (R Z7430 u16 16) u80 80)⟩⟩,⟨⟨(R Z297 u72 72),(R u93 Z1529 93),(R u64 Z2845 64),(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103)⟩,⟨Z568,Z1857,(R u64 (R u62 Z3266 62) 64),Z5732⟩,⟨Z1134,(R Z2236 u108 108),Z3868,(R (R Z7046 u44 44) u108 108)⟩,⟨Z1352,(R u113 Z2552 113),(R (R Z5214 u39 39) u103 103),(R (R Z7524 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z7714 u44 44) u108 108),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1402,(R u113 Z2615 113),Z5279⟩,⟨(R u65 Z434 65),(R u93 Z1595 93),(R u113 Z2933 113),(R (R Z5473 u39 39) u103 103)⟩,⟨(R Z722 u77 77),Z1966,Z3464,(R (R Z6782 u16 16) u80 80)⟩,⟨Z1184,(R u45 Z2338 45),Z4982,(R (R Z7181 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7800 u44 44) u108 108),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1445,(R u62 Z2749 62),(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103)⟩,⟨Z505,(R Z1760 u97 97),(R u124 Z3030 124),(R (R Z5565 u39 39) u103 103)⟩,⟨(R (R Z933 u81 81) u84 84),Z2070,Z3575,(R (R Z6866 u44 44) u108 108)⟩,⟨Z1229,(R u109 Z2412 109),(R (R Z5087 u20 20) u84 84),(R (R Z7378 u44 44) u108 108)⟩⟩,⟨⟨Z247,(R u93 Z1493 93),Z2817,(R (R Z5372 u20 20) u84 84)⟩,⟨Z547,Z1825,(R (R u124 (R Z3104 u108 108) 124) u128 128),Z5679⟩,⟨Z1095,Z2161,Z3735,(R (R Z6942 u16 16) u80 80)⟩,⟨Z1321,(R u113 Z2511 113),Z5164,(R (R Z7447 u16 16) u80 80)⟩⟩,⟨⟨Z340,(R u29 Z1554 29),Z2867,(R (R Z5402 u20 20) u84 84)⟩,⟨Z593,(R Z1869 u108 108),(R u64 (R u62 Z3278 62) 64),Z5760⟩,⟨Z1142,(R Z2240 u108 108),Z3877,Z7065⟩,⟨Z1356,(R u113 Z2556 113),(R (R Z5239 u39 39) u103 103),(R (R Z7581 u44 44) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14573 ok14573)
