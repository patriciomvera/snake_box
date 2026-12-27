import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s37013 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3408183) (lf 1071946878649925644) (lf 90119)) (node (lf 134702322573461) (lf 1117004870861127756) (lf 1071965575314260038) (lf 134702322573461)) (node (lf 7852466245) (lf 9150404811357684154414) (lf 7852466245) (lf 7852466245)) (node (lf 132507192058031) (lf 1130494776941264932) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 3162467) (lf 891820483057057806) (lf 14161207443)) (node (lf 417835) (lf 7527055295275178770462) (lf 1071986461069115472) (lf 417835)) (node (lf 1827037) (lf 9298239976024551850036) (lf 1827037) (lf 1827037)) (node (lf 69827109511255) (lf 1062957274601717828) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 24741763391493) (lf 963859941058854942) (lf 118757188632656) (lf 24741763391493)) (node (lf 17248559295) (lf 7527046293573482151976) (lf 17248559295) (lf 17248559295)) (node (lf 1990891) (lf 9150548940839411433544) (lf 1990891) (lf 1990891)) (node (lf 1024123) (lf 1108015261108060268) (lf 1024123) (lf 1024123))) (node (node (lf 59926403915789) (lf 1008913530995081268) (lf 891802891542118436) (lf 59926403915789)) (node (lf 128107668906183) (lf 8264925065921484406828) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789404873) (lf 138004279394312) (lf 132506789404873) (lf 132506789404873)) (node (lf 3187075) (lf 1044926379994693640) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 1071965570347876364) (lf 7158066364012550996100)) (node (lf 1499191) (lf 1117015860944044099) (lf 140753059119208) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 8265060175009817395246) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13577312605488510992464) (lf 140748495478820) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 47832447049751) (lf 3457393) (lf 1071975465952673806) (lf 47832447049751)) (node (lf 2056347) (lf 7084369466302363254814) (lf 1153055659521900632) (lf 2056347)) (node (lf 16980386013) (lf 8265060179407863906358) (lf 16980386013) (lf 16980386013)) (node (lf 136905775440055) (lf 1044943975603830854) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1368103) (lf 783718705078321192) (lf 738672807629848598) (lf 1368103)) (node (lf 1728707) (lf 7527082322370501181480) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 8855446073854818779212) (lf 6778560549) (lf 6778560549)) (node (lf 9445872513900345131228) (lf 12348129288) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11142112669538808283150) (lf 918839888039215168) (lf 8781695104366632828964) (lf 11142112669538808283150)) (node (lf 44535388921925) (lf 9297978762848117375020) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 138001863180300) (lf 1925227) (lf 1925227)) (node (lf 3293453) (lf 1044942872669356040) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3490125) (lf 90169885884430) (lf 4764803079)) (node (lf 135802102669463) (lf 1144050653250650179) (lf 140750642348100) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 9372026949020989390894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913395) (lf 1130537658029604902) (lf 7986913395) (lf 7986913395))) (node (node (lf 18791202838) (lf 3187075) (lf 1044917586855002134) (lf 18791202838)) (node (lf 16980091061) (lf 9371810767442782191646) (lf 16980091061) (lf 16980091061)) (node (lf 15101321375) (lf 8855337980866691924032) (lf 15101321375) (lf 15101321375)) (node (lf 66528440393833) (lf 118755510911056) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8486322024707362447522) (lf 864785697394393132) (lf 1153030366324899862) (lf 8486322024707362447522)) (node (lf 118210990497927) (lf 9298023796645367906344) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 9372062999808240975958) (lf 7047274535) (lf 7047274535)) (node (lf 140204310388927) (lf 17179983880) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1581231) (lf 1116999922857476160) (lf 140749837746214) (lf 1581231)) (node (lf 129757137707210) (lf 8265060173910305767468) (lf 129757137707210) (lf 129757137707210)) (node (lf 110016824881924623630630956) (lf 138004279394318) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3473695) (lf 1071975465952673800) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006739467) (lf 3473751) (lf 972867685371379726) (lf 1006739467)) (node (lf 136902151184565) (lf 9371702681051725103134) (lf 8781623065464292442182) (lf 136902151184565)) (node (lf 8120967257) (lf 8265042163909842763828) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028083) (lf 138004682702958) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14966579351) (lf 756694358199435294) (lf 107764488765508) (lf 14966579351)) (node (lf 17114341567) (lf 9150548917749667250206) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942040) (lf 9150593972437638709312) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141303956283625) (lf 1071975468972752984) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 128105521160357) (lf 878307492130979886) (lf 7969741127546529169444) (lf 128105521160357)) (node (lf 48933166964745) (lf 9150548923247225389096) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 90170355646472) (lf 15503777959) (lf 15503777959)) (node (lf 141304224751857) (lf 1071939182068416520) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 12148170899) (lf 1080973874818842696) (lf 1153049059096592422) (lf 12148170899)) (node (lf 7583965261) (lf 9372062976718496792620) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368016167084) (lf 118757658886232) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3391789) (lf 118753161494540) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 972868784883023884) (lf 1138821)) (node (lf 101716973625493) (lf 1008923970718318659) (lf 129754720993360) (lf 101716973625493)) (node (lf 186924762021956) (lf 7527136368864564609070) (lf 186924762021956) (lf 186924762021956)) (node (lf 1144046262788374758) (lf 1130512369127571492) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12080816274) (lf 3178857) (lf 972886377069330446) (lf 12080816274)) (node (lf 1548459) (lf 9150368773764572102686) (lf 1099009158747635792) (lf 1548459)) (node (lf 1810587) (lf 7896071254737473241142) (lf 1810587) (lf 1810587)) (node (lf 69826975260727) (lf 1130537660042870852) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88255274414891845003001860) (lf 1008913529518686238) (lf 17181081680) (lf 88255274414891845003001860)) (node (lf 17248559293) (lf 9371720700947792756776) (lf 17248559293) (lf 17248559293)) (node (lf 1990819) (lf 9150593976835685220424) (lf 1990819) (lf 1990819)) (node (lf 2089211) (lf 1130537662861443182) (lf 2089211) (lf 2089211))) (node (node (lf 11611234469) (lf 878307492667850806) (lf 1153030367264423972) (lf 11611234469)) (node (lf 127556839325892) (lf 9371729710346070769708) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835899593) (lf 138004682096648) (lf 136904835899593) (lf 136904835899593)) (node (lf 3482023) (lf 107764488110088) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 17180524556) (lf 4630585349)) (node (lf 11437260579116744491030) (lf 1135030264486920288) (lf 140753461772398) (lf 11437260579116744491030)) (node (lf 122610110881991) (lf 9371864819434403758126) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192107241) (lf 1130511269750145062) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615985488007) (lf 3277173) (lf 140753058463758) (lf 100615985488007)) (node (lf 4362575917) (lf 8264961087021922041886) (lf 9076861061328427384936) (lf 4362575917)) (node (lf 6510338135) (lf 9371864823832450269238) (lf 6510338135) (lf 6510338135)) (node (lf 135805995245751) (lf 1130533262130511942) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30239724199943) (lf 878307491728326696) (lf 8707610882799672016918) (lf 30239724199943)) (node (lf 125907840344261) (lf 7379517376979811090472) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 9150666036628746534988) (lf 15638241445) (lf 15638241445)) (node (lf 9335178535360133824700) (lf 17179967496) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11142328850567594819598) (lf 963875879145463872) (lf 9076861023945032040484) (lf 11142328850567594819598)) (node (lf 44535388872717) (lf 7896071249239915102252) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 138004547862540) (lf 15906726091) (lf 15906726091)) (node (lf 3408153) (lf 972886377069330440) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617434119) (lf 3457359) (lf 127553281785870) (lf 2617434119)) (node (lf 135801968320663) (lf 6346436652957855711262) (lf 1153040265016705092) (lf 135801968320663)) (node (lf 8120901719) (lf 7084369478396991160372) (lf 8120901719) (lf 8120901719)) (node (lf 16577880275) (lf 107764488822852) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269907) (lf 3416479) (lf 101166076821540) (lf 1269907)) (node (lf 4362592311) (lf 8855337962174994251806) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 7896125303430559924288) (lf 1843297) (lf 1843297)) (node (lf 1693419988264583256) (lf 138004547862608) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1384489) (lf 918841537910636588) (lf 1107967979624726550) (lf 1384489)) (node (lf 1035937878814244998) (lf 8265042157312772997160) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 9298276029010826690656) (lf 7986798663) (lf 7986798663)) (node (lf 9445881521099197104318) (lf 12349243400) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 16174653609) (lf 1144019869408149568) (lf 8781541983078813581350) (lf 16174653609)) (node (lf 7449747527) (lf 8855401020266358947884) (lf 7449747527) (lf 7449747527)) (node (lf 139104127639757) (lf 138005084798990) (lf 139104127639757) (lf 139104127639757)) (node (lf 3195173) (lf 1071984262045827080) (lf 3195173) (lf 3195173)))) (node (node (node (lf 3020005387) (lf 3391835) (lf 140748494503950) (lf 3020005387)) (node (lf 9150449853405433594024) (lf 7379472335485979164702) (lf 9076861042636729712710) (lf 9150449853405433594024)) (node (lf 136903762043081) (lf 8855355988668131672116) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104933028021) (lf 17181376667) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1843393) (lf 810737553727979550) (lf 127555698065512) (lf 1843393)) (node (lf 12819226783) (lf 9150593953745941037086) (lf 12819226783) (lf 12819226783)) (node (lf 827427) (lf 9298239982621621616704) (lf 827427) (lf 827427)) (node (lf 136905641107641) (lf 1130538760896692312) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3154485291) (lf 1008901980485607470) (lf 882806693040783396) (lf 3154485291)) (node (lf 44535120437257) (lf 9298167911833444024360) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454227529) (lf 12349300744) (lf 62129454227529) (lf 62129454227529)) (node (lf 141304224686273) (lf 882795691481792520) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 8929043885775664726162) (lf 1135017065582231619) (lf 1153052357631524902) (lf 8929043885775664726162)) (node (lf 62127843418185) (lf 7527082325669036064814) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007367613317292) (lf 138005085061236) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3359023) (lf 82473304375308) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 127555697704972) (lf 1138823)) (node (lf 134702859460773) (lf 1117010363385823299) (lf 17181376592) (lf 134702859460773)) (node (lf 48934106488855) (lf 9150449847353957941294) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144046262788341934) (lf 1044925283906158628) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1237015) (lf 3342697) (lf 1107994367903711246) (lf 1237015)) (node (lf 1564843) (lf 7084360459103108497438) (lf 9003056061838852423768) (lf 1564843)) (node (lf 1826971) (lf 9298023804341949300790) (lf 1826971) (lf 1826971)) (node (lf 113038991888536552793096246) (lf 140750642700356) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 99517413499013) (lf 1116979577060089886) (lf 1062977065341255784) (lf 99517413499013)) (node (lf 2105537) (lf 7527055300772736909352) (lf 2105537) (lf 2105537)) (node (lf 7852597349) (lf 9298276015816687157320) (lf 7852597349) (lf 7852597349)) (node (lf 68727329366077) (lf 140754334629998) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15906218149) (lf 1008913531129298998) (lf 1071946878650286116) (lf 15906218149)) (node (lf 1663051) (lf 8264952087519248678956) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 138005219033096) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178761) (lf 127555697704968) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 140751984590860) (lf 11074183301)) (node (lf 11437512784544503480342) (lf 1117024657037197379) (lf 7969885260326791331908) (lf 11437512784544503480342)) (node (lf 118211661586583) (lf 9298122879135705120814) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175194345) (lf 137999850012710) (lf 16175194345) (lf 16175194345))) (node (node (lf 819742003734659206) (lf 3309943) (lf 140753461166094) (lf 819742003734659206)) (node (lf 499765) (lf 9371765731446508404766) (lf 9076870070726705397868) (lf 499765)) (node (lf 778327) (lf 9371909859828724056118) (lf 778327) (lf 778327)) (node (lf 135805189939383) (lf 1098987168984891462) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88859811120682653817520134) (lf 963862690173468712) (lf 1062950677196406806) (lf 88859811120682653817520134)) (node (lf 918844288368394372) (lf 8855256902879259574312) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443547845) (lf 9372062994310682837068) (lf 16443547845) (lf 16443547845)) (node (lf 14093884496544902529118) (lf 12348145672) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 16040452263) (lf 1008911876090257472) (lf 882806693175001126) (lf 16040452263)) (node (lf 12248998395249496195084) (lf 9298023798844391161900) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9224444023324234301610) (lf 12349300750) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391773) (lf 118753162035208) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3293521) (lf 82468740972558) (lf 13355901063)) (node (lf 9076626847213796245654) (lf 7084306415907579953182) (lf 1153051260133146692) (lf 9076626847213796245654)) (node (lf 5973401673) (lf 7527136372163099492404) (lf 5973401673) (lf 5973401673)) (node (lf 2007157) (lf 16845832272) (lf 2007157) (lf 2007157))) (node (node (lf 19059408908) (lf 3539325) (lf 1044925283436396580) (lf 19059408908)) (node (lf 4228309039) (lf 7896125284738862252062) (lf 4228309039) (lf 4228309039)) (node (lf 193520556818512) (lf 9298077853035035983936) (lf 193520556818512) (lf 193520556818512)) (node (lf 136905775554777) (lf 138005084799056) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 57727112224777) (lf 1080971124496269356) (lf 1153049058022850582) (lf 57727112224777)) (node (lf 44535120453701) (lf 9371846801737359360040) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 9372081028500401651824) (lf 16577798375) (lf 16577798375)) (node (lf 141304359002337) (lf 118757188632584) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1974441) (lf 918844280247222339) (lf 1071947978161913894) (lf 1974441)) (node (lf 5033746447) (lf 8855446056262632734764) (lf 5033746447) (lf 5033746447)) (node (lf 132507057823949) (lf 85222218694678) (lf 132507057823949) (lf 132507057823949)) (node (lf 3162407) (lf 1108015258624950280) (lf 3162407) (lf 3162407)))) (node (node (node (lf 3154370575) (lf 3318163) (lf 972868784883023886) (lf 3154370575)) (node (lf 1116998273120764072) (lf 8855211861385427648542) (lf 1071975465952673872) (lf 1116998273120764072)) (node (lf 136354006221000) (lf 8855401024664405458996) (lf 136354006221000) (lf 136354006221000)) (node (lf 9298276040563618513076) (lf 1130512371275055172) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 352291) (lf 864780749256523806) (lf 17181376660) (lf 352291)) (node (lf 1581121) (lf 9298239963929923944478) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 9372081002112122585152) (lf 1925349) (lf 1925349)) (node (lf 136904835801273) (lf 1130533264412213352) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11745468587) (lf 1135014320159031342) (lf 1044936279626416164) (lf 11745468587)) (node (lf 57730333810761) (lf 9372026945722454507560) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500509225) (lf 108862053597192) (lf 66527500509225) (lf 66527500509225)) (node (lf 141303956119745) (lf 1044925280483049480) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 11363716799950764785700) (lf 1144024269602144328) (lf 107764488208452) (lf 11363716799950764785700)) (node (lf 1728595) (lf 9150395804158429397038) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 101165472858134) (lf 7584210991) (lf 7584210991)) (node (lf 3522863) (lf 9932767244) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 1044942872669356044) (lf 1204363)) (node (lf 9002857885867424759956) (lf 1144031961552699459) (lf 1108004267937939544) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 8265042160611307880494) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856946257) (lf 1071946881670430756) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3691241495) (lf 3309933) (lf 129749620490254) (lf 3691241495)) (node (lf 1466523) (lf 8264952079822667284510) (lf 1153051261475323992) (lf 1466523)) (node (lf 2056395) (lf 9150485880549023481910) (lf 2056395) (lf 2056395)) (node (lf 140204444672231) (lf 138001997496390) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 8412526040113757855906) (lf 1144003926154002462) (lf 140753327259756) (lf 8412526040113757855906)) (node (lf 680003) (lf 9150368779262130241576) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 8855401037858544992332) (lf 7315693637) (lf 7315693637)) (node (lf 141304224719085) (lf 939622408) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1433647) (lf 900825483422728227) (lf 8560262117887677497380) (lf 1433647)) (node (lf 13758980235) (lf 7896026213243641315372) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 90170355646476) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326217) (lf 17181376520) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3424585) (lf 140753326931980) (lf 1105927)) (node (lf 105015777091751) (lf 1144046257687216240) (lf 1044942872669454404) (lf 105015777091751)) (node (lf 8191327264458147414166) (lf 9298167915131978907694) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248952557) (lf 1062940781927301158) (lf 17248952557) (lf 17248952557))) (node (node (lf 963870386419851398) (lf 3424633) (lf 882788000269369366) (lf 963870386419851398)) (node (lf 1024061) (lf 8265006123018195828766) (lf 1024061) (lf 1024061)) (node (lf 778271) (lf 9298239977124063477814) (lf 778271) (lf 778271)) (node (lf 9150697582724241866934) (lf 140750777180230) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 100617059360903) (lf 1116999921246863400) (lf 8707745990788493377558) (lf 100617059360903)) (node (lf 1630279) (lf 7896071247040891846696) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 9298167937122211463254) (lf 1892455) (lf 1892455)) (node (lf 115457101795695841518534718) (lf 118753161494536) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12953444525) (lf 1080971125838446656) (lf 1044936279760633894) (lf 12953444525)) (node (lf 130306960629957) (lf 8265042159511796252716) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930605) (lf 138001997414414) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522845) (lf 134148203872264) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2751537157) (lf 3539285) (lf 747687700647411726) (lf 2751537157)) (node (lf 101717107974313) (lf 8264898036627138740254) (lf 1107994367903793222) (lf 101717107974313)) (node (lf 794713) (lf 9150449850652492824628) (lf 794713) (lf 794713)) (node (lf 68727597867061) (lf 138004280049768) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1288081174635470870) (lf 3441023) (lf 882796796362391590) (lf 1288081174635470870)) (node (lf 8523341871) (lf 9298077834343338311710) (lf 8523341871) (lf 8523341871)) (node (lf 141302345474265) (lf 9150548936441364922432) (lf 141302345474265) (lf 141302345474265)) (node (lf 141303956299961) (lf 1044953871208480856) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 15637749927) (lf 1144008874291871788) (lf 828753601907441700) (lf 15637749927)) (node (lf 48933703852103) (lf 9298077839840896450600) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 10401988616) (lf 16040911047) (lf 16040911047)) (node (lf 141304358969537) (lf 747680004065902600) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 3691421747) (lf 963880284506996808) (lf 1153040263003439142) (lf 3691421747)) (node (lf 12322848423588385046542) (lf 9150666019036560490540) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139104127590573) (lf 16845832340) (lf 139104127590573) (lf 139104127590573)) (node (lf 3326247) (lf 90162369511436) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134659219) (lf 3473761) (lf 12348686350) (lf 10134659219)) (node (lf 1007677) (lf 6641611579735509680158) (lf 1062977062656868432) (lf 1007677)) (node (lf 778315) (lf 9150593965840568942644) (lf 778315) (lf 778315)) (node (lf 1135043461982748852) (lf 972885279906660420) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1400995) (lf 900806791725080606) (lf 1062957274131955780) (lf 1400995)) (node (lf 175926223028284) (lf 9372080983420424912926) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925351) (lf 9150503904843137646664) (lf 1925351) (lf 1925351)) (node (lf 9187586568371679461560) (lf 140754334580840) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15772016811) (lf 878307492533633076) (lf 140749837729828) (lf 15772016811)) (node (lf 99135754527527676485877828) (lf 6715398563727063498796) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751456828358694338600) (lf 16844980232) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 9482770506746634698944) (lf 101166210138120) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 101716973740181) (lf 1008918473160097859) (lf 108863999836230) (lf 101716973740181)) (node (lf 16309182611) (lf 7527091332868290822190) (lf 16309182611) (lf 16309182611)) (node (lf 8523735087) (lf 1062934734277804054) (lf 8523735087) (lf 8523735087)) (node (lf 3473717) (lf 882795691481792524) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 548871) (lf 3424567) (lf 101166210138124) (lf 548871)) (node (lf 103916265447589) (lf 1135019264605519939) (lf 140750777417798) (lf 103916265447589)) (node (lf 1531287650886631492) (lf 9297978763947629002798) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 140203907735727) (lf 101166076878884) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7748434236364146507923) (lf 3195235) (lf 107757508788238) (lf 7748434236364146507923)) (node (lf 11585104751533025017898) (lf 7895990176750040891422) (lf 1099008059235991632) (lf 11585104751533025017898)) (node (lf 1810643) (lf 9372026952319524274228) (lf 1810643) (lf 1810643)) (node (lf 69827109511223) (lf 1130533261996294212) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 88253503491431971867082756) (lf 963857187447791646) (lf 127553281785936) (lf 88253503491431971867082756)) (node (lf 12953559225) (lf 8264916056523206393896) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 9298122893429356281928) (lf 1925315) (lf 1925315)) (node (lf 1040507) (lf 1130538762238869612) (lf 1040507) (lf 1040507))) (node (node (lf 11068316684945203691532) (lf 1144013272338382900) (lf 7969885242734605287460) (lf 11068316684945203691532)) (node (lf 128107668906181) (lf 8855220876281263800364) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 129752774836232) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195139) (lf 1062940778772611080) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3195205) (lf 118753162035212) (lf 1089541)) (node (lf 65424633258023) (lf 1117015865977405536) (lf 1071986466035187820) (lf 65424633258023)) (node (lf 103367511432038389123694614) (lf 8855355985369596788782) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1657386792662171728) (lf 140754334023716) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 100615985488019) (lf 3482023) (lf 140751984590862) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 7379517371482252951582) (lf 1153056759033544792) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 8855355989767643299894) (lf 16980353229) (lf 16980353229)) (node (lf 136905775308983) (lf 1044943973456347206) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 30239724216359) (lf 810740302842593320) (lf 7969732112650693017622) (lf 30239724216359)) (node (lf 1613893) (lf 8264952085320225423400) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 9150593979034708475980) (lf 15906709733) (lf 15906709733)) (node (lf 9445872513900345131196) (lf 108856348868616) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11142328850567594852390) (lf 918839882200670272) (lf 9003056033251550101540) (lf 11142328850567594852390)) (node (lf 59928551710789) (lf 9371765739143089799212) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 10402529292) (lf 7449976939) (lf 7449976939)) (node (lf 3162383) (lf 1071964470836232200) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543626759) (lf 3539277) (lf 91269397528590) (lf 1543626759)) (node (lf 100617327796375) (lf 1144052854756982908) (lf 8560262135479863541828) (lf 100617327796375)) (node (lf 1777753) (lf 9298276001523035996206) (lf 1777753) (lf 1777753)) (node (lf 7852679251) (lf 1130538757541249062) (lf 7852679251) (lf 7852679251))) (node (node (lf 153937533648904) (lf 3219847) (lf 1062931985364516886) (lf 153937533648904)) (node (lf 16980091053) (lf 7527172388865490616350) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 9150485886046581620800) (lf 17114587351) (lf 17114587351)) (node (lf 66528440393817) (lf 138003205521488) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8486285992611741450374) (lf 864785690951942188) (lf 972859988790345750) (lf 8486285992611741450374)) (node (lf 127007083520135) (lf 9371810772940340330536) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986864231) (lf 9150666047623862812768) (lf 7986864231) (lf 7986864231)) (node (lf 9445881521099734106334) (lf 82473304375304) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 16174817455) (lf 1135012670153392192) (lf 8560172046994641551398) (lf 16174817455)) (node (lf 1062970472097464516) (lf 9150503889449974857772) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110016382146554406048989228) (lf 129752774836238) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3490079) (lf 1098997064119549960) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2885787659) (lf 3490135) (lf 1044925280483049486) (lf 2885787659)) (node (lf 136901614280873) (lf 6420241643651337650206) (lf 1153040265150922822) (lf 136901614280873)) (node (lf 8120901705) (lf 9150485879449511854132) (lf 8120901705) (lf 8120901705)) (node (lf 136905641320629) (lf 134152767889524) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 999903581552459926) (lf 774706001822973982) (lf 108864000393286) (lf 999903581552459926)) (node (lf 12819292335) (lf 9298122870339612098590) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 9298167925027583557696) (lf 843877) (lf 843877)) (node (lf 141303956283577) (lf 1071975466825269336) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15637881001) (lf 900815587818102830) (lf 8707610890496253411364) (lf 15637881001)) (node (lf 57729259986953) (lf 9298122875837170237480) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 137999715434504) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224751841) (lf 140747554865160) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 16308936883) (lf 1117002666804314179) (lf 8781713119864653971494) (lf 16308936883)) (node (lf 6510223433) (lf 9372080991117006307372) (lf 6510223433) (lf 6510223433)) (node (lf 8855504637150434525356) (lf 118757188919384) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3457325) (lf 127550328258572) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1044926379994693644) (lf 1204357)) (node (lf 134702591025317) (lf 1008923977362178134) (lf 130854232637520) (lf 134702591025317)) (node (lf 186924762071108) (lf 7896071250339426730030) (lf 186924762071108) (lf 186924762071108)) (node (lf 9372026984762366017710) (lf 90170356006948) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 98966046916740) (lf 3211625) (lf 1044943972181000206) (lf 98966046916740)) (node (lf 1548443) (lf 9297942726354516951070) (lf 140753461166160) (lf 1548443)) (node (lf 1827027) (lf 8265006136212335362102) (lf 1827027) (lf 1827027)) (node (lf 65428660084791) (lf 1107993268728021060) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 88255274414894044026257412) (lf 1080950779504255006) (lf 1044953870738718808) (lf 88255274414894044026257412)) (node (lf 1581241) (lf 6641611585233067819048) (lf 1581241) (lf 1581241)) (node (lf 8929278100447367282850) (lf 9298167929425630068808) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056435) (lf 1130538762373087342) (lf 2056435) (lf 2056435))) (node (node (lf 15906218155) (lf 963870386754863158) (lf 972867685371740196) (lf 15906218155)) (node (lf 1044953874296258756) (lf 7084360466799689891884) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835899561) (lf 134150821412872) (lf 136904835899561) (lf 136904835899561)) (node (lf 3514795) (lf 108863999754248) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 1044953867785797644) (lf 2483134469)) (node (lf 11437512784544503578662) (lf 1144037461594194016) (lf 140753864425588) (lf 11437512784544503578662)) (node (lf 135804250415303) (lf 8265105211006091182126) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303419363565) (lf 891803996086911014) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118208171532423) (lf 3162487) (lf 1108015258624950286) (lf 118208171532423)) (node (lf 532541) (lf 8855256897381701435422) (lf 1153051262549065832) (lf 532541)) (node (lf 794719) (lf 8265105215404137693238) (lf 794719) (lf 794719)) (node (lf 140204310323415) (lf 1071965573368102982) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 56628540203047) (lf 900812295390167080) (lf 891813891356016662) (lf 56628540203047)) (node (lf 112713432342661) (lf 7527091329569755938856) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 9298239989218691383372) (lf 16443613413) (lf 16443613413)) (node (lf 2089087) (lf 9932226568) (lf 2089087) (lf 2089087))) (node (node (lf 11745452199) (lf 963877535526600768) (lf 1153051257985663012) (lf 11745452199)) (node (lf 59928820162573) (lf 8265006130714777223212) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 17181925388) (lf 15906726059) (lf 15906726059)) (node (lf 3424537) (lf 1044943972181000200) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764917767) (lf 3539279) (lf 130851816718350) (lf 4764917767)) (node (lf 7010591510958326464662) (lf 6420223629252828135454) (lf 1153049061109858372) (lf 7010591510958326464662)) (node (lf 729175) (lf 7527091336166825705524) (lf 729175) (lf 729175)) (node (lf 16577880243) (lf 138001864130628) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269899) (lf 3441021) (lf 882795696850763812) (lf 1269899)) (node (lf 4362592303) (lf 9150485867354883948574) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457315920) (lf 8265060184905422045248) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1693419988264484952) (lf 130852286480464) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 22542605918217) (lf 1008900885470511148) (lf 140747555340310) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 8855337967672552390696) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 9372063005305799114848) (lf 7986798631) (lf 7986798631)) (node (lf 9408965512754617893054) (lf 107762072190984) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1581229) (lf 1144019866924638272) (lf 972868784883367974) (lf 1581229)) (node (lf 5436399631) (lf 9150548925446248644652) (lf 5436399631) (lf 5436399631)) (node (lf 139104127639725) (lf 138005219033102) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227941) (lf 1099005860212703240) (lf 3227941) (lf 3227941)))) (node (node (node (lf 3020005381) (lf 3440987) (lf 101166210138126) (lf 3020005381)) (node (lf 1116998273120780468) (lf 7527046288075924013086) (lf 1153052359779008582) (lf 1116998273120780468)) (node (lf 136904298930377) (lf 9150503893848021368884) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641205941) (lf 17181925560) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15033958558) (lf 810734798842003486) (lf 129754721321068) (lf 15033958558)) (node (lf 17114325167) (lf 9298167906335885885470) (lf 17114325167) (lf 17114325167)) (node (lf 843843) (lf 9372026958916594040896) (lf 843843) (lf 843843)) (node (lf 141303956185305) (lf 140751984877656) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7181017131) (lf 1008913530592428078) (lf 891813892295540772) (lf 7181017131)) (node (lf 57730333745221) (lf 9371954888128416448552) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 16845832200) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304224555201) (lf 891802890870751240) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1482805) (lf 1135017070347386952) (lf 1153055656166457382) (lf 1482805)) (node (lf 62128917192781) (lf 7896017207143898185774) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 17181139092) (lf 1957999) (lf 1957999)) (node (lf 3408175) (lf 90169885884428) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 129754720993292) (lf 1204359)) (node (lf 134702322458773) (lf 1117010368419266646) (lf 1044953873154637912) (lf 134702322458773)) (node (lf 65426915254295) (lf 9298023799943902789678) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144045712696983726) (lf 1130531060825522212) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2080563219) (lf 3457387) (lf 140750776483854) (lf 2080563219)) (node (lf 1564827) (lf 7379508364282998194206) (lf 8781713147352444665944) (lf 1564827)) (node (lf 1728715) (lf 9371810780636921724982) (lf 1728715) (lf 1728715)) (node (lf 140204444672243) (lf 140754334285892) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 125906229502117) (lf 1134996726899245086) (lf 1071984264596013160) (lf 125906229502117)) (node (lf 565315) (lf 7895990182247599030312) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 9372062992111659581512) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675347516) (lf 140753863925876) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15906349229) (lf 1080971125167358006) (lf 1098968476817162276) (lf 15906349229)) (node (lf 630859) (lf 9297969755648862617644) (lf 630859) (lf 630859)) (node (lf 136904835670185) (lf 17181138952) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211529) (lf 129754720993288) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 1071984262045827084) (lf 13221666949)) (node (lf 93696104730988573316399126) (lf 1117024662070427760) (lf 8560181070686570725444) (lf 93696104730988573316399126)) (node (lf 122609976533143) (lf 9371909855430677545006) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248952559) (lf 1130522264866586662) (lf 17248952559) (lf 17248952559))) (node (node (lf 963857191810515078) (lf 3342711) (lf 738672812193251350) (lf 963857191810515078)) (node (lf 8389107765) (lf 7379562407478526738462) (lf 1153052362329145452) (lf 8389107765)) (node (lf 8523604055) (lf 8855446061760190873654) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363734) (lf 1130537660177088582) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 88859811120685952352403462) (lf 1008913530189774888) (lf 1071957876451164182) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 9150404808059149271080) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 9372081008709192351820) (lf 16443547813) (lf 16443547813)) (node (lf 14093884496544902529086) (lf 107756703039496) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 16040583343) (lf 1008913531800387648) (lf 891813892429758502) (lf 16040583343)) (node (lf 12249124497688531386380) (lf 9371810775139363586092) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941613) (lf 16845832206) (lf 1941613) (lf 1941613)) (node (lf 3440925) (lf 127550328799240) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 972859988789870606) (lf 13356032135)) (node (lf 9076653869361651826838) (lf 7379454321087469649950) (lf 972886377069412422) (lf 9076653869361651826838)) (node (lf 8120901719) (lf 7896071253637961613364) (lf 8120901719) (lf 8120901719)) (node (lf 68727597867123) (lf 118759605100632) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 19059408908) (lf 3359103) (lf 1062939681945911332) (lf 19059408908)) (node (lf 4228309023) (lf 8265060166213724373022) (lf 4228309023) (lf 4228309023)) (node (lf 193520556769360) (lf 9371864829330008408128) (lf 193520556769360) (lf 193520556769360)) (node (lf 136905775554745) (lf 138005219033168) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1333122667058069512) (lf 1116999921515298860) (lf 9003074039953478221846) (lf 1333122667058069512)) (node (lf 48933166964805) (lf 7896125290236420390952) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 9372081032898448162936) (lf 15638257863) (lf 15638257863)) (node (lf 141304359002305) (lf 127553281785864) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1974465) (lf 918844288233209928) (lf 140748629082150) (lf 1974465)) (node (lf 7449698319) (lf 9150593961442522431532) (lf 7449698319) (lf 7449698319)) (node (lf 139104396091597) (lf 90170356564004) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211559) (lf 140753326931976) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9961448981879698046982) (lf 3375457) (lf 1044926379994693646) (lf 9961448981879698046982)) (node (lf 516157) (lf 9150359766565317345310) (lf 1098997064119550032) (lf 516157)) (node (lf 1117015867454570696) (lf 9298122882434240004148) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1135043461982863540) (lf 107762542051396) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 417827) (lf 864777994370547742) (lf 891820488291565636) (lf 417827)) (node (lf 175926223028284) (lf 9372026940224896368670) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990885) (lf 7896125307828606435400) (lf 1990885) (lf 1990885)) (node (lf 9445854497302812360920) (lf 1071984265065775208) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11611234443) (lf 1144009973803499566) (lf 1062950678135930916) (lf 11611234443)) (node (lf 48933703852041) (lf 9298275998224501112872) (lf 48933703852041) (lf 48933703852041)) (node (lf 108807751488355205487820872) (lf 108859906113544) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 9482770506747171700960) (lf 1062939679260966920) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1387172460931489842) (lf 963882476215304259) (lf 1044942878038360132) (lf 1387172460931489842)) (node (lf 712787) (lf 9297969756748374245422) (lf 712787) (lf 712787)) (node (lf 8523735147) (lf 138001058545686) (lf 8523735147) (lf 8523735147)) (node (lf 3375413) (lf 118757188632588) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 140750642249740) (lf 1597579)) (node (lf 9002839869819446395028) (lf 1080987066810892384) (lf 140751985377368) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 8855337970971087274030) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856913489) (lf 1130534359360454692) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5838725143) (lf 3285391) (lf 135247849717774) (lf 5838725143)) (node (lf 2056371) (lf 8855247890182446678046) (lf 9003083083436616695896) (lf 2056371)) (node (lf 1663131) (lf 9298059833138968330294) (lf 1663131) (lf 1663131)) (node (lf 140204444672215) (lf 972886381565771846) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8412490009117514285188) (lf 1144001175226966046) (lf 140753864130676) (lf 8412490009117514285188)) (node (lf 1614019) (lf 9371729708147047514152) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 9150548943038434689100) (lf 7315693605) (lf 7315693605)) (node (lf 141304224719069) (lf 9932210184) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 25841409253391) (lf 900825489529700416) (lf 8781623046772594769956) (lf 25841409253391)) (node (lf 15772246155) (lf 8264961094718503436332) (lf 15772246155) (lf 15772246155)) (node (lf 9150634525732254580904) (lf 137999849668620) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178765) (lf 891820483057057800) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006706695) (lf 3457353) (lf 140753461166092) (lf 1006706695)) (node (lf 105015777091735) (lf 1135043453861691459) (lf 1062957271447371844) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 9371954891426951331886) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248952553) (lf 1130533259983028262) (lf 17248952553) (lf 17248952553))) (node (node (lf 7896026205551422750854) (lf 3449251) (lf 891795199524126742) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 8855301933377975222302) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 7527172407557188288576) (lf 8523603999) (lf 8523603999)) (node (lf 9372063017957162926262) (lf 140750776918086) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 127005875364007) (lf 1135014319756378152) (lf 891795194960723990) (lf 127005875364007)) (node (lf 5839069255) (lf 8265006128515753967656) (lf 5839069255) (lf 5839069255)) (node (lf 7449944167) (lf 9371954913417183887446) (lf 7449944167) (lf 7449944167)) (node (lf 141304358953199) (lf 127550328258568) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1433773) (lf 1116998268757737507) (lf 1062950678270148646) (lf 1433773)) (node (lf 1062970472097464516) (lf 9298059827641410191404) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722466349) (lf 10402529294) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359007) (lf 17180524552) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4899020805) (lf 3359063) (lf 101166075904014) (lf 4899020805)) (node (lf 136901614297269) (lf 8855193846986918133790) (lf 140750776565830) (lf 136901614297269)) (node (lf 8120901705) (lf 9298023803242437673012) (lf 8120901705) (lf 8120901705)) (node (lf 8121131061) (lf 129754721378412) (lf 8121131061) (lf 8121131061))) (node (node (lf 1288081174635470862) (lf 3473791) (lf 972868788909965350) (lf 1288081174635470862)) (node (lf 8523341855) (lf 9371864810638310735902) (lf 8523341855) (lf 8523341855)) (node (lf 15101305049) (lf 9298122889031309770816) (lf 15101305049) (lf 15101305049)) (node (lf 136905775456473) (lf 1044953869060997208) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 128105521160359) (lf 1144021519279570988) (lf 7231871364596804927524) (lf 128105521160359)) (node (lf 57729796874311) (lf 9371864816135868874792) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 16844439560) (lf 16040911015) (lf 16040911015)) (node (lf 141304358904033) (lf 891795194289242120) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 3691405331) (lf 1008916280780783688) (lf 8707908129171172032550) (lf 3691405331)) (node (lf 12322920488879407054862) (lf 9298239971626505338924) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 130307497500845) (lf 107762542608452) (lf 130307497500845) (lf 130307497500845)) (node (lf 3424553) (lf 91262015356940) (lf 3424553) (lf 3424553)))) (node (node (node (lf 12013707411) (lf 3490145) (lf 127555697704974) (lf 12013707411)) (node (lf 516147) (lf 6715398556030482104350) (lf 1071984262045827152) (lf 516147)) (node (lf 1007711) (lf 9298167918430513791028) (lf 1007711) (lf 1007711)) (node (lf 2023543) (lf 1130522266879852612) (lf 2023543) (lf 2023543))) (node (node (lf 1466531) (lf 900827138461597726) (lf 140750642905156) (lf 1466531)) (node (lf 21475369022) (lf 6420241649148895789096) (lf 21475369022) (lf 21475369022)) (node (lf 1990887) (lf 9298077857433082495048) (lf 1990887) (lf 1990887)) (node (lf 9445854497302006923448) (lf 1071986464089030764) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 15771984011) (lf 900827139937992756) (lf 7305793448880598712356) (lf 15771984011)) (node (lf 99135164195684672269221896) (lf 7084333445201925619756) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487591464) (lf 118757658394632) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 9482770504547611443392) (lf 891803990382395400) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 134702591025331) (lf 1008918479804039244) (lf 972886383511928902) (lf 134702591025331)) (node (lf 1089988771729391762) (lf 7896026214343152943150) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140203907735787) (lf 1130533258909286422) (lf 140203907735787) (lf 140203907735787)) (node (lf 3506485) (lf 891802890870751244) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 882796790993436684) (lf 77978150488493595035746308)) (node (lf 103916265447573) (lf 1135019269370642508) (lf 118759604551760) (lf 103916265447573)) (node (lf 186922882973764) (lf 9371765740242601426990) (lf 186922882973764) (lf 186922882973764)) (node (lf 140203773485231) (lf 138001058660388) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 98966046916740) (lf 3309923) (lf 1071964470836232206) (lf 98966046916740)) (node (lf 1564861) (lf 8264925058224903012382) (lf 1108015258624950352) (lf 1564861)) (node (lf 1810635) (lf 7379562420672666271798) (lf 1810635) (lf 1810635)) (node (lf 66528440148023) (lf 1130534361507938372) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 88255274414894044227608610) (lf 963877533244899358) (lf 129752305074256) (lf 88255274414894044227608610)) (node (lf 141300197728441) (lf 9150359772062875484200) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925283) (lf 9371909869724328706120) (lf 1925283) (lf 1925283)) (node (lf 1007723) (lf 140753327317100) (lf 1007723) (lf 1007723))) (node (node (lf 11068532865973856059428) (lf 864791194952532022) (lf 8560181053094384680996) (lf 11068532865973856059428)) (node (lf 1044953874296258756) (lf 9150368781461153497132) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835915945) (lf 138004547862536) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293443) (lf 1071947978161569800) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3227973) (lf 127550328799244) (lf 872488965)) (node (lf 65425170161703) (lf 1135030262339436640) (lf 1108015263054217324) (lf 65425170161703)) (node (lf 119311441748167) (lf 9150503890549486485550) (lf 119311441748167) (lf 119311441748167)) (node (lf 1657386792662138960) (lf 101166211096614) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118208171532435) (lf 3539313) (lf 1062977062656868366) (lf 118208171532435)) (node (lf 1548349) (lf 7527091324072197799966) (lf 8781713156148537688168) (lf 1548349)) (node (lf 138553499295948) (lf 9150503894947532996662) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204310421719) (lf 1130531063107223622) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 25841275035655) (lf 864783498371137576) (lf 8707601875600417259542) (lf 25841275035655)) (node (lf 5167980613) (lf 9371756729744811786280) (lf 5167980613) (lf 5167980613)) (node (lf 16443580645) (lf 9298167931624653324364) (lf 16443580645) (lf 16443580645)) (node (lf 9445872513900345000124) (lf 5368807432) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11142328842320922066958) (lf 918841539252813888) (lf 1153049058962374692) (lf 11142328842320922066958)) (node (lf 42336231399437) (lf 7379562415175108132908) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261412394) (lf 16844980236) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3211535) (lf 140750642249736) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617368583) (lf 3359055) (lf 9932767246) (lf 2617368583)) (node (lf 135801968418967) (lf 1144052852273938499) (lf 8707836088069808390212) (lf 135801968418967)) (node (lf 6510288983) (lf 9372062977818008420398) (lf 6510288983) (lf 6510288983)) (node (lf 16577896691) (lf 140748629696550) (lf 16577896691) (lf 16577896691))) (node (node (lf 18791202824) (lf 3375485) (lf 1071939184619274262) (lf 18791202824)) (node (lf 1135012671898681516) (lf 7896107270340352737310) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 14967038111) (lf 9298059838636526469184) (lf 14967038111) (lf 14967038111)) (node (lf 66528440295513) (lf 138004279394384) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8486322021408760414342) (lf 878307491996762156) (lf 1062931982679932950) (lf 8486322021408760414342)) (node (lf 1035945575462789314) (lf 7527172394363048755240) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927751) (lf 9298240000213807661152) (lf 7449927751) (lf 7449927751)) (node (lf 9445881521099734106302) (lf 90169885884424) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1974447) (lf 1135012667535679552) (lf 891803991053746214) (lf 1974447)) (node (lf 129757137707204) (lf 9371864818334892130348) (lf 129757137707204) (lf 129757137707204)) (node (lf 139104396091627) (lf 130852286480398) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522847) (lf 140751984590856) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5033287691) (lf 3539287) (lf 1062939679260966926) (lf 5033287691)) (node (lf 136902151184553) (lf 6641602572536254922782) (lf 8781695123058330501190) (lf 136902151184553)) (node (lf 123709622509769) (lf 7896125296833490157620) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664576181) (lf 138005085356148) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1581215) (lf 878296495940796446) (lf 12349243472) (lf 1581215)) (node (lf 12819292319) (lf 9371909846634584522782) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 9371954901322555981888) (lf 942181) (lf 942181)) (node (lf 136905641238745) (lf 1098997064589541464) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1044936279962468516) (lf 900827139535339566) (lf 8781397866791225835556) (lf 1044936279962468516)) (node (lf 48933703852101) (lf 8855446054063609479208) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 91269867290632) (lf 1908841) (lf 1908841)) (node (lf 141304224751809) (lf 747687700647411720) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 16308953267) (lf 1117002671837872200) (lf 9076861025044543668262) (lf 16308953267)) (node (lf 7583965257) (lf 6715425586424339398702) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007368015970476) (lf 127553751908456) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3506477) (lf 130849265795084) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 140748628738060) (lf 1335429)) (node (lf 134702591025301) (lf 1080981565829988419) (lf 134152767570000) (lf 134702591025301)) (node (lf 1761367) (lf 8265006131814288850990) (lf 1761367) (lf 1761367)) (node (lf 1080995317913796782) (lf 137999715794980) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 98966046916740) (lf 3260777) (lf 1062958370958917646) (lf 98966046916740)) (node (lf 2056381) (lf 9371729702649489375262) (lf 8707908156658962727000) (lf 2056381)) (node (lf 1827019) (lf 8855301946572114755638) (lf 1827019) (lf 1827019)) (node (lf 69826975031351) (lf 1130538759554515012) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517413531813) (lf 1080971123556745246) (lf 1071975468502990936) (lf 99517413531813)) (node (lf 17248559289) (lf 7084333443002902364200) (lf 17248559289) (lf 17248559289)) (node (lf 1876069) (lf 9371954905720602493000) (lf 1876069) (lf 1876069)) (node (lf 2056427) (lf 140753461534830) (lf 2056427) (lf 2056427))) (node (node (lf 130303739125925) (lf 963877534855512118) (lf 1044925280483409956) (lf 130303739125925)) (node (lf 127557845983430) (lf 7379508371979579588652) (lf 127557845983430) (lf 127557845983430)) (node (lf 136905372803273) (lf 138005084798984) (lf 136905372803273) (lf 136905372803273)) (node (lf 3547567) (lf 12348686344) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 1062968266563715084) (lf 4630618117)) (node (lf 11437512784544503578646) (lf 1144037459110920259) (lf 140753998643318) (lf 11437512784544503578646)) (node (lf 119311441649815) (lf 8855401021365870575662) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175194349) (lf 1130512369261789222) (lf 16175194349) (lf 16175194349))) (node (node (lf 118209782210711) (lf 3252619) (lf 140753326931982) (lf 118209782210711)) (node (lf 8389140541) (lf 9150404802561591132190) (lf 9076870068527682142312) (lf 8389140541)) (node (lf 8523620447) (lf 8855401025763917086774) (lf 8523620447) (lf 8523620447)) (node (lf 140204310323383) (lf 1071965571220619334) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88858040197222780681601030) (lf 900827139132686376) (lf 101165136740374) (lf 88858040197222780681601030)) (node (lf 125907840311429) (lf 7896026211044618059816) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676933) (lf 9372026965513663807564) (lf 15906676933) (lf 15906676933)) (node (lf 69826975227999) (lf 90162369511432) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 16040452267) (lf 1008911876090232867) (lf 1153052357497307172) (lf 16040452267)) (node (lf 59928551661581) (lf 8855301941074556616748) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 90170355646478) (lf 16040943819) (lf 16040943819)) (node (lf 3473689) (lf 1071965570347876360) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4765048839) (lf 3211601) (lf 738672804676943886) (lf 4765048839)) (node (lf 9076653869361651925158) (lf 6641584558137745408030) (lf 8781713136357328388164) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 8264961099116549947444) (lf 66526963769431) (lf 66526963769431)) (node (lf 16309182643) (lf 138001998348358) (lf 16309182643) (lf 16309182643))) (node (node (lf 2326540) (lf 3473789) (lf 90169886244900) (lf 2326540)) (node (lf 4362592287) (lf 9298059819944828796958) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457315920) (lf 8855355995265201438784) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1693419988130267224) (lf 130850138996816) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 57727112241189) (lf 1008900880973979692) (lf 8560262110191096102934) (lf 57727112241189)) (node (lf 1035945575395639430) (lf 9150485872852442087464) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 9372081019704308629600) (lf 6912794663) (lf 6912794663)) (node (lf 141304359002361) (lf 108861583835144) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1974445) (lf 1144021520621748288) (lf 1044926379995037734) (lf 1974445)) (node (lf 6376005647) (lf 9298122878036193493036) (lf 6376005647) (lf 6376005647)) (node (lf 130307900154029) (lf 17181138958) (lf 130307900154029) (lf 130307900154029)) (node (lf 3260709) (lf 140753058463752) (lf 3260709) (lf 3260709)))) (node (node (node (lf 5167751181) (lf 3490139) (lf 891803990382395406) (lf 5167751181)) (node (lf 1116994424628740264) (lf 7895981169550786134046) (lf 1044953867785797712) (lf 1116994424628740264)) (node (lf 123159866687688) (lf 9371864822732938641460) (lf 123159866687688) (lf 123159866687688)) (node (lf 139104664461493) (lf 891820488761327684) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 303139) (lf 819744752982736926) (lf 130854232948846) (lf 303139)) (node (lf 17114325151) (lf 9371954882630858309662) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 9298276011418640646208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956185273) (lf 140754334449752) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3154468875) (lf 1080959579020197934) (lf 101166076264484) (lf 3154468875)) (node (lf 48933166948361) (lf 9150666016837537234984) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642281) (lf 107762541953032) (lf 66528037642281) (lf 66528037642281)) (node (lf 141303956250849) (lf 90165322481672) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 64324987412517) (lf 1144024267454660680) (lf 1153056755678101542) (lf 64324987412517)) (node (lf 62128917192777) (lf 8264952088618760306734) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523751535) (lf 17181925524) (lf 8523751535) (lf 8523751535)) (node (lf 3457327) (lf 12349243404) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 17181376524) (lf 1335431)) (node (lf 6936804533563976614036) (lf 1135024762163740739) (lf 1062968271664152664) (lf 6936804533563976614036)) (node (lf 65426781003847) (lf 9371810776238875213870) (lf 65426781003847) (lf 65426781003847)) (node (lf 1974385) (lf 1062939682415673380) (lf 1974385) (lf 1974385))) (node (node (lf 3691175955) (lf 3195245) (lf 118753162035214) (lf 3691175955)) (node (lf 2056383) (lf 7527082316872943042590) (lf 9003074076237361938520) (lf 2056383)) (node (lf 2056403) (lf 7896107283534492270646) (lf 2056403) (lf 2056403)) (node (lf 136905775538391) (lf 108862053679174) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 125906229436549) (lf 1134993975838007326) (lf 140753058824296) (lf 125906229436549)) (node (lf 581699) (lf 8264925063722461151272) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 9372081006510169096264) (lf 7047258149) (lf 7047258149)) (node (lf 1711436586065756220) (lf 140754334679156) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 130304812884133) (lf 1135007169977540662) (lf 1107975676206120996) (lf 130304812884133)) (node (lf 876619) (lf 7084369473998944649260) (lf 876619) (lf 876619)) (node (lf 9150666052579048063176) (lf 17181925384) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227913) (lf 130854232637448) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3375433) (lf 1071986461069115404) (lf 13221798021)) (node (lf 101717107957927) (lf 1135039055815114819) (lf 1153030369411907652) (lf 101717107957927)) (node (lf 135804116066455) (lf 8855446057362144362542) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303419347177) (lf 1044926383417786406) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 963870386419851410) (lf 3375481) (lf 747680011448008726) (lf 963870386419851410)) (node (lf 499757) (lf 7527136360068471586846) (lf 9076897092324469669996) (lf 499757)) (node (lf 6376054815) (lf 9298167919530025418806) (lf 6376054815) (lf 6376054815)) (node (lf 9372063017957968363702) (lf 1107994368239648838) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 100617059377319) (lf 1080956280485314600) (lf 140749837615126) (lf 100617059377319)) (node (lf 1026930679425286276) (lf 7379562412976084877352) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 8855446079352376918102) (lf 15369543845) (lf 15369543845)) (node (lf 14093884496544902398014) (lf 108856348885000) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1071961176664260774) (lf 1080969474624847936) (lf 101166210482214) (lf 1071961176664260774)) (node (lf 12249124496039062568972) (lf 7527172396562072010796) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68726792478765) (lf 138001863180302) (lf 68726792478765) (lf 68726792478765)) (node (lf 3473693) (lf 129749620490248) (lf 3473693) (lf 3473693)))) (node (node (node (lf 108862792450183) (lf 3391829) (lf 1071939182068416526) (lf 108862792450183)) (node (lf 9076653868811560468630) (lf 7527028273677414498334) (lf 1044943972181082182) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 8265006135112823734324) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867109) (lf 138003206307928) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1302559) (lf 3383707) (lf 1071946881200668708) (lf 1302559)) (node (lf 8523341879) (lf 8855355976573503766558) (lf 8523341879) (lf 8523341879)) (node (lf 15101321433) (lf 8265105220901695832128) (lf 15101321433) (lf 15101321433)) (node (lf 141303956300009) (lf 17181139024) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11342766245) (lf 1135001675037114412) (lf 9076861016248450646038) (lf 11342766245)) (node (lf 57729259987013) (lf 8265060171711282511912) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 10401972232) (lf 15638257831) (lf 15638257831)) (node (lf 141304358969585) (lf 129752305074184) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1080969475363537064) (lf 963880277192015907) (lf 8560262118987189125158) (lf 1080969475363537064)) (node (lf 7449665551) (lf 9298167914032467279916) (lf 7449665551) (lf 7449665551)) (node (lf 139104396091565) (lf 91269868191782) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260711) (lf 140753461166088) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204243) (lf 3408225) (lf 1071947978161569806) (lf 1204243)) (node (lf 499763) (lf 9297933719155262193694) (lf 1108004263508508752) (lf 499763)) (node (lf 136354476007624) (lf 9371909858729212428340) (lf 136354476007624) (lf 136354476007624)) (node (lf 1117027414004498612) (lf 138001863278660) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1351843) (lf 878307491057238046) (lf 107762072289348) (lf 1351843)) (node (lf 175926223028284) (lf 9298275992726942973982) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 8265060189303468556360) (lf 1876163) (lf 1876163)) (node (lf 9445854497302812360888) (lf 1130534363923857512) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15772000427) (lf 819754099167117364) (lf 1071957877390688292) (lf 15772000427)) (node (lf 57729796874249) (lf 9372062974519473537064) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487820840) (lf 138001997414408) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 9482770506747171700928) (lf 1071946878649925640) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 1387172460931489828) (lf 963882483530252364) (lf 1062957276547874884) (lf 1387172460931489828)) (node (lf 16309215443) (lf 9371756733043346669614) (lf 16309215443) (lf 16309215443)) (node (lf 69826438324271) (lf 85222218137622) (lf 69826438324271) (lf 69826438324271)) (node (lf 3391797) (lf 127553281785868) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335443) (lf 3522881) (lf 108857020432396) (lf 1335443)) (node (lf 9002857884217955877012) (lf 1080987063388209219) (lf 1062977067757174888) (lf 9002857884217955877012)) (node (lf 103366625961301253300994070) (lf 9371846805035894243374) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129722695761) (lf 1130537657895387172) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838921751) (lf 3375473) (lf 17180524558) (lf 5838921751)) (node (lf 1400987) (lf 9297969747952281223198) (lf 9076870059731589120088) (lf 1400987)) (node (lf 9224371956932425629850) (lf 9371846809433940754486) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204444672183) (lf 972886379418288198) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8412526037914533249156) (lf 1144021518340046878) (lf 6125057705276382412822) (lf 8412526037914533249156)) (node (lf 1630403) (lf 7084360464600666636328) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 9298122895628379537484) (lf 7852564549) (lf 7852564549)) (node (lf 141304224653533) (lf 90162369495048) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 61026049810471) (lf 900825483422752832) (lf 1153040262869221412) (lf 61026049810471)) (node (lf 1053954476615417994) (lf 8855256905078282829868) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9150666052579047833768) (lf 16845832204) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3195149) (lf 107757508788232) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543577607) (lf 3391821) (lf 140753863868428) (lf 1543577607)) (node (lf 101717107859607) (lf 1135043458626453624) (lf 1071964470836330564) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 9150666020136072118318) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153054011731837160) (lf 1071947981182058534) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5972877321) (lf 3473785) (lf 82473304850454) (lf 5972877321)) (node (lf 16980123837) (lf 9150449838557864919070) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 7896107289032050409536) (lf 15101321431) (lf 15101321431)) (node (lf 9372058511608756486326) (lf 140754334302278) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 127005875298439) (lf 1144006675268616232) (lf 7969885235038023893014) (lf 127005875298439)) (node (lf 98531217821732469624815622) (lf 8855301938875533361192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 9298239994716249522262) (lf 7986815079) (lf 7986815079)) (node (lf 141304358887647) (lf 129749619949576) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1433769) (lf 1116998271643877440) (lf 1071957877524906022) (lf 1433769)) (node (lf 120960038027460) (lf 9371846803936382615596) (lf 120960038027460) (lf 120960038027460)) (node (lf 68726792429613) (lf 16844980238) (lf 68726792429613) (lf 68726792429613)) (node (lf 3408159) (lf 1044953867785797640) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4899282953) (lf 3408215) (lf 891802890870751246) (lf 4899282953)) (node (lf 136902151184567) (lf 9150341752166807830558) (lf 8560262136579375169606) (lf 136902151184567)) (node (lf 729161) (lf 9371810779537410097204) (lf 729161) (lf 729161)) (node (lf 8389566517) (lf 138004548485228) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551960982613777367054) (lf 3506559) (lf 1044926382948024358) (lf 10551960982613777367054)) (node (lf 12953575607) (lf 8265105202209998159902) (lf 12953575607) (lf 12953575607)) (node (lf 17248821469) (lf 9371909865326282195008) (lf 17248821469) (lf 17248821469)) (node (lf 136905775456441) (lf 1130531064315183192) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416524453) (lf 864786796906020910) (lf 7305658340891777351716) (lf 12416524453)) (node (lf 44535120453641) (lf 8265105207707556298792) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 10403086344) (lf 16577781959) (lf 16577781959)) (node (lf 141304358904001) (lf 972859988789870600) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 7717969971) (lf 1080973872671359048) (lf 8781695105466144456742) (lf 7717969971)) (node (lf 5436448841) (lf 9372026947921477763116) (lf 5436448841) (lf 5436448841)) (node (lf 139104127393965) (lf 10403086416) (lf 139104127393965) (lf 139104127393965)) (node (lf 3457321) (lf 108856348885004) (lf 3457321) (lf 3457321)))) (node (node (node (lf 14161191059) (lf 3514795) (lf 130854232637454) (lf 14161191059)) (node (lf 516139) (lf 7084333437505344225310) (lf 1099005860212703312) (lf 516139)) (node (lf 680011) (lf 9371954894725486215220) (lf 680011) (lf 680011)) (node (lf 66528440377431) (lf 1044942873944719428) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1351717) (lf 918821190502998046) (lf 108861583917126) (lf 1351717)) (node (lf 21475369020) (lf 6641602578033813061672) (lf 21475369020) (lf 21475369020)) (node (lf 1892547) (lf 9371864833728054919240) (lf 1892547) (lf 1892547)) (node (lf 9445854496202495295672) (lf 1130534364192292972) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8633859947400709554314) (lf 963869287243235380) (lf 882795692287361060) (lf 8633859947400709554314)) (node (lf 119310502125765) (lf 7527055302971760164908) (lf 119310502125765) (lf 119310502125765)) (node (lf 108807751488355205353373736) (lf 138003205521416) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 9482761497348356702400) (lf 91264834125832) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 99517816152213) (lf 1080976073842098252) (lf 1044943977549987910) (lf 99517816152213)) (node (lf 7852466259) (lf 8264961095818015064110) (lf 7852466259) (lf 7852466259)) (node (lf 132507192090799) (lf 140754333909014) (lf 132507192090799) (lf 132507192090799)) (node (lf 3522869) (lf 90165322481676) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 1106053) (lf 3359035) (lf 891803990382395404) (lf 1106053)) (node (lf 134702859493557) (lf 1144026468625399884) (lf 127555697705040) (lf 134702859493557)) (node (lf 186924762071122) (lf 7379562416274619760686) (lf 186924762071122) (lf 186924762071122)) (node (lf 140203773452463) (lf 891802896575283236) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10000416900) (lf 3342691) (lf 108857020432398) (lf 10000416900)) (node (lf 1548467) (lf 8855220868584682405918) (lf 140753326932048) (lf 1548467)) (node (lf 2056413) (lf 7527136373262611120182) (lf 2056413) (lf 2056413)) (node (lf 69826975260759) (lf 1098986069473263684) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88255274378863047984037892) (lf 1008893184392585246) (lf 130851816718416) (lf 88255274378863047984037892)) (node (lf 1581245) (lf 9297933724652820332584) (lf 1581245) (lf 1581245)) (node (lf 1990851) (lf 8855446071655795523656) (lf 1990851) (lf 1990851)) (node (lf 2072827) (lf 140754334613612) (lf 2072827) (lf 2072827))) (node (node (lf 11068532865973856059404) (lf 864791188510081078) (lf 8781541981979301953572) (lf 11068532865973856059404)) (node (lf 118760746303684) (lf 9297942734051098345516) (lf 118760746303684) (lf 118760746303684)) (node (lf 136905372803301) (lf 130852286480392) (lf 136905372803301) (lf 136905372803301)) (node (lf 3449251) (lf 140748628738056) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 130849266335756) (lf 2483101701)) (node (lf 65424633159703) (lf 1135030259721961539) (lf 140753327554668) (lf 65424633159703)) (node (lf 119311441748119) (lf 9298077843139431333934) (lf 119311441748119) (lf 119311441748119)) (node (lf 1657386792527921232) (lf 138001058676774) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 118209782145171) (lf 3195253) (lf 1071984262045827086) (lf 118209782145171)) (node (lf 4362575925) (lf 7896026205547059920926) (lf 9003074085033454960744) (lf 4362575925)) (node (lf 1826911) (lf 9298077847537477845046) (lf 1826911) (lf 1826911)) (node (lf 140204310421687) (lf 1062958374113345606) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 56628003282983) (lf 864783491928686632) (lf 7969741119849947774998) (lf 56628003282983)) (node (lf 97926681079912863791333380) (lf 7084369471799921393704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 9371954907919625748556) (lf 15638241477) (lf 15638241477)) (node (lf 9445872513899808129212) (lf 127550328242184) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11142328850567594852366) (lf 963875884313002048) (lf 8781713118765142343716) (lf 11142328850567594852366)) (node (lf 59928820162629) (lf 7527136367765052981292) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 129752774836236) (lf 16040960235) (lf 16040960235)) (node (lf 3375385) (lf 108857020432392) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764852231) (lf 3408207) (lf 118757188632590) (lf 4764852231)) (node (lf 105015642742935) (lf 1144052856904466556) (lf 8781623064364780814404) (lf 105015642742935)) (node (lf 5973401673) (lf 9372080992216517935150) (lf 5973401673) (lf 5973401673)) (node (lf 16443662547) (lf 140754334040102) (lf 16443662547) (lf 16443662547))) (node (node (lf 1302683) (lf 3391869) (lf 747687708029403172) (lf 1302683)) (node (lf 1564735) (lf 8265042151815214858270) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 9371846814931498893376) (lf 17114587295) (lf 17114587295)) (node (lf 66528306077785) (lf 129752774836304) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8486322024707295297670) (lf 900827139401121836) (lf 1071939182068891670) (lf 8486322024707295297670)) (node (lf 963880284776317062) (lf 7896107275837910876200) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927719) (lf 9372026976508780085344) (lf 7449927719) (lf 7449927719)) (node (lf 9445881521099733975230) (lf 91269397528584) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1417385) (lf 1135014321366990912) (lf 8560181054193896308774) (lf 1417385)) (node (lf 5436432399) (lf 8265105209906579554348) (lf 5436432399) (lf 5436432399)) (node (lf 132507057873101) (lf 138004682096654) (lf 132507057873101) (lf 132507057873101)) (node (lf 3178789) (lf 1062977062656868360) (lf 3178789) (lf 3178789)))) (node (node (node (lf 111062084173963) (lf 3359067) (lf 1071946878649925646) (lf 111062084173963)) (node (lf 864792845495992488) (lf 7084324430306089467934) (lf 1153049061244076102) (lf 864792845495992488)) (node (lf 136904298930391) (lf 8265060178308352278580) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104933028069) (lf 138005219573878) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1843359) (lf 783713201077731358) (lf 118759605043288) (lf 1843359)) (node (lf 17114325175) (lf 8855446048566051340318) (lf 17114325175) (lf 17114325175)) (node (lf 827459) (lf 9150666030031676768320) (lf 827459) (lf 827459)) (node (lf 136905641238713) (lf 1108004263844298840) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1400875) (lf 918829992434565166) (lf 1153012775078117412) (lf 1400875)) (node (lf 57729796874309) (lf 9150593959243499175976) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642343) (lf 137999849668616) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304224686305) (lf 101166075904008) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 16308920467) (lf 1135017068199903304) (lf 1153051258119880742) (lf 16308920467)) (node (lf 7584096337) (lf 7084360467899201519662) (lf 7584096337) (lf 7584096337)) (node (lf 9298226494919463764140) (lf 130852286791790) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3522861) (lf 17179983884) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 12348686348) (lf 1597573)) (node (lf 103915996881045) (lf 1080981571400237142) (lf 135252279214160) (lf 103915996881045)) (node (lf 65426915254343) (lf 8855301942174068244526) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144046262788374702) (lf 972867689868099620) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12080816260) (lf 3309929) (lf 1071965570347876366) (lf 12080816260)) (node (lf 1564851) (lf 6715425577628246376478) (lf 8781695132953935151192) (lf 1564851)) (node (lf 2056415) (lf 9150449851752004452406) (lf 2056415) (lf 2056415)) (node (lf 113039213253971786519593014) (lf 140750642962500) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 125906229469349) (lf 1116982328389730334) (lf 140751985082456) (lf 125906229469349)) (node (lf 17248559289) (lf 7379481348182792060968) (lf 17248559289) (lf 17248559289)) (node (lf 7315726437) (lf 9372026963314640552008) (lf 7315726437) (lf 7315726437)) (node (lf 2072701) (lf 140753461272686) (lf 2072701) (lf 2072701))) (node (node (lf 12684992677) (lf 1008906378532118582) (lf 1062939679261327396) (lf 12684992677)) (node (lf 127557845983428) (lf 7896017206044386557996) (lf 127557845983428) (lf 127557845983428)) (node (lf 136905372803241) (lf 135250333057032) (lf 136905372803241) (lf 136905372803241)) (node (lf 3383707) (lf 118759604551688) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 1071975465952673804) (lf 4630814725)) (node (lf 11437512780695877238806) (lf 1144037463741677664) (lf 891820483728162884) (lf 11437512780695877238806)) (node (lf 135804250415255) (lf 9150548926545760272430) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303419363561) (lf 91269867634726) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118209782145159) (lf 3277175) (lf 1108016358136594446) (lf 118209782145159)) (node (lf 4094074925) (lf 9297978755151535980574) (lf 1153052362060709992) (lf 4094074925)) (node (lf 6510338079) (lf 9150548930943806783542) (lf 6510338079) (lf 6510338079)) (node (lf 140204310192311) (lf 1130534361642156102) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88859811084653856798556166) (lf 918841537642201128) (lf 972878684648833046) (lf 88859811084653856798556166)) (node (lf 1026932878649893058) (lf 8264961092519480180776) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906676901) (lf 9298276018015710412876) (lf 15906676901) (lf 15906676901)) (node (lf 69826975227967) (lf 91262015356936) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12819226791) (lf 1008911880586788928) (lf 1153055656032239652) (lf 12819226791)) (node (lf 12249124497688531386436) (lf 9150449846254446313516) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040943787) (lf 137999849668622) (lf 16040943787) (lf 16040943787)) (node (lf 3375389) (lf 140750776483848) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3244369) (lf 891795194289242126) (lf 11208417415)) (node (lf 9076653869361651925142) (lf 6715371534432717832222) (lf 9076861041537218084932) (lf 9076653869361651925142)) (node (lf 6510288983) (lf 7379562419573154644020) (lf 6510288983) (lf 6510288983)) (node (lf 9224480056519836713138) (lf 12349300816) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2326588) (lf 3506557) (lf 972867689398337572) (lf 2326588)) (node (lf 8523358271) (lf 9371846796239801221150) (lf 8523358271) (lf 8523358271)) (node (lf 193520556818520) (lf 9150503900445091135552) (lf 193520556818520) (lf 193520556818520)) (node (lf 136905775554793) (lf 138004682096720) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57727112241161) (lf 1008913530458210348) (lf 1153040261929697302) (lf 57727112241161)) (node (lf 1646665) (lf 9298059825442386935848) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 9298276037806919712880) (lf 16040927463) (lf 16040927463)) (node (lf 141304359002353) (lf 9932767240) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1581225) (lf 918844280247222307) (lf 1062940778772955174) (lf 1581225)) (node (lf 7449747471) (lf 9371909854331165917228) (lf 7449747471) (lf 7449747471)) (node (lf 139104396091621) (lf 17181925390) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309861) (lf 1071986461069115400) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9887797121270128132100) (lf 3539291) (lf 91264834125838) (lf 9887797121270128132100)) (node (lf 1116998273120780456) (lf 8264916051025648255006) (lf 1062968266563715152) (lf 1116998273120780456)) (node (lf 136354476007638) (lf 8265105214304626065460) (lf 136354476007638) (lf 136354476007638)) (node (lf 1135043461982863588) (lf 891820486613844036) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 319523) (lf 819741998096760862) (lf 134152767832180) (lf 319523)) (node (lf 9371810785588483047582) (lf 9150666011339979096094) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892581) (lf 9372062987713613070400) (lf 1892581) (lf 1892581)) (node (lf 141303956054201) (lf 1062977065811017832) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7181033515) (lf 1135002774548742190) (lf 972878685588357156) (lf 7181033515)) (node (lf 57729259970569) (lf 9298239969427482083368) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 138001863180296) (lf 62129453998121) (lf 62129453998121)) (node (lf 141303956250817) (lf 972867685371379720) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1387141674136125476) (lf 1144024264971190339) (lf 891820490707484740) (lf 1387141674136125476)) (node (lf 12396716473473078755400) (lf 8855247898978539700270) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826572574767) (lf 738675561106538518) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506479) (lf 107762072190988) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 972885277557686284) (lf 1597575)) (node (lf 9002857885867424759972) (lf 1144031964036055126) (lf 1071975470918910040) (lf 9002857885867424759972)) (node (lf 65426781003799) (lf 7527172397661583638574) (lf 65426781003799) (lf 65426781003799)) (node (lf 62129856946281) (lf 1130533259848810532) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838659603) (lf 3244397) (lf 127550328799246) (lf 5838659603)) (node (lf 1466539) (lf 7896017198347805163550) (lf 9076861052532334362712) (lf 1466539)) (node (lf 1728667) (lf 8265042165009354391606) (lf 1728667) (lf 1728667)) (node (lf 136905775538359) (lf 108859906195526) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 6641602578041397330052) (lf 1135014319085289502) (lf 1108015260638298220) (lf 6641602578041397330052)) (node (lf 614467) (lf 8855220874082240544808) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 8265105227498765598796) (lf 7852630117) (lf 7852630117)) (node (lf 1711436586065690684) (lf 140754334695542) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1062952877763674276) (lf 1144014371850010678) (lf 140748494864420) (lf 1062952877763674276)) (node (lf 15772262603) (lf 7527091331768779194412) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579048063144) (lf 16845537292) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293449) (lf 134152767569928) (lf 3293449) (lf 3293449)))) (node (node (node (lf 107763146588293) (lf 3408201) (lf 1108015258624950284) (lf 107763146588293)) (node (lf 101717107957911) (lf 1135039060579942512) (lf 972885277557784644) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 9150593962542034059310) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175177961) (lf 1130531060959739942) (lf 16175177961) (lf 16175177961))) (node (node (lf 963870385950048390) (lf 3408249) (lf 101165137297430) (lf 963870385950048390)) (node (lf 8389107757) (lf 7896071241543333707806) (lf 1153056760375722092) (lf 8389107757)) (node (lf 1040479) (lf 9371954895824997842998) (lf 1040479) (lf 1040479)) (node (lf 9372063017957968232630) (lf 1130538759688732742) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 127005875314855) (lf 1080971124227833896) (lf 7969876227838769135638) (lf 127005875314855)) (node (lf 1026932878448541828) (lf 7527136365566029725736) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041038983332) (lf 9150593984532266614870) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 14093884496544365527102) (lf 5368823816) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11745468585) (lf 1080969471201927232) (lf 972878685722574886) (lf 11745468585)) (node (lf 130305886871749) (lf 7896107278036934131756) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 108862053597198) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490077) (lf 130849266335752) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4899020807) (lf 3424597) (lf 140747554865166) (lf 4899020807)) (node (lf 106115288719541) (lf 7895963155152276619294) (lf 1062958370958999622) (lf 106115288719541)) (node (lf 8120967257) (lf 8855301945472603127860) (lf 8120967257) (lf 8120967257)) (node (lf 8389599349) (lf 127555698122856) (lf 8389599349) (lf 8389599349))) (node (node (lf 1288063580368977934) (lf 3408255) (lf 101166211039270) (lf 1288063580368977934)) (node (lf 4228243487) (lf 9150503881753393463326) (lf 4228243487) (lf 4228243487)) (node (lf 17248821471) (lf 8855401031261475225664) (lf 17248821471) (lf 17248821471)) (node (lf 141303956299993) (lf 17181925456) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12416524455) (lf 1135014320024813612) (lf 1153051257046138902) (lf 12416524455)) (node (lf 40136939708425) (lf 9150503887250951602216) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 16844423176) (lf 16577847527) (lf 16577847527)) (node (lf 141304358969569) (lf 130851816718344) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1466419) (lf 963880282359513160) (lf 8781623047872106397734) (lf 1466419)) (node (lf 12322920488879407054918) (lf 9371954890327439704108) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139104127590605) (lf 12349300884) (lf 139104127590605) (lf 139104127590605)) (node (lf 3309863) (lf 9932226572) (lf 3309863) (lf 3309863)))) (node (node (node (lf 5570224147) (lf 3440993) (lf 140748628738062) (lf 5570224147)) (node (lf 499755) (lf 9371720695450234617886) (lf 140751984590928) (lf 499755)) (node (lf 778323) (lf 8855446060660679245876) (lf 778323) (lf 778323)) (node (lf 1135041812513980596) (lf 972885282054144068) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1368227) (lf 900809546275553310) (lf 1044942875622441028) (lf 1368227)) (node (lf 175926223028284) (lf 9372062969021915398174) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876131) (lf 8855355999663247949896) (lf 1876131) (lf 1876131)) (node (lf 9445854497302812229816) (lf 1130538761970434152) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11745452171) (lf 864790095440904244) (lf 1098979475154960420) (lf 11745452171)) (node (lf 57730333745161) (lf 6641611587432091074604) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807456308923179341512744) (lf 10402529288) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 9482770506747171569856) (lf 140748494503944) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 101716973740197) (lf 1008918477656555596) (lf 140750643200068) (lf 101716973740197)) (node (lf 14430134419) (lf 7084369475098456277038) (lf 14430134419) (lf 14430134419)) (node (lf 7449960495) (lf 1044920335768289302) (lf 7449960495) (lf 7449960495)) (node (lf 3424565) (lf 747687700647411724) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1044943972181000204) (lf 1597587)) (node (lf 9002857885867424645268) (lf 1080987068958376032) (lf 1071984267011932264) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 7896125293534955274286) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1657386792662171752) (lf 1130538757407031332) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 30238650327059) (lf 3408241) (lf 1044953867785797646) (lf 30238650327059)) (node (lf 2056363) (lf 9371756724247253647390) (lf 1153052360986968152) (lf 2056363)) (node (lf 15101305037) (lf 7896125297933001785398) (lf 15101305037) (lf 15101305037)) (node (lf 136905775440087) (lf 1130522267014070342) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8412526040113556504708) (lf 878296496611885096) (lf 7305649325995941199894) (lf 8412526040113556504708)) (node (lf 1663171) (lf 7379508369780556333096) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 9371909871923351961676) (lf 7852564517) (lf 7852564517)) (node (lf 139104664527037) (lf 91262015340552) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 61026049777679) (lf 900827140743299136) (lf 8707908128071660404772) (lf 61026049777679)) (node (lf 1679437) (lf 9150404810258172526636) (lf 1679437) (lf 1679437)) (node (lf 9150666052578913616040) (lf 107762541953036) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3244301) (lf 972885277557686280) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3457357) (lf 82473304375310) (lf 2617319431)) (node (lf 135802102669479) (lf 1144050655733727352) (lf 1107993268392165444) (lf 135802102669479)) (node (lf 9076798002144061472918) (lf 9298239972726016966702) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1990771) (lf 1130534359494672422) (lf 1990771) (lf 1990771))) (node (node (lf 153937533648904) (lf 3539321) (lf 972859992816943126) (lf 153937533648904)) (node (lf 12685058221) (lf 9298023791147809767454) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 8265042170506912530496) (lf 17114603743) (lf 17114603743)) (node (lf 2039929) (lf 118757658394704) (lf 2039929) (lf 2039929))) (node (node (lf 6715398561535624495238) (lf 819749694678155308) (lf 8560181045397803286550) (lf 6715398561535624495238)) (node (lf 127008023060679) (lf 9150449844055423057960) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 9372026971011221946454) (lf 7047274567) (lf 7047274567)) (node (lf 141304358887615) (lf 130849265795080) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 16174669993) (lf 1116998268757762112) (lf 1098979475289178150) (lf 16174669993)) (node (lf 129756131049668) (lf 7896125292435443646508) (lf 129756131049668) (lf 129756131049668)) (node (lf 68726792233005) (lf 127553751547918) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440927) (lf 1062968266563715080) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740205152082650513412) (lf 3424599) (lf 90165322481678) (lf 9740205152082650513412)) (node (lf 136901614297257) (lf 9297915704756752678942) (lf 8707836089169320017990) (lf 136901614297257)) (node (lf 991321) (lf 7896107282434980642868) (lf 991321) (lf 991321)) (node (lf 112434676557187077582389300) (lf 130854233006190) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12819095703) (lf 3539327) (lf 1071947980712296486) (lf 12819095703)) (node (lf 12953575583) (lf 8855401012569777553438) (lf 12953575583) (lf 12953575583)) (node (lf 17248821465) (lf 8855446067257749012544) (lf 17248821465) (lf 17248821465)) (node (lf 136905775325369) (lf 1062968269717995608) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15637749925) (lf 864786790463569966) (lf 747687703466000420) (lf 15637749925)) (node (lf 57730333745223) (lf 8855401018067335692328) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 85222217662472) (lf 16577781927) (lf 16577781927)) (node (lf 141304358772929) (lf 1062931982679457800) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 12282405043) (lf 1080973869248479299) (lf 9003056034351061729318) (lf 12282405043)) (node (lf 6510223437) (lf 9298276000423524368428) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007368016167116) (lf 16845537360) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3375405) (lf 5368823820) (lf 3375405) (lf 3375405)))) (node (node (node (lf 12013723795) (lf 3539297) (lf 17181376526) (lf 12013723795)) (node (lf 1007679) (lf 7379481342685233922078) (lf 140753058463824) (lf 1007679)) (node (lf 1558312547588390986) (lf 9150666023434607001652) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 66528440377399) (lf 1130531062973005892) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 29140078370853) (lf 918841536971112478) (lf 1062958373643583558) (lf 29140078370853)) (node (lf 1581247) (lf 7084324435803647606824) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 8265105225299742343240) (lf 1892515) (lf 1892515)) (node (lf 2056315) (lf 1130537662727225452) (lf 2056315) (lf 2056315))) (node (node (lf 1417261) (lf 1008905279020490804) (lf 8560172045895129923620) (lf 1417261)) (node (lf 128106595147973) (lf 7895990184446622285868) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803303) (lf 127553751547912) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162371) (lf 972868784883023880) (lf 3162371) (lf 3162371))) (node (node (lf 134702322573477) (lf 1117004865827602499) (lf 1062958376059502662) (lf 134702322573477)) (node (lf 7852417093) (lf 8855256906177794457646) (lf 7852417093) (lf 7852417093)) (node (lf 140203907735783) (lf 747687708499165220) (lf 140203907735783) (lf 140203907735783)) (node (lf 3359031) (lf 1044925280483049484) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p37013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4db2a1dc1b1028550e636a9196a86f190434852db800e005c96d542fa85e11baa1ac007002608340455433861609baa18c8710fad50be26f9196a85b155c39d93e50a02182aa15d41d00bd50a62878578a84f15e421fd3b3111110f621e848b087d4d160299344a84b1914298850aa8470c6c96d5421844e0122a0fc34f06fa15e4289917ca83b009c0128ffca837152420c833c84a721c43cb425184a20a3c12954198a4a1b9c2cd541780860184002404981de0122a0ac60d0c261d543a35413885a0d2aa08c00b000e02c2a07c007016501262a080490261503632286d30d71087e18e83448437087c143821aa65b014c996540b88560d12a04cb9318b60adc5c54b93855a0a9c1548b928173121c24082e70e8d02d605c80130169501e34e936e8cf314f428886410ae6222446088ab0d1d19ce03c80848bd319e427986728bcb17a427885e4a80b127c1e25403919a1f8e45187e28fcf207c3f354018a7e15e29ffc169034d4ff629a811ea7f719142988670a7f30b8c12553f780f202ca9fac4ef09e2182a9f9d2072416185c90453f1a4e249b430b926ea5ab069c38192d4a7db204444847e1a7da1f829f7c52d2629041e076802b0302041a35dc7090e0e1dda35bc6b709f61aea9f6c8c911ad051e2af8146a7d70c6c24f8336901f237c141881f101d4fa611693e791b2200e45d8802a7cb155c39d86b4a7c71ad4359824908714f861208438914f230c45353df81f205cc01053dd9b161b0c6bd53db802a142a0d9c1b30e7e182a9ecc79300bd4f5e18a804d067922a644d88a8a7ab077c15153d38066021a9e8c0f70ab6142a9e7c8810f214f36040842707f54f2e02f87c98f924f264618792a78f2204444485190e221429e2c05f105623043c848d391a6235442953c386ea0d6c6ba53c19196215e45d8856a5a71c0496946498a161c2c324849c8fa30c5407787d1105604c4342833ca77f03b4015851502154ef62a78596a7770a0c40988d5100d4ee616582f691730aac17b47878f0e22e29dbc313064d4ed63e393b3918220aa9d8c48909360ef29d7c0ed020d1c4e3808712a75b153c2ca46478e16191a9d5c3130a260d9c19353a98f3e1f2a9d3c18b0545191e323849ca74b144c1b58578a74701e404353a1898e0bb43a45395a72a133a9cfc70909861abc3a3539d85a6026406c539b85ae01c406d536785964d9a9ccc2b70b7e1c5a9cbc4d1272b0be49c9c87b10fa206a393c70905c212fc3af87470aae0af425087270b4e4e0a9c7c4bf271d4e462db92d2a71f1c243af938d85c21d229c5c41f27134c8c3df538789461c9a9c2c3e70bda4a2a9c1c7070e4a1c9c322852b0a150226044800b011d4e060198330869b01441a6537f8e121a4c3a3848b0c9d4df6268873726f74b2443947ab91761eaa1a6c31d086a15741a6537985d61d2a9bbc527065d4dd607b823d02b605129b9c515020d4dc607b8157047a05129b7c2e70e894db607b855502b2050a9b5c69109ca15e29b4c1df04994d9e15682f8a6cb00cc045536380f202da3a5c7090e954d8618d80f5006a00829afc52d07720cda9aec43109394d6e6e38dc509394d669aa888aa6af14d401a8332a6ab230c3e4535383d609aa0d7c553269901ee03d82a280cf032c03341ab835e06ac1514347863a0d1a9a6c31d06914d1618e934c8f774d143dd43d987b24b5e3c487c090934b5c42453518b4e18229a7c709028e156c2af874aa69b15841a4534b8abe05129a4c0f7028d4d1e03c80b0908b21149a2c8d510e54d0e2808670a6830c741a6533fa64a134299ec31d0ac20d3299dc0f70ac2051a99cc7570eb21d34671479f915a1e7a99bd3370ea21d6c69553379a421d3c692533591aa211244bc8ad112d1ff624f83bc8f1b1e343fe533389420b04998c7070e4d4cbe4618822a65b15840a2532b912e22b4412485b91aa216a994c7b110e91e263c48848a64f23243f05325918e21d2431c87d10c54c8e3c3885ea643218c43e8804a63f209c43887cea63b128c1e1531b8b260e3a98cc7f711761eca3a2c7090e894c5e41188c311154c562d385e0a6274c1c31153118fee22ec465459f89de1ad22cec59d09de167a987c4fb0a021822986c4ef09e21822985c78b119d4c262ab86b4a60f234c46a889ca60b4b942dc88cd0c4622863c488a0a5cb0ad49725303a5922312980c703096e17b439852f785624bda97fc255052e06d297ec0f901f60a8a963c7030bda4b1a97dc7070586177439452f98ada189238ac7010e294bde38086590e294bd616492dca5e720543d8c8c90f614bc696f82f4a5df20543fac8c90fe94bb618f832109394bae1f9841ea5d304440cb52e780a20d22972c5b90e2d4b8e0ef817182e20afc15152e18e02196417a871325bf231c40a478f8f1e216c20f52dd83b208b296dc53106694b663e3888191821f42308c7b705f5183e30784f90c2120763c6881c8fe31e343f847818f02220427652d5a5aa1cda96bc8a311b54b5646d87ed91461fb23f4c8d50fd14b4e3118717113e231e46488c6a5a3204c967c8d50f754b3606d92cb91ba1f0e43e87c2a593235446952c7859e12dc39b92c585f21ede46988d510251e2e3c587b6a5870f9c17ec4ab09a10bee17e827305f54b0615580cea57f17c431252bd872e0eea95dc3e707be34a295cc2c905f5) (ReplayFast.packedGroup 6 0x520c3485463840a09c2a27c20503f20a8aa26c5a30b8550ce0b1947ca827154c18e8381282550c627e84ff00414dd611b82a291330c54113941b28aa17dea18883089d3149ca354349a31a17dca3183490292143427485532892513c2cb44e9a89a46541a4937522be45b401f814909c64604274947509f6153c8c89485029245b427486370b3a14341c1917d0a3a464ca3f919689d3465401f850d09d2138c706918f0a2e14648c9917d28ee13ec2a7919128ca462ca1e883110e21f5c44c82212865519e106826ca8cb0c6c1c1859d0cea4ddc337863b05824e1aa26c34922da052428684e31c1a1544a3785970b36463c31d86310a2e14648c9917d0c8a0e0c1bf918b230251e4a0686b509864e3413753758692052428685550b2e166c8b6937522425134a27d17d0a32519c8c7544d870651ca1a4d4630691512e1db849ca88f1a4c28547d1808250f21a4c34928da1f42a21c15928c91f461a484e909c6460402094430aaa153c2a8915f23224654a23944f00be1e5c3c8887111821f5c3e8812f0be245b40b1863716d9510e1a4850d22da058ca3248278c521a2a1a4d18f0a3245f418d88270aa60d22413d18f0a3245f42869181104e1544a23944d2199209e020918f0a3245f428b919309ce138c413918b28561e644088833287a465432284e709c61e643cb881110e220cc3eb833d28961034208944322bd209e020944f0706017c3cc881110660cf420684708bef463441385f6a8d30dfc2cc4827a8c6209c29181492902154ca345481904e51bc8ca8149230201042a4947509f215542a7915f232245b4a409485a31650f441888710fae50cc0778221113152060a4916d286618dc2ce838322fa513c07791950a92010418a85231c1a382c110948103320b8c09987d30fb2230c408882310660c9ca0d839f2242178c11b8193274d5206a4091969107230c44184eca90721c445854819c1a382c18681d504e2064c0c581df05460b9c26f877aa8ff1c6433754758a460524a34546f8a4605242a894658c6e165a455c0f70289209ea318826905723044554827904e154c0a4882b231651248be94750b2e14942009192a893154c1bf85270b3520aea248827a8c646040208315231e05248b6946f22be03bc2a6882b0a9e15448c891950b460164a198827231650f441690cd11860c2c441827109da08343209192904f209c8c748998266067c82f48278a9e51d4a3f917d232208848cb85a30a9a03bc18a830d28ca209c43888990fae04cc7fe81990be20eb40ea817f0b8551fe1c1947da8ea1672a3dc20d0ce920ae0a4918f28de457c2a6882b231650cca3cc041044202f489090cd04820c2c8ca8271287a103c1068831232621c4361864111621a42415d433231e513ca37915f0a9a03bc0208315044220ac8ca947709e2149c292917d23261904a3d882710e222143eb84ed0266168ca3c547b862a51948c75479a3220664318860c9057513c2a680ef00820c5412091211ffa51dc293917d075a0c9c41088c10efe20ac19e8097282e417aa3bc59728eb18ec8cb546f80820c5407b855526ea0514890823f232a506c41688c3104651bca39c0bd231551be18a944f219a51948be94418a4e51322fbd18d288217dca369463a8c645b2a36d16d0c6e154c291946ea8d70dfc2ca5439847e05122fbd441231a51ac8af85f728ae50e4a23468b8b4e18322fbd181283a15340778041062a017c3c987990f2e230c4088871110620cc3eb833d28aa04bc0cc946d232a1a2c27685a10bee4644a38c6290a9e1832a36c54d01de04bc0cc831528d951ae8c6855528d645b43789375287e462aa35d18d0aaa5104291946b22d9513618d944ca8df058c2cb546d8aa2512c280863f09da17dc8c886290c1951ae0ad94698b2e519e31a9196a8871ae41249120a88346348c794432882457c01f942b0f26230c41181af06fe45f4189802928cb0c9c1d68ffca88351248c58553288245b2a31c6ed232d51863d887bca8bf05e4151434986fe0d229e4d3c9104551262a9831d07020d22a21d18f231a4604a219448a8bb4644a2dc3d520bd5136019944ca8b315540ac863b0b2d5156077854d026151462aa9374a8870104a27805f0f32204441983152886457ca2891952836515489054578dd6465aa2ac55526ea45b2a28d44322be514411f916ca8a7232443a84cca8a3155407b81590289510e020944f00be1e5c43887d70f322044419831501de1534a219195283604c48908221232a153407783151c1a1e4c3cc879711862044438888310661f5c19e8131025e10343458199016a13b42d085a32322153c30686130c5e0bb42638746a887153407780410db651443cb944310e208843eb8130a8a3017ca27c023005245f418d8527289b0e0c19a5449a892462ca23943f22da1afc12081632865510e2a8854d01de0c543c987990f2e510c461881110e218c444188330fae4644a2585a30c7e13b2a25c31501de1534098833d0442103435c5449a31645b4a1f94470dba15441209448a887153407783150f261e643cb88c3102221c444188330fae0cf4097840d0332510c35c544982c62d341c385270b2e074c1375447a302462c0209195287a511641588c10f2250aaa21c5010c7e183427685a3232151069ba943f817a4482a1ec3150a92103c19e536d8362)) (q (ReplayFast.packedGroup 6 0x150407780930261223630b85728fab11fc14187d510d921563609436904715649a6480d8b4e177a3ecc2e325c51f5643e880c8f0720443ec434987320f021a2c235054509269e3857681274f1c2bc405981ee09249a540399eda00e40a4916d00b20104a47918080b33db41a4803922da382c7068149029e457c02c80530ac251140a2405986923db401c814f22be45b48c08059231602f41a240599eda0d2401c916d219a460429f831506c60164206833d106221c4458814f22be05241858093232a1e0c3ea9435232619043488221232e1f5e377826e8fab43347b683490072053c8af91810a7e0c541b18059081a0cf441888711162417c3ea81b129011f567b68349007245b40a4814f22be0c2c04991950f0603dc0a1813f09f613bc11086910c82465c8c986ef28f51e0e01c916d02921afca484345a242013c1a2937080b30d247b691810072053c8af80f722da052402c823d009e526409f4059a9060162049c23f0dbe09ba047c0f7047e157c0a04059a2423db4a3983491eda00e40a7915f1c1638340a4916d219a460418a8363066a4654a0d882d118601642b284190f06024c1c48033011e05141a2c55b28b9051607b8145028608d40d5408f840a023a049c9d508da039c82f8ffd158a024ca0b433581ee50e201ccf6d069200e41b7917d06360ddc8c5836323020d3c8b690cd00660cd428684f709de14b4298918f23260d14206842b085a4654890853d10461b043208691115e226c3ea888d009215d48af861702ae014ca1d91908f2f1574a05443380a64d32193c8c910a900e67b6936322be00fc1a4936322be1504448831d00720c9c8c58f6d26ca43349969121086210cca06917d0f2e1f5aa06c349274a1e5e44788710f2e50aa9b2c3490d8a465421a943ea6c722448b6832723163db40ab9496912300e4206832723163db41a4856523020e3418a853f00820cf44188871111e433422f9401274a14348be831b00660cd23ebc033069238347058579285214348c7833726be512a01cc32723163db41a4916d0fae503401c91950a7a433403c941f00a213949b1915f044203bc01f81310fb220444489364a83f43341a48039232a14f4a0687d722da0c9c8c58f6d0aca46041c68041287a103c41889d91a022d1c438825f111e4d8c9d28579000e45f4286833489cb055ca444039a81a1f5c8b68f6d048243349b1803900a2013c8c0915f09ca50aaa06d32d22414dae97982f2a65b0c9c8c580bd1ed91f5e8b6832723163db41a486bf0d8a1b1c8ca9193232e191405e9121048250349f2855d2322516c8c0468f862a524a040c647093a02041fd44e581de0d2429f87990f2e204443888910fae50a42bd812f231e18540cc868e864f3db41a484e5283e1034215842d232a448401e916d064e208ca4e936a90470884113915f02ae51e2193c3491eda507c272842b232a10b4890916d1c1a382c35f86c1232e464c996915f28421f4c4618823219a137c10684750bd20df438c917d231e3ff4a0e83130a260eb4193532d861a03dc029856102ae4cb40a182350356081c138536b8a7a4daaa0fc4e51eda45b4a0f803f291e055c8af541fa2da13941a4947f224250bca4d91950a7a507c866549f81de067c097541f80a20d249b18221047a457c07781310fb22044448941ea9371394a3f912100a245b41209363219951fe8b684e5069251fc8af854129364654a1087d910222244a17941f8af2507c28891930dd211c2a3fd16d09ca383470580f700a615840ab932d028608d40d59445a19a081404448b381de04c2272cf6d0692460418a853f008251148c084e51165515e16082a289cb13948af80ef285e46048b6949f2242526c8ca8f6d00820d2429f8e0d0f321e5c408887111221f5ca2b9401285215ec098812f232614348c78615044206642f886e908de02d48c884c10c1e1a2c17684fb28fe1d1a272d42f230245b4a4f9121293646547b6804102ae013c272542f8d7e50baa50c157047a09baa4fd49b232a46048b68f6d00820c541a4941b106221c4447945723261ba4a17549ba2da1b7ca1748b39eda0104a15468f8be246442ab868a89cb527407b83490a7e22444599499280215ec0a1813f09ca156c110949b0d1d511620694450679527640887992855526e2f69190828f013c07b8249028d52660d8945ca6d72244459936aa92f5224a1f54958a221b1ca005365a74a15e48be8511232608349b2548981ee5222a49c4110679523e01f948f01ee457a42fc47f10be22ec435549186921b048c99197041a0c3c138548f807e00f48af9121291308f49965453a8a62152a2bc5110d825002a1cc55f287150ce2d3873b0c114fb644788710f2e017a99ec05326794b9e3cc93ed0aed46369f687988693515c1a4834f231a154c18e92e71eda45b48c694892865504e0289412a5cf4b9c890548d863a014421a834aa6fb12b49be548b8c62166244ac8c31129515e8c08349291650cca2b918ca86750cc8b647a391821e8aa19d18d06920d3ca19548ba3160d847b6480791aa201c14154898de251ca274c55309d1521e27c85968693520c1a454858c8a1acaa41c0070026021c866548187aa4642a3ec5010c190d261a48f6ca8f303dc99654778d4610f2a3ac31b066951be278860ca8db15442cb546b8926123421b54659062) (q (ReplayFast.packedGroup 6 0xfca5d9037290a42aa01ec03d22aa3c0c780804f02aa531c9278035292e4892a55cfd1295652ec7e89037004a051402f403da9763f4481b8025028a00f402f9225298246a441492a90f264cbc81b92852676493c01a8fd125620514a5d803d297a144495a850d2989531e2009117256a00c410992250a66057408e54c582ba082c08e54c3806a51d2a60cfd1007a52ec81b92b110524aa40a28515297a4a12a5fc02500bd52f6012853b0c364b9e973805ea97720a49548fd108530dd494244258852109424e54b9817a4a5aa5bc19f078952d60199422a967058429494ad84120472a53c5250dc21652414c82902c64892a51c051035d526629093b6a90b151c01294a690534ac494294b5244a0514414948529265122a42d285206e3f4492783bf06d25212414c82923524a141a78fd1206e0094a5681452562017c3c9932f28c652dc92754638a4245fa414d2b1293220a494252b78be204ba414d4a3249e518c41485291fa240dc01294ad028a0ea402f8793039a4cbc2cb93b70a3a4adc37092b4a94720a429492b129464a14a5994b786fe52d61e49268a96707342cc54a3a56252662a99498a8c70d3ca519463252d52c61cb85b0a95f154c2cc54a583be093a414c529294a046a3ccc8290f32017aa56cfd1295700ec85554a98a8e00fca53c19f00be526e9e7812ea8c74e1c95b4145a93652a4954800702923f440a291e50296529a0a2c5551fa23c0c78094ab22aa02f49129117252e051418586f128c552ae82f9224a9533f440a894a7a35252960189116a937526c95854a39fa20dcc942549d86d24a12a4dcfd102923c0c780949b255252748d4814b23ca48942aa905f2156455405e9117252e0c2c3788271040a051402983d524d152760a48529023a48941049116a9373f440a48f031e02053c0a891e5244a46a4a4b8053293349a41ea90aaa92f52540a284ef023a046c0fb818903560a8c11c813ea92b063c1018116a9271bb495b54918ac2050aa47c11d0236080ca46c189054552161d48b44a9074edc98b8576a903215c434547f8a660472a3dc1df05c6093aa39c48108755176277934ca8b714a408d53778a9e4ddaa2ac5350239514629a811aa89704248d45445869e0df492792850c364d5a1e2c541029e04ba1dfc3bf090a0f12a21c2e5049d50fe0f580888d1f012c347543b8cc2142aa1cc0d501d550de3dc80d0a86b133c4048874a85f077c10a542b8abe050aa14c1790a1550963358336860b081c1828270a83f0e8443353058aae4c12a0dc4c901d5505e2a785230c52165aa06c5230b2d502e1d393aaa7fb18c49de53e38a4a15443678596a79b0b9c151530fa61e1af29d6c4a10e414e863718270a73f1ec4960539b8a1e18742b953998ab24d029c8c8670f5d2146428857aa67700b499d4ac5a7222b1404c8c94a723027404d8aa2a71f027419e538d850a0952199c52706654e1e3759370a703154436e859aa6ef18bc2ca53738aa21b3ca42457d909e20922bdc57d09c615ea9b8c63b0b394d9626380e2a6c70e64033535f9c0e382424e52ff85c64bfa8bfc3a9276d45ee8bf918506ce45ea239c4c908e52146428888ea6af144c2bb534f8ab20d2a2fbc5f723294d2e2918594a6770ea49d5532d8dfa191437d517f86b60d448bf5305a61e1aca97dd30d27594b961e588d58792419a464c1b10ab6050a461c6d50c9d23062b0834a9177154c1a54081a5da0202457c55f27c505160ab8144915b1c049c848a38e024c1233cc6c10cf1226e07b934e91330d7ca4a48938a46510a443c31b28492216374947a90fb013444c487b862a506a0d9c633036521c6076937290df1c049cc47278e4e4e3a082c0ed0209042e076810a820703b4081410981da0422099c0ef026504b6077812c867b0c5419e412f81de04ba399c7030e651ce638187388e6b1c0c39a47318e061cc240fc70125c91c5e38087168e6f1c0c39b47c5903e1f123dcc81f0f71202e43e880a908321f443d481190fa21023ccc8110f311e164388784906321c441847a190e21e822d2c8a30b4920fe451883e9077228c41d47dd91461f7241cc8bb10711fde45d87f68fb722ec3ed4809919220223bfc8c90efd20f6464883c90cf235443347ff91aa1ffa436c89b115d213e456884e8f3b230c3ce4005918200122d2c8930b4913b644384ec90d72214276447f90de11fa434c86b08fd219e433847e901721b423f480990d211fa141c80b05051dfe4048282800b1dfc00247858f0a0012971c5010bc1465e2ac821ea32b0134a2a47d186c21f428c9c0f527f9041e28d8106a3230c849e6518f8e0e4e1a8c5c4b92735460618d9380a2fb1c249c6516d86364d7a8afc31b26ed020e06480828c9f1c2c327417d81f205f23a1c7090e851d1e38487468e931c243a4414381ee050a0a0c0f702810e7618f839c823f03d408f411d81ea047208cc0f50231046e07a811a827f03dc09f433186360cc219bc31b066d16c638685b08e4b1c1c39247238e0e1c8a390c7070e410d2e18e834a83d303ec0f443fb86420fea08bc0f5022d038e06380e28e531c1c394512185721c52199c31b06650cbe18d832e80b3013c02c50cd8aba523282fc04f28a13ff6173939e9edb1c249d04e0d80a64cea705c31b26ad275625192fa91630a5c148824c9123008427e81428263) (ReplayFast.packedGroup 6 0x197438993c1a782467aab7d3cf1165467e1f9844b080d458e154952c9ee73dcc8cf814f22c511f62808676823f14cc08f43a188fa0e84202556d85d655ae34d956989861d1aab3c5d3077555963629214aac71d6cab0c6031199557e40e847eaabb12fc3ab88cd85d61d22465c0710bf2069a0f8c659056e16e438988cb119a1fdc3f181f0aab71edc39a554189425502aacc7e90341555e2af8140aaab0af49985553890610eaaa8c56d255d553e0b48071034d5486a9088caaa9b17bcaa5c2db09761cdaaa4c8a10c4d551e15780ff03e95516297811aaa8716e4a998716a8af01c41edc1a728ae0f6a81bc52b206e178aaa0c76b266154fe381868303b2203c39a5347847a013c9a3553d900e1f7c0c2553b8fde069aa9cc52f023154de34e87468fdf1f0c3f741f181fe061414081f0aa6b17bc399553382d2231446687e90fc622840d18185029a187aa98c7e50f16034aa97c1190a6614bc39454b3895a52caa96c169030d0ece1c983b2aa570fcc224841eaa531d8ca93c6690e49549616785ed096e4c4aa91c477080d548642b8406aa3f048433d8250827304e49fc551d8f0a21aaa73c4b329cd546e1678734a9d312dca74551991a2533aa8bc2b30cba1c52a8ac5ef115953d625082c3097e1d4417393310e8e1d242e594f4a9d70b0ca75551389720b6ca7455118ada484aa87c5ef0e6d54360ef8218aa1712341e055098a5a51d2a83d2f10e291e360f9878d10b152ee25d94baa8971b24a258714aa0b0bd4a81d2df0e2d54062f69312a9ff124c1e054fd85861d8ca7dc4a10e494ad695a83aea7cf4f9c39a54f987260eba988c2b326221c52a75c4a129d553de2ad8140a347052c8d154f58aae4e0aa79d2c90e6d53c611f843aa9df1ee442c54ed903a22faa75c76729bd53a62f68736a9cf1a0439a54e5897201c406e410d821a085aa71c65b0d9108ae091822aa9c30e4c1ed54df8baa4cc2a6ec051268d4c4e9898736a9b74b5c1ed530f8aae4c3aa01d403030953662ae821e909321241eb54d78bf21cda988d31103e5535639b884907b5534e32b8714a9a311e41d954cf8cae4482a66c78711b1532e40588dca993215c20154c58d1a1cd2a5dc2d529671a0c39a549da61a51f62a78598a8d315540a054578fe2212aa25c787119550fe41f87b4a56b204446752a98a66046294bc8cb0f0e1b32927c7b10f51489698c81f4a3cb00c408b51a9812219ec127515580da29c288bc529023142ae08c811709de001c0a14fd180e22c5a414c051068d1f5629394688867153409744298cea19bc0ef945685070fcc3ea426d8a8200fc1e288b303b20b440d7c1a70fda0a0a0a2c4bf0e8d00f67e8814523ca445c01e814b085200c48d4403da44a20a47e890ab007606bc927802900be094c4478791110205148f2803d1166088413692a90a2615e435f8433061609aa219d22510523f44855803b035e493c014805f0f264d5488b81eb0412512a136c14523ca3f44855803b105206bc927802900be1e44440803d11660884912879326aa445ca4a843302c646a4136852103d6042201ed22510523f44855803b035e493c014805f0f264d5488b814523ca138c2a092a9292a46a408481eb007a10cc0b1826c88671bc4373929708024ad201ec4e31fa206bc9278029105242ac01d805f0f264d549129117028a47942a092a9292a46a49d7817f0a721e44440803d044204b40cc863102c60754219825d0b2d40de2808674905306bc927949d1fa106be0d790368853445c0a291e51fa2052c0a791a9244a52cc95441af835e4aa488b80331052508c95a8511028a47947e8814f2156009401d94750a6a46a48aa87930852017a8aacfd1004a4d54a1f8108905342ac8aa929706fa20a28aac34f22aa4892a20c4fb28f945560a291e51fa242ac01d81af255215040a794c10f222204459822104a6223c88b94bb061615e435f86c704d6083495a41afa15620a488b837f28824a5c7e881af00a202f48aa54c390260be29a9d353021152ee28685150a2246a495a8035298952e629a94c2a92b00c4a595493806214cc109811ca91f217420d544586fa51d2958c535006a0cda942c81505ed49a629f8363004e3c0e28a92e6828b00f42ad8fd11e063c040d881450292050c0a08011000e49a431892a902a248948d48239046a525415181890b5e05f2934c03d0362156ca37803d0362156c0a48143000e05047e88f031e0249a49548151244a46a411c8235291d49a60a4803d277a524c9124145807a06c42ad8fd1028a4aa49b681590c62013c8aa8433277a489437894b8886700f4318946e828b00f42ad90ab1fa20514942834f06c610cc93452859fa2530481b4145807a06c42ad90ab028a46a40aa814300a620a693483cb250905160a29224860714042788674828b1e4c9aa8fd1004e21c40bf851504a6223c01e81b10ab63c0c7808157028605040298239046a49a41b1853f0aee185430681d50b5e0c0c151403da562051441492a9297600f48d494c90a2a14eca228576a99352ec81b81451fa2223c12994c12155531e12994bea9830094a55c03b00bd525e03c8209011500f69588829255200f4a22c61b250900f601e92972956094c44794bb256220a4954853b028a4d5c2bb924f0a1a4a1401a83c924d25114a3a403d9fa24ac40a2803d23ca)))) (q (q (ReplayFast.packedGroup 6 0x35c4207936d1b0e150c35f8d71008e50f4417886d1b261a4437086411b1505060a4898d0aaa35646589479028235c40d883d51b0d32c60a480910a4618dc4c685550b2e0a4c14c95bb049d26366ae8de11abe35940658d7b0c6e148c0a4849105260a6424b8df71b5a3b7c21d82551b1e089c2098cad1bca2634ae78d870e9617b46584de5829218dc2918edf1b1e032c6bd80331ada3794657946727b937860a48d5d1bc236b46fbc0311c2937860658d7b0c6e148c0a480c90922125c0638edf1bc235b4ad98007016610dc2a985971bcb1b9c2008d8a9bc303249e94dd58dda364a6ddc0351c2936c60a4828b053236b410c8191222d02ee02481491b76385401880bb1aba37940a78dd4817701246dd81491b62032c70a8031017635746e880bd1bc136ee0a48dbf1b7635646fb88c91b0e0f3c6bb4df79b7e36ec0298def9ae235641e58d769ba718b47124dbb8292032c6d88dbf017637dc6dd80bd1db102ee0648491092e031c0278059047a522421b80ba9b77032c6d881511b7e374c70780c72b66569405e8dee9b6336c47088d689b63052470a80311bad032e0a4849b0516122414c80cb1b7614bc70a8191006200d408c83bd0432381c6d88e029c0f18dc76386e5290d380e7808d689b6336ec0a48e15000e032c4648e5f1c9e0f3c6d84dff9aee35641e78d869b77032c6b48149019636b470885230c6e15542cb86eb1cd136b67018d68819713940a480cb000e38546d685230de2165c2aa8d83066a364a6d6c1490196001c70a8dbf00a638946c18dac910b00e40a58e2e866b38840a58e4481970524064828b0912032c6ff833503224d84acf93b109ca17946c18724866b37fc0a4828b09120cd431b86f10b3a165c1c184fb09f250c49d885df006e360c4428724866b05246df88c9066a360c6df8149292236b219acd831b7e05244648e35066a36b66c98dbb1c0e0f546d64e35838a06ec6ff849b091238d472d83bd0bc538d60e281bb1bfe0a2c24493b10bc617942808725110a00da6ffc14909de13c429685230a5e4ec46df8143038a360c0dd8e809b7f37fc77d8d7e9b5b36fc0a88dac9c4b156c0d8868a9bef37dc0a88dee9c0f3a840a88e069c0738940a58e029c23395c0a88e029bff37fc71a814b1c2137fe0a781511bfd3c0672b814f1c493bee6b2814d1ac13bbe31b85552b91263606480cb131626340104edf8dba51b2763c6370a46178a753c6370a4652ba740c28b091217942f1852b0e49396e06480cb0a0614140104e398aae183270ac1912a8901260248ec69bf31e7c3ca4da7a5b24eba024c0491b4d370e06480cb01ee014c0104d83818e56b2275d3cb275d01260248dc2813f052c02f40499b06396c02484eb013d1e8e027823d027d13ae0ab81b129220f2c75340499c7213ac024409f879e3bea024c09f29824f3c024409f893612241e0834f06ea0da4777915f1d010126030803b1c720f3c77d87a31bf20094a6087930f22094c997809f111e0f2c7538e15116601242a58eef007a3b7c72d4e158332009424d84890782088409582271cb600f476f8eef26763a049588e152bbe145430a85791e0a1afca164edf8ab218c40b186dd0faa165c740850d22fd1e8e71c802500761e8c76f94c10f261e4499783cb1d4e3c0444088b30442576a780c4e30a82152c7778f01219a0dfc8bf8e809dbf0d741ba83731d4e3bbca098edeabb7032406383cb1d4e014405847a39c7213ae0a495db0296396c70a8529079e3bec31893bd0dda3c1204fc0ef0f462204097812d00e613ac04f8004abbf052c1ba85411e05577625d80daabb738e40a78eee8afb15f49db55d98a1e053c2bb53178ae64c5c99d55d7829a00e2aeac2b90e2d574e96882f6aba336dc1e783cb1d55139631c8dcd0c5a18e4272549180a652429adc3750a2a0544a5e4e198fc62062272ce191da90cd6248849700a615842729341269a0df419a843a9c330f3c7864dbb9c3205447794db78936124424484971b764d6c1e48db6a97712eca5d92cb2739573e00a80170a9e56f2ae6c5590d15572e1d28866ab93148c2cc55c78d3610daa38c5a728e157163a68724ab871f240814de79c32397ca4a8de6ab83198432755bf818e03aaadec5230532125c2d394170a161b9c36e864ea6874d0c2f053a9a75201ba08fc031023d1f4602093c50fa156ee36a8d92a4d3010493455b98e8e1822339c0330ce556de020833cab6b0c6c18e838aab67032404355b18a7a1b142bc55af8192031c21680b2ab5b137c18780eaa86303240659430ab5714943728594ab530eb41b793b68f331e649db55a79ada00d46b055a5847a5042abdc4af2af5568e2aa81428b2316441c44da3859a0bda6cfcda307560e9c6cf4da39b460eb473955a18e72088c0d1559f84160462acec06d01a1566e2e385d10a1556661ef806d01a250fc1d95597859208a4acac2f72b27200c40b55918e1a16b424e558f86560e3aac6c0a501560082ac5c4ad0e06202208fc213023d562618d831f0775561e2e785c50a155616332866d0a15560e25694b326f6133aac0c4a9095a3372abfc4fb09de19d2430c38f070e154c9a047898f122182a59c2d5296555f6249848d087555ee06d95798f76133a16fc2df05da1deaabbd2391f660d5c92a557586d20d9c7e65573a4823e941ba924aaae3) (q (ReplayFast.packedGroup 6 0x85c10c8a1f8062046a50dca1b143e142aa87c5b9178154160f1866326fd54060f08020a98b19ac37a54bd857e05c497e81e30a1552de8c582d72a7552be3d580c2a8271ab4a0954a7800e4d041c65499872e0e640be5429a5fa50a415154878596521aa46d2f305f5521e1648bfca90b078c151546d89e613bc35c5467a6da08723e5c8970f95518e15192fd02ea142aa28d5d7239d511e15f81f72919511600c80b6a5b34b6408454438502068aa19cd871c723db2a18c4c705da1d2aa16c6070a15505e0fb8196a8271a9c28553f982ea52c29eec2c925e14f6e30294b0a79f0b9415153cb85d206d29d8c0a1274b12d406c538f903a0bea9c5c5b70e2d4df62858811027609329b6c297032d4d960fe819690231a5c350850a8fcb20443f2460183be510a2fec5fd0c02142a9afc37529794d66381937c84630d5411843358c720cd299fc5412bb14c7e1569504a5c30ad4acc47d186c21f42934c0452909464e16c950e9b1712a46c5488d8a762232413c511104d45fe15995709e0b0ac4067410d857e0432780c15124d13bee01f94b6860b1b8c18247058056518a2d2c7050b493bbe15a959c9c5f12ec7174e0f85aa383a6bdc2c11af53b6615c80d0905f14cc4174ea182b23bba219c04d08653a6e299959e8fab154c3ea4e95806651123cbc31d0f2d224e2aa889290f7012c43d4e81855a4b8273bc03528a139b615e95409183014c4604e69806a464a72fc2db259e4b2472f4e63aa264dec9614e5f897638bc06c867b012210ea72bc3eb09a1394e25683e72a0139261588e4588c238f62678e35a652033a717c2db0e6938ae15c8e258f62033a710c2b9019d384609a93f89c1f12cca624e0789660b3c340955b05f5380e25f82e70e8d37fe24f84e09bef12b42674df18952133a6f7c6031bc31d547b64db1a71603626c9c4b5013603626c7c4cf26f61cd26c5c44525d5361e26382ed0e8d360e1c9847e9af719a43914d77855a534a6b8c0332a1135b62ee918e9ad30bac30187449acb10544044d618d32511a6afc2ed098e3db43a385ff288d357617693649ab30b2417943b9876e0ee424e42318a7e144c118845f280108c644493b3089656da117c23104f608ba1e2c03f07892236287888c9aab18b4ae648a78b4e21b62ac8608904f14f43608578811b012404686391b2515d623486fa811b35dc0468d7107963562046c08d0aea15646c38293092215743a58d8f0ac2359414e829900a235640da8d5f04aa067c113886c8aeb02342ac8d870aba363c2b08d650a72209c6bf80bb2862229cad78d7b0d8a35640cf8045025e220444493a52b4e14546bb861b0ae9229e0468559052612442ae874b1b1e158414c8d5f04aa35646b282271b0e0a74149819f036a21b660285ed17fd20be0ae959e811b37fc6c18db1104e35fc4178d8f0092169c05d808d0a561c642f0819110da35849aa8515111656c46b4408d9b06209c6bf882f1b1e14f402485a70176032414c84971b16193c36085110c8215e44459355114e21b46aa831b0a5a142c2f0800d0e1e197c0f5808d1ab935566bf8d8f0a7a1b04288857911164cbc6bb8d6d267635526c1cdb1104e35fc6bb83711ad335ec6c18d689b6320bc02485a709220a4cadc4249849204ba049c093025d21b64138d7f017601240bf81911aaa35840158870905f364ca198048904f37bc02486370aa6209c0ac8eef11261f541c08d6d105e35ea413cd650aa6012431b8523017635dc6ac8045079e209c6c381990b4e18244368db11ac20e046bd8df106fe1f4c6f08d6c9be3012431b8523017604bc2a58d8f1ad2379e0b18ede9b63154c2ca934d1b62370a6f0c3651bc121b60af886c9bc300bc9979355293237841cf817f1d8d209e1e788271b0d37966f28e9b1d2a0d947364de59bca39dc1ac8e729bcb0d4c1a88ebe996314840178cb09bc300bc29093ae9bab0f5474a4dc3802e4f6a6d8c49105260a6424b86930e8e529c3274cb1a76e4c7c9d747c98f9221c24c6d35910e1221644093b3271e46522a1d33f0e2d032e12d80b48177012406580ba866b1c640a0c30d0ee9032e4c683350aa605040658cb10a8622146d8814b079238aa6d8c49b0922122424b83c926bd0cd60a080cb196236b431b85230292165c376833499630a4c4c685430bd6032c31b852302920a7470a8191006236ec08c8cb11b62370c2cb8261036a07526e1c6370a46370a658c523032236ec31b8cb11b8713e49d885e29963148c0c881191b7618dc2cb8669276217924c6c0cb0c6e148c0a485511dbe165c6d686cf1c2a00c46d84543819618dc0a484910526150c2d3854f282e21b46d686ed2b7121b62a785a70c6e148c145829901ea38540c88031001e04642f095bd2b0a08622a1c0cb028238f40a58de68197148c0a48637028221b402c8edf0196150a436c4910a46052431b85550b2e3bbc0658497018e21b418e805306fe4d046e1843b2b4a394c72484011cc61b84734486d819603242488497018e10dc436804f016521b629181490c6e15542cb80cb0282124424480c70a861bb418584e101d5150e6f880bd1ca5050631b8523029226342aa85971baa148c0a48637131a15542cb8eef069e032c6bd8491092e05046af804f00b222ac6c782210a8610dc1bf8d6d105f10046c586e11b25150e6ac85552682) (ReplayFast.packedGroup 6 0x1c8ab42c0c70e124bf4b42544380fe510ab90c44b18dd510e32581e88457048ca21822aae3f14ac33b571da99a1b2ab8dc6510e415c660a68fb2ae2f2d9407f8bd0ae2b0764b5e5713854e07ca324c55d0c915c4639c867b2da11dfe0b482af0efd1c4e1598712accb0b6cb3294e6ae1f1fd40f955ef918e4e2a708c2e3026a0b6c25d8e112bde0932b50d3270efe07b40c2550faa1e34945ea85bb1a89543eb5085b72a1d5a86b508bd09adb0b0c6b6570da91a3c12ac9cd592b2608bab85c2c30cc21c92b84c2c305455c1e29785dead7b0ac4b5e8f04abef0bb438480c725fa57dc99857058d3a1d2aafbc5cb2bed5c0e2299598ae034c6478256bf85625afc7825695859e5bcab46c2cf2d290fe61fc864ea7d30b54b46868d013a4fa2acbc1d92b2d5bfe38581e705455bf627f85050c115bee32e9310adf30a9c095568d89665a32b7bc2b327155bd6782930b2a2d5bce9b58f04ade31a8c37d56d18502075cb6856dfade25b7c61d56f18bf217b461a56ef8f623c12b76c7af1e095bae16482cf196d5ba604d80c0adcb128cb7256e78b665552b72c5d72dc7199c390560785ce581aa1dc4a3231e1c942e485d728755b862a9850aadbf17c46a356dd87e61012a71c44929c55b6e3a69614acaf0b94b2b559daa5a5734ace56d985ce1a743ac8746adaf59e43d956d58eaa5852b69c1d919155b46126812103455b36b668f04a68714ac9a141a98a5204720d2c1a904fa0692b67c5b3077d5b363dc88d125ed5b2e3188f6cad9319ec21d53b185a64ec2b63d55729ee1d2ab62c6990b315b0e16a94e8ad8305449105455806a5152b5fc7b30fee07bab5ed31903e5352eb5e8d4b0d0a34eab5ec6830d1a34dab5dc2cf29d15ae61548184a85b1814a1656b78f5e1cd69648734ad6b001c04356b3858259a439456b1a7465a42b57c2190062085ab56c4bb05b60362aeec2db2bb95aae3dc8864ad53117422f8d08ad4b15b4b5294d2ad4f50c41208d5cad4b117c32b9296ad4706c4a0356a18b7e3482b4fc33f071905de0bb9362aab70b2495c8683096e556ab4ec2ad258d5a6e04e809915b95a6628084f90d7104e60548138ad2f14ac2f05695a58a1cdab49c8a10c3d4b36aa582db09764b32b48c2152ce6046ab47c52f0bc15a363468738a8bf1c34a2f568b8a46165cb44c4f90bc1028e05480a300415a1e467878b019d52163859484ab8b0b0433495c4ad0b128c8c785c92bed5a0e0488d5cad03194c3c047ef82461fbab3fc3f7093959f615482f8acf71efcb3cc7ab018159de328919eac1f0b94b07567593ee27ec01051a989760b6c96792c9235154de1739536ace708542998218ace3014405b53cf83be4f3ab37c1692ca159b610b82a301fa059c0c25633896a112cb19566b8b6e1c4ab34c2170a5e54eab33c4a30ba61ca2b32c8dd0f86364ab31d5cd030d04ae16782f8825304ac094951ca9af0b64a6b418382d2060ab30c4c501c5597e34e824eacbb4bcc067565b85b217bc0d3565988be102aa91c7af0f664b2442b95230e6d595e26280ad01c559562ae86b4aca70b4416c8cb6aca317c4a5b564f8d0a0fcc22480a1083d59363c588dcac9757340c1564985ae0b6457647ef8fde0682b23c0910181591626392ec9f0f153c7c356438d0a0fcc6d8c4b51b61493e92780c4a9ab12dca6a55f78e0e361c7b684c70aae57dab20c6830d9154d61689534ac7f13f42818608ac7b003c00f8086ac77156c3055639857e19b42ec8722ac6f15542cb55ef8cf60244af754afa95e1efab1ac3f50d2a198caa0563387e636c2b18c059286158be7b694310db21df2af6c2db097657b4aa5562d86aa3e9aaf4c2b92bd158ae9de85971f0f15443a54f779eee3e1a951c46f254558a644b85c2aa330ae406787b92a3157e62f595f8ac4f0fec24e56258f8623747175623896a0b6c70780a12bd95886a77919eac3f0b64a7341fd83fa0a8ab0ec8cf0f163882b0dc1df0d3a0932b0cc5b71995585e3ff87a6a97b0baca5e56158d3a361ab09c4b3232558461748170a5d7112c975560f8d4602b4127560d89764e72b05c3ab0e2d5806aab8e0d027e013c21e4f779eee05347e647d983be044c3ec870b2c01226e26382ed113558260f08079042957c6af88cb4ac0f1abc3a5560590260bea39ac4b70e69580e2ea87611af554d63419534ac03077c3ec82e30e1a4df29b6c2bf26da0852affc60726f152f63038605297957f63a6869d01721c92afdc66b021e086a6afcf6d0bf6357aafcc67b0e9557de9769382abeb0a440cb55f38ba6463aaf8cb69024630e2a6bc4b729ad57be71795eda59603628d4ce2f23520362a80c0fb2a0157ae3018f6cabd31c5c9858ed8abcf1204a8555e58e1a05d41514113857e044c3358216abc716e4af0c1690309577e9b580ceabb71d54a0355d9a5a20362ae7c2b92b9e033aaebc42f08dd512e32b845f2895573e9859120a2c7458cae6c7e30f6956f60278142aab30b2c9b381692ab2204aaddc66f04314cae99585c2a98b0b9c0ef858d0eaa5414a03869d298a3ff42fd85ff1b0e09341278dc327a2007c05955b989724e72ad9c2cd2ba6364aad7d2d101b556b616582cd1509569e40995a5a59e462aa37c4ef28dd226e44d959f809e038aaccc09d018155c614b8289042d32ae655809b155155060f1864eaa77))) (q (ReplayFast.packedGroup 6 0x14d43248e4d07923942ad4c36f06c6392c726855d2ffd07266b58e271be6057c72c81492842220444481c92b520d3c1b794b91c9556a64138e65023e3762436c70b0e0e144c1b78579104e1afc3388e648393057c72c8e27029237cca1087d3265e35ac0e481911cba3674ad48e4b10da21f61a794b890db143c7138df328422204444867b0a8221f42bb886d3027185c73055a9804a143cad45811875a4edab47c70d0e0e5a3a436c70d0e1221b2b47c1912d1d603e21586bcb01b3b741b18d7c90fb389c6f98e4d10fa399ac05d80b1afa3a7c1ab8e7ab017602c6b783611ce1602e1a9836d1ae960262168828b00f1b1473358059c9a013471358039c62013474c58018d8a3952bffc70d0e1603d418d85350a1515f61d385190afa0fbabfec3eb0a8716dc2a157fb8a260d54a0057f98a8215e2bfbc6190b4606042e142498a82092206bc2cd054e076417980d7102537de6fb93931ab15b5eb6b80ceafeb17bc9ac57f3859a12bc9cb566f80e259babf8c2b70b72150aa5ec709297959ce2579672a2b30b8c8ac552985821284a9457ef9c425fae994844482e30afc0b895e50c195f76bf597ef2fba498abf7c36106e6496abf5cfc51f760d647d75727ae4e496c91a836524c55f761ae9276ae4f5c9c924835124ed5c9e19c83592fd5217e36e86d51f321b6c36a86dd2436217cbee86dd0daa5c9c901837f21995c9e36a86dd24220f2c83f409f804e027a42fc0bd2269108e42f842283db0abc0f683c905a25c9a9ebc54d27ad5fb61b2835924695fae920835324b545de017810aa2d345dc8b4840122dd5fa671288d6afcf41fc90181b107aa48a2bf2c14b1f315f8e15695de888b11146f85717ae2e31da7cbcf8908023e5abf0c4af09a24dec71757df8a4e5f7636e86cf0db61b5490d91f7080248aabedc1c102f95f6624584e0afaf3e4c8b9814b23755ad600996b4afab033499484ccafa70af439154538952514c8cf57d181320b4c8dc5417857e0a5ca0b512189964c9489057cf90ea231cbe6d6cf2ba95f2e71097c9a8c20362be3cf0528c2364aa81c2ad0b72540cb3e57c58cd25df2be1c3e70bda5f0696197bf8c46228443c57bd88c2134abddc5d30e9e1c82bdcc2bd0ed257cabdbc2eb0e8952c62e494b0af6b0b6ca7357b3854e0bdaa6dc07129b55ec63a98ffc901f1c0c0b4880f23251136254844d099d59460389650aa43545c32e952088431a04210577185b2363ab0dc25b2c35593e25a964ea98b096ca6243358dc60cd2b91c2ab2ee14f6e161972287f305e49ed41e783ce0fe2136c14f04d954fe16a953eaf5f113c4d357ad85aa2fdabcdc2ab2f355bfe06496feaf571a8c21b54f3895a53cc26757a996862c9cb118a50980b0b3c16582c918095e9e7cf83671f795e9610b94b504295e8e15a80d0aee30ad4bb857a188aa11144ec579f8aba1af2448c0f711215e767778b94af374dac0685799895a12bc2548ae4af2f14c419b530ba61621babcac2cd1b2522e616688b8af270bbc151579190ea1342bc7c05106955e362b0850aaf17016421b51cd82a2052c8e6578982f616c2bc3cf8906aa3e2abc2d1f306ae47f2bc1d74306614a1638b88c7059e4a12bb5d7691f3e5dac7de578189de0d2abbfc2b5019d5df61608728aef712b46fb82cf29e753cc4395779851e0a1410b577789a65dd69c982fa80fb01f40435773859e4d62bb8c2b917615dbe1b79236a79f031c9e7576dae860efabb4d76924860d5c92e576b86aa3ea2bb4c36306de48c2bb3c2ad02555d9629785e6aec752e41df57619c160cbc8c0853104355d7e2928529042d4f9e293947484674f9c119575da5a259f2badc2cf2a0d5d0e01a9742aeb30b04ac287289b1f12b46c75757810e5a42b13c1e12c4d5d562e785d3066d589e14d81e32c4d5336a6686ccaea70b5c8dc57519dde299aba7c1df05ce092aba6c2d716195d16047974504dd5d2e01f935aa8c70afca3157498f623bbaba3d25324da0d8c7d8574585ce1d2a6cfcd9f009156be296832eaaf30a3c142821ca79b0eb45da51b9895e55e406c5171859a56ba8acd4130e953dfe38481df27993de67bf9159029a05447bc51599ece053c8ac4f7fa2e246e40a58f909edf5d147b7814d02a23dfa7b7cf6f029e4582ba2d1991f7a052c8ea5743857e00cca335605a59e58129c0c5292701255615482ad12a95d06967939ca5bf4b7c17d573f89f613bc337573d824646d2a83c2ad2a0d5cee6bb82ad25e159ce26887bb01b556eeb3995baae732104269573788c21b2ab9ac4a908355116227846119b100460089444ae673c14a3093b081af0b5c06b52f39dde4bccb3e568585da5a123f0d52d0fc2464aa8fc4bb259e4b243f480d90e72068c048951eab3b01b42dd959cae630b5c6c95729818e5ca40715693ad26236aaa1c5ef056a550ab73ce772a720efaaf1c4892dce02ea912d2251e095736af195cd019d5cbe22f80c10f4e1ea43ff87b1045a09d406756bd88a6026cb3d8d92a607196cb5e419ba3264c0c9c540d7a59e1ffc40380d7033608a2b96d3030e2d45fe2dc917ead37148c29586f499575a6c655572b8a464c52338c5330ce15ca612282a2ac33337cb0c8ce2abf7098cafd572782d206bab92c2ed2c2a55ac05b5443848209aa122c245288541ee82d907b02a23cc2b91c5d90cce) (q (ReplayFast.packedGroup 6 0x144c18985a30c2e223433c888b11121cbc3968895110620ac2e185c101e203cc34883a30e220a0a6e7c1c91d3222147628da51da219c449c8e750a26382c6e784ef1bbe3b3c74d888c9bbf221476285131c16377c74dc88b265e60526efc5410e1a1c242b986150376182a6e7c10f295a377a6d2c70b0e0e14ccbfd8e509273072474c88851d8a4d5c7058da51b9e3b2449c8e9b1da124e649c8e509b9f1c343839764927319c473a8707075a24e46978dcf0dde3b5a6e7cdcf1ce924e673a8513301e4cbc445888d1d9e0eb476b89390dde373e2008ec292732f0c2dc86331a5119c636086c71da63944b478ec283934d5c49c886d0392043c6ef91e5041239420e4c17f0ce224e46e78ec50a26382c76481c91d9e168c30b8da5075a4cacc0741c99272373c76281c90e1a1c243098e31029e35e274dc10f1d3639426e7c93926ae14a4a408529127219c49ab83391c161c3438580f51d92373c76785450b46525428585510aaa3b4c71898031b4a03bc28c83150e120eb4c07882127661e049eb943d0c8219f43438ec31da21b94698549592723b246e78ecf0b4619c428c93571c16043c384800f28b605fc6d283ad301e281c41285ed2c51373e49c8dcf0c5e3b5a6e7c70d0a9e1c2430449398e1a1c2415089390a9e18c430449398ce224e41d383a926ae21b46d4493992720f2c6e049399b9e4d5c19c8e0b292a24e2b83c6ef0ee952561508dcf2c764d5c49b81c90c3a38ec0a78d849b9f0a8431983cb1b9d184e0d8855b0c254c5e29f8513262d39fe9ab886c92730e2467b49378e1a1c1cb83486d8e1a1c1c43646719cea0f2c6da41c98ce24d5c386870703923a0c436c52f302107263388e7526ae382c08781c91b422d120e4d4950ce24d5c705810f0e1a1c2c38380f50a5221b4c0981c91d1a1544285893b125e16dc49b486d9cea1c34385892d0a16153c73f41c98a5219c473a810f0e1a1c2c07a981310da24e430c8e850a9e0724285486d81ea043c33885291cea4d5c19c886d1b430eac6d058139cea3a4c3178e7f87923a1249cc939126e39fc5b649398b1a160449c850a90db1afc33d870d0e16123c3838709092a24bcc09850b086e11944368e92b02b603c6d2581396b61a045a958118322179a6f4c3110ee921b62c087728ce3043c338949326ae0ce470587071bd23b446bc804100523694c088ec507122d3c32b886cb023043ca498ed11c161c34385870701ea14a4c0a8ec9075a604cc0858158a52520638687072902177ac09cb59125e142c32b858316ad60463838b4f0802195c7618b4d0dd63b5ac07c02d3021520631a8ed69bd319c46f483a9074e52046ce549586720e22a40c10f295a14bc6d44de98ce24d5c19c8e0b021e2d146f49495071137a69ab810f125e1c1c5ac8e0b168a0ce4386870b01ea37a432b8b57071214a473f4de98ce2043ca498e649b2f0fcca40919e8ce34d5c19c8e0b021e377c6cb8b451bb20e1c087870716b219c46f4865716ae1bbc6f64d978752365abffc58d2b695fee10586768d771bbc35d578d8e161c242af823f0d6958ee3868709036258eaa56c03129595b861888778a8173be43608f14a78717c42fc8d0e9cff160c2854e0b869e4f0c7058e7f28160d741ab8e74a81735e41a88d6e9cff0d3c9e18e0b1cfe35d473883691d314f0e1a794b926af126424383bc9df73bec6ba8e9906e63a7a77dcefb1af20d646be4efb86ba0d847614e89a78635e41b18e989cff5b84a058885069e3a2473f8e0b1b77043c24c84871b760f02744c3752f1939ee35f870b0e1239ec74493571d193a2635f86c11c963bec74445c38b46185c2e1578da8160d3ca5c8e74adc3502c1a794b91add502ea05836706de35e2a05c88528163602442c0f50a522212a05c3691d89157638587090aba603a359c02928150556386870b063a5e32087c155021d057638587090abe1aca087c15d021d525e0189496ad1f1c2c38486df26ad595638587092ca93bee38587071df556a66bc83711af94d5e2ae842b0d6519c6385870704161ba43384efb841619c235dc30f0d75399e3bc86f49be71c2c38486b30d6a103411085f69b7b3a9477a83c91d8936ce3408f168bef17dc9eb48858e1a1c2c18e96e090db4fb4bfd46498542162e76783d51b790a861e583c91b8d043e6b58e27021e392cbff86491c9a154c2ac8e591cc2162cbff85591cc2154c72c82a11112220477d8db285435ffc2a98e5905420dd472846499ca20f2c6d942a1a67e3974b4786391cd5043e713810f1c9a057c72c85131ad60d5c2a68029007e052497386152d1e397430e8e50849730742f68c1a83931c24b1f410f8e1a1c2c07a831d021e396429496e0821f389c07a81c91ad600fc1258e670a960c740a4836f021e156473082a126ae162e30a86172d1e3972150c36f005200fc9f6410f8a9635ac01481490e1a1c2c07a850b0a5e043c72e886d11164cbca058e5084970c740a4870d09321c2c150848f090e1c2486684350aba19241a786bd0d6614342c582210d7e04c472c41c982921c2c14a87090536092c0af8d6b1c4e39646f985410392399cad498151c96604c4428e4d0aba02f435e842b1ca9604e289870b0e124d5c2bc86150d7e5a3c98498131cb922162a0803f110a2222c0ad7ff0aae398424780f50636121c38684990542) (ReplayFast.packedGroup 6 0x3bba35dd2b52ba911e642a84790d761c4400f800f010e4402388c953145e2154388831d003e003c18d95191446021c88486eb071128be42a8d6f1427137c26a84db1daa3b5c9764a0bac3a5752500ce2b0f79254e42a82fd1402254c18d97ce940311e450088750f62231c76c83ad2ba9280642a82fc92a7215449b8a0109a2129c18e832109a6134422184a9095a27d4ae38a0688f311e442a8d850e220ae428184fd09ea0c74283831b0642490491789531b4248dc1c2858d0daa286c91f840f141610dc2618a2f2c7e17b491e495390aa0c6c4a98855063639cc73a8d850e1e129497684a7126e134223cc855142611e476c8a338f6221d417e447990aa284c23c84ab09a221d443f88c7103a57542d9831b077e49048f8830f05f626924a9c3bf095616cc26893252ba911e642a8a1300da11e46d48a33039a254a6d4c85514265ef415c8875118e534a2c8c31d06361642500d7bd140111e615c97fd271616dc23c92b49b4b195c8904d858636490473a8e7316ad284e5098d6f93b61c42509c7111b0a2154237831b09be490242ac71110aa0ae44ed8d6f14263686221846908d636845054a1393b635bc6c28443057254645098da187e6033c6c6c7b310ae10126c2c4652a32288a6b7c9db1c5621d42218d7c90ab215438889db08860ae418d8e2b10ea35bc6be89fb019e1ee446897cc9afb12ac2674d6f93b611ac6ab95191401355e24f86c696af135c26e92ec93b70c6c18e8386939f0ae43d888c712cb582c76c493988c22082442c3df07ce27f2410c3df14011c4641089db0e220c741908885126e134c26884a7095212b44ec89f1086e1a6c23089e4926f0ae471a48859042276c442889790ea2256255888d88b2133a442c2b906361ec44638ed92baa582c2d983bf13a521561d483a72bd1208615c80e901ce267c47d8781859a1cbe9b58e208e231e04221871113a61cbc15c870f0a0613d441089e10bbe16dcbfe938b0092276c46288cf0f163bbc4a3885513e221b626d882a90ab4b24b0981bb12c920863c0840d08861c444e9872f0e02007c007831b10420fcc04384711c421db43d790fb283e4422415c709097e4bb2410c4430e22274c39789db099e208443a478188861c444e9872f057227643c089db099e5ff443a89e110431ec477781cd128d1cbe25889d90e5e1e06233951913c91c4638886c7093e1cbe25589da8e230c6c363849f13b65f3c26746c7863e0c6c1de46bb8802573a359c31d06360dcc1b0922e8d23155c316868a8ce30dd42898029276e4f24309434584720d12317c4ef09f2178a309c03b06ea017a2e1c04109d7009c27545738a2a15da28cc519301d15762ae8a5b0ad629722aec56f0ae22bba141c28316ce350c2b78d0885070a0c5b2856b16910a0e2b685711a0d072699884a101d50556c0098071dd1043e26f86ba81e7073473b405380a636ec95840f19e220f2475e40539c16043c07a80f10b860724442828301e61584a3c805302aa088429988c9268a4d041c7840d085615742b98e85079e36d22b9c6b310424cbc415888b0ae63c241e78dc88ae715cc1e78f0b0a7a21522b9cdc71b961b0444640f38392221407880f501e6157418e870d0e161c242ac850b261a18cc77c455d9b820f3c77a40f38506170c0788e0b0c3a03cc7148541029e00fc99f8889110222cc6d08221039222149ab8e0b021e1c245a28b5b071e110c2ae8e7b1d1a2d5c346846916a503ce07882830c3a07242e18e0b0d664cbc445933f1c4e03cc7208573273610043608e332d1e390a2b9c53d1c865a3c338428381e20a0c73f8e83075236a2141d357050621b47414283839222149ab828310da3bc2141c5c30052072444280f105060e3c9ab810f0e12144c9d58821265e2204445857316b639fc28985730392170c70586131c76150401f97f911660884341855d0079184e28985730392382c07a81550a663bfc413803d2d1e39722b9c1c90b8603c49ab8e0b021e053c4368e5d1c7603ccb47805311923bfc01e8efd0a7a1b0430d85728507072444285c326ae382c0878b4510da3bc40a793451c7507269ab81c9050621b47544283839239c41418ea50a2603c42e1838906264d5c705810f0e1a1c1c38483a70d6633ec4e78b4510424cbc0a7888b1c9a38b407986131d663abc2d1853b2d022232141c5c3039239c401480f126ae382c087870d0e1603d429486911d5214641d393b7104a225c141817f0d8e3abc2a7862f0a1618544e993bd1d7a1bac1c346c78c325132141c1c91ce203c43488ea9074e170c0148e0b0a324edc41085290626043c386870b01ea445ca2d800f0a160a0c759820b1c99170e0e485c3110a35d2317c70d0e16153c28589fd0c5e3af2348c1c9110a4d5c49b86351d79170e0e485c31ae919e61e78db88b874d5c2e1886d1b0919c672084011c65170e2e1831d01e2382c087870d0e1603d46c08d891ade156428585331b1a19c46ab861d0a1e4cec997888b0ae615046b38053119119c636086c71b2235f4b478d6a8b8703c41e78d5a8b831bb42cb42838a72153c2a885551d5e3adc71685a30c8203bc3c040f38e161c1c29997fa81e34d5c078886d1d9103c672881c91d3222147628da51da219c449c817f1cea382c08786ff1b9e38c4a3c8053044208fc76980f111923b3a078c53d0c82))))) (q (q (q (ReplayFast.packedGroup 6 0x3b64943523f87ce5ef28dcc5bb25c1264e25185e084bb0974072825d13260bb4263801f002e46e47054993932648f6bba92c2a3731d34b9280e29dff0ab49c5499384ba0bb408e89932ad61d3477f4993823a09744c996db1dff361451b4993823a283c4dc8993089e12a4759c4cf1d5321fc40e92b89b8f0ab49ca4507854e356212ed41b03821c241708759023a007c00b956b0166097427e93490a0618343a287491b8e141c0f484910a06006c18381cb2fb60a8a6e3c4f5003e003c13081cf0396046c6e380870435371e18e831b0da21b3c35983871ef224b26dcc2ab2fe509763ac850309fa1a74a03825d04a206c43064da5abde20524b8cd8512e1286e7b686d7286111e618e831b08f255dc1aa89d986c63e724bdc6eb0db6361a23cc31d063648bc6da9254823b11e408e831d0636286c6d286b313b2256c6e382ab12f5369623c8a1b09920c7418d8ea908d928f692780ce93b30c7418d86b31b8e36e24bdd7a113b2274c25483df099a21d43d880d11e0a3accb01897a94371d5450d49c1889e026c8dc4979855a5fca494d74910e920861ef84d08997031c77f4479823a11e425584cb0f7711842c8d775099d132e6c28a3c88f3256c23c87b110ea132c2308d7c8997208417e4479a5820472239c2ed2ad504760e9811d11ea0bb426380e308e627043aa801f002e5c92239c4790d7e276c22184ab099236944e3874f1b0e0c86aeb8d5c823b382c08e84c90e9e276c22187bb0902130cae2846e823b11e419089c1023a1acc4cf859104e21184902411d88f2132c190923f12f213d400784430f76120426184730b2224a408e803901fe375c4a247bb895611e4ab089610f76462a190c0d5064226ac06a801f002e003c059808b013642f2265c479138e25e4255923d099621d495ac8c72a2d48fe4bc84ab08f21d543a789c1138e19641598715119e2104265923d8886276a91ac4cd1fdb4ca478247bb8f76133223ccfed03a60f8c4ad8479138d48c66c28916a1d703fc0ec96be9fdb074c785c3df13493bfe38496449da70b0c2ea87229baf0b0ca6f495b8946256a514cf0529de101a062c45d00ba031250dd56b05da0c824fdc0c50f56205c17b49b39e165e147c84321863a007c00b83210eaa3ff4261869b016211024c8d795013659ea4c0c16912d701c4a5b494f8cf652921d9c3e1076510a621489b312670aac484d65d05f510a628384f509fa140c0e98a1b038225ac2148981003e003c30685f1039e072c499811d129e03fc04290d4885310a40e78932885310a41308149003e003c0438eff145219a46bd8e15043510a600f800f010e0c2c0a4801f002e10a44c880e5121202c404c90b68853375c18d90e11bb20aec27a800f0a0e077c16e8ed3085256ec10a9691031a3bf47f690eb075a27ea8f7c11b0435448625195c4a1f719a416082189f47077c173965e9e175e1c1b1836f23dd3bfe3b28a289dfb0c7c18d85dd26393bc615992f12a2d3b6692083ad20513b4e0ef825704313b461568d589d930aac9dc4eb7a652134a759c9d300da251a755ce8f019d3aa62c683889d370f9c51b4e8f8f6221d46be4e8d85b253ca742c2cf1b1d3a0e0a88d949cff0b9cb0d4e7ba6f6132a4edc6b313b6267a6e7c2cd25e528be4ed8a2e92b70c7c18d9566923b0c7c18d8d85148e1284a758dcf12b6247416692f32ace281a739c2b12d29373e2508707063e0c846e74e719ce20f541e4906e9ce347441e590749b770aac9634b57894212fc3a884e0945f1acc51780e9133d28be359831d003e005c5ab89e11ce639c451789eb0ece138425e84c113b223ec059809b228236ec8a54e738d661d6c25f8e7109c12d5e3598b5713e212fc73884e10ea228bc4f54e71894236e66c289ea96af185428184fd0e5617b4b5d860911be20747388e7316ae36e4945849f1ceb0f844e94e738e0e5d9c4f54db99ce20c749768b5709824a2c6dc926a9ce30c740638ecb1b723aaa6e7c0c71b9d38ce33b86fc92a338cc4fe85bf12a138ce2db85b9129138a625e84389c1736144e34a299b0a28a26f2c4a11bbf12f42704dcf898212726e5d739119d3726bb4836106ee0db4919435386a60d7c7d046b38d660c7418d8dc91f3e3ea41a88fb09b930c7418d8dc906ba0da49184dc9863a0c6c91b835724a5371e2c683849b7713046dcc9f111f60f2c1e492cc9b53127cac44d8588f2254c6b7cd6f063a0c7c1908d851426137c26a84db06a23ae475e849c9b0b0c7418d8da91bca36126d4c31d0636602a6c2c31d06362d5cb934d6f863a0c7c18d832114465c9c26e84d73016379424e4a238636137c26a84db1d263a3c976495388f2288c359c6b3063a0c6c4a94a2388f20d3c27e84f5063a288c6c2836906a20d9c6d48faf1ade3eaa6d4ca2308f236141a88369063a3ea26c2ca231b0a36a26dac36f2c5936a623c801f002e003c18d801b064a59d41df85b31415361649b84d294470c6c5119241063a48bc91b8479069e13f427a8f9d06c635bc91c4a2388f20c7418d8a231b0a48cc6d0c3751f353616511831b063a11e4918923509ea0d3c27e8d6f8dd618ec2ca4a2388f20c6c1ae8fa508f20d6c1ae831b1f4211e4511835d069e13d418d86eb26ee0f247d14a2386ba0c6c7cf495390aa3e6c1ac8f9c90ab0d941a98fa68d670db43594711a616) (ReplayFast.packedGroup 6 0x1d84af9411da72604aa00dc81d2cf9005e1f19738801f006c2148017001e047422c84ab099e21cc96481c50e89005e00d8429001e116408e801712b60c844e68f0b09a621cc43a92c90f62535c4b081bb26ed0eee1ea928a8643006c48f428b88b2164212ed27724c60f2494f41018bf253ca00dca2f09b6135414592ed02020eea007c101001e006c51784df09b6135441582930e91006e0078017020210a412e801b0efa007e7b680ea803710a40078459002e03ac00d801f2eee10a200fc429002e097408094310642276a007c01f001e24b451784df09b613540438ded1bd64bb2496c0170852247c4e689b908b212b4267887310ea4b243d8919312c206ecbbf8944923f2414214491d895a0b3c4468873259253a2482c45911ff3a3c96048fb88b223d62568590912312fc3a14885aeea13423a2c74513c904ae155812a8037221477e801a90db0b9c3a4480f8ada4ab200bc1cb002d1d16a6b89708c93131c265423383b208ca2f1c4612ee111e616e84788a07095c9b444fd895a464a27ac2d92fe9132e3a9917c88f3095ca52435585b6364a18fcf77029605448f0431d85b2203a18dc2e10e89005e00b81d300370c7c18d83bd13260efa00bc0e9085219244c4864909fa13d400b81cf03a6166200bc50309ea005c0e985e2802f11e43249279063a495c18d923b06aa13d400f8017001e006c0e081cf1122046ca28892c88f3132c32481010b6623d447d847910d923ee3b4863c91eb074c4a844cb8b66192427e84f503a625442cc859502be1d94265803890db251c4e985bb13c1192618e831b07120c7418d8649070d132e18d92871db2132c814464991ea140c27a81d30bc6192451b850309ea178c27e97d30dca21b247ac1d309fa13d4375886d839e165a398cfbb0296474a324c0e90852074c44244cb8302252220bc35b1b410eee3248101063a3abc33c8e988517040418e95d11b6e375476541018776040426584290c5a36a2080c7310202132c21483bb0516180c4b080e711ea462c3de87b1039a4dda145c101051623d44e684cb08520eec4d288ff082e4ddca758e0a882f0b6c25d8703099610a451785eb0f5e1ee496792c901b21ce41ee8393133e11fc2328417135504062658429145e0404509428b8996039c21441018202132c21480e7077628bc2f58d6f14460a2c232891d059e1844aa5873709662412145c9f113a623ec1d482ab2a965934068410191fe0eec26584290eb613d400b800f063618b431881d1039a2324145811b10da247c08083ab074e4064802814d1ff1040600783bb039a13d40e8811b002e2324318831d06362524080917b0712274a080c4cb0776185418e831b0202060449c814d200a24bc803493989960eec30a831d0636406480f892f86a215f2436c4cb085228bc024886c923f24bc49d85bf123d0e861f983a110cd245e167979a91ff132c2148a13145d132e47f89530bd61cc4bb984ca8e63074c1dd44cb899623fc4a984ad0bd64d6426882db122e1cc4b2b88f491ff0eec26588ff131224e44a985eb01ca5dec78548ff899623fc4c4c3df07c6274a47fc95309960eec2f5893925e20f7c47f493988865ffc49c49579fd20ea485c4953877618cc1dd811d0996281c1ef83bb023a132c503831b0c5a493a48bc2cf05aa2622398c7030bd621cc43a92c9266a1cdc39882cf134a26ac1c9890d9aca0f5a472c2d526b11b1e75b8f048d671164bea44cb8776256c26583bb023a17ac4f284ad26b21344315c2731c69132e18d84cb077d1366b96954a89970eec314895b0992132c4a983bb023a17ac523831d06360f8c4f58385088653cc16780e5138d132e1dd86290c56256c08e85eb063a0c6c2658a47122e0b6ca7984432fda56d44f544cb8992254a1ddc31f063613641dd84a307790eee26584290776361474d44d9899610a444283ba8997355c265963f07761acc00f801709b21b1c232963d0166136c41583e111fe27d404d8dd08d8f1accb1f83bb099613641f286b32c7e0eec2658e7509b327f426c89e1063658f41928ddb10d91366486801f002e1194b1e80b3141e026c6e8886c899758fc98686b28777136436393572c7e1acc26583bb051712849a4828b2661132e26586c726d64d5c35984430852255c4a28db911c9255e269887f103a21d46c289570f620c7c18d9231263a2812918c31f06364c749bb49579c1648c44ab937b859a59f2916d22b24421b049164a3792a24a1a265d36b26ae58fc359844301ce10a426988750f62132c9bd84a31b0a4b044e344d98d8e4dac9ab963f0d66110c39e8a3709b210a412e877d09464dee26988750f624b049bb4a0589a621d43d88eef14094dde4a28eef134928de38484cb25da0124ac489510ea210a451b89b9128a16ec4d24a37940a36e448685bb11c928166dc88fe8d8f4d5c4c9850309ea1b1c2f149938a0613d44c985e287771c2425f84db0a0613d42f0831f06364bb402483bb12a3254451b89570b7628129b5c50309fa070430653578a0613f40dd860ca6931284415532b8ea635b2986c4db09954c2ebdf84d2a5e30b6ca7952e1aaea55ca966c2c12a4d48fe15a959c93cb361452346b3863a0c6c1c38a2f085258fc12e86b313c227941f3923f133e36144f5875308ae49da91fd63f0d662784517842904ba2794bba923ea49f)) (q (ReplayFast.packedGroup 6 0xf0e12482a1021e00bc025815d0126014c38387090786386c71f830d0a2a150401f813111661afc4408775111218542b943c384920a84087802f00a61c1c384853b078600fc28888b309da220401c8e1f11120c3430d86d9267e1dd431c8e1687870a8429d8249021e057401780530e1a126424387071c0238c4013861b0ae6222c9aa887102fe366c08383c31c7514fe0298e01004e14ec30d8f028a2314ec0298709007e22cc4408889104e13b401c8e1d0c360cd499f8e1689db14ec459888111121c1c38485150ae604c40a0c6150d7e0502124c2a1021e00bc025815d0126014c6bc8d671b12358c30d8515029a09246ad443f8db259521e1c63912a21782124c19f008a0922150c04b1b02012c017815d01263bd40298e131c6e052c087802729523702087c02f0096043c150433d8efe2052049c7070e120c343198775128e1afc37186d90125056e02985150a223872049c70901263bec307819902b60cf46ba8d790796356a049c0530e1a1c242ac860b03320a840ad833d1b22358c6ad8d670a7a1454022814d01250cf619e8515004e054421f8889078622041e28e30887f5fe42bc853d1c850f0e444888f1102094c1e286131b5d0cf60298e011c3a387c0a783c5278e209a0adc0531c2638dc77b8dc10a9601146c0814b02b50a8614f8ec51dba0dcc6c0429fab520dd41bb8ec282bb00bc0ae86332c7505760ae804b268a0a7c19e82a10c363aba0aec04b268a05746de433d9dea0f24752415da68a057414fc58b1d3105769a2815d0497014c1e48e1b1e0236220aec6791d5d056ea4d809e8097012c01740f181e230b42f68c3281e317e42f88d3e809b4f0c125404b8dda058c9b8402f878600bc14f8ebd1b2a0d7476b402f887e3be414f8ebd1cd61c24025840d009a00bc723815b02ba2d446d98b4c805f39ac21f8ef902c600ba026c6dd0de23c5c2078eec805f003c21f8ef9009a3c442a7804b081a0a7c75e8e6b00a6388c386870b0e0e1c244958b4f16a250642858f150a1a149c749802f0fa64654110868d0d7a3c5a026c29f0bd603c476b404b887e3be414f8ebd1cd613b429f8f110a8a012c4198783067a391c026812f02c61c242fc8b50867b123c24a905f088210e436f978c80974f5c19e8e470096417c6fe453f801e13b421f8ef9053e3af473580531c461c34385848f0e0e12542a7816312562d3ca0c850b1e2a14342938e93005e20b49eb8e4720be1104bef978c805f00bc9aa865d021113b621f8ef91cd6058c5a3443f853e3af42fb829f1d7a13b4776835f0a7e39ac0298e230e16123c38484950cde391c2ad867d115e08fc36986bd1b2a3c5420681512b6e10fc44c467d801e1c2c386829f1d7a13b4776866f1c8e4f441af85651cd6123c38384951e2e10dc20786c51a063404379866b0ca2317c98881d90786325412f8b468cdf0d7c0298e230a2a0534026866f1e2e56c421f943c8cdf01340298e23029a0d7c29f85150aae37cc35f97f90262222411093b312c113b66ca8e6b09da1b7cbc68e4711820a7c75e83631be6155c2fbcf1107923b5a276c8c1053e3af40298e231e2e3654013804106c613b46fe93c510f513b614f8ebd1b2a0d8c0298e23004e3c5c460853f0a2a159418a80ed0e0e1c244b88e471312500435f940b1062088433791950bee3c1c3e987830d0219f49aa84ed1a2a16d44384831853e3af41b180531c46009c29f85150e12264c4cf8685106256dc9da93ae933f17dc3408c9c906305fc2b2940b0d7e0d8c0298e23004e14fc28a831501da1c1c342867f2b6e20b441893551106223c08485b50ae607ac78386152685264e38387091a2a1a0c64d466f8e161c1c295866e92e3014c7118515053e3af47358709047a055c4b8498986c6014c7118041004e4fb24b8c3630a7e2d44594868d0d06509cadb48c180a63a0c711429f87860a7c4608eed0932121c6f68e950a5a0f048c0429f92e236ac76b8e9300a6388c3868499090e1c1c1d4829f077a32c45a2817f03a225442f349719d2636541b48ed69183262478b848f052a0a6c24a844312e23a4c4c98dfd0876104c4608e4704aa089c64a836d1b29264e4b8899329463be24c9ce931cd61c2c383836b08023c546f6820d2e3e0a7a4b8c9930aa63be44cf8989132615842a989ab1e2e3be43628e470886123c14a829b092a37f421d82550826089c65789710de5264e22189891e2e014c711848f092a264c77c8515134a56c44448881137237f421d94211182391a4dcc989132626944d5cd9500a6388c78b8ef90a2a56c44459355004e04240f586731bd926964c98ef9133f0ddc6ca49938e1a1c2c2938dc3269926266ca90cd1bfa39acb4780bd1dd925c6a5a8dec92c3155c385870926121af4206833d06be217c77c43c3801e014c711870d0e1636540a8814b1df2391c07b85551d42142c2938e931dae0da414fce931e0e014c711829f09320a342438dab032e0f0c0c093cc92b70a5c144821492a716742a897df0b3125462f2852d0779252638387090dd61dd24a3c7070e125c1a4a2cf8b1f220d6c7c6493b88b2112c5ae482b88b220aa49cc00b281d24be1f183e719ed247e48f892f20460e9c80b492f875624b61d69236923f49bc81683a9248920ae2258cd48e8b053c9344591a9ae4b2c8c5442981da1484017951c8643) (q (ReplayFast.packedGroup 6 0x1efc3d5801d002a02cc07b80f5089613042fb91272246030c346814b12ea097c49148998ec63792260c97d0ec6128400a801d09c2130447480b30896223e04d912e91172074bd948838ef64cc243dc6d50b2d21568b882fa90670b8c0da48318b8a20c43a48481091a4cc414485b090630a141489331090a16c2417c2a126dd1a263558688905b0f84a7048278c061d2a09ac13526d10d4e6e4976b10aa0d4c7cd48118892590a400d5d301b11f66ad287ae8fa705e4a5845858b0a05923ccc6990c0e5eda22dc45b064a102a3c1c19d0e8d1dfe1fb80a508751c9e35586a502d51c4e38980e5291a3232389c0e525823232382c44f2eea37c237fd6a10e251b768cf85f51b251b4e22f96d68d1f0aacb2e812a8d13130c3a1467f854e5bca33ed67b01b119e63a8866f85821c9231ac4bf09421d1c0ce87488c17536c8c545fd8556577a2fbc09b2c6517d642b87be813f0da404f4195804e052c01f8da7116506360c68195054517ce2a8864b02d5168e25f860e8b171c9424084890e8e4bf414f45799dbe1b74a36457780520da401f8798853713e412d81df09f613bc14d457385865c2c9ed93310b9605aa0cec5572662169c0ce454d8d3a380a2a2c5a70ab205aa29fc3bf1cd200e229dc2ad1b45146643d841928c914462988728801f003c8ac450b801e518a276c00f2eb1125600795008147003c051448f801e50ea21fc00f285910ce00794bc8787003ca144335801e357a187c00f0fb10a860079412853f003c6b0429b801e4df2146c00f0bf909b6007881084cb003cac6424b801e561a124c00f2b3508ce00795848463003ca7a4225801e4f7a111c00f27a107b60078726833b003c9c1416b801e142a010c00f004105660b0938082ab07440e281cd0c2a49c40aa92930c6e4a3c0b58159233639dc9238fc1205e0d9c0a791d7242e5244047882f24c24a7494d86c1262d05ae7e0928f24e24284817837529821e4c129932f111e4cec1e5924724c239dca48919b23ae15042b94155a4e207440e690a102aa3f040ce919b004e40bc1d5806102d506de261869b0e85067673b9247205e0da428c93c9298105ae0c093a9020d05560e881c502aa4a3c31d929e82ab49c47e0814f23ae52440aa415982a23f02087c10f214205561e59260821f0f241e790888097096c9b4402f8096043c0aa802f0622123c14a84df1d12602407180ea80970564017804b021e055438393450e12057430a86331c9a092c728415d89be5b820aac155021e012c02981ed1c09056ea15824f027d05560ae93450096056c025870b033a0554298870700a60a6c14694b5042a19da0aac00f021e1454025815d02aa06dc0ce816b01ee04842b280530e1a1c2c146848f0e120a6c24a8217044614b428585390abe15e421b86f9111234045a68d1318c64ecc25981371c9a1a3c64c840f05aa08ca111c04b1cba012c087851502ba05540b58e4d2802222c9aa81071b3906de0258e54833b012c72a810f009606740ad8e4b1c9a06dc0f6c1511ad506de1188d6a82ab1c2c2478709092a1afc4578154833b4d140ae416b821e05740b593450aca603474f416b86ee0d7c9a28d7482bb043c14f8159805e0c4408785650096014c0b2870902b22d443838b4f051a0a6c59a815d163e085c328975a82bb043c2b2804b00a60594384815916a20b3c3838ef1169d05660298e05029a389a087c04b1ad6043c017863b02b20c444a441598096014c702810f005e012c0ae8159029205ac0ce81b71caa154c013863b1cca389c01f93d9001e147c386870b0e0e4d5420093af1c9605fc29381410a1639744ee85b913cd06de01386ff1cca39447268e27300a147c2a6805f0f261e449aa888102124ebc21988b3079607b20cec10f005e18ec38387090dc237a20b5c04b1caa0dcc728415d8c764e1c2ce86e11caa39942008dd91c9600cc9f3415b80a638120a0c5230c6a1782087c04b1cb1027e38293c9297d024e01f809e809700bc02987090542012c28a850f02b60cd470b404b849200bc0ae804b0126043c15084ed0786144411080530dfe05ac0a0888b11124d5444093b3078a0b44187819d1c3e009c084887103d607643bf880104d608b405e86ef1dd1067602987090db210fc35b840d27ae38240139352828315043838709028105ae150802f02ba012c049810f049213b41e185110a821c1c384816b111605062bb81412ff105ae0db819d054200bc0ae804b0126043c12484ed078614442a080ef26aa05ac44141b7805e05740258093021e0a8412484ed0786144411285410e0e1c244f789e90d060c342bc899d11120ab417a888110260f1496494d6833b00bc0ae804b0126043c150824909da0f0c2888223044a150437f87070e12190433f86890af2344c68a8b5111121b8c13288811e12331c1e2819d055a4eec17a416b805e05740258093021e0a8412484ed0786144411182250dfe1c1c384826d1a2a2d441868cc7055a0bd4409816b177a06dc60e816f100d05ae0b5880684db150402986ff0d0615e4444888f1102094c1e285f502de3b3c70d8027021221c430982af04d9144611084ed00a61c247008e311c7e03b428a861b0a7e14ec2b980030082222c716843f1c86144444185a31c7618e42f98d0e8a231c24320867f0d1239043718d1289db014c0a781511c01) (ReplayFast.packedGroup 6 0x46b407b91e91e1e14542a0856b1faa009c01f809305ea1e4c3c8881326aa2204403810903b222ca521ca3f09fe13dc52146b5901e28fcb7e84ff09ee1dd46e089730be21ad40e38a438b2e554449e46b59486141427b86b512b137065218a3f0a0a13fc27b81bd0376165c49e89590bc215b42dc92aa934f03dc07c93ca901f142415592c70a135bf427f84f7139226f42f685090eea203c0e389250b2e5542407c9c30a0a13dc4a086b58bc23702284c9c9096e17b44de96fd0a120a9416082c312ee250440781bd12ba535c0b488db11ba54fc3f68841130a1ad4478965701ce269a407c9bd09fe13dc07a89250b2e15b407f91a08a131c1c28446b580e205a4b2d4509939217b4b7e8dc525fa142447880e705be4e144d74509939217b44de96fd09fe13dc284859111ee257435a8985037a1a0c4928597101d371607b80f9018e0a4c6e288f1036a01c44ae4a37854e28da183c29309221d2217fc2ff060e4bf270ec06d22c63bba04fd0ad1fa640e49288045013d386e80a92110756489a70bc0610a362d12709c0611689382eab992e124fe0dbc7dd4e0581ee03d47e591a323bd36b61808e048b83052407b80f51b5a17046df4e09af5e26ba702c1b303a938068e097e522f137f607b80f5063d37e627f814909ee03d407b831f10be165a6f9c0f701ea479c8d5814b1fa537b691091c1029a45e23bbc7772d4e09ba6f5c0f701ea37a68ec919d02963f12509c70703a6074407b80f901ea18ec3b08a131ef1376e07b80f523d246b40a58fd49bb30adc43785bf2805375679481811fa50c7e18f8f7722ce053c8d24dd19066265a6e4c6592a0d370e15f8f7e940f0bac5034dc18b724aca50bc7070622285a6ded4792f1536e625187289b6f53dcaab87429b6b1db46ef4db38d02539c229971c892b1d8c9d6424782221252121c24704860a8a6d7c535295936ae6fc806e9b531bdc42f86fc9b4f082ca3f40b78016001c05b47cb8a9e14a40af948a820f0eac28d81070f965fda6d0d7eb1e09367615593949b37130c34d874d05d61d1a210c4b30841365616c9542831b014c0c648c18ece2302408c2d31021364615395b2925f0f7c4974d89818e58426c2c3671b6920c63a788308be703ec2f94d798c525caa3bfc4c50efd209e17588268a070b742814d7584b63e8a290c52122ed15363ab854c9adf17349fc4d6380a6358a6b5c2d92a3d04a607781289acf0ae4ae6422b85a208aa6b2c27b2da1358613a8d589abf56bcbc14d5b8532589a6abc1912ec5345615395969a27014ca23430f84b60c3a681c2c32bed0cd63aa833499ef0f9c2694caf89864de43e98726993b130c39387469937130c15e82e10f0532660f2864e8f071d4c3c184ca992b1d3caf94c6385c21d64ab54c5f859a5d3231ac7510c692d4607c80fb0e120b841514b478e0e5c224d3c9af088a269a5a2c02b27524eba47bc2e705c623da523c5210aed170627f84f70b8128de16695d327611846308954c945f0764b894a238e9e18c43a44a1785fe578c97e4a1384e209bc16093ce941f0b3c1658972940f12fc3a44a05aa520032419c0f701f220ca0d9c28501f203d40d98196937303dc07a8a04836706ec0e3850509fe06cc18080f701ea26e4499895d124a26d447880710be2281679f89fda0ea052c8334855897201c442a49f59ef605347d549f1926624924dcc1bb06020bb42d982c701ce27c415582f91026206c9648841137228e49618a2a93e326d44e48e53135d27aeb49954a889b269c22689bc928f11844a349e7aaa613824f2c813259212dca8d49e183a209ba4eec7572ad51cbe165872e93b71ee471049d7a91a38824e9d2df103d273636f86d10435271e1f98a28826b096409a49b9ad76535c4b649ab81ce24624c5c4bf1315269625f9562933f206c42092c293370afc0cb49938eda37fa4c8c2ad27ba1c524c5c75b1bfd2626778827b2df5260e16485fc92fb1184ac14901818e2402408c099102125d625197ba92df462c4b74971895e118426749619b4625269cf8814928f12ac9ca493181320302495c6c929da0bea480c70905da4bf247bc9c90b222572476c8132cf923a639b861909a123861b39482803b141427f8747003a1d0a33bc75708e5130634692dc86970b34167891881170b2433f408583b25bea00ec2eb0c19005615585ed2a96237c40e8da2801b03a40738015001a1d5c00e89770d1e260a00ec2b11e0a5bd43d889c3122620546d1400d803a0034042808b12ee23a496087af0f624b3c40a834b2b7225d21a5c54d0256260a045c01505623c143d88815011619744e18da31225022e27b8509002a19dc88d40158982119c235844311da005427f834b09ee0034a3a801d01162382476c9d701d2039c4cd899111ed238647088ed21fa0da487948ed86ae0d7487a48e19e9a3d2c1a88f4e89831304006801d010a2384476844b0562033c3d888150ec603a425084e116ae12f450b89a705b60bda476c7630942377c07b90db01ea433c15880d5002a007405990bf013602644c590e7147a097c0a5893091c3007400680850982039c15887630942377c07b8015003a03d448080b30896439c86790db217e28f404e814b11da097c470492388ba28f2460c4a11bfe174ca8548af9c4a1ef2260c0e711d222644be84b501362d5c4c182db01b2)))) (q (q (ReplayFast.packedGroup 6 0x3a43af870306320c5c25d847f0f8a219c3d782db0942138425e8d9312b90ebe41e83ae90932124b5d499baa2621262f68848932b557c095475f93361d7c0f683191356285425e84e1093e280c07489c525821ebc3dc92cf0972360c9ce8703132a3ff452249ab81d227144d3d6052f291d7e4cd875f01d227123afc99b0ebe29144d0c2db0bf91d7e4cd875f0a1227124cfc4b52f2a114c3df93231281266e25c89978e020c6418b88670f5e38824c2c8671026368a4bcc0e9139525de2db95d48d7716dc35d4973897e1d5c270496f86320c54050841d10ca1f149d8496d8d0a0b4c0508db083db110c189831903da0c9c2024967858e364a4aac8650f8a0d520f6c46508d612e442e844306320c5c4a08a1110d228544aa885310b2219c3dc8703143207b44aed2c11351256617384fe92ab110c4a5c31306321012434c31306320c5c3808657299221a24a0c319062a026c20e493d8f7a462a49ac2bb27a9089e16086692bf906561138194924b1184bbb492188ce36d248cc31706322022489c5c902d5233e22c95172a42233c23b88411119243e31293072a9524063a884a10dd21b7c3928285028923de250872891e317e49ac48e994663882006c2e1057a128c00648a59f1e052c8b748959036210440992c9059e12b4474931e910f1d5c448483384ce45e2417c0e7159d1fbe2db931e8f07154436a8594801b00343c14777801a326a393c00d193918d60068cae8b8300344174545801a15122b9c00d0e4d0676006819c8a0b00342b944ff801a18d214dc00d0535003e006800e89db003427640a3801a028a247c00d091d10fe006843e866b003419a430f801a0c3a150c00d05410a7e006829e851b0034146426d801a09b2132c00d04c9092e006824a849300341244233801a08ca118c00d046113de006888683db00340f6416b801a05aa010c00d004106360c6811a806b00d46d3444d8bf22602184c5151c250c1616c92d483670aa4aef40f588c24e52006c00d03a2074c07a89f081ef3e140a891dc81eb003407a86390c6e37f207ac1b3001a03dc07a83050c76479a180c63b2d9503d60d9800d060218c418480f502963cf41e78fce81eb03d483283cf234d0c2607b80f5239e00e40a58fb4860b06cc180c0f701ea0bfe7b982ff23b6052c7e342ff82a205347c141b383660bfc00681d30ece284c07542ff801a06cc2d981cd089a0c2426b95e705fe0c0417d8813259e0c144bc83df001a071407c8966860300340e981cd06022502226c0f5001a06cc31d80f71ef218cc0e981d1089a13dc489890f11e20bec40a88c71aed13de0738776889b03d400681b30c7603dc7bc81cd038a1d543b686ef1ede11344aa8a0f2bbd113600681d308b226ba184c1b3061200343b680d5061b074c0754309836624cc006863303a607144ae83092316164447b92cf13921d2c439875b0d5e11344d74309801a074c0e681c512ba25044c2816900e20b5c3f7918a860b00340e2896e8603270c2df89a085ff28944a585bf13ed06ce00681b31bb618c46fe41b381ea06cc17f83cf20d10bfe07b81b3079e3d040a59076836703dc07a8308801b141427f84f701ee03d400681c103961834180830505fe06cc6ed85e11be61864184c73100710bfe18283010a0a13fc00681c10c1a073c49085f11e1a3c4417f430586220032180c00d039e24d418285c106010c1600681cf126a07044b6850509fe18346ed8df90bf20c6c51c4301801a07044b6850509fe1834186830906022d4497e8a390bf239820d9c00d057a285a006c00d126626d207cd5a726cd00761208268801b24cc006801d11e2240407389af258621d43d888c71e0a25dc16081b2803b24cc006870909fe13dc07b80f901ea20cc0de81bb05d624944a081b50bd600742e092fd054a22542cb89bd1ef215b418282711c0a0b0432b89c2912b1d343ab89c301f626ba00ec933106606f4492800d05d613fc27b80f701ea37f46fc8e010b2e0074378956b097e38246f540fb8b7203ea419c9330a0a13fc306895d00e259bc2f88941038e26e4492480fa73a4b4495c4509859a17f21a5c2ab133e0be207dc3e725a5006e15492c6801b00346dd801a801b006c28496fd096e03ec46b88dd118e210400689af07ce1342006ca05001a06ce4e180f901ea575440f85b31336250207dd4d72a2625744d388f08037006c4e496fd069603ec0d982a912b106ceb7e89c90696269c50782f910362104b7e89c90696039c44a8a2a81f7031c07c80fb038e24f46fe81b301ce2d1c3bc434b8696246440789732316594496782772985203e48c84b9069606ec4ac82a9100202646e8401b93921424b7e80f7003625cc0dd89a712b20d2c48c82a90972217c400809101324bfc4cb401b8a1217c400d96fd127a03dc07a8ddb0dda1ad68ba8f95029646f200dc9c90596159428481c70b2625644f683e5257e006c45245098a12203c521877b1066283c4b986b50be2071c4ac816905520bd440987e9034e01c44d546b5901e20cc4b985f10a121ad45218a3f2dfa13fc27b80f901f6165c0ea893d1b5a15b47798b469067203cb7e84ff09ee06f42cb893d01ea03dc7bc883304dd290e27f84f7148625cc0de85971bfa24f2521ca3f2dfa0b2c2f88a43038e25640b48dc1255e058c9144dc1838e2564154814901ea) (q (ReplayFast.packedGroup 6 0xad42d989f900da0ed43f2d43710851e3615881d90cb61e3449343b1a7ca036c4c78a21076225fc3a0c1d926050ec606d85fb0c0a25a450e85af0b4e1d040df8a270e120c4c18b82c1033a1c8c8c7848913f20a8c1f08943129a0ad403685bb07621f94a96494383fe065a490c0db098606fc51384cb13621abc4c1898e906317ec418480b9b46204c96795b88e57176439447159b0e18cca1841bfaa32036c5108715132e12c450481bf131e02b46ba96f512fd06fe06d81bf130626c238ac0db120e036c0df880b1361108e1758091059a036cab58a090142263c6ba97b312fd06fe387870101b60c6418b81bf1442318c3ac8a090846241c25a886710121ebc3de93b12316263c4b496d90d3a501c05c81b91ad212344a68eef13f20ef49f783c08d8717c416b954e8847036c0df8a2118c628243ac8d870cf612c4b418422837f1c0406d8319062e248450484530e2a263c25888670d8606fc3d780910cf611e4782897e8e2b036c38089211412114c34284b1037d1b0e18b83190e02219c46282b908461cac361871488471c0418c8315062e108a493c31306321022490c0db0e020c6418b8927118a2484433492781b6130c4a187c5124e287440f895f839625324a1c701062e0c6423f80db1241249e06d875d2ac203944b4918b120d248607284b9120d23e626288f89233462c4b44903a5de28ba079c0f31ef121161f38844833b1cec0ce48eb889e240a422d2c3108a23aa488cc631221115e22b89108d1317fc34448f984ca038a475c315062e12ac1eb48278d36130c41387551b0e239a434c319062e12bca1a48538bfe06da41cc4d3107221da424cd87085e10d4931483792363254485483586260c6418b8e9128691e2632889d48ebf131c006441b8dd21bbc39243af81b60f7c483422fad0610720f6c123045d036e07480db075e26a40f6899d088e0c4c18c840510a6216496787b90836272c710977f019e27144a1827309421d446818d9311e5106e18c83170e0612cc433437b86320c5418b84b107ae1e2420d41bf86320c5447540db81d20ebc0df8467137e036c4e2844306320c4c32b840313b6216206dc0db037e0ebc0f6899d08860c4c18c837b080a21643dc977f128653ac6b689b707d2268a1bdc4df037d036e1d7875f075e12e40df8467137e110c43489c503da267425e80db12be0dec4db89a529d6272c4a187030d770c6418b93912efd0dee25c8315062e1aec41a92cf266a4e741eb89870bd617b4b0389ca81b70b5c06d41bf875e03a40df89cb075e07b44ce83130632117420288590f7238845ab89c4837f0ebc0f680e9133a0c6418b8703037e268c1bd83e9136e039c47984bb10ce1ebc4628eef128653ac4e282b912c90dee07483af037e268c38181ed133a0c4c18c8315062e039c47984bb1012219c41b87af1dde250c0e3892700ba11741bd41bf8e060ebc0f680e9133a12f418c8317109226dc4c989bf096e039c479859108c6202446b87bd037e2176aa583cf2bb906fe1d7895f03da26dc6ff8993137e267431d926d0ae206fc4934849875e07b4074899d01ce23cc25d8315062e0f944cd483b872e05aa395c319062a21721d7c1ed075e1afc4ca89ae8d770c4c18a856b07ca0de21d7c72b075e29044de80e716ae24444058a3a875f26f41d7872b03da278c07389110d76261425e89ed109228c235dca1113861aea395c9bd107625cc395483b875e20ec4d7472b923226bc07383af03da20ec39588f908a2240c4908849121520ee0f6849f08ba2742395c98503da110c39584bd09c21d8c4908a35109227a2395c4bb08861cac1d781ed13e20aac4c289ef118220ec4ef49ef942a11444f4498589762612146c661051921261f288489077114450c883b1419277e4ef92c713dd27c64e8845113e520ee1f2883a93db27fc51d87671bfd25763b18d6c909312dc41dc315062e21221d7c3af107607b44ae89de9077039c41d4963a69a10e241dc83b097e1d6cab0895d03da23e442a8962930b0ab418b83190e0626124e1c45108c6284241dc0e7123220ec4d7499588ba117c4f1483b83da20ec22e88f892831c0c18c831710ce24fe3d780ce923326bc0f6845d13dd23ae48c948e91c70cc419780072f0120ee25d870306320c5c4ca43af8a120eba35dc4b512824e24bca43af83da238c1d781ed06260c5435d80e7122a246c47c82cf0cfe23aca9489110ad6118c41d812a875f0ebc0f688e387d2039c47c43af85560c4c18b86bb11c60a1416382ed122a12843a89331075e0be2471c6bb06260c5c4e184ff13da0b0c49f8843076201b407388e2927f0aac40e87b91dde356449f46bb86260c5c35d49ed8462039c471948d1ddd270e073891481b701c406d483b903220ec1bc43af902a16cc1d7495d88ba26ba405c701055a0b3418c83170972202c40d82f891df0ab41f089ec83db23bc4ae81ed01ce1a3c48d48ef92ba07b407389c316ae2454a8c89110a9a260c47749ed8be222b24e4c46b1181270e4ae89bd888626ba4dcc163071d26d632d8a28935f0c4c18c8d8d258126ae4a497669343077cb07485d9232217420e495d81d225724bcc3272cb125760f6875f81ce23ca0f6c50912ba1d7c0f68b5712f1036e18a831709720f6406d495d8ebe25743b3876b134226dca8984bb0e06246446b495d83da) (ReplayFast.packedGroup 6 0x1d3423949bd98a21d04643472b819259fa280c2c30cce1caa27dc4fb137a505227dc4fb0a0250524f7cfb31f6e185c7da40afac8e3572053c0af014e00824d0c25b134127b6241947293d30a5c9b249e383be09522e6c5db0b9a05aa4efc66913a927660ff8b46880f195c20341fd80a607f24e8c7370bf23044a598bf693975f0c66049c5aaee36144ec922e93870b3c132c2d92f5908960558265044a019a4dfc5830b1205aa4dec1e92bc926deac88d6e93630fd4327422b8d0608aa114c123045126be3d880cc9353118457049a388b2117c69b499f8cb61b324ced3db053d266e14f97b691eb118447a46998e9a4f6c282970b087e1a64bdb46938d2610fa4cbc5d90b9605aa4cac5f11059263e27992e28813194420447858f0a21aa4c3c4d1264a21ba4bfc189031e0a8a4b7c6e1043525a62db85b9177d25962c786f492bf0b3c1668ae491cf0b3447344e7800a1f1a214c4e728e9000e00184288253000c094400580060012435c00310d51e1600187848f6f1edca6b494d82e6028a4a5c2cd05962a0a48bc91715c1249e25c89109237462c6164917a31630ba48ac3910781244616980992f95242e24f88fd88d625ca2c0c581027a158a479c46b197903ee15b80fa91d73c1463848e785922a9a44ac0910cf611e45f5486988be195c94b94ce908b12e44134839858613fa41ac5bf1c39209e2f8807123164b5c41644e780160fea22bc2cf258a464a201c5f92d190ebe16782a9258a535a1c0c2cb272d0dee2ab87070d1638e40b88d7b03be5a621bcc3e72fe10c6616b83e700e259ca18bc2cd2eba462a18ac1df04b23842189c8952ecd09fe4948e56837f1ef446b8e2f2d5a19ec048847881b70cac4304003924e115c06d8003135e26fa001c00301b606fc18c8317104e50d4380827f04f24e544e24003935e06fc255837b075e036c0df8319062a0c5ca1a8403000626dc3a78d87120e3aea001c1bf06320c5ca1a8279099e21d43d880d110e6216c06d831506f2267400188351dd60df475d400381b60de44ce837b0626000c273831507023a7473783831d4635cc74b86c10ada4d7c75a873b1d590e0606d8379133a18541bd845706260e0473c84e91d823b6c30d86c11dc61cec773438181b606fc1898319062a0df41c08e7d0d825cd4745842b1351100e201837b01b60c4c18a8ee51e263ac4743874f06fa26dc1bc899c880706fc18983190ca2209c2678875064e100a41bc0ad1ab9115e22b837b922e036c1bd89ca88af0dec1d7845708e61d5434d94310bd6036c0df8845136d115e0df845708b2252a413c4ab037d115e06d81bf08b237c41bd89a8875f21a40df83af11d60ebc43481bf08ae20dc48b88691236130c06d88f305561a6c41c890b2772209a41cc91710d2246c0df88450bd617c49bc88e6906f0ebc48b8869123606fc18c83171036207442084ab2586208423f890b11fa1c0448a88370e9e0a14ab58456875f06fc6be886901b65dd44794379837e0c4c18a856b07da20e41bc40db92be036c43481bf01ca23ac230891081b706fc18c831701b6253438084ab2869036e4af8927075e257c3a98927037e036c18c8315062e50d441a8eeb1d760df423a8c6308d90ebe0df83af09a6252e43a832712950ebe253800d10d203941d788fc92bf21a448b80e51235253643480e5122921a60df84af124e21a426782791c6925061618d6d065e56bc2988722924f11640df4917837e0c6418b8703095a1164a1a4907869a35723a1c69d2a6e122c35d80b9280e17fc2fd824b2dc605aa35dc1e52b811a5638395c51af60b0433484830902173c2e2858b053e0a3c32787430bfe092a211c69f0d2a05aa1bdc1bf08b226ba0dfc0db037e28b425b837a876301b448b437b81b60dec4d882ab037e2504516437b81b606fc516870301ca241c25d86bb12bd06fe06d83b11412112c0df422f9b6e3de20dfc0db037e26c41898319080a21643dc977f12bd06fe06d83b1141208bc48381bf133e28820dfc0db045e241c16683b1141212d40df8a270e9a0dec4c7822712fe3c143d787b1259e205406c918b084625a21bdc0db076228241178907096a112c4b7422f81b606fc513822f14421d34b6d898f0592249c4fc837b066a4f6c979894c86f7036c7b685eb1b0e28741f0837a924f036c0df8a27045e2884b6d898f0e9a3db46c384a32dca571414f897f0b4e5c6cb8a437b81b60ec4504867b08960dea48cc2c925e50ed615e87530e4908be06d83b1141212c44cf8453120e08bc9c78864845f0c6418a822e8763036c0df8a2709860ec41da875313620aac48c943126f2241c4b48921ab4e4ee248cc0db037e289c48c8651124219b449349219232248432880db037e289c332892792fe249c42c87b91e09246606d8919120e0ed40df8a270ea626c42fe82c92cae263a490c0db076a06fc5138753136210fc490491992ca036c0df8a27076a1d4c4d882ab07620b346d18813102a4b3c3d88f0512fe26144c3894d25e627e46dc85d7087e24624c3c0db037624624c2c3f52a81259606d81bf144e0ed43a989b105825c344bf492192d21e3616585fc876b036c1d884c30e8e0b844d88d87120e0bac42a89688763036c357898f0d36288435286ab037e289c189831712424f941d885730f1a25fc1609639046606744a687230946))) (q (ReplayFast.packedGroup 6 0x16ec53a4db19dde2de26d6ceef174533f67778a7699f712b426888750f6233e427a827f14c533e67778a70982f31045468b89095e09fa33ac3df01ea19d41859210976b398c6224a4789562082521c5ed151919d618880f48403074c261875305c21d1c3528777091245f42ab8c63057a1c1c51a868b09e216bcbe98675054608040fd90e48d3f1d8434f458186861602506c14b148d0636297818c841f290cb0041f3856207ca0fec20f03f926763a6899c93d30afc4f4437989560de249ac2dd1269130616a84c0937b0b3450646958e9a1a52429c75510a51aee34b86ba8e871d3c3a1413585c604d214dc2e30535162e3a6858a90030b34400492f889e514a260c09d098123d61ad931691c32b5c47a8ada8e270b2c1668a808b7b0b2c1668a8888170b2c16782cd15190ce616582cd150d0996164871281eb26f413285bd125e102c1f184ab182e03d419c88e115850ce660b89f719fa0ebc0e68bb481eb102c4de85bd04ca0f8c60b82cb0956132467c80f519f60ce40754da7902622e26b9c0712af5250e3a78831128516f62de941a994b1164be84943858235dc11984830e46173c12585732a8116f66d389bd081609942de894309563294695c4ab142d32961558c27080634ca4a1c9f707ce12ac50b8d2a8b7b26f42058dad1b4e26f420582650956250c1f385bd1ae5250e16582c9128503d615680f48b7b12ac15580f51a5e20dc0e68ca517864c7cbcd85bd0b6a01ac0348c250e024ee440981690fd2201c0ee81db025255641e781a29b4f26f420582651b6227c46d3846907ce36d43b0858d0d3e19fc5f48c6d020311640804db5895627c46968c230bf20aacb464db1937a0ce6205826507ce12ac6b983391b5b17f46d3c2cb059e30a219cc459067135ce95d8c2308c20b2c6ce45e394fa2af42f18ac08817099420584ab07be302455a88e1a3164b3c439888c8e4f0b5c03884612af5102e1328d0308161c9c4fb83df181233446698a1d29ad1c9e132840b07be334466784ab057239120d0c1a3079e068229ec6f30d46099a205c727137a334c2568c0905b235cc30a826507c617e465d8d8d199e1d84234858d0d3e1164628808922163c1415887af0f664b243fb88570e7219ec29e86f30ca228f40fa840b0a2a009c0a888e09b1b1184a794d77858208cc39249bd87be099234fc6692c6a35ec379869f04951c9ea0d826513e20bb46b988310e9e1c9c7fe85cf1afa0f7c4de8cce867327c43a78ffd05da20c439385cf1afa09ac6c38339243535ce1328d0387ce0f7c6664a199dde2eca504c2a72d190e760b9817507390996132941a93f3074413348859dde3c145c5426584ca12ac4424943906e2fe2266c4591bed0c0e6c386a50d563db417689f1018e0b0c0e689970e4628d42d783031286579219cc42f1ab909961328339099923c625586b3104113364748c128673099422c8d7709560ce426648e5838e2d02359c8750f625c8c067433990e621d496487b129ae2862132c265181212ac19c86b308b2133491a887518a21ec4b0184388d6712ac6678461099a48d4439887518a24b243d886b329ae334a359ca0908735dfc5d3433984ca333460484f519a627c460484f519a6340c667426584ca27c419c84ab08721164359923500da2f9cb018b7a8873305460785ed11ca0ffeb2b8bf6867309941ff81cd0ec227c42628459072612ac266923510e621d496493350f6220f47778bb317160b642fc958b0e7235ec1eb83f10cf616cc19c94f9086e0c942348ba487ff09944f8860f098a10e422c89f111e212ac266923510e621d43d8883d07fe27e427a8c5687ff19a46bd85b307fe53e2478c5f10bf233aa1ffc39309563b3494483ff10cd10e61c984ab104221cc43a887725924cd43d887ab1b1a0f5c19c8459019e09e443383f12c8e10e2132c8f11822118425584cd10e64b246b98c152cae09926b9cc111a0712ac2308d7291e3340c6d388f119dd369e6d38d0308c212ac266887310ea4b243d88eef29ae07345d94da79a06369c67384f519dd369e681860f09921dec23084d310e64b249458d8da9ae17c46754d7d858219b43914d77895635ce2668d5f90ee1eac0574d038956208443b87ab1aba024422c80c0995f59e443b48f185b223c264ec2a92771274673d94d684cb12b413289d099372f742db8be296a30b241658c02956358d4335816a87370e6cbc44aa78db21bbc21d4a4589863ff46db4a43a922023c11e843c94730cfc2c18a38948317bc7464a3f8bde4bc251dc5150b8528e634f8562832b152c0ca406780ce091c0cb4a358c1e38e4ab44a318d5e140a517c4c32c0d28b61c683870a4e4ef2515cadb2fa232a22cfc4f30b3d289e354816a87eb0fd43548c98914b00e47c6814b236910068b48401114a052c7cb4401a37e46dc20091b0944b48847cc814f2381032601c9207029a46d203dc0c900f528869968e328daf120c4f694dd086d10e622086d7087107ce0ec81f286d70ddc1b58f9c943b0ae4bf44a199c4233c250bc937111928463348a1121f52856261956094270afc9744a11ad5e4e8a507c32f0a62357a506c2cf05922ac2504c4c505da1d3c3a38f6d2c7217ec2b94549894613b228cc5490a31281621f86349407130c3a6953693ff3c1454849f99e0a31724fbc75508e527ce7828c4e93e3) (q (ReplayFast.packedGroup 6 0x21d43d8827f13fd291e52388750f62072c4a6cf0518a521e643b878710f222842b692f92bf25cda0dcc1df04b259dc086412b825606e407a894d16fe12a422784cf10ea1ec41788e1096ff24645e7494d8e0a1e340dd8c32912b077c17280c7168e05cc15f95e51129178e3d88e42825706e425685e3025524365bf8711186123ae22c8cad2fa22b7a420c94d0c01178e40d8841104107be15380ff2d720a040f744f58bd64c2a13cc40504f2572a186ceef16fd09fe22796e883730c3407a84c9037213d4ac08cdd19d603ac222844f07d609fc43a8877246a2ecc46387ab18ba25dc67885e32b32324a2f1c707057e031c17281df279e57940b985e3112b096c33481132d5e09b405194a48bc703d466e844f09921dec237927689eb03d407281c12f3213d422784cf10ea1ec42f183eb0396305c54a8cfc8bc72bcc54a8c4089eb5e6469f827f03962f3a0dcc30d01ea06e427a84ad089e133c43a87b110e64cd49648eef0bc622540dd8bac8bc712b422784cf10ea21cc99a92c90bc622561f5890c8bc712b42f18c0e89eb12b466b83eb09ea09fc60581bb175106e607281b9038212b422784cf10ea0e9444a83eb039633ea44ac7b1039633e20dcc0e5095a225422c81b8912b03940e084ad11d60fac72b84f510e621d454192cf0f625f84b568f05112923ae56f8c2d08b212b426797532ee221d4048867b0f6211e4475490d8e060e4c2f6890d260106e60dc8adf07d613d40e08a8283735f4465683eb09ea09fc5fd81b9173127467828a968bc70f7c4e8430d838a0c321d2c2db13810c361d280f5061a178c0728b9719ba111443a87b119512e5e18680e5172e1114227887310ea4b243d88e0f1dde07345ca8b7b110a5dc412d82c103be19ec5088600972f0c340729581039a2e5c4464ca9839a28622f1c0f50bc60c325cbc8750f623bbc65445e381ca178c66e97ef19e1178e07285e3088a21d43d88eef039a5fbc5d845e3895a039450b8cda861b1324186458f8df6093c126858f0afe56f21d2c0f50bc60394ac09445099e21cc43a92c90f620c9c5cb8cb919ba0fcc06780cd080a09e41d29434997332e4a738d4184e6033a65cc0e529ae302a5cbc0f50bc60394ac09445099e21cc9648c1129ae33ba2f1d799172e118426788750f623bbc2f18cb903a6305454a8ac09973074c66e45e3972e32e4b32868103a6178a65cc1cd03a62ea25cbcb971972111443992cf06aa074c55e4cb983a633625cbcb9715ed32a60728ba8972f31146a08a9585ae27024a3c2cf059232a21f6c3ed09a50d2e16782cd15b504762f695ec81eb03d47119657152a389c4a3811d19720d2c6cd898319510d2eb2b81bb1b5a0d2c1648ca706f22e5a6d6d65704ca17f265cc8fb152932be99492c2952b251c07a811d1bb62a546cd81bb17452a566ed811d1c4e03d40dd8a9498d73c146284ba399a62e9c2568674928f03d408e8ddb1c46389cb2b8e2d17460aac17d881b10824b0c6948265128d2e8e17496610122333c5d38461173f0ad4b6b4a9599a22e9c1bc8ccc91c3238455a4a338eca4b324b8c97112534c9440f49259e0a2a52478c0ff0309150e7828c6a89a316ec71f411d87be047217ec5bb19d10476713811d1c4603d4b2b84d111e227c40dd82ab0a86356440d884105f9150e2a184ab130e46e465c454397422e74255854291e313447118e2d1232595c4928b9f09563aa441044d191e2134448cc4ab12522082478ce2301ea039408e89f1037623c241fcc5712ee316a268c11d1c4603d46ae809109a2118465784d289a303940dd8bae899b0fc4433411d9c4603d417496572cc2024471384d1037604741f58265099a2e8c22c82a92dad13369798b9d0556133208ec0f51c4613440dd9657023a2462268c3df01ea388c71381bb01ca13446758bb3143216ec13f806d107e1ed2268c0f51c46389c0dd84ad09a221d43d88eef01ca595c25684d110ea1ec4bce887325925b0c5d64919974624645198dac9747260c5d14e4390ea291a720c2c92f350476256811d09a138fe15492f304fa28c271dca710b7e2bc271bc2cf2cf938d617193d49c6706f452f4135826a5aca718c1bd14a138b60dd80f49c4f071407a4e2587aa480a711cddb2835387e12d947a9c233bbc9608bb29c132bc413f8a749c0b3c147778a649b9711843888dfd14e20fac6e589769bfb24dc4b84df78e220ae4bfe8bd89bb7070407a40fb8be203ea6d8c16905ae0e4c2f894569aa321cc43a92cf0f624e746d84bf98b7e35425f4c0990cf928c6777806d2cc519d64468201a6525dfa07acddb0cea03d46fe8201184630a425583e718c63094bde887310ea4b3c4638a3117f203949ce8a809463318c6128c232f621abc5178c2725ee0de45f48b7d038e28c2100cdfd1bb619d407a820118c634b49618873259e462c6fb420181ea19d46ed8e051c2203946fe8ddb0cea03d456c8e0904022b6a708c0e515aa0de40e58a6a9c0b0b5c03896732af6118495d4dfd9bb619d407a8e051846398c6fe4e058cea376c2fc82d901ea164470293589c130f9c56a4e0587ce039456a4dfd81ca2a026fccf0517d137de0728ada9be704a40d1483f907e53426f5caf110de29c26edc1d301e93746be88c029b8b14541b185c299fb33ec67e4a3185c2095c51894a51b83156cade4db58b6e) (ReplayFast.packedGroup 6 0x1d4c12b845908de486a486c5ff0b8118ae06180f50c562464222887310ea4b3c3d88f0512192466664850915a118ae06180f50c56111443a87b1124a2a540e08df88c5718ac632431381ea030c0e18885062623ee222887f103a24dc47d45438f76150a41fc755107d2436628979512490c4e68e8cc90a122b441898c65121a346448c8d1b129e0de45df494f8d3a50c473f855b03be031c173870902e12466a8c8d1c921b12acb6a87bb1a350c4e664850915a2347433f8f052d9a0b2c3d88d1b183e21d46f78312910b039407a80c3110a111443a80c31c562b6454a81c1184d221668e870501ca2b42382c4af142d18ae78287b103a621d4189d2c31a31070e06181c301ea347c189870519a513f615896d6862703d406181c31a3e0c4c22780e514550c4e0e180c301ea0c4c27e8adb057a1c1c68f844510ea1ec41938f0518da095c0ef93cf2efe467c5e286510312085a27ecd1f074b111431589c0862703d406181c31a3e5fbc69941c3838613f418980c301ea22141d28ca3123a321a1d2c44f05aa1a346c74313921a246422784fd0626070c06183a505ca259416081df04b622545d18a11129e3a124b2c0c3088a21cc43a887f25921ec440e8c6b2df20b3ca748c68874b0e9422297751569246627e81c301862464222887310ea4b243d889650d024c024b2d2c1199d24666668e071a51243627e81c3018603d4442cd19123a332227ec0e50386030c27e888491d35184bbf44fd91d20e942228873259213f40e08a8091d30e9456a4885818603d45688d190382116451f8c1e862703d406181c3110a0c4c222887f103a21d44748e2b11f70bec66848e981ca2212189cd191a3a03941898cc891c317bca994885818622141d28445126e2b62442c4ad018603d450b8d1c838703d406181c30e0a23ec68f48778c961eba0e1c8e110ee070c061844510ea1ec447488852c0603945d148e990ee111443a87b10386030c0728e2119a1238606181c310ee111443992c901ca334c667961f038a3022442c0e518d521de0e180c301ea039466441c390ee030c44288e9088a21cc43a92cf0f623c144709603038623aebbf8a6a91d3111443a81c31c562b620e1c44510e64b3c1aa8a9519a6070c61448e1924a0d54636488590ee030c0e98cd3074a238243bc0f50186074c664485f8f5e216c6c5464b90b64baa1d0c7af07421eca322d4071cfe37046ba40119eda17ecaf58d8705da031c38486450c963b4c151801102f9210604e809b154120fe0ef82e70d3a531412d8d6908da163a410c09d0d1a4baa1d0c857074119769e9821a89f70b043348d7b04b6077c2e785c52cd209b44b244cbac2e03021f5c0ff2bc10f7e32e919e861b0afc06382e504b6077ca8696af042e579408981fd04da210213cc00b09f5043616181df2bca0432061c279018509fe15f93ce84f312acbba8820802300446ae412b9c7218342ad85028187030c07a812b04f224645d4412b81ca04ac13f80c301ea0f7c1868753089e12a426788750f6213240e9883f19f20fac93b846f2b8a35ec24085b3261617ac265483f8992113c25484cf01362a543a986c7229e11bc11381c11aa11b1e15d80b51272077c12b81cf2d610c3609581d30bca113c25484cf10ea1ec4363875903820c3467c8db507d64a1a363c4a90d8e38246e58df68d8f0704186c9c104e62a5422784a9099e21d43d8830d2ffa3bbc5c343df84fe030c09586c70ea603d40e983df044e098447583eb24210f7e09586c70ea603d4264845908de0f7c93b46c781ea12ac410887310ea4b3c3d886c72316070448646c79dde29b22f1c34f2955134e8c58c0a861b12a422784cf10ea231c6f58a9507be30fc4c38b8284ff030c07a827f01ca0c342f1427f899209fc075430d8952113c26788750f62221213fc0c301ea09fc22784a9099e21d43d88eef1c0a3c1454a81c116ed09fe255882110ea09fc3d881c1061909fe4398875259e1ec4363422985a208a2061c4d304fe072c09580f528360bb40e688e90b1620fc254844f099e21d443b88c70f56274404e81bb038e226c4bb80c3172e2f3c6c3885f1449256e0c4895a979f340c90286eb173346d40a79206972f0bb40638d130b96361c523c85f063d172e37786ed1edd162e15f87090e9a19a46bd93db0b96162a4bbcb4112ee2cf24e8cc8d12ee3242474c1cd0256506c26382ed01ea51140e389d10952133c43b88e90f5656624e8ccd719b22ce41f588792f7923a66468c8f148e2c9a41fccd711d2336a13fc4d3025603d40e585e30952113c13f84cf10e621d442d87b1118e274404e81cd107e2e5c3a68d870cf64baa5cbc1cd0952113c26788750f6209fc26382ed1e0a315c62c83eb16ff21e40e38b1c93a33c1462446c7a3162742269c1cb0d8e04ac07a827909a5291e1f58878821b077c17382590219253638482bf279e05cc08880a31ab9134e0ef82bf05ce073466b83eb11d2336c113944519b2134ca0d80c7098e57944a688791672043608682330d5a04dc9b4494d85ce096443c8b3891d30fac47445e38bc62532363c12b01ea291c3638279889e12a4267887310ea0c9c3d883f3019e09e4066483f9e0a20fa363c4c701ca314c4a687b911a21b1cb6d953719b61d54b7b8cd68d8f51141ef86c6948f291c0e5827f8952113c26788770f56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29bc4998bab03822f5c2c88b80837f03ac0e081bf01d62a1427c822b0eca4b34251923f15a508ae27c81f5037e2bb4542964901d62ba40e7822a86271c0c96487e9100e0c4c399422ba47e2b4c25185ef14b21fcc1158aa88fe7077c12b96b30ca2117c42344f9837e07d45768a850bde03ac91f8ad309462a6415e81cf14b254bc07f83110c1e46b20dfc0eb038213e40fa81bf01d61fcc3b292cd094620b440488e92c1920b661d923f1a4d1fce0df87f3105a58343e188dd2976553461b4847aa465dfa404caa5194106fe07581c101d613e40df87f28ff71ebcbbf41bf98d606fa3f9c1f50fe513e607581c103ea03ac3f982bd1422128c3fd8725039e4aa4404860f0bda13e407f91ac8ff70c4407547f3acde30ea113c0c50ade0fa4aa487ac83eb24cc0fa87f3175629bc3a982e1044e2e6c16980990ff62f1c261956b0e8e2f4c33d972e8ff7026416987f9896a112c33e422794de089c12b97b117a611bc5e386c708a6223a3f9c7f30ff21fecbbf87b30f56211c261800d177d1fee3fc87fb09860034656484b81321b4a3fdc7f30ff2070447488628ff31fcc0fa89331572322c3fc8c0d06f6332c247863519c2204466a47f9926659bc55c47f383ea0b040ef80eb04ae5ec40e786c703825d3c23c942b0026001cbab478b926632aa0fac933174607d45d58a6f17220ac425183b50ca21ddc5e3878b1702123c4e88bd28f17462cb2887bd05025c3a0facba3094624cc0fa8c5515321ddc15a8c6f01365c84b6b41f59746128c15780eb076a073c32887f314b203fc0fa87fb0f165dfa3f9c4a3076a19443a995550b66073c3bb81c1055e212c27c80ff03ea1fcc3fc92cf0fc6364c13e8184974724cc65c8bab178229bc0e08ba2997332e45dfcbbf15a532e64998cab195b0704508cba3142132ae1bd8cca995306f459d416f82de332a652c2c905525bca647c4b70bf21c0c96487e92b42201a643c81518d71ec4bbf4c278556309a634c2ab290e577a632c1ad001d312e251977d0a9219b4303800e98670b2c0d94c2d84be0752057c453015d309e9638d26826b096c09a4a3f81fe2962508cad32cde3082404c8091531220e16097c51105281617a93b913370b3c61d41358cd2077c13681348813128c2e492bd0e420c8c20446358c6a17242eb8a050ae6261633289848c6b128cbbe83f90a9219b430386349287175c27647d385421c8227cd66f1629123e175874d2dca13e42478287128610fc3e9816a92871d34330937e89f313e4303899a90c7212c9d8882c909759bc61542a18b92175c150484799562b7422580c0905b59bc5fe4809acde2fb23f8c5d70a911e1604e86ad88965b5a23dc81308f65d02353c98317351a263478bd6833b06743a3464397022e6c9ce8099147d147604884b910010a9e15395a7142113ee3b084fa88731d3c3448942817320c43a7843901721ab4353441f855a115a1edc44710c6107a115c22b2a69069638c966882df2114606412795ce164461a40778be20f841c985b70e0212e416b882d07b6211c425827702da05bc41e88c710121f143f883b329f259ac06e81a5005a14743218077024a049c3c246998e9a1a620f6c6850142593c99081ec983f0b9cb824c1787c253e25e7cb9112ca2fb22a2c43d13da1514998499580e22652466c2e726d252946e0874a8d330bac34c8481119a1d1c302899c977f0dec5374ba386f621145c04b9798f21ca45914aa5973648fc5fe4a3f88f6035a394c56d0e5128ae10d871926d928466d182f705962a12292cf870a4a165a4e8c3f3089226d2486c5ed09b1101e1f9840691a7539c469890c938317bc26c49778bde0e4c1f08976931b386464e44ff858213fa4c3c7552a6d25de03894d48457236c3f688d9100608aa4b2c3e1097236c2266c4bb0e06133472f494f84b60bba492c70307e6532ca73491980da592c77744338596076419ec33d19390dee2dd806d1dde50fc1d9430385da3db46c380c72c7210cc181837a921b1124b6e47298c3e0eac97c452585861764292872891f748e4936836d1f6523ae28a97f900562632470c0391f6e054493d487985b2238235cc7572ad9192e34d88868c9312cc22b462bab2a07b2008cd8700221ae2086c8eb0c92070c31584a9021a027443c874d1b0e19ec222864b10e521e6086862b110a030c04e84a9088a21cc43f885b103a4ae466786852a5504363158885021a030c43c462b910a18aa475d41b110b039408680c301ea221447d844f088a5f4443a87b1039623aa47dcca515a1221664f83a5154919263248885018623ea43cc44510fe207417d8c868c932214315c10d018603d464f89831991022e08680c301ea18ac072808b089e12a46d08c4b1d663142045cc9f18ca022c6644543813a026c55244398e9e20c46bb84ef12190c4e33d8d64821b070c06180f5062624642a18925088a21fc40e82fb10ea1ec432484390c92253c66696db199e131c06382e7021a2cdc6818878929f1d3c4188f6d1b0e17fc353c6a70542092c6be49258c9224cc66446498e120b049e787530c92095c6c385af0d5a0a841198d7d0a5e55c22a1c31303862464b6d80c301ea2494b6d894f0952111443a87b10a8631aa4a7cc651a3612ac7244925838603d4264875308b211bc044910e92330c4c264862b01d6070c11380f50992) (ReplayFast.packedGroup 6 0x2bc05c82c3054e33946068a032bfa0b5c66a84b90ca2026c038919f0bea0372153c2a71406269c33942a79876351c4228d26815f0a9c0578ce519c2315455c82f70997595c66a42f788a65a0c27e40af85ee0a9c2658d2715a60bec40b87ab106e02bc68b44cb89965c345f644cb81721fcc63b85f109960bec40c88a1038e2e5a153c2a702df05bc66f42a7859a0a9c34186898cfe2fb2153c0d518ce0a9c61046838d06211463b468381aa0a9a339c4b9185634d44138d1689972fb4165979a85ef31e43f98c36826b1e345f640d385b625da05cc13509960b0405c97b9192a034c3448baa81a704d426582c10172599c32884a30ba65f14bdc80d305ee19cc6708c8b08be0b5434196410e6a22d217bc0d30e0604d426582c10172599c32885d309465ee433982f72cae335425989151b2d19ce34780d285ef04d405c97b901d5034e09a84cb058202e464a97b919ca034cb7585fc81a704d405c84cb05823254b33865101a6595c69d96212efd034e09a80b92f72132c1608c9519ca211c44e40b9826a074c06984cb026a2eac05c87610cd235ec27d86950b8a173c5cd82ab17ae4b043d7885b0fbe2f1cb1a8423049615fc34f86f5088611a41318a3d1772017458140b981a62eac09a84cb01720bdc5eb8bd32ab62e6a17bc0d317562f4c09a84cb01722f5c17b8e072cae2f1a17bc0d314de034c09a84cb01722f5c2c881c5170102e65e980b9087200445cd8bc7102229ba069c13503a604d417b84cb0d2a13ec0698ccb128e06ca069c67305ee01b415a872105aa034c3d7885b0fbe0ad403681350ec2132c06987b30f5635ec2e785c50cd22084b1a8423049615fc37a86f304c611a49798cbf018a2cea410d2f319a91f7e25988208e4304d43b084cb1af616cc27d8c8b1c3a1c82339c13505ee132c34a84fb1a4e01b415a80d30f5e4b3c33980e519ca5bac97946738d2a13ec65b95b915d917fe15a86d285ef04d40e982f7026a132c075801119ca332c67085ff19160b5434196b71ddd17fe075965705ee04d407584cb199600446728cd519c23bbc3d792c92c3e267a008c74f0172004217bc5ff059e0bdc9798d2285ef218c2ff82cf05520bdc3ef867290c717fc07588631a463bbcb2b87b90e0634dc25983f31b05218eb2b89e48bff132c46580eb026a223c00896eb10c500461608f6d087217fc008488f899604d405c8d271dde1ec440a8c9d111d232e4cd82cf026a0ebc0e288ca93cb0b3c15482f71026205496487b129ce3bbc68b499b826a1d3c4cd82cb111d267e0e28c0c93371d3c43148cba5e6308244ec135099602e4447c1c51875218e9798d26908f0c5c576482d9cd20efa404c2b514611a9eaf383bf09ee1d1a265c13503a6132a281c2b51095132e2658bab0a061a9a265c503099631544c18c4c8fbf1a0c4f244cb8996140c64581d9026a5afc07f81d11675132e09a8503194a1f7a260c4c1013a112c26547df9e0a1ec440a8c9d0e4307145fe4673a5e632822d2c0b52269140e09a81d3026a07142d28c551756140c59d80ff181a05a415781351232332c25185d30ce61d843908651244919ce2d28bab18aa140c59d81f519c116963ef85a50ce630cc5f64673826a1d0c64397b3193a266a2d2c5a501d6140c13886728fbf2e443f98b808ce70b9409a87df16d630ec5eb8c7d01fe0b2c9798d272dce174caf383bf219219cc07147df85ca1c54263890714461f7a3f9c2cb0cfd1f7e3a78ffd08de41fc1c696a9240a0f2c8fd478b80e22c522d2c2cf0b4a19fc63c45a5859e0aac17b881325921694a6b8b808b4b0b3c17b88132592539c07583af2cae30aa281c1d102690c4e16c88ca826b24cc09a8cdf17a20c4c6a380e515ce11340e08c34862704d44998cdf0626350c6318d3517a20ad4072844b15ce0c7604d96d6862704d45e8893319be0ad40728ae70da6026404d8cb32f6234d2182cb2303b22cba115c62f2819077612b81df2ebe165cb1b85510a0506fe22f899e82f321840288386806300c40b28f79167504d649981bf026a03945d54135837e0394499878b19ca0ad409a8c8b019e5934b614135837e0774499822b0f1633941608707279e595c0bc8cd506f6332c25188830bae04d42f68ce10ef61fcc3408453260a4a8a0eec933037e08ac3c582b519ca30340b482d90bde48fc66584a3110616cc30784b70626322c64787df113a54b40c2806b00d20c7418291932626187c0ee81db11b60f1c28a87ed0b4a37ca189c8830b66339460682d902d20b04063870703be0b94b2b87f30cd2096cb3683130fbd1fce66a8ce10ef6114c237929e8f1724cc0df82b50fe63574048878b091e1b4c67047f3926606fc15a822b181a48fc66584a32b8a33846ae80910da508ae0df80e504551cce2b68db2845724cc62a87330456322c8758ca888ff117427e422b926631540df822b0e660dec665848f19ca1c0c157965719aa06f425b8b3b01fe5b9c01c8089019e0fcc82087b9078e11fa399c22b1266315415781bf181a05a491f8ccb0e66322c0ec82d12e0207cc32887f319ca1c0c40396ec8fe7128c38793391b0e5b9439085c9053d1cce1158c2d126606fc11596db19ca17b430784f9811243b2115c93318aa33841158741191508ae0df89332cae315467089d119a907d632d8f052632551a0dfc1f5037e)) (q (ReplayFast.packedGroup 6 0x13bc003814307f911f618580ea810f0e2c076971708fa03fc17b8bd517822e04043807688fb319c5e78a9887172c0c5aa8a59162a25945b240af871602ba219cf7920f6524411380ff010d0dae219836b11f510ce1b2837106e63e8220ac16304e110067c9920906ba47fa1fed21d1f26053c8dd43d798f616dc63b435f9f665d1c1af8fa6873b5e9c7d8438b96d22d542db8b64860f0e34141c283017105b6a878f932412404c90e816d237639a40a791f507522d520b6cf7902da2da4581830393a62d9217bca3f14dd05b65d58ccb18aa2cec07f816c85bf529cbcb42a78efa489a042d33918aa0214645428385060f741f28d2085073ed493c837724dd089e0408038844b303467181691bb1075e58181d716a907ce63d8b9118ce2fb441a8c5483b33cb41e58f6a82db05b401c41d796d216fc018416d9ee60eac7fb8fff029e3c7209fcc7b17da315407c8a988223342c5dc8c61192e306465f87010865037e0e381d10bc9037666583e119bd02e66858c191a0e33d44778cbe815f2da459d8b1505964c7a043ca6f00e22e02040c3cb22d501ee295847d0bcd00c65b48b3b16462c545b382cb1d01004e05c81cb006202e400985dd0376128c6b689d5039a1dec441860f2dbe1b8c27c40318172004c2ee80311ada1d3c25180eb05da131c3a681c70a4a357406389d5073e05fc1df83c1073200dc02b826f0416528405180ad065611bc06e82831ede427c94691991c2e40aa02bd36d12b6276201bc07927a500c607580b9002635b43a784a30e9a17740dd89d5077e0f041cb957f0c1a13dca184013817206ec05780e5006e02e40578057006222540b6801300f605bc0ce96530102048c96684811af619a444a81eb0586064410e80df051e021a01bc16d0172015c0578031112a004cb5a813f00f605bc6bd866903d6067401b812301bf064435f817f0e1e47ac80691670a3e00ac08587cd1152197c3208a4723d9021eacf813e80f7580c181403796761a3c5b54013817202bc0b68057006222543a6819d2ca602040b78669058600dcbe2848100f604440c492b10026021c37786ed01be38341c583530bfa32fa06fc0b90586015c05780310cd200dcbe2848100f604440b68895033a05bc3a69653010206240098087018e344c377812301be436c85a80bd1e8d021e02b97c5090a120409180af01720b0c87d828f01c6019c028804f236641ac1e5973c80274ac40ce816f2ca6020409180870412004c09f91bb2362400c1d685fd1995044608893a328cd0446afa80e280f700c402b80372f8a120424180b9015e05b444a874d033a594c0408669018e0b0c383800702225d0c09f8197052e0a44ab880e30dde1bb436c80b70a6e55042e584370a160cfc2fe845d197d00de05c819100ae01ec51580af02da00c444a874d033a594c0408669058608740eb816f2c0616cc37786ed051e17640f18997006e0cdc0ec4037800e04fc0f980b7044a283c01b42258c1e28e20f9c12301c6183c262822710564ae440987ff0452027407890de80f702e40c8818b0bb216cc057816d00ae00c444a819d0e9a594c04096030cd2031c161870700f65de40f983370449089e8eb9127013a03c2112c6ed0dde07620f9c03100ae19a405c81910e0e0b0c05780c702da22540ce874d2ca602040c5807b2ef21bb437785b32c0600cc0ecc78d071e332c66f8227197d01ee03d944f010e4f4c003813f1ef21bac20040818bfa2cea018c0b9039a00c40b680af03e609bc112816f010207648e084c51c1a555c09f804f0882001c03e90f0844b015c05c8303015d07ce02b8031015e07ccb2b846f01ba486c106910e83e702bc01880b900ae0b0c38393cf03161c8a018c0b9039a00c20ecc6b71a9611bc06e9218810306740b7812312662cea018c0af0ef6020444d816d04de357426382df0172031c02b819d02de0b440ec871b0a4a00c40c489d8806328ac01893a283b31dec0578d5d05be031c02b80b90586076408892b103220624bbe8b47090a0784033822500a211bc06e891f240a0e1c69083e519e90766057877b098e0b7c05c80570586582410b821b010e27a438e8525006317f401840818ef602bc6ae84c702da02e4063805705861c1c9e7894d015a03740ec87070e360e7404041d983be024410b8241018250c43d487ad0f5617ac3d888a1102e0bec6658ce119be2cec39480cc833b31a4606416f98d2322a0b6c1c7017102be05c81cb01d502562448491033a0c1a02bc0b9039602e40dd805680b719fc6264057817207340b780af1916332c17b8c0d054e339462a81d919be17bc9f48cd50e060ac416880b92d7e033c3d787b30f72201c3fb816d03e6147c02b84690112183c88684b707fa360a02bc9ad02fe32fc158892308fe016c02e8057012a139c9d742a799be02e409382a685ef02bc0b78c8b19c21d0462a42a7908a2ae20b7c0af18d1049e3a682c30e0e0bb42638d87133a05d4b9440dd8896268a057c0b9039a02bc09380dd19be303462a8ccb157217bc16c87031e0a1ebc9649335096e0e4c1f083d70e72219c20a84ca81bb02bc1678dbb01b9049e0b780af01aa049c25d86110bda28245f640dd8cfe31da057c0af01ba0a9c67296db15710a9e05c82c3054e5b6c50195fd15322a1456e86510596467c4458858854f31f43f98c3a81bb) (q (ReplayFast.packedGroup 6 0xc40e28013027d00c60e281d1002602bc5b48b3b162a0b2c01887551b922d9a018c05b03a2073405c847f105a0efc38a80af1676004c5b48b03038a04440188b6727f619648d78181207902e60e880af1676071458a801316d21c040e68b0314b202e406f8633145e037206fca5916763ff406ecd9116b902e659d82cb060a0cf2057c1c500b607440e68013003a02bc5d58c0d19c62ae407f81690e020b5c06e882d01be1d5431d82710171037e02d81cd105a007455c81c5181a01c483440dd855e16cc31686390ba2171ca9e85c12da500760e881cd1aba1c5423f830100b220b418f8f790eaa0072057c013039a071402d80af105a037c5ea8c39193a205c3c395e701ba1d5431981471a920b9c517874b1a7219eca7140dd80b602bc00980df039a2f5407f95e703a220b48bc80dd130e09c206fc05b039a02bc41680df0c66051c517811705963bc20a3c63b0eaa07140e881cd04d210ca06fc0af038a073406f8147170203e4537414785ce016c0e6882d01fe45e4af387470e9208fc318831e822f07145428d911855037e0578013039a2e4c0e281d101ba03fc17b89211701037602d81d1039a20b441940af802607345c981c500b616cc31686390ba2171c2e0948705ea205499380af17aa0fac61c40af802607345c981c500b6174431c862d0b8e1704a4382f510264b3c2d98e81015e037406f40af8c720714057411183a2357438a847f2daa27dc19a8091077e19ec5978b5d06524bd42588b49100a0fcc1ed40af986e02bc54240dd856603fc0b4898d030902be0e2862d2bb62ff40e2862d036e28dc615405b8026016c057811101ba072c0e081cf16062da45918b55162a2d945b582af033612ec0728a5881bb02bc02d8013028e016c00980af022203740dd81bd2a1e2c0c5b48b3b16d60abc9424111815e016c0098111022e072c0e08bd517222f045c08bd117ae0acc0cd84bb01ca29ba08bc0af00b6004c08b814798f6319c62a8c7d055a0f5c9424117815e044402d801301ba06eca878bd517ae2eac159928481bb02bc02d816d022e03740a38cca822f004c08b8ce281bb0acc38b88d1103a28146068cdf19ca0374a8a416d80265c34b0c4147984e348208bc0131a9a36ec6a24111815e016c009817f0bca543c08b81c10222051c63d8c6717da31dc63e82b710f221ba0a3c01302fe543c2f280ff062246aa088c14902324fd4b6f8110822f004c0bf950f0bca1de408b91ab01fe31ec62a8c7d28124a1208bc14923ca4462088c149222e42ac9528fcf029e478a057c1cd03a607440e280af00262da45818b3b16aa20d458a40af83a6073402d80af17222eac7398bd6815f07140e981cd002607cc0e281d3039a016c00980af055e03fc5028815264e231c088818300da39cc6934111987221bc61040df8c8629ba05cc1d1038a3de4a48822720f502be5d580ff1756089466540ad86d60e72043c03906e60dc47b84085850e4e3202dc013010e357408b81af00b6073c0e381bd01be543c04280af015a02a415380132a1e06742c9934f080202e2057cf9324120a9c4bd8593242a0dcc0884085810e045c02d81cf0026071c06f81bd035e3574042889b026e051c6c3877d2862226c26382ed018e1c24a0a85af058a090a042c0132a1e05240b28e691f2648748099209237647d428983a90aed016e04380e5035e021c08b8d5d098e0bb4009816d037602bc0428f872b7a05bc0ce805b015a02a40d494550a521f2c2cb897b10c106a61768e010efa1b54458824d050e065a02dc013010e045c042819d1aba05b40b781bb098e0bb47c395bd015e06bc063870903d2361c3be805b031e09e40d4405b80265f5cb0c8089290e1a2402d812321ad07a604381af1aba0bb40638709048a1cec4bf8e00833b3db4a1886d50ef905be17680c70e12064c0c585230546177c12285a7286102160098087022e05b40dd80af035e357404280a902de051c464943082df021c6ae8117035e05b400981bb015e021405480ad05da031c3848f7928aa25fc1229431273226cc1c480b8810b06ec6ae809105da031c384801311363de44bf82451b0e1df40ce816f010a04d40918d1482db021c08b81af1aba004c2f2950f03aa075c0b691172fae2da458183031675075e0d89630835f021c08b8d5d05da031c3848013035e06ec0e581c72c5e02bc13882672c2a02b4054823d046e1bbc376897f1ede4e641c680b900ba11441af83dd1a2d06be0d78087022e3574072838b037a058c009962f060e361c3be86ef04be361c3be950f098e0bb4063870928820a0c1c6855900a250549a085af0efe07a40eb43078026543ca2186df069a0c1a1c5c087022e357417680c70e12004cb1781d5035a099c1629374835f021c08b8d5d05da031c384801301be17940c9818b03960a8c11b8266822f021c180847f0e2a07140e881d3039a357423e8059002606bc1c5824500b20bb4063870900263de408c811709e200240be81d7858a0a8a0d7c3fd16d22c0c59d8b1503ae1c0415b816905961d54b0a8de1060a17ac483920923fe0f2c0d7447f8c5a18e47b6447d810e357438a81d103a60904133438b96d22c0c2df8b54810f03ac0e581cf071611f40e981c1222e004ca8785e5010e45ca1c5c47d002603ac0e981cb2a1e17940e781c10716021c8b98119022e) (ReplayFast.packedGroup 6 0x17c457941278186015c008822503a6318c07a813505ea03d422c8e21142e1ecc3dc847710ae234420281272ba90bd622c82f4844b030c02b801103a60892140caf508c20bd2112c281044a34ac0e58a74844b0a041128aef2a322bc2140c0f509461ddc14082f701ea128c3bb84591482072c53b428195de0a0457943038b6609a217bc4ab0ce90bd65788a4115f10b7612d96f0836f58d43aa869b10a606dc2fd8ab102d6161c37942c585823252159d541137d0a9e22c8d728507164467542438bde27aa0e7c5b9056e270203bc07100ed070ead2887319ed049e19196ce81175ee408640578386015c04581d317dd022e02b808b17d6015c00883a514f1022e008805714f2070c0458c63039d022e02b801114f2070c04581272f721c145f9412780ae2fc40088a7917de090c5f581271bfa2fca093c057002229e40938be52cca2fd4230808b0386128c3a983b52aaa16cc29585c907ce13d42e0424380ae2fbc5f881c3002229e41218bf312e2072c5bb424380ae2fbc04581c3002229e42518777039f398c5fa41c38022015c53c850917cd04fe261898680af004402b80c303a6221409a813f038611640e784af126e133a0e7cc3f1cc6311a0e1c13f151a12b44428135142e2a2a09fc885026a1d6409f81c30396073c3228459095e5f442678b7912522ffa0e1c885026a04fc3ac8c631862113c0e786451ba104fe6318a8715162a0c2228875118e207c09f4185ac0613ea09bc7551ffa20fa02bc0c303a600440618057151230f45da8459110a2a2425784c9099e061443a8e2b1885015e44280570386072c2578461026e0b740ef8257099e21cc43a91a90f625dfc5c44137895e11842678201026d070e230888500ae13240c281cb08c212bc26788750f6238acbbf8b86830b0aec251875326561ddc8c786c708de453c04d809917f60a8423c4057950e015c5458379027f072c5314057950e11842518057151a12b426788750f622a3406782731486363202bc3b50eee015c328892f1505049e23097d081870044a0d405787ce2a1a008c905024e004402b80e517cd015e02b80e50185015e0728057027e303c4ef822516f5015e60880572a32304a02bcc1108c2132402b8c1502de12b41218b7a80af128c6088461181e132417684c703862dec02b81c708de2c3429281850ada442a0e1c225181d04d62518a328187030c604401181ca04d4093890517ce004409fcd2b182504d60728127120a2f9c0e1813518163054256844510ea0c9c50b8c130582174cb3b8db8826b04d409f8c12826b305409a8c1108c2560c1ff413f982a12b450b413797122e144be8b78809704dc025412781ca0a0c26382ed027e24141538c570566049c62c83e716fe4b0a093c2b3024e34ac62d42b398ae0acc5c582c518b211841f397bd04d221d42d987b12f46060429f42c597160acc07d8c5b13e25b6c3a6968518a631246c382a5013a19ec42f80ce854f241409f82a70567030c62842a7827e241414184ab035e0a9a141c0e505050a9e50b8c5a850704fc482810118b90a0616c85f91b1909164839399286107a621483b8827f09140f44057899203d40e680570efa04fa13cc281045109a61f385f12615091622c84ab1abe133a121c201099d08fe43b80ce844f0274342878f10e50896657977e825704ac2d7893483e712946ad41f184b61a7446641e9920a07a408681f101ca040425197c50b6604d467585f107ce5f020f8c10d0956039422c84cf10e621d496487b1064e535c677977f176627542ee8651077e0c8cb2c41e9920a07a4080c2d9020107a607284ab142e33c20d7c74f1eda361c2ab82ed106225d42e986a6828f0aac0a341a989561eea0cdc4ab08b2371a09fcd871eda155c17686a50b9a28d40e384f102ea35745098435085e28b4a3a83be80af071c0c2813f05da595c1378056830b17746ae8037077d015e2ee89d5018e015a008c6950021060e22a83ec82e70f8cba3416f89461774441416d82e64d8a0a3c4ab07ce0e0209fc2ed0b1504d63b0811789464b3206fd69b2629037616b94e4815f0a04b5f405b859a19fa00ec013003a072c0e081cf03a6037402d8c7b18ee2e445f68b231b2a31f202dc01d01ca037400e805b03a6073c0e081cb00265b7c0578b8114de16445eb40af815e30e4575844d1a9902be40f88c52592037cb248117015e1e2c52c40df950a544c61d40dd803a037406f80e51531037e00980dd18f600740e98c7703822fb40e58b91103e23143f486c281bb0074072801d0396073c09a80df026a00740e781c10396004c61c8b81162a2a140f880dc826b0074072805a82231a2c2779314815f16e40b493ff015e1faa06fc01301be2f54b378aea81bf037c088411781fe359a088ca6f05ee359a06fd18b2dde1ef206ec0ff186e318c61597c704f65afa02dc01d03a607045738c3500e2016a05cc14f20b1016e00e81cb039e074cb8b805b06165b9c82d401d8026007467196f518a902be1598701118e1bfa00ed70d003a06ec09a401d80265c3463d801d18ee274c5c84031859a540a00ec013039a071400e803118aa31f4a0480af17d900c601881c5181a007467294d725925bb2018c013039a2e4c00e81c50062353461c80af8f6e2812018c01d002607345c981c5140a4ad440a401d80b607440188b23003a)))) (q (q (ReplayFast.packedGroup 6 0x454a2f85e1077d03ee0f58095001e03d413081bb002e045c17480c7040e07eca2f96972bce038c070c09101c103d60f58095037a07ac04a81bb001e005c08b81eb012a0ba407a80fb01c65984240812703ae087414b828903b9049e0f5809505d2003c00b80f501f6038c25380e5022e1bf4221811b8d66133a07dc0fb023602dc9d182188237045c17480ab02ee23e408d816f115606d46bc812b2939046e14b82892d5d03ee37e86f5085e03ec05b812681eb003c00b80f50dca06e207ac00f0cc607ac04a801705d2132408d966101ea110c49d86fb0d7a157c51240f5801e005c072811701e9046e0078017022e046c02c86fb0886039407a411b8122003c335801701ca045c2648161016e046c6f6893b01450586007801703061bec21a81608307003c328801701ca045c2348a252e46033cae787b116de2d3c43a8182843b06d40b788ab000e5ad410cd45b04350776baf953a83af153c6bc949d261e182437b83832579049e9d191ee802f003c0f580950992039400b8127034b131c0b9ce7f0362307a093c25b03be06ec3bc82c10946220c0de81a481eb5c8c755401783d6025400b8d5d0122003c89081bb01ca038622c80a3ae465b5a00bc1eb012a06ec072800f05d213243bc82c10946220c2eb81bd024e005c376859902de0a5c0d2401783d6025426480e50ef2128c4418017024e0ba400781bb037a03842d980e508b2028c07a80e3091a0ef4a848007068e05ca07ac0b71052542407a412783d602540de84c901ca1de425188830b920b040dd800f024e1bb44df81e30349049e26481eb012a0ba400781bb01ca1de42518883037a005c07085b30cd20e341c7933d114e39dc0da957108b2172c499818c81c3128c33482c10e0e1bbc375846d034a078c0f083fb01c2038c24683bd1cee1972070c0c701c259c41dc8388802f07ac04a81bd099203943bc84a31106175c2e48707001e0ba406384c52c6a59840b581270dde1bb4b4f85b308b2028c0b9843107720e7402e818d05f6005c40d418d967a5f0c5a14127899203943bc84a3110617242eb800f2c6a05ac21181eb012a0ba4b3084c5037a19a416081bb018e069414b816f0df210b4093416f8b0652742aa81b4824f16cc26487790e0e110c23486eb23220ee407a80a391fe028a07ac3e31389028e4e58cc6801f07ac04a81c5001d011e8a1841924a5003e08681eb012a06f41cf800f008e07ac04a80d50332028c20684c908de11646f8914f214640c47e288750086009403087b100e61e943ce977f00dd028e0078047081a07ac04a84c908de116485180f5015205dc09380a282570cac1df4127a4ee036c1a383cb24c503d60078047081a1164264846f01ca09bc90d400f821a1324023840d03d6025407281bd0efa1dec07a8d5d03ae131c16082e9018e049ca2f82a31b1205bc0d685d7034a003c137412789460a5c0f18d5b036a0e5c3038943087d03d638487070ee5011e07281eb012a07140868127008e03d40f58095031a13243be8459214649dc09a81dd00a204ac9a041dda4ee428c17480e32bce0f3c453929e831b049c07a84c908dd03d6264877d03d6025417480f52cc2595c0bb88f9031a06f413781b988b2486a0c6c1eb012a03d40dd84c9085a06f423a832b077e5a2c1c44047824e13243be8d5d1b0e0d34023816188b204d68519263079649da023c1eb012a1324093877d08de35746c3834d1eda1814174819901ea15cc1cf850d02ee23e4011832d08b2361c6ae842f01aa212485190312492011c03080730f4a4cbcb9393b6824f043409382c10992128c0b0877b11061c944d1846f0b92428c09a823282c3049c0f58095099211bc0b0816f8376357426384a305820ba4bbe83f90cda19941198c4b087e02dca1893a30abe06d414b81bd04de5a420b0cd5d031a06ec1609685098e0ba438c85d70b9205840dc86071f0e003c05b816e83730b04b4287190bae17240b08d5d031a06ec26382e9018e05ac2ca948502de319405b416f812251d41a98d010bfe2eda0b0cd5d031a131c17481611f0e0e320b0cd5d031a131c17480c702d605bc0f18160831b0144122416f837a58aca534161a746087410c818d02c20e32093c2c10e0e07ac04a84c901ea18d4251877b110605bc39285c904661164264877b024e428c09ad27702570f3c1e5929f0ab2498a093c2e901ea5984264877b2cae024426280c7084e10b423a83b90712153c093812b270a12b409a82651b3904d66739583191904ae1f38b9f17b9049e92d83bb213903ee27984ef0d79030e23686db139a39dc1c483bf2682001caa2409581f6015c54a80c30022015c07d810d012a04d422288750f62072cbf7812a812b2a540e997ef012a043422784450502049c439887525921ec4193961f2efe467c3c48a76824f2bbc5208af6812b5fbc20684c908de043422782bb024e095c04a8af115ea111443a8327044e06e40ee951114bd089e22288750f6204aebbf8a74812b0b8438482bb09461d4c04a955502560a8418d4127881a1324237810d089e12a405a812715ea2abc22283f3044d049e22784a30ea655548a785b3013a09a455540fb8186074c00880570186049c153810d15be03ec0e58a6c81f70bd407d8ae285eb0aec09a89a914822b943a98303231d049e0938057054f0b5c15342258bf2) (q (ReplayFast.packedGroup 6 0x5f24960431b8a12249c5fb4277921616242c6854d061e0c64074856506360cb413b84b923162114967881306d614ec4888c8c86d73b246744277a3161ef43d8827723164b3c40987bf1006328c66680991ac208a219ed18b0f7a1ec413bd65104ee033a196c33d065a1e3455a433d957e2d442fe432d865a2aec19ac2ad0e5d0cb62db83e10be21884715889e8637242c2c9858d0a9a0c64074831b14be294452d88ef14a90c6e25c831b165624445ac431b89722114598891116dd0c662358b5686232cdc4228a50861f1d5c187831082031284080431185d60512187c6932ab90c2e25883f3088e0cec20e42f7801a21441f742e1ac4a5ab2153c3e10c4d0a2e1e9954a8503579c3a34269896a462c1c9833b07ba01c41ec42038ba6579a100c73b073615ca0ebc5bb156906be0d781d71f960dc47dc41d786ee0dcc93e41af9f864a441ba9272815b02b414081af11f60da492141af86ea5dba0d4c4ef12c5066e26182e082df00346658cbf0502247a0a3c697193104366748bb10b763342080c7630a090256259951a80af16e42db8ba680231124203400f8bf2015a006c00f012a0404072800d095a080c008828b18ad004600684ad002206ec33a8203123a2e2a006c1010406003408680e518b90436101800d247a320a080c101040604340a38a9b123a2a420a3c203001a14240b7410d801a31742848a9e8203070400840978836094204ac1c50021022e4638efe80af17b46074003812e000a008c0570406004202bc00d0116025402b810d151902560808094821b12b408640958956022c04a800d153e04367f6888c8117022c1538057095e075c782408b854e015c006808b119e311a045c2a7001a015c2848f05182a1ec4045887525863102006c00f021a080c17b810d038a051c1018057001a0b2c0d4819b153906a6284800c8307029c21d400d840600341538a90828f06bc086c00f040604341008d2b190104360c18147040604342478201035231fa100d23d0307051c101800d18ae060c101800d18ae051c086848f037631645c583e704025ef20c1cc5b06f206ec5c541478406060c04a801104d2051c54d42698a12060e1018011001a025462b81831521089e71981c284073c143d8889683870b34101400d8382074c11382bd0ea60c2c0088057021a02540068d6d231e130c2d981c3152e31c4b378b8e8387113c13481c3152a31c2134c2691535070e22781c2861703941858227110a3684782875f001a1ebc25384c3259e392448b4227812a089c008805703a60c3c6318311063631c418c8a968637074c54a8445153621d4463881f06350c4654e8a9518e50c3e0e9830f03a60c441bc83190637072c532431198fe1c9c54d430f99020c6454e430b98c63c143d888750f5e4b3c6d081d32586246c56f4227adea36840e98f050f6221d41138c63258634f2113c1d301ca3c143d8887505624b0c5788d4f08c2089a183d09b20a2106484342a1a5e603fc13e82a0860b265496b80dc86070fcca9042fd920e361a17bc1c5002106be08697b9035e506a119c4c71eda307c3be4225844a08cc54342f5950e2a2c77f8a8085d3270c60a82d1192505be0b78c5685c31cec21d42bb864e116a070c02701c10a8615a8918851312e430541378a9a04da140c44306d50996029897e84c31164b5441dd859a077204ac1eb0129019e14b806684af120436b40f3829203ca122c56d159508ce1128a42844f12bc71e421d864a330a10cc5bf05f908464818d5884070b2c54541fb8b7234ca0eec2db05ae30520ebc7af0f625e440dcd2cf259221720d6d18b181d063668785911835060e18c805682df398c62e4147828e015a0b0d14924ea104492c41398bda188a09ac62f269504b62f6890e8143336c0508c9082572f244b48bcc824f326c5e2411bad4639fa08bc9bd05f104562a9859a82133e64b60917881f7286466940f58276278a05bc397137d003e00784c9016e03aa070c03f02964b6409640c385d610fc0d69484816f07ac0e0809480e713bc27887f0801f04340f58095038a003a02cc35d24b9005e24194fe801f003c0f5809505d2132400b811700e6585423995051eda361c303843f120e19acbef81bb1aba02dc9d195fb00b2030c37e8115063e24ec09a407383d602540de81eb012a1324063800f002e01cc07281df04b604e414d89a1061e045c9a080e101ea03ec0f58095018e003c00b8073061e077c4d0825b053604e49a0811701ca038408497e71c01042600784c903d60254063801700e60c3c0ef89a104b60a6c09c9341022e039407080f50b12287c87840f59cd6049c51280f5035611b41088da881f711b42cc866b1b5103d673b838881c31324255893b0235028e372821a80e7003c07a8263002e045c06a81eb012a066407d80a30de2045422c92a1214646748188fc50a3e00ac030803b00e61e9407093551bd20422070d4790362498c1ea929e814707ac04a84c9001e03d413081bb04c6005c08b82e901c20454095893b014504ae18f9479024d028e05184ab0122133c071887f2bce20742d982fb031904560dd8e77022a38541df40e1801e09840f580950376005c08b82e901c25982093c31f0362049c7a08faf07aa3f52093c12724ce42a41ea92ae824f0544834918907aa46b208ac1bb05d2031c0fb82031cee) (ReplayFast.packedGroup 6 0x27dc33d80132e4611fc1f1c42728961002100c2010041034635586a500260f8c1fe838701a10ff61fe84a481a3004c23f840109ee034440a447f8e2201b42248e4108f1034646387b12e463bbc213831501a257544e7846312590ff6b9186d287c709241df4353894e128c768844682df03944fb89e10bf615cc301889b0e760bb426280e3085e0d3433d809101ca004c0b785270a6a03cc0b281cd07f20fc41fe84c92f364c7c0c0917882df180c07281d108fe0c04279838706a605bc1f1848506361324155862a89ef109c2088ed1085113d68c583d889e718b41df44cfa3160f5a218c369099d03d617186b101e90c2e218830b01ce2a6a278c4b501365f2a185c30b01d210c2006c00d2b59139e00696de803b003400e4013801a004a267c00d0af9132e00695f089930034a4344c7801a4cda258c00d170112be0068a84895b003461c44ab801a3512254c00d1a91129e0068d24894b003469143ef801a0fba251c00d194112160068c9688fb00346454479801a32d223bc00d178d11d60068cfe88df003469a446d801a34e2230c00d158d116e0068ad288b3003455c4455801a2b9a227c00d135911260068ce2888f00346654445801a32fa21fc00d19bd10f60068ce0886700345c84431801a31da214c00d1735109e0068bd4884300345374419801a2f02208c00d1755101e0068bd0880300345e943ff801a2c521fec00d16050fe60068b3a87e300345b443ed801a2daa1f5c00d16a90f9e0068b6487c700345a443db801a30821ecc00d18690f5e0068c0c87a7003469043bd801a32ca1ddc00d1a850ed60068aea8767003468543a5801a33921d0c00d1a8d0e4e0068d4c8717003461d4381801a2f5a1bcc00d1a0d0dae0068d0c865b0034684431b801a306218ac00d17710c2e2848c5684d3167c3c141bfa5620e22086c75b1ff902860068ce3063602840868cc5037e1e9c06288e4837f0374678838b19d212ec05092c90376464c60940a1801a04346628ce30352028466d846719da0e2c674856b01ba33c45d880e7157e12eca5d977f19221ebc3d992c90f561e1c8c980c5037e0c5460940dd801a338c0d484df001a338c0738abf0352028466d84431ffa324425c82d317d102860068ce30636037464882d3081a028425a81a9021a33146c987bf26460cec18540dd821a331419d800d19c612d40d480dd0a9a33c404d895506150376006809b04d233a425a81a919c60cb467889a50616304c43287c501b90cb667681a908862554196430b88860fcc20e42698352026c206810d198a0cec1f282691052087c2ac8381228d09a6006810d198a0f940d4839319c506a60868cc50352336c19d836b157e09a467483e50742026c9298829228509a6006836b157e338c1348cd1131633c416d81a919b604346628d9301361efc991830a84d30dac55f81a919b60434662826906f10e860868cc5088611440d48cda8727137c92d4381801a338c2f88c1309be0e820d4c10d198a06a422e838119a20c9480b806d176204346628cd1064a11747cf805d11c90e060068ce30352039c55f84bd021a127c1de8391092612e41c0800707261ebc96784cd23164e746788c1319220e74357934d086d0e4e0868cc52efe2ec40e681bb19d2304c1f285f105110e060068ce30352127c1de83970732124c25e84e1077e0434662845d01ce2afc1c9977f176207342ed8ce907020f9421d93a322010e4e3d787b30f56003467184bd1cbe33c40c189311921060e35781828703003467180e7157e15cc6788381072506a6006810d198a338c25e845d01ce2afc1d296b5006e4f4c01983f7035251d21d2c10d198a440482383e500e20de467443a1801a338c2f585ed140e33c2182c4b906090e7635595fe872733a467887750bda1a8caf680991921043608683a1001a338c1c98465093e039c55f839d0132324425e84e1071633a41d28cf10eea1644a8986a31826235c70f87b11e0a316a1d2c00d19c60e4c232849f01ce2afc1ce8099192212f4270838b0e1225cc51786af05ce33b40cd843d2afa117c1f88497067e26d462d83c1077a077c0b893ee873b0034671839308ca127c0738abf07160e7467443a1801a338c1c98465021a127c0738abf071633a4048839d823a33c44b98ced08be12e41ce439ba20242f405e8f4e821b00346718cd101ce2afc1c58ce9021a21140dd8c1287270034671839319b60dac55f84b501360e6c1f9846b19da110c1d0896d1922380cb5e867b04e654acb5580ce872700341b58abf19c60e6c2358ced0726336a1d0c00d09be338a1cdc00d19c60e6c18d439d874219f21cdc00d19c6336c04d839b0716112c1ce88fd19da5af41d0c2732dad0e760068cdb0896026c6748ce3093e1374668839d07c2450a1cec44b096a035405a89391c064e8c33d91011bc617dc1d08d40873733c41b58abf01360e2c08e8ce8821b33446748bb12e46043403687e507650e4eb328cf0862b316c18a8b4085170a2caee438b801a0dac55f8ce3071633c44d28c1323161ef43d880cf039a5c8a1c5c36b157e0e062c88379838a304a1b5c00d01ce338a196c09b08410c6e0738abe863312843b184e0861f1c2c386816a84ef039c18c854d0b120c3c485858d01d209dc18d8a7b15162a1c5408a7d05921fba18dc31b1826300c5a880990972))) (q (ReplayFast.packedGroup 6 0x51bcadf80c9101a003429c854f0ab2019c3eb838d05020de2033d1b51f1a41e48079209240e2e648fc804509960094287836325ce0fe41ff88ef07d5003613f81cb0376071c0e6800d1aba004ca37880d003a1c24adf82bf0c1a05c42d68067015607ca064c39f038e072c00e8013039a007c3be81bb04fe1cf40f8873f2d8e1cec38482bf02fe0324345860d02e216840ba9417032e46d47c69079201e483c90481ff01de0184012854b241a01bc28b86410f4221aa064c01f04fe1cfc39e81cd037651040e580130efa1c2400e82bf0a9e1564064818b054607841c58379082e0ee40758d5d23220a061af82812e8d0e2e1c6838908d20fec1dc4379802607ec27c40c98a9e071c0e5801d0026073400f877d037609fc39e81f10e7e5b1c06483db236a481c7c6814f01a20fe2064c5590a9e071c0e5801d002607343be81bb04fe1cf40f8873f2d8e05fc01c83790192481c8fc8dc51f190de61df85590a9e071c0e5801d002607343be81bb04fe1cf40f8946f0fae1b8c1c6976d28e90a061bb836124a907ee1fe8378803f09fc00e82bf039a06ec00f81fb1daa0e2c1e681df05ce370caf2818b1c720a021e6cfbb2052009484e806102fe0e7c03787a10f9e3b5400e81eb038e06eca7b921107b600e43988102871707ec76a81bb039a51bc13f801d057e004c0e381cb001a203417694332bca505c90841fb879a3d047f38dcd03760734a37827f003a071c0e5817f071607ec83483db20fd07ee849835d03f600940f583e72b8652fa1f3c14b02a241dc85494f70c8a4ff21edc01d0396344c17680ea879b0f2c0e5827f071603ac75c827f0e1200740e681bb1b0e0bb4348855702e2505c901438b85fa03aa00fc27f0396007a13fc1cb01d6072c00981cd0376183c2738779216213141c583d7079609fc935438b839606ec0e68013098a183c273877921620f2c935827f095a0f64b4e838a84ff072c0dd81c7039a004c262860f09ce1de485883cd1faa3c4481d801d292247a4091814b029e46b4289819103121f54959827f077e0eac25143cd87f20ffc1f883e707da0f3420f400d8026111c0068013076a129c23d400d801a0ab41798813102a4b3c46383db089e12ba1edc4f51dfe03e41ed4447888e0fe2227c45511de116a223c43f089e11241eb844708b1182e221846b08ce0134078805d013652bc6c946078672037455d8605940206b219cc3390bf901de03b8abc8c072c5c2fc8b708bf709dcb6288868beb51bc2efd3fd04ee51f22e8cb4b07fa2cd45878b4f01f2294a29fc3390a7d172e0a68f748a0b14140078cea8abf2c5c2af8b6e8b93294458685911685171e1378dc304e117060a891fc8a570a14afa44178a5627146c284168b6b2b5c2848cce8b5f24cc59b45378a6e2d322d3cb3f0b3f5464050408b8556022c52f95b316c5022e155808b0f1a292a045cda32b6620540458b5e8b2b0b5c278458b87064e1a2c4c54301322b422c3c2cd149515f616697e2848f091c132457799ba090c55b455f81f24d9c3db8af28a77369429d453f96de5cec5b6421d99ce08741f492388a6f294c5a78c5f2e7514ae4e2852b06d20d447d5452b9f420d74919407793762cfc6738c1100ee333a292c797232e2242289c4e70c1e4aba283d2b3255e1874945444780ee111a282c00f0be23052069c0d319dd0c166608cbb180e0c1455944fb90aa12b227cc461088a0ecc07c831a8993330465d89991566301c03b8b34894f129c42284ac898b1de4273860f25150f4e1e984c501d23332262c4c50d1e34b2263ce73061513162628ad507a6131c69484c90d72215461144c7898a2b5416684c92e76131c7fe8ca30556212a264cd1905561314ad98ad4898b039c1e944a5843e53642ac888688ff534c32b93c088f7004c2554433894219e2186c4a10cdd044e089843f09561d941dd41138226339c3b18ce882271dc43b58d4e818f0e042198e730821012e12c81df05ca031c15f830d2bca044c331826d0096142a22bc2630df510be1f296bb260e4afa1fec0e7085e0c6c1fe81bb06290ff61fe801313a60eca217c01307660cd41fec0e508890f8e22e8b4c86a715b443442d3823611dc70384008237046c169831d2a522f34155835301ce29d21a9c31d2a5212cc22b8b87059e588c5d081df04b60b8c8d494c2863b004c21342d3ad3a046e08d835314e1046e5e4811b134e2eb208dc4070ee20c7418583e305b60b4c16b8bdd173a046c5c143e3880e0c74185952917b613c45e4435381ce101a18ec2b106a6110c233831d17910d4e78287af259e0d4c5e4973306aa2e742a68bdc86a72264b7a8bda84c32ef41aa8bb681af0264283847b01ad082e0e0820a84935934a89422d856a54c40c3420b839612c410581d307b216e400984ac8417004c50584ac840313bcb4441fb807601048494127824e08042dd81fa84032fe469641db9b6a29ac2dc8ad882df38ec56a4167871a52e2094c1671011038e10593a081a313242fe40a5a0fe01ae90183cb242101a638a81cd01ca27dc17684c501c602ac052816f1eda10bc1a6809101a20ff40348261021e0744137920480d3004cb91867b07c608041a984a70946111c40989912b260b243ff979b263e08b40e2806900d616d425286530caa076c09483da84031aac352824906520cac10043fd81ca) (q (ReplayFast.packedGroup 6 0xf3c8ee40ef879e023e81991a1029601d2030c1cb0376071c0e6800d01ce010400280ed073e05fc0858061011e04147d98f271c260f3c28d8fc91aaa3f1a047c12f011e04cc077408f811e3eca030c00d039606ec0e381cd01ce0104002812f00c20344082808fa7fa3e9c1ea8fb680c3072c0dd81c7039a00340738041000a03b4085812f073e05fc0ce80ef1b023c9c7c08d7f1ef20184015804504e209bc0378221011e1e6c7e488810a8e09e20cec1cb0376071c0e6800d01ce0104002812f020a04ce9fe819c825f176c1e64105839a071c082410b838e073401c8f7103b204162a987d50b2e176c1df40ed893e0e7c0bf8565005a02047bc8dbf01a209c413781eb01da358c0ec83cf1eea51bc047c1df0c1e51042ac82e70a1502061cf8081007207641e78f75010f51bca208d550ab220ec1e040818a2a384c78f8081020a07ac0448f1a8103150402287c7110204bc038893314a100b61a7839f02fe00ec01680810a2a13aa040c34f073e05fc01c867100ea3fe4194832b01020f2c7fd408182fe0e7c03a8d99093e0f3c7f5900100fa168ca208559136e05aa03ac03b00c200946d594be805b15940688151029e3fdc030802500de1e7442683cb07de02041e7861d00ea4592002c39f02fe167404781a10472021c0f88f791ede09c413781eb044202e4002802d02a2053c7fb8061004a01bc3cf8825275602f48ad90c7006e4472016c0ed1eca3c74030810b00de008c0168f691e8a51d4b5a945c82171504022879b0f3a2204426813307de01c412240ed829a3c7c030802b27524efa002c0051e4e3dc4030802b00de1e843e7810b079e146c7e480759aaa0bfa002c005079e43448d096b51045001601d80ed0296009c805806100de1e6c3d080050f9e01d429091c327a6437205cc0b91e7641cc0a59062817302e4797814d1e5902e60a880b8810f08e42ce808704fe3ce41ba909e84ff0dcc1b88f3a810f08e42ce81231ef209c413781eb0442021a13cc19f026508e62ce839f02fe00e406881f1015a078411c85151c263c941bb902284730e7c0bf90251c26143428d851f28ea49e493e80070bba5cfc9a641e19e6e425c1bb90948343023c2ce817f09be1e5cc048d6d063e07c40b883e5007206840ca8f3683430f9493f855d0ad601c458c4195a0de425c828909b0a2a06520b8c53f1679048e1f281099fa2296a047c59d073e05fc04784df063e07c408481f3034209e2084c27f06c60d7493f408f8b3a023c08481f104fe0164140410981a20424091817102960f2c83941718796418a091c151029e048a084c1d901de05341e58f2e811f167408480d1010227d40ec40818102471c0a59184810305440a7915c8083003424f839f01ce07340e381bb039605fca48838b0082020425f83eb2e8a137c047859d021245ac2e08f8a821316740b8408f87b60e32040c49f0716524404083db071a137c8c4926724b649ac084861b0c05020624f838b29220e7c0bf859d0102137c04781f304f207c40d0c37524cd02062ce9491073e05fc040817183e609e402c81f081031674a4881a1010205c402c8151009a49920b8c1711e6904267d7815124cd01060dd81cd001a127c1c580e7038e072c020835f021212fc2ce81e12e8a41ec1e5803902a2481a0f0c23903c2238211cc3cb07923cfa084c1cb0376071c0e6800d01ce01041af808f0b3a524430781a1021208e41adc0c906b63ef211cc60f009a0f2c79f41a18c1e2384140804c82131674a48808107960682047c59d2922127c26a84df08e200bc0848271011e09bc11a87a304720afc2208493092e4e9c1e0435fa9220f6c1c684df07ce0d7c1e5803902a249fa1afd0a902a241a2020d49102fe0d7c1ed838d0082137c1f343eb90da36da1f3cfbb07963d021edd63711260f36194940480830d3c24f839f00820e2c51d92e500710e2e6e9855b0c1a16b41e0404180820de41e583c920c6429c2e18dd30a3642921bcd41d204a425c02f80611b550d7ea48839f02fe16740f8827f06ba0d8c14084df24fd09fe184827f07963eca184cf3706b63cea13fc35b00720c2479242799f563c8c79a83091ed507ce01c9255210e0c2480e41f194a62cd442a8b0e83c30f5479b41af9e7e0f2479a41a182a2429c1e4908a833b0f2c0b8417589be3f320b8c3cf1f590206a4881d92922167404084df20d20f2c8c44081810205c41e59061017a41320b8d491230602f488f4081a9221e8c040907a82470f2c82c40ef9e760f2c7d540d180724734b8c8f7c810f3dbc0648087015a0e7c0bf837306e23c9c79d8f8100c200ac022806f0f361e8444087cf0216138c28d851f02660bfc0d7819f1aaa52d488940c9850201641b883591f5501661ba837300b102ae2db8a0a80cf0ab429d401f8efa39fc3bc400d802607340dd81cb04fe00342f5801f0efa032405580668193004c6ae819d2c5e50c450d834d071a0de4140894506e6043a055c1cb2871019e25785f108a9003613f8013039a072c0068067241658bc07540678396003413f81cd01d6004c6ae962f28620d3483e83cb240100360e58013039a007c3be827f038e06ec39e800d01d600740f88d5d0122004c068844907ae0fe423e82b9127e048c16887e90ffe09e40d0400d838e072c00e8013039a007c3be81bb04fe1cf40f8873f2d8e) (ReplayFast.packedGroup 6 0x14aa037c06f0abe2cf2037c60f00de0f3c03a83cb06ea3eb47ba9491029a03da037c60f01a22384a48822505020774305402d873e00b4037856f011e01747d9408f8ade183c1a78075044a18640ee805d1f8e182c0568d711ea501d68d08fc902960d7407b949124c901be30780ef0b92040c2b481230072384c813402d869e127c1cf84bf0eae15344b98db708ce1494016812303e60f5419d83d116260a2452b402d8eae0c7a015c02700020034002895d01ce07340e381bb039600ac2e8802d007e12fc3ab854d1b6e0c7a01fc03f00e22b34559969d159d00fe6038dbb183900b660d8071159100ae4ae849f073e05fc47e846b0c1e0e34a48802b00de020403a802d007d020619c850480df0344307839f02fe01bc1e780759f92023c8ee406f805a186c01fc5cb1f0900ae307849f073e05fc2e4855f01de00ac016808080573f2403a9032804f0004006800512ba07340e381bb039600ac1a780268057024c2b280e712a600ac0378887007e03b42e4855f0207040c525842f14c1040e077812300e2243c58d40ef844a01c42f68b1a81db03bc07640618b32572403040ef879e229437686f12fb903b607680391eea0d748c340ed81da3eb47db83591f821bc47ca40ed829647241ae91d0807f00fc2e840938bea183a01fc887009a00fa037c5551d421664030c527077d00fe01f8041029647241e591d0808301847d6403f80de461a013c00d000a127c07381cd038e06ec0e5817f04ee11ac097860f1ade26fc01f809301120104191838729223d24864802721ad0106002800d0376073413b860f1ade26fc0e581c7093e11ac097803f0126022400080410dc2138424680ec808300142c1800d0376073413b860f1ade26fc0e581c7093e11ac097803f0126022418780e702fe010426b80ef052e0a640f2864d28d2040c14383b9032d040e86c8f4b004e432a077c005039606ec00680e704ee11ac0978583061e07343078d6f038e127c4df803f00821b5404980890002193c24980ed8ffa1f5487183cb21c9024e15f81e30cc6085a037c3cb007101861e58fb68083127c27086f70922579c2f9826d0316064cbc9403f8dce1bb476f84e1091655040a3826680030034002849f01ce07340e381bb039605fc000803f29221f542a9802b077e1ff42e6834f04ee11ac249848d09c21bb436a86e12a8202247989041004e410a01fc1cb0376071c0e6800d000a00040bf8061077e176c03183bf28e2039c020846b1d4200fc79b8f351e7e3ccc1a8804c80830efca3880e7070e3a84037803f808200fa037cf371e7e3ccc79c8365009901860dd81c7039a003400280010a4e018c3078061035e3cda030c1bb039a071c00680050396039c000852700c6183c6b7895d02da127c0bf806100de11ac2c1832b137e18fc04986970daa108ca3482ef016a138402a95e70042062c0c996fe8127183c35f803f28d256f41109477012642448479089209e104c07840938c1e024c857851920a9024e07883c9060d00fe3078107004e042c01c4027804e052c049803f0f261e442e4935511024ebc08184e30a3e0ac410888b280df183c2e88599009a15544fe40638bbe17ea030c061210e0dcc844858b212501861ae8361212a162c84e4041869e0e7c1df8ea100820d741ab9082808341748369087141a4202015c7d51d4e0efa000c39f02fe00ac01c8f371fbe425c01381510a2a2d149d780010f9e094c02f834f03c20d8c23381f310525364a4881948057127c1cf817f005652441c58041035e018c03083c9214d0186030815125c9018651d806080c7422c82e8fdd02a203ba020c04106ea0d74845404186123cd2015c02b04fe010479c84df1e8101061ba909f09be42a2015c0b9073e05fc030802b1e5e41cc0778fda805702e435f817f008200aa030c6bf20c60bdc30d906720d21d5c307404182fe009c049879326aa21c4076402b9e5a3c644758f3a800b0e7c00680e7039a071c0dd81cb02fe0104002812f00c2018c7978f2d1e3200ac03780b91e7614544388541168a1f1c0008881116608841378f3080df3cdc0e3810527fa06ba031c061039606ec0e381cd001a039c0208005069e05fc0318039283a41bc0a580930f264d54081887103d6425c20a808921c9018e030800d039606ec0e381cd01ce0104002812f069e0e7c0bf8063020a165c9fe85390aa201bc085814b020f39c4836406f80de041c085c8d520b9041e012834f073e05fc6588107210a423c85783830fa24282083c3c9020e41b4846803f012617743c8817111024ada037cfdd07923f92031c0b901da018c7ed8fd90126009c3e44063804a03bc82c803f0a8252fc3c987910f2a1e74440884f00de0f1445983ef00c617c44b582d10bfa2942077c0250a2a21c45a287cf0002531a076d0731fc6418c04980250f264d5408181eb01124122030c00d039606ec0e381cd01ce0104002812f069e0e7c0bf80ed00c203bc0858133071a137c18f80750796407a099d3fd07960674013813300ea401ca549020833b0f3c8c3413382960f3c8e4410b807600e4a0e810b0b2e4ff4099814b238a0f548e8413380be1e4c9aa93af0206147c0f584152afe4832077c0610076072c0dd81c7039a00340738041000a03b41a7839f02fe0414077810b81a20de2077c49f010e05fc1a7839f01de))))) (q (q (q (ReplayFast.packedGroup 6 0x117c03585d907c2019a035cab50486334a033c03924da3ec4b1b814b2395018e328871900aa15b40318ab519a6117ca66954c80c7117c48f86cd064625e445b4055957a034c667404186220b0c25087250ca201540208abd19b20b5c36e404186220b0c0e485b30bb2062c25087250ada018c033963727fa165c9f1957f0aa6224428286b5041a01ac0208f3e80d743540a590de80cf15b416181c90b6602ec03384d500d608c42e3822e80d7183c282955080cf12845ab84e1071a168c282949123ba46840a58fc880c71674238894116ae02b466385772cca2aca02ac2c309421c9425e84e108ca16744a08055199e32ec2b6805d00c63e441068f5280ab167402a8cc30ade087202ac59d0ada01544228ab280c7022413890e880ab01741f48fb2805b003407381bb005a17f41638839081500b64eb81bb001a039c01640358c3e0eac312402b8596161a013c027058600040e683d3001a039c0e381bb039600d459e8abb181e00ac3a8828280571284392865105ae1b7466b84bd09c2119c232802b19ce0aec6604035839a003407381bb0671009e0e6800d01ce06ec0e5802706722aea013c1cb004e02840e681bb0c09009e0e681cb037600340738855150e14246074005801a072c0dd81cd01ce00040c8818f000a0ce40738abb004e072430280a080571ea43de973119ae11940628cc0804f0f4c0738abb09be06b43de8e2b02264ac422f891e800b063c0c88001001a039c0e381bb0396001426f802700561e3455a8b37006a02840268cd30eae0d4c667404d943a553201acb3701fa1d8c47b8b57199e038ca498cd30ada00d2015c02b1811009e00680050002039c0e681bb004e013402987510a124b7c17a4053881617f2026c027001a00140c7819101ce07340e381bb039629f4586804d182a014c050876311ee30440718533292615b401f93fd01e1014e2db82b91219013600681cb000a1d4405580dc804f003400284df031e064407381cd038e06ec0e5878d004e02ac050402791ee2d5c0719493108a009a01fd21d240e0eac8084035aa9a17bc46c95ed0fb6439c05e8152804f2b042f7860f21d9001600680e703760014013878d0bfa0b34164840b0a9a29ea015c7130bf9009e002800d01ce063c0e58191039200040e381bb0142009c01a846708d600fc02e804d156a00ac604404d8b6e0fa47da403f980e2acc16b80f6806b072c0dd81c7039a00340738001031e06440e4800501424ac401a85b7007e02b41c784c8807f14a403180930a0a4a0481a83a9249900d655a833d181100ae16b84f11991009e59b8a51108a2c32002c00d01ce063c0e58191039200040e381bb000a009c0158b37015606a2015c2fb102a00ac016c1c30bf900ae4638eff0b5d009e015856d03960034073818f03220724013402b800a0034073818f039606440e481890002071c0dd92b1005606a40558cce800b0034073818f039606440e48189000207340e381bb256200142b28027005601dc050402b8b6a00ac70d4027926621a40504005838e06ec0068001000a06fca4881cb039a039c0c781910392119401392b103122894138802d0ada16d46cf8d13058e00ac0508cd909e22af2015c2fb1026205496488c7005500b61049114805716d46cf8eff0b8e310c57a954d1aa5009e2d3808b0b5d001600680012562039c0c781cb032207240e681c70376167400285a71c1614da002c4710b3a382c0028a2520fe291401f400584e20824002856d222900162da8cc31a22019c56540018056009c006849f000206441e0849b0926071c1df94552bce063c0c4805302da039c0e681bb039600d42708075000a36bc68981f70b8e09bc307823b068a020c9b0805506fa0134283802c800b35b40c883c1072e01ac1c58e39144a43c40029493245901ae6b680ed02e2289483f949100d500d6015800d093e00040c883c1072e126c1df8535038e51540c4816d01ce07340dd81cb09be03e41638103006a023c077873f0c0e03b69f980ed2446187490f40ef8eea0bbc13680ee811f023c4a78774811f1d5c2e34035839606ec0e381cd001a039c0008191077e127c1e083970056137c0b6945501f20b1c08180350426023c39f90ed0c0e03b69f980ed0c364872082c0b5158a42da047d455042600d429a860f0eea52e4331808f02d5040ea2a819113aa2d5c2a480350426355c307808fad3e023a07cc397093614d40c78189048e52140b581670686355a07bc4f1197903c628290ec81df1dd4177825b0df103b630c93f280eb11aca5c402b801a127c000819107820e5c24d8493077e14d40e394552bce039c0e681bb0396024c3ea802b0b2e16742a8838328d601d44ea8b57006a07fc1098265058e023e87682250a0a03c4b028d9280eb003424f80010322579c1df81cd038e06ec07383c109260e5c015859d070613843ea85350b2e1544a358093093651540c481cb0eea370c2e380b50c0e01bc03a810f017a3e541e78f3080eb44c430c913280df44b47c680bd240900aea2a802b297100b60c68ac8805711ac4df84e103c6198c46140278002064443e83be800b2dcc52e8b3f01f22c62000c00d093e039c0e681c70376072c0bf800512ba0004013802b069e00b40378709097e1d5c2a689731b6e119c292841702123de46df86df110e0514a37944103d2) (ReplayFast.packedGroup 6 0x54e402081d3082e02fc15a82ab1749006604280968013038c0c285d500260744a9c80410942173c2e2826d0442019c3b086bf09c2122c04486bb049615fc00480070b0204f4baa8563015a20a4021400981c6173c2e2826d0ec2004c25084e109161aec125857f0de61c7c03381c50df6061404484910baa0744a9c804101e2088438386bf003202cc11a8009068902ce2b18347069e010e021910b1ea602f486040438166010c82380bd1e55010e02180d31e8a3d1c0a685150261034e05e81551ede3fcc93490da81673d0c85a8fe9218a1d1481f400980261d8407184a109c2122c35d824b0afe07142e785c504da1bec0c280890ba601040e980f10baa0a440be825500121584baa838d082e0394069903f21760f2c85e4019847608dc05982a3003205f203fd49104a20934028807f016503c6073801281c7019c3b081c50026020c24a93310c7a1b9c071406780ce004a071c6e50d9e0a1c142858e81a72b1412f80d701e2026c3de939f1979019e31680e3092a18c4069804113920e3c03382de81c71d8425084950cce18c406984e1008254a435f919704060cbc0e8808900b2038a069c0d30c521b9424a40bf88d6110ca7595290c2a039c07280cf0f5e1ecc96787ab01e242ec86090b31e0202fa078c0d7158a1d0c04d82611b9e32f206bca5315262acc1508a6881a7034c316849481a7074435f87612a52010423586670cc2034c36886e901e212843169331050a051473694eb01ce11ac8cb841702320a1414386e90da21944235844328464b6c49c815b010a3de406b8a4d16162bf42268b2481af271c5968b1314ae035c59c40f1894218b49988285050e1944a7580f11cd20cbc1e085ad044609347bc816516525c5458f40f18c5a465c279808903a2038e73694eb0c2a046407380e301ca03c47f883a71fdd03c61d683ab21e9039665d8ac3134e33ca071d0ff2222434c88290f91e0223d478d40dd96b62c44580844d14a9034e333828c819b33045d2837b19750326a5c97a4818f274c0008a68818b0314642848501ce142455140c581d21212054cc85198652ec55940959986546466240758ece3792034c2ad056e1042025c01308f201d4224804b076a007c04a806908da027415580a907261a3416481d1038a0fc431584ac81530aac23c846d013a0b246c395eb0cf612b431581d107e101a602583b500ea007c03481c5072612dc22482ab080612b204ac07500960ed400f8095072601a400f8075012a0e4c3aa84a908f2112423682ab1ab2205c3d59702812b12dc22482ab2d1a17e40e284ac80eb012c00980e50769012e00f81d30096007c00980a108f202540e882c900260fc4054846d1b261efc967880310260264164801300ea0bcc2568275045102a60098a1509f50256009847901420e4c25d880e8097004c23c804b014213ec40582a903760c72025c01f0eba1da43b7839308f252ec254401f818a007c1de8983087d007e00e80cd018a10fc0ef801f018e0eecb07846f00960f6404a82cf034a0e8204ac0c5018e0eec0ef801f2c1e11bc02583d9019206940ef801f2c1e11bc172843f00260e843bc84b30e6e546c33d9369267a389483f404b818a10fc064804b0cf61a7404a83a08097031421f82cb03320b9423d8013003e18049b480a9009656f4ad195070ab619441198e668097007c17293690242031421f82cb0026000420388ed02d21fa40d185eb0466012a064ca1d08f5012e00980c50ef20e840cc843f09ce183c1d78f110096101a063c0130191007e062843f003e0e8406383bb04b6131a063c0c5003e033421f80c707410336062943908a9007e00f843f018b004c062401f88f60ab400f84550a3a0334185898908f5033600f845508f60ab400982f11aea1df4ad98ffd08dd007e6ae801305e2090411e8d87003e5c3418540c9aa3212aa063ce072cae11ba062c0e508aa07042558e2b0f7a13d202cc281019201641ad8fa8815716242a18c9e81275fa4717408f861e0f0a045c4010b720eea041c4a1002501de4d881e7016501d650a846d2b660aa40dd842680d71db42c683850df64cb4bcf40678b1a15641c640638a8e527a02ac32f2b5e1442016d1fb225602f47c540278bae244a006c027001a274c0068001005a0cd4258402d804e00b407280130c2a015400083812d76237c40e84f70702595c16980c680ab009c02a802d0376260c21440559aba003401380012cae0ab4048802d0d5a11da016c00d13a6009e00680e500021044007c5b91415003600980e5000b24cc2244001805a072c00280a10572009c000800d01ce38843dc88d1001e072c0dd8001004e00b400280a1057238843dc88d10fb24e2c604400fa7162ad2002c02d004e000400680e7038e06ec0e5800529fa194402080551e0a1ebc00792cf161a2944b988b3880ab54a458e805517cd010625e804080ab54a40078f0518a254a442289fe8083119c18c400f8f5e1ecc96787ab10ae03148cf800f0632119c479400f897a134c55b400585860034250802d004e001400080e7039a071c0dd81cb008230246088b0d0ada003c0e487250b66194422f86cd116e22f43d8832711420334b2c83a90c4d003e6088b0d0ada039c53e8751182a077425d800f0e6e27ac48788d7075626ba020c2c30622010426f875100c623dc2d980550ada)) (q (ReplayFast.packedGroup 6 0x130c1ce410189fe004a07ec0832ef903e6a94801281d712cc49240db800e036a04cc75b1121006607584670eae130c27080eb0c96119c261869b0906127c4f6843700a2208c07587570d36119c13b86f30aea19dc2a6809918c60064a0882672f2e4c6a07bc365009503ae00e809981ee03ac3aa801f18c60262075c47301ee318c07540f789861a6c3ab854d08ce19dc07b825709c103de34d8c630eae119c35c81b713ba0a3c14280f104c6115c0af821481e300040ea40e588ba012a071c55110f5035e09382e101ab076c0b740d3a8c2133a066d3eb268203340b583970e5600840bd9362819b0fd435486472afa0e6405340c7930a009a062c0172bce0f0421d8397144d02fe66e80b3aa262ada056d0b721ce02f47a440ab815a0e3c02540a980961674056409d975e1dac5ef4099801a03aa03fc013001a0ed400081c100fe0c7204ac33b009501feb3784ac80ef0b043b395f280d7039c00681c5003d017602e804a80b30e3402c804a80cf0e2420b804a80ab0c94025c05500ee111403f8cc7009632f4035875708e62acc2a680c500ce249c662404b80aa01dc0338cc5057222bc025406b80aa01dc035404b80aa01dc025806b80ce0252025c05500ee1034222804b0155019e04e805500ee111403f8cc70ea2026462780a900ce01aa04cc05500ee0274222807f198e13fca9482eb05ce0bb403580c51566204465e843901320c12054c05500ee01fc663874113a203147fe8cbc813b015403b844500fe331c5ab807700aa110c222807f198e1d440548c4f13e61ecc42b80b307e632f42338ffd013a01aa059c05500ee02a4627844500fe331c3a88a29136a194403594fb2dca1024142829f028902a602a8077088a01fc66387511ada2e9416284ff19820bac1768c072cde2aca04ec741018901fe02a8077013a031416a80a9197a1a3403f85f7156502a602a8077088a02a4055c0e7156502a605580a900d502ae03b80550976027406280ab12223312055c07700aa010422240a981aa015403b809d0d7e02a204ec05500ee027404a807700aa11140558767198201fc55982db29d2164446b8c070f6206ecbbf8ba48157015403b807f156602ac6b68ba52efe1ebc96480b32a263302059c07f00ee01540598ab2815701dc02a844500fe2acc25080ab1bae2e94bbf87af01674b3caee81c500e2301a055c05500ee32ec660807700aa01fc559884506f6301c0dd8ba4813b01dc02a807f1566111404e8cc50ec654a44f987af259e5ab40488355197a1a8c2338018813b01dc02a807f15660b6c25d8445013a33043b684f1197a1a8c233801901225f2a04ec07700aa2acc50e951280ff015403b80e70889012e9d88355018a1534025407781d2074c0fd846100260ecc0e0831b1c5624f202ac5fd0596015403b82cd01ce29fa02ac07f059a06cc02a407f8d1e01fc417807680ff015403b84bf134a0bac03f8ac9018e2b343a884a109fe1d1c549867b09a22b0c247806b16ae110c4958ca50ca21f4c06240558d1e0154175807700fe027441c84ff14d2016c5c6409d813a00045dd409d80fe00042be8a68812f06ac97f407f81ce01de00983b3055a027423080772b6611d203bc09700ee0dac04e8461059a004c1d980ab027e007ca81807e81571184166973b00d5027604b807706d607ec0e2831b05965b5403580132e760eca04bc983018901fe000831480ef004c4d583b280d70cb403580e9198501ae0358509159501ae073832c80cf039c004806701d2330465d8ab3108a301a033d52900ce03a462740678ec6128478287af0f664b3c42b806729fa140416181012e1603a434c86511566331cb8a919f2d5a031465e80910d4204ec233854525fd019e0748009019901560008bbc809734140258cc706d6269c417404fac42033a025c0e906d5010e24197d8803312f44f340098e1e1854004804b29d654a40738041016a006407481d104ce23040278e6900fe42dc021870f0c2a0024025804100ce439485b90ed01560f741e78ac50b1a41ea027c0190e1e1854004804b118254a407481d104ce2d5c02080e7016a01ac04490e5216e04141ee80aa80331c3c30a8009009654a4250801908360af44fc40198e1e1854004804b08d6010407380b529d654a4250876100ee4cc4190872500aa1b940e981c503a254e403f804f1ef2383420b80e5158a006203fc70f0c2a002402595290111013e38786150096074407380b5009e02ac85b40778e1e1854004804b08d6110c02080e7016a53aca9480670ec20a9404480770c7a174cad7871f038a074437a95572a723de402780ab2dad01de38786150012012c37286370929013e00c80438086293c04e8a568087026c04c8b2c8033255c85e40098ec2038c2e785c504da004c25080f1001200642bf86e50de2092c39281e5050a0934127804f00ed006607180130ba6002423595af088606142ea81d12a7201040e980f10942173c2e2826d0b661d0c0e280190122025c20b804308360a94b6b4043a92201fc7bc82c70086295459b82ab2b662d4a021c0431492294470e8a4a812f004c0c28019008203c4004846b01c617540e88091038a110c2e981d30e86039406b81dd008719f427e84bb096a31d200cc1850112038c2ea8185002607440e285cf0b8a09b42508009003252442e9846b2b5e) (q (ReplayFast.packedGroup 6 0x143ab84bf01f200042f2849f121625cc0318111110e1d2436d828f050a032403340ff827a497a027c00100d606440078121009e0ae4ad9809b096a5f2c71082db0f6603fc42b83de830b1414307910c8243003c09082db01361fe2090c40d03220014007809b01ce04842a680b5011242dc4808b568243003c057809b00d600045d982b50d5903fe0358001000a2e2c62e82b50a9a3124457939c815f269c007404f81422e4cad9400f8322013c07c800f000201acb918908801f01ac0738abb0002299c07c800f0141013e0c8840d01ce01ac00280890896064c0ca8abb009e2b042a680b5108242fc48090b6809f01ac0738a9109822a84259800114ce0ad402785b3000a1d8c22589ff138e1ebc3da86510fc653ec142818514a2048407f80ae830b1c0c073806b0002299c0de825f14fa0b640b485ef0309065607381910002001415592c10f0a1ec440a970d14ca2a3c71b854d153d064e22580e70002064c96087b911a2065c33f8303032a09ec53a80ff2d7d065e1858a9d103e29920cac44b01ce19fc18182268327039c03580011576299c548917f0141013e00284a10ec612549988651054a013a0c8c19100d6039c4998abc82e301740b8816d1f6506464d3800100d62ebc15a809b0d59063e05d8eff17bd0636002849f2bce138208bc2ab022d062e071945927fa4bfa0c4cce7175e16ec66741878cb6314a0b9cba9175e2e545338aff03da2dea0b0d283254e04c494a41598b7e2bfa0a3c4bd28f236f47144137826e482209cca6703ae2aea08bd5d9022d04de7c9815b23e9039e0738004825b2ebc608806d025900a67949029207200a480d412d82d208b208acbc32a0634ba085c20d01f903de03580010142015c5d685b904320f4a034c0691f8d012e8af810b009649040a38fa4809703dc0258fba821749dc924815b1f8902a600284dd09b604b412d8259021602ac0548553022a18542cd8523268a04dc0958fc524ee49240149298826f03946f4412d800a137426d849f0902120c8af832f0a6a4604bb0805904b60964096831f291253c2096d10f0257057c1f1412984b625ba085c4810906042a08ac481090605642948115086d042e9f08436820b148c03340e982e23f3206cc4bd08ce5eaa023c161008e104c207913a81ab2cdc66880d3857200d2063d0231e4a04ec8124043808612f41dc95ae81770aac04b83d308321a3c5e289a501762df204bc949012d02ee49080e714d5025e45c810514d5024e0358093020a00045e28adb1a62334c61481bd16b600c49bd8d33102a03e499387f503de31b2049c00501ce01ac0008093012e2ad45358ad7018e02ec56c40c785b2540a05dc06b156a0aac00280410c922b4204bc5ef00d60004aa588dd0f8618445d381cf0142333c035800500820d54664409380d62b6c42a8cd2811f1674097805d1f2101fe1e980d522aa08b2035c0e9000901a67d983ab1e4d013673b87fc806b039402e8a3c804f057c097863b1f79007e2b686810e66114c13e86cb030e1f9c45f401d818e1aa4013401383820714000801312662eb2009c933000a00340e283d3038201ac0de80a1167a2aec15a82e3020233ac07c8ce72cca335c160807303be033c369845f01261ebc0488a3d0cf64b3c96480f500ba2614047846510ba3afa006c2e3038201ac0de81c500020034009801f01422cf455d82e3020233ac25d82db01f2339c160870703be3bbc3d792cf2592036471797b52a96024433d8cd70bd6007200fc001038a01ac0e082e3001a004c00f80350202373c57940359b9e2bc200fc001038a0704171800d0762004a00ec0f5012e0a7424d80bb0b6616c4085401397b62eb4080868f17b9003617181c100d606f4000800d014203e4080801315fe299c5d78bb30ada0f84096401385820b8c080870700265d2444f40138b7607040de801d00262d0a00ec5bb002b0f8409c4013817604a471a400d801a134415592c700020b8c08080f900d606f45848a7717c20b3417d856d2f36206445082a701f22f8417d8815064e16cc1d680fd0ca25962006c39f00d606f40e2800500020aac2688b0714ea0b3417c979b1026206496788a1002a2f8c25f817317be15b415380350bd628bcbca812a800b003400e80130009007600681d300fe007a006c9db0002003400f81d300d223440c594d3087a237c0e883f9082200740e2804d01a604dca6b83a481a71164069977e826f04dc0c4418b8002003400f81d3038a013416580692bbd013649983d6801b0004006818b009a282a045d423043501362dc842105ae18542789519009a11dc04580190701062e00680010416062c22c89d30841062e15c878100020ae410584112d0e207a0c4c755038a0c0438a889b05fa016403386df01e5061696487e92e22201a0c1c62d27dd05feb378c1082fb195c050405f869e017a0bdc34f0af5012e1b6804a82e315bc025416f86de012a0b6c3e50095059e1ee804a82bf118c025415b86d2012a0a6c3670095051e1b9804a827f1144025413d86ba012a09dc377009504ce1ba804a82630dc4025412f8ae2012a091c56b0095048615788f08233130c0c141138daa09a2031c019094900a60148430808b0114031410f980a0ba2041c0831aed042e04184ec80ef01dc0094109861a004a083c43300250416073800c8207) (ReplayFast.packedGroup 6 0x400d8a73160a06f442a8b848037006c01880e713062ab2018c2a91b4612e418b8813259e4e7459981bd1801006e00180e70002006c5b08ae1179606f418b8c2e803700c4002801b1ffa1d4407385bd00020134539950315e9013617d8813259e0004026918b1709013607385bd062e540c621401b81ce00040268a7300362bda026c001009a2e143088be0809b0bec40992cf0036462c6224031800206f4582803100362dd2018c001037a2c140738a5d000a3ff43a8803116e5011e002849f05ce1abc517838b26d100b615582f9102a231c01692f3022a0f4a016c18f17b1007e55b8ba919ae59bc605401180d62fdc0008b95191a039cb378aa0801f3f04938813302b604f4947924709d24982004cb4303a201ac0008aff038a2c34073844d14a1000e49980030136003c03580112d5a1f043f6800880230044001800f038a00140358001003e1d6c5ab80a1008e16545bd401f805a2eca008c003001e07140e880e700d600040028011009a2ecc00f8b7a809b00b43ad8047813612d415a823f2efe19ec3d78145259e259a016c09b03ba23a49d2401f80e21d6cb9887bf26461f043f682d70886026c25a840d07e617dc20e867b012a0264701846b0bd64ffc0b940118006026cb5687c10fda003c0358009803e004400480a100060b6c278401facca000a008c1c500d600046088baf02d20c4a001c0e700d6003c0e28a7d00222b0416c84b30e060004533816903a22944002844b07e6007c2fc82b52efe1ebc3d992c90fd2219c42b87390346069c1c88065078e0e541e884050a961a1c092804d0072000c023401f800201ac0738a67001e071453e816900222b0438184b308960fcc55a8a672ea220243d787b310ce215c1d1840480230014073806b0002299c225977f0f661eac42b801f0a9a2af4008804f0141007e42080c0801f007c007806b1266028415c847e803f003c073806b000224cc031801f15822ecc04d85fe803f001400f806b01ce003c4998063005a114c34080ad011629f416c88d301d60c8c1c887fc803f01ac073800f1266018c01680010146007c056d665001d028e5608bb319a616ec404827d2d79022e073806b037a29442b686cb116a4b24980401f9266039c035800114ce0ad40318ac1001e00b409c8ab500da007a031c063013612d400780e700d6001404581070202194416386dc81171d4435f840d0116256470182a50cf608fa045c26b0b49018e499800f009f039c035800114ce114c1f989b52efe2a443d9810710ae59da00fc4b301ce01ac000801f14cd011e1f980cf2d561072016cabb2cca33aa00fc7e1003e38c453e400f81460644002804708d6000402780f9005a1794007809b081a039c064893901960cc409b4047800a022c01680630322013c00780e700d6000405180f90bca07ac04d84b5081a01240238f5f1bf644c4861826304b60824106820503f203c489291530356066428f912901c2052c40797a8808f24e4065804700a24fdc05680ab284a4ac410d40ad86fe2182023c939008e01642938336814700b40318191009e03e4007840d000203dc093979502364b3c4098e36811700b42068191001e026c027813f01460164073808b12720ccc00080f90bca247c1e9840d0322039c027800f0136018c016813f0146022c065800101f2179490280ad024e1864af640ad81fe3efa051c8e30156154cbc791372286056c7ae408ba27a450c09e8f5c808f11ac1c3402d800a013c24f8063032203e4007809b01ce0004045846b014602bc194832b016a01642c98583061e00b40c683c1002e1b840718397056500b602c80f9013610342f0802d04b61bb42bc8047016e4502016c0ad00de00b4b5a807d1cb60ee426b80b78796415a05ac005000201ac0738191001e026c0278063011603e4057837f0652028c235849f081a036c05a818d0782126c1cb80b71cee06f41319499015a07f408f80ee816f103499e809b096a037c0568f7902ca5ad40789341053602dcbd440df813612d4131825b016e5ea42258f6e816f0b3408b40b5881a4cf407c8201030617849a085ab2d6a02b4131825b01e238540da82c72af2364c37192cf10260c7c17d97a8815f11ac1df87fd0156263c05b40a38322001400080e7001e026c0278063011611ac2068179009e1034073893927460644065800100d6003c03180a31cee06f40ee860f1b2643b49678da70a09028e0278005081a039c49c93a30322032c05a81df0002003c04d8063011611ac07c942f0436028c02c812926e6063406f844b04b9028e14280b5069a4cf4126408b81f2103405794b9014624e406593a3011502be1df87fd0402263c1cb821f020a05aa051c13f081a52e405793e7000e00cc45d8111014644f41e5905281471bc40514111a2861bc487240af81f202bc8a1815d229502be07c80af229a05748a840af82663d740ae8f6280c70644027800f0136103407380050eae153405a80af093e242c0318973037a1e642928061012a44ec89f81331eb502be20680e7000a06442a680b50eae003c04d8001009e03e42f280af01ee455a064cf5f228a0324099813d11c6457c89f40c9a27245140ad8f5e80c7018c03580f104c600143ab849f121606341df83c129720e5c064838b0b0a1832064c757097e221c3a486d12ef1018e03580f104c6)))) (q (q (ReplayFast.packedGroup 6 0x1d443838009097a01ac00a81bd030a183c04492171dc208344dc80fd065601f41dc40158026039c035800101e2007457f801514a1007600985ed000a00a43b18011001200343a884a101ce01ac000856d003a235c46d87b111425dfc312803114cd00762f6954b29d25b0c5338273154207d4369801d1521004600280290ea21d8c387801301ce01ac0008933013a2af400a8cee801b0044006802f00220034073800500521d44020400d9266004c2dd800100d6039c00280290ea21d8c3878009031204e45d9845f29762e54000806b07c221148808b7b001a0222008c933002200be00280290ea2004c073806b00022e9c55a8cd3002b0924bbf40119266001401487510ec612843838013001212f40358001009a00441f08015182e0c8c1c380ab005e3b1c0378e4f0b524d7200ac843107a1ee444f801501f5013600983e124124414085808880830d2c2fe402f815626e411540298026002400284bd1bfe00bc25080e700d600042f28029014201047e99299017a489c8ab9119292e4d1c023c0372356479c7e9814b013e4a1a020c2ab12c2076a014c00101ce01ac0148a0b0afa076a017c0091bbe0012014c0571415004e009801900d600a46758001175a039c55d8009000a12f4bbf87af259e4b2414584cc80530aac073801300320014020896115e626ac578401380260c2c073806b0052339c02d8aee8053004c044806b0012117c7f98f51208e44048738025007609c4135841502ae0524110910b21b6184c2a0956e802701ac0048001000a004c1e98029175a01b477787af005e2d5c38880a0805f01ac673845f01ce2aec0048ceb0372408a014c013000a039c00480010bfa09f416782cd14e22bcc5ab807e802701ac01780f11266039c035800119ce00a4a8c8012805f039c0358001029206f400d8339009e00a42828259008d0046ad78135015500260048063000a1194073806b00020044026402995762eb42818c8c802300142338149003600a40178259037a039c004806b00c6000419c8abb175a140c008404f86722aec5d68981181d00be002802f09be43c2026c04d00ce013a017c00508ce11940318009005200bc0a4801b037a039c03584df00ee0424a5a808a80ef01dc915973f296a56ac04c4077867205f2017c00501ce01ac000859d009a026402794b90066542402e808f1ece2f6426f8dd480530024031800508ce1194073806b011200a40de802f04d6105426f8ffd0c1e015403b8081220d01de0998f2b00cb0f3c7ab4055a20641241e79112805f43947a4815b027a04cc87090e309d243a2014c06b0b3a09c487490e502663d22004c00508ce119400481d100d609c400284df00a900260028467001201dc0148065000a11940178067855600d2017c00508ca01ac017406583a2039c03580010036019457f8a51164e028415b884a80cb039c0e881c5005501560458f99242204f4099920328924882015c02b0bf900a60e281d1000a119422180e700d60434014803f80a61722014c06b00ba00a4017c0d3014100a607382ab081627ea004c00509be0014000802900121794250862f08ca119c09a806b005e025401f8067085610b402a827104d640dc0ab808529f5015603385b30212020c10685a9084a02346ee813300c900260148095007e001423384650886039c03581d1038a18e431b826f04e23ff405481df00ce1394215842d2922021412a8295084a16a40048725041a026c88a8167248205bc7dd400983be07440e2863700ce524412a82c70c7200042f3852f001249047dd816f24fd002618f8009055627ec099815b249500260e8806b001100a6051809500c6001423284df00aa00a492883ab2481028e002806307a6119c01f806b03a2119413881c501ce00040518565270e4ccc06a871301760aac17985af103201743ee8dd502a5028e002806307a601ac0e880e708ce119404dc5af0b6a01740978174812b018c002846500d6457ca5c8331065e001c277809507a607440e281430b5e137c18f4095800a1194ad7918122be001423284df221202540998ff50756444204acf1b07563d5201fc063000a119c232809522be5d848c08331065e56bc00384ef0a62026c01f90e502663c841d58f9281370f4c0e881c5028603cc00d8b210cb643ba04cc09b0132056c0a68f90812b00142328094813747c47c6816f240d02667c4813323e501c63fe85a90281018e00284df000a119c035861500c603c40388163013213a405240998c2a018c002846500d603c403881630115025626f808b9f3247dc0ad921080e30014233806b0c2a018c07881490036119409184df21523f3493f815b027a492c93383cf222a4abca378e9480cb43dc0ad910280c70014233806309be0012031c615000a11940de859d00c6006c091816d24fd018e002846509be0174074404f8a12296a026cbad167a0ad401a403180d600041f0804d19a600c45d3404d800a119425e861500d600046ff8775009a2ebc0188cee809b001423284bd00d600042b6804d1766117c0dc811d0bda27ac45a80910b661b2c00b96c8809b001424f846500d60ad401881f510961b4c62e8c93003b024403980f5003a0312018c1b90ff5006e073806b0002006c59f8abd175e07440de817f19cd006e073801b006216f42fe4031838a06f45b6401b81ce) (q (ReplayFast.packedGroup 6 0x262c6ff89930c7218ec1e083bf00b2126c24c9491000e563c194969f06820334137810f01e617f42e44007800a003400484bd001637fc31d80590c7201d44c981d100d600441378013000e4d34358973f002a006c007812b02c200f4360928c802b00340e881c5000a002425e800b1bfe18ec02c9491000218e41df8e770c6601747b780b901a204c401040138012001425e800d0016264c0e8806b002209bc0e28dff0c760164a4880010c720efc73b849f069218cca3a80a709de4d34b5a839b0026003c02e80650171004e17f812b002a3efa008c00d03a207140028009097a002c6ff863b00b2524431c83bf132603cc00d800f02be4852005c01100160024002800d00ea07140e880e700d6000400980190eda163405580591cee524418f80dd00560564050401380160024002800d00ea01ac00089330142004c2df9519199d004ea8c8bae80230024008804b00250056099910a8027003400585b3002218f400480ab0662001c4118058802300340e881c5000a002431d8059292200040558e770c661db400585b3001e017405c80d11ede009c0988f8100d23f240cf8c24801f00340e881c5000a002431d86330eda000400d815f02aa003c008813300263ce2008c3cf213d003e02c9491015639dc06391cb007242540cf818115f5002e0048005097a00340e281d101ce01ac000800b09c218e43ad863b0156016473b949105fe00fa005c009000a00340e281d10c2a121c24484dd001e18b431b80ab00b2010c958916d2922002c0118033002a005c00e8055002205440a790c68023117c00885e2803b003431b862d003a3ecc010c3cf1f91007600681d1038a002431b8059292202ac958831f000a00340048637015614b4316807503a201ac000845f0036008400e809100ca0e6a010ca2100f614f200ec00d03a20714004805929220d0430a80e7003605ec16e8889016222047ac80451ec1005e00681d1038a002402c94911e82411402a90431fae412cba59040802b00340e881c500120164a488155002a42547f08f39213e41c4ba59060802b3dbc009803b0bc61e444408045201247548e5935b22c1004e1e78fb0801f001426e8009001e4a62008d18d02f5003e004800d038a0744073806b0002003c072845f002204b466740118032163405580592562524417f8a5116862bfc2268b0c801f00340e280e7001e0064029400f800a1374004800d038a07440358fd3244e02f4138820f2232455c1048046801b001401484dd001e0fdc00880170b660034499806b14160282008c001001a17940148013001200441f08015003200bc90491050dda4f4c0554011801a004c073806b000200440108019005e007404995250bda02844518ba6802301ac499859e801f003401480e700d60004007877500220054010859f001a00a4009800901ce000415582fb012e204c40a92cf118e009440f8ad8804b12e4400939d0122066c51789d3194d008656b8ccf059a00b200ac001001a179403580290eea004c00480e712660f840508057057222b49378fb5213217ac05e83d5145e44148a294dd24ad00460028001001200a4006801500d6003c3ba8013097a004400d803100b200dc1db802108be01649f88fb1212a408c9368087036200ec01281230ace06648e5949b00bd00860028001001200a40068015097a004c035800f0eea00440188059006e0edc1cc8397093605b419583292d3e0d0408c857302d6008421d81e700f217a402086190c3a0124909928f040e030c043404988be006a020c059003601ac01e804904de06f404380408093559490e404180824a4c30d928c80831b1402a40378e120f0424e89510b66060c2f08293011a1d2c21a803702da0cac1a08e5a806f3afc05e8df480631c2429384e9086e1cec6f38573072e1274ae88e4e802b02ac03883be802301ac00680290eea004c0048001000a0524078810302ee00540089405281a02aa008c1491cee004200ac14900c205c2008c14906560ca408c859704de051c7bc400f800a003401480130012000435f8019001e004400e8015015d00761f080e700d6007401780931b76028455a82b909b100be035800101ee049cb9192c6803b0f842f68619012500560028001001a006400480130052003c0088015097a0f041a4832b06520e5c211843708760dfc19f8341012200bc0b5802103ce1b8c0764015803212f42f2820126a202bc29683b706560c3c2f0849d1cb60d04ae84011800a000400480130052003400784bd002a00442f28201015e00dc29683b7061e377424e4011800a12f40048029002a02440008013001a0064007801d0dda1b5421b837f280a0044904401d800a12f40048029002a02440008013001a006400780ab2d3e00bc01b801c805f18242d6959107820044024401da206441430b9106801f12f4007816d002a528c02880ab269a208c10089ef27e204ec01b9102802b2a9c037401181ce01ac00081db01ee049c06b97232bda1cb4400400f803212f406c843702260162006c933000a00a43b18011001200343a8801301ce01ac000845f001e2b045d9966f056a305442586d3147a06f46498091168615b402e81f50062317493680730315003e008845f0012001401487510ec6004c2f68015024605b400792fb24d9005600985ed0022117c0028029001a) (ReplayFast.packedGroup 3 0x2adc5d4977f0f5e4b3c00780118a9a56e4644400f8006002c003806b00022ea4bbf87af25924b3c0078cd719ba000c003806b01ce02ca007c003000e01ac0738ab7001b0714269400b80120014005854d000e039c00188e70bf9002e00380e70006257c2fe4009800e000c073806b001233642848ae08013002403580e70006001c006800b12660714003800301ce01ac00080051752335cbbf82b50f5e5a9496480a116ae02fa005c0070006039c035800100162adc5d488e909a5003652b85091671002e4a585fc801307440de80070006039c03580011266007a003c0e700d6001425e8009001a07440e2800b093e))) (q (ReplayFast.packedGroup 2 0x3c3a88e0305ce19ec08081870d91003e96480be8017000c000800700d62ea4bbf87af259e0ad40738ab700120014235800b19ba5834644800f037a00d459c400f99ae03c4605825f02d217bc6b5400b800a000c000800700d62ea4bbf87af259e039c0088ab68013001c00180e700d6000400280090016) (q (ReplayFast.packedGroup 1 0x1ac0008ab717525dfc3d792cf001a000c000800700d62ea4bbf87b911a21ecc3c387af056a039c55b80090886001466b800b19b2212ca698c890142) (ReplayFast.packedGroup 0 0x24cc0738003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37013 : (runProg 6 (evenMask 217) (s37013,get4 s37013 0) p37013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h42 h64 h72 h76 h80 h88 h103 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u10 := (R u42 (R u14 (R u12 Z472 12) 14) 42)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37013 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3574,(R Z6955 u70 70),(R u1 Z8 1)⟩,⟨Z1343,Z4612,(R Z7701 u28 28),Z1343⟩,⟨(R u42 Z2150 42),Z5529,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2820,Z6352,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z447 65),Z3765,(R Z7128 u71 71),(R u65 Z447 65)⟩,⟨(R u29 Z1477 29),Z5226,(R Z7808 u104 104),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z5648,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3005,Z6550,Z3005,Z3005⟩⟩,⟨⟨Z895,Z4230,(R (R Z7265 u10 10) u104 104),Z895⟩,⟨(R u88 Z1641 88),Z5318,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2515 113),Z5776,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6682,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1114,Z4452,(R Z7531 u104 104),Z1114⟩,⟨Z1852,Z5426,Z1852,Z1852⟩,⟨Z2660,(R Z6008 u68 68),Z2660,Z2660⟩,⟨Z3318,(R Z6812 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R Z7005 u70 70),(R u65 Z34 65)⟩,⟨Z1360,Z4699,(R (R Z7722 u28 28) u64 64),Z1360⟩,⟨Z2214,Z5554,Z2214,Z2214⟩,⟨(R Z2863 u24 24),(R Z6398 u64 64),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z531,Z3829,(R Z7154 u71 71),Z531⟩,⟨(R u93 Z1498 93),Z5247,(R Z7831 u64 64),(R u93 Z1498 93)⟩,⟨(R u109 Z2358 109),Z5675,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3034,Z6578,Z3034,Z3034⟩⟩,⟨⟨Z936,Z4258,(R Z7312 u104 104),Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5343,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z5807,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3205,(R (R (R Z6720 u28 28) u68 68) u70 70),Z3205,Z3205⟩⟩,⟨⟨(R Z1169 u24 24),Z4518,Z7553,(R Z1169 u24 24)⟩,⟨Z1925,Z5452,Z1925,Z1925⟩,⟨Z2681,(R Z6064 u70 70),Z2681,Z2681⟩,⟨Z3378,(R Z6842 u68 68),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3677,(R (R Z7039 u10 10) u71 71),(R u1 Z92 1)⟩,⟨Z1396,Z4727,(R (R Z7747 u64 64) u104 104),Z1396⟩,⟨Z2241,Z5583,Z2241,Z2241⟩,⟨(R u49 Z2895 49),Z6440,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28),Z3866,(R Z7182 u10 10),(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28)⟩,⟨(R u93 Z1533 93),Z5267,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2412 109),Z5713,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3054,(R Z6603 u104 104),Z3054,Z3054⟩⟩,⟨⟨Z984,Z4326,(R Z7369 u64 64),Z984⟩,⟨Z1800,Z5371,Z1800,Z1800⟩,⟨(R u49 Z2579 49),Z5861,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3255,(R (R (R Z6747 u64 64) u68 68) u71 71),Z3255,Z3255⟩⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z4544,(R (R Z7587 u28 28) u64 64),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5476,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2756,(R Z6148 u71 71),Z2756,Z2756⟩,⟨Z3464,(R Z6865 u68 68),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3721,(R Z7088 u71 71),(R u1 Z195 1)⟩,⟨Z1452,Z5207,Z7778,Z1452⟩,⟨(R u12 Z2261 12),Z5612,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2973,(R Z6520 u28 28),Z2973,Z2973⟩⟩,⟨⟨(R u80 Z757 80),Z4190,(R (R Z7238 u10 10) u28 28),(R u80 Z757 80)⟩,⟨(R u93 Z1583 93),Z5300,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2482 u104 104),Z5744,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3089,Z6638,Z3089,Z3089⟩⟩,⟨⟨Z1030,Z4380,Z7494,Z1030⟩,⟨Z1827,Z5405,Z1827,Z1827⟩,⟨(R u113 Z2617 113),(R Z5974 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3301,(R Z6775 u68 68),Z3301,Z3301⟩⟩,⟨⟨(R u93 Z1286 93),Z4576,(R Z7622 u64 64),(R u93 Z1286 93)⟩,⟨(R u39 Z2033 39),Z5507,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2782,(R Z6206 u10 10),Z2782,Z2782⟩,⟨Z3528,(R (R Z6894 u70 70) u71 71),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R Z6964 u70 70),(R u65 Z20 65)⟩,⟨Z1347,Z4675,(R (R Z7707 u28 28) u104 104),Z1347⟩,⟨(R (R u42 (R Z2161 u10 10) 42) u46 46),Z5533,(R (R u42 (R Z2161 u10 10) 42) u46 46),(R (R u42 (R Z2161 u10 10) 42) u46 46)⟩,⟨(R Z2834 u103 103),Z6368,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3793,(R Z7138 u71 71),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1486 93),Z5232,(R Z7812 u104 104),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z5657,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3012,Z6560,Z3012,Z3012⟩⟩,⟨⟨Z907,Z4236,(R (R (R Z7271 u10 10) u64 64) u104 104),Z907⟩,⟨(R u88 Z1647 88),Z5326,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2519 113),Z5780,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6692,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u88 Z1122 88),Z4472,(R Z7538 u64 64),(R u88 Z1122 88)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5430,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2668,(R Z6016 u68 68),Z2668,Z2668⟩,⟨Z3335,(R (R Z6829 u28 28) u68 68),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R (R (R Z7015 u64 64) u70 70) u104 104),(R u1 Z39 1)⟩,⟨(R Z1381 u28 28),Z4704,(R (R Z7729 u28 28) u64 64),(R Z1381 u28 28)⟩,⟨Z2220,Z5558,Z2220,Z2220⟩,⟨Z2867,Z6412,Z2867,Z2867⟩⟩,⟨⟨Z555,Z3847,(R (R Z7162 u64 64) u71 71),Z555⟩,⟨(R u29 Z1502 29),Z5253,Z7835,(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z5679,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3041,Z6584,Z3041,Z3041⟩⟩,⟨⟨Z953,Z4272,Z7327,Z953⟩,⟨Z1750,Z5353,Z1750,Z1750⟩,⟨(R u113 Z2552 113),Z5811,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3209,(R (R (R Z6730 u64 64) u68 68) u70 70),Z3209,Z3209⟩⟩,⟨⟨(R Z1173 u24 24),Z4531,Z7559,(R Z1173 u24 24)⟩,⟨Z1937,Z5458,Z1937,Z1937⟩,⟨(R u113 Z2713 113),(R Z6084 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3433,(R Z6849 u68 68),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3684,(R (R Z7047 u10 10) u71 71),(R u1 Z102 1)⟩,⟨Z1406,Z5193,(R Z7753 u64 64),Z1406⟩,⟨(R u42 Z2245 42),Z5587,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u113 Z2933 113),(R Z6494 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3875,(R (R Z7204 u10 10) u28 28),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),Z5273,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z5719,Z2435,Z2435⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6612 u104 104),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z989,Z4336,(R Z7375 u104 104),Z989⟩,⟨(R Z1814 u103 103),Z5377,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),Z5866,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3261,(R (R (R Z6753 u10 10) u28 28) u68 68),Z3261,Z3261⟩⟩,⟨⟨(R u88 Z1240 88),Z4550,Z7601,(R u88 Z1240 88)⟩,⟨(R u39 Z1983 39),Z5495,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2768,(R Z6160 u71 71),Z2768,Z2768⟩,⟨Z3489,(R Z6870 u68 68),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u14 Z255 14),Z3735,(R (R Z7094 u64 64) u71 71),(R u14 Z255 14)⟩,⟨Z1461,Z5212,Z7789,Z1461⟩,⟨Z2276,Z5621,Z2276,Z2276⟩,⟨Z2985,(R (R Z6530 u28 28) u64 64),Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4202,(R (R Z7242 u10 10) u28 28),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1593 93),Z5304,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2494 49),Z5748,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3094,Z6648,Z3094,Z3094⟩⟩,⟨⟨(R u29 Z1044 29),Z4403,(R Z7512 u28 28),(R u29 Z1044 29)⟩,⟨Z1831,Z5410,Z1831,Z1831⟩,⟨Z2640,(R (R Z5986 u28 28) u68 68),Z2640,Z2640⟩,⟨Z3305,(R Z6796 u68 68),Z3305,Z3305⟩⟩,⟨⟨Z1304,Z4583,(R Z7629 u64 64),Z1304⟩,⟨Z2042,Z5512,Z2042,Z2042⟩,⟨Z2786,(R Z6224 u10 10),Z2786,Z2786⟩,⟨Z3536,(R (R Z6901 u10 10) u70 70),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R (R Z6986 u28 28) u70 70),(R u65 Z24 65)⟩,⟨Z1351,Z4683,(R (R (R Z7711 u28 28) u64 64) u104 104),Z1351⟩,⟨Z2198,Z5539,Z2198,Z2198⟩,⟨(R Z2838 u103 103),Z6378,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z512,Z3800,(R Z7143 u71 71),Z512⟩,⟨(R u93 Z1490 93),Z5236,Z7820,(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z5661,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3023,(R Z6567 u64 64),Z3023,Z3023⟩⟩,⟨⟨Z926,Z4243,(R Z7278 u10 10),Z926⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5331,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2524 49),Z5786,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3176,(R Z6700 u64 64),Z3176,Z3176⟩⟩,⟨⟨(R u88 Z1134 88),Z4496,(R Z7542 u104 104),(R u88 Z1134 88)⟩,⟨Z1871,Z5438,Z1871,Z1871⟩,⟨Z2673,(R Z6024 u68 68),Z2673,Z2673⟩,⟨Z3351,(R (R Z6833 u28 28) u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R (R Z7021 u64 64) u70 70),(R u65 Z69 65)⟩,⟨(R Z1385 u28 28),Z4711,Z7734,(R Z1385 u28 28)⟩,⟨Z2230,Z5575,Z2230,Z2230⟩,⟨(R u88 Z2873 88),(R Z6420 u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z559 u76 76),Z3856,(R (R Z7169 u64 64) u71 71),(R Z559 u76 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5257,Z7844,(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5697,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3045,Z6591,Z3045,Z3045⟩⟩,⟨⟨Z960,Z4290,(R Z7348 u28 28),Z960⟩,⟨(R Z1760 u106 106),Z5359,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2556 113),Z5815,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3232 u64 64),(R (R (R Z6737 u28 28) u68 68) u71 71),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u88 Z1181 88),Z4535,(R Z7578 u28 28),(R u88 Z1181 88)⟩,⟨(R Z1946 u46 46),Z5462,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2731,(R (R Z6126 u28 28) u71 71),Z2731,Z2731⟩,⟨Z3452,(R (R Z6856 u68 68) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3694,(R (R Z7060 u71 71) u104 104),(R u65 Z129 65)⟩,⟨Z1410,Z5197,(R Z7762 u64 64),Z1410⟩,⟨(R u12 Z2251 12),Z5599,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2946,(R (R Z6504 u28 28) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z3879,(R Z7209 u10 10),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1564 29),Z5279,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5723,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3081,(R Z6620 u104 104),Z3081,Z3081⟩⟩,⟨⟨Z1005,Z4356,(R Z7387 u64 64),Z1005⟩,⟨Z1819,Z5381,Z1819,Z1819⟩,⟨(R u113 Z2603 113),Z5871,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3293,(R (R Z6757 u10 10) u68 68),Z3293,Z3293⟩⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z4555,(R Z7608 u104 104),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u39 Z1990 39),Z5499,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2772,(R Z6170 u10 10),Z2772,Z2772⟩,⟨Z3498,(R Z6876 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u39 Z320 39),Z3756,(R Z7100 u71 71),(R u39 Z320 39)⟩,⟨(R Z1465 u76 76),Z5218,(R Z7799 u104 104),(R Z1465 u76 76)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5639,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2994,Z6536,Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4210,(R (R (R Z7247 u10 10) u28 28) u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,Z5308,Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z5752,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3098,Z6656,Z3098,Z3098⟩⟩,⟨⟨(R u93 Z1070 93),Z4416,(R Z7516 u28 28),(R u93 Z1070 93)⟩,⟨Z1835,Z5414,Z1835,Z1835⟩,⟨Z2648,(R Z5994 u68 68),Z2648,Z2648⟩,⟨Z3309,(R Z6800 u68 68),Z3309,Z3309⟩⟩,⟨⟨(R Z1329 u28 28),Z4588,(R (R Z7689 u28 28) u104 104),(R Z1329 u28 28)⟩,⟨Z2083,Z5518,Z2083,Z2083⟩,⟨(R u39 Z2797 39),(R Z6250 u28 28),(R u39 Z2797 39),(R u39 Z2797 39)⟩,⟨Z3543,(R (R (R Z6909 u10 10) u70 70) u104 104),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R Z6995 u70 70),(R u65 Z28 65)⟩,⟨Z1356,Z4691,(R Z7716 u28 28),Z1356⟩,⟨Z2209,Z5546,Z2209,Z2209⟩,⟨Z2843,Z6386,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z518 12),Z3816,(R (R Z7147 u71 71) u104 104),(R u12 Z518 12)⟩,⟨(R u93 Z1494 93),Z5242,(R Z7826 u64 64),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),Z5669,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3030,(R Z6572 u104 104),Z3030,Z3030⟩⟩,⟨⟨Z931,Z4250,(R (R Z7286 u10 10) u64 64),Z931⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5337,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z5803,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3195,(R (R (R Z6713 u68 68) u70 70) u71 71),Z3195,Z3195⟩⟩,⟨⟨Z1148,Z4513,Z7546,Z1148⟩,⟨(R u109 Z1906 109),Z5448,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2677,(R Z6046 u70 70),Z2677,Z2677⟩,⟨Z3359,(R (R (R Z6838 u28 28) u64 64) u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3654,(R (R Z7030 u64 64) u70 70),Z88⟩,⟨Z1391,Z4718,(R Z7742 u104 104),Z1391⟩,⟨Z2237,Z5579,Z2237,Z2237⟩,⟨(R u88 Z2881 88),Z6430,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z563 u76 76),Z3860,(R Z7178 u10 10),(R Z563 u76 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5263,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5703,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3049,(R Z6598 u64 64),Z3049,Z3049⟩⟩,⟨⟨Z979,Z4304,Z7357,Z979⟩,⟨Z1765,Z5367,Z1765,Z1765⟩,⟨Z2575,Z5855,Z2575,Z2575⟩,⟨Z3237,(R (R Z6741 u68 68) u71 71),Z3237,Z3237⟩⟩,⟨⟨(R u88 Z1229 88),Z4540,(R Z7582 u28 28),(R u88 Z1229 88)⟩,⟨Z1967,Z5468,Z1967,Z1967⟩,⟨Z2749,(R Z6136 u71 71),Z2749,Z2749⟩,⟨Z3458,(R (R Z6860 u68 68) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3715,(R Z7082 u71 71),(R u12 Z155 12)⟩,⟨Z1441,Z5203,(R Z7774 u104 104),Z1441⟩,⟨(R u42 (R u12 Z2255 12) 42),Z5605,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨Z2959,(R Z6512 u28 28),Z2959,Z2959⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z3883,(R Z7217 u10 10),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1568 29),Z5283,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2473,Z5740,Z2473,Z2473⟩,⟨Z3085,Z6630,Z3085,Z3085⟩⟩,⟨⟨(R u88 Z1022 88),Z4366,(R Z7490 u28 28),(R u88 Z1022 88)⟩,⟨Z1823,Z5388,Z1823,Z1823⟩,⟨(R u113 Z2613 113),(R (R Z5958 u68 68) u71 71),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3297,(R Z6766 u68 68),Z3297,Z3297⟩⟩,⟨⟨(R u29 Z1255 29),Z4568,(R Z7617 u64 64),(R u29 Z1255 29)⟩,⟨(R u39 Z1999 39),Z5503,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2778,(R (R Z6192 u10 10) u28 28),Z2778,Z2778⟩,⟨Z3506,(R (R Z6887 u70 70) u71 71),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),Z3761,(R (R (R Z7120 u28 28) u71 71) u104 104),(R u65 Z434 65)⟩,⟨(R u29 Z1472 29),Z5222,(R Z7803 u104 104),(R u29 Z1472 29)⟩,⟨(R u45 Z2303 45),Z5644,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2998 u106 106),Z6543,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4215,(R Z7252 u10 10),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5312,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),Z5758,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3102,(R Z6672 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u93 Z1083 93),Z4428,(R (R Z7521 u28 28) u64 64),(R u93 Z1083 93)⟩,⟨Z1839,Z5419,Z1839,Z1839⟩,⟨Z2652,(R (R Z6000 u68 68) u104 104),Z2652,Z2652⟩,⟨Z3314,(R (R Z6807 u28 28) u68 68),Z3314,Z3314⟩⟩,⟨⟨Z1336,Z4603,(R (R Z7697 u28 28) u104 104),Z1336⟩,⟨(R u109 Z2128 109),Z5523,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u39 Z2807 39),Z6274,(R u39 Z2807 39),(R u39 Z2807 39)⟩,⟨Z3568,(R Z6949 u70 70),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R (R Z6960 u28 28) u70 70),(R u1 Z11 1)⟩,⟨Z1344,Z4615,(R (R Z7704 u28 28) u64 64),Z1344⟩,⟨(R (R u42 Z2157 42) u46 46),Z5530,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨Z2822,(R Z6358 u28 28),Z2822,Z2822⟩⟩,⟨⟨Z455,Z3767,(R (R Z7129 u71 71) u104 104),Z455⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5229,(R Z7809 u104 104),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2314 109),Z5649,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3006,Z6552,Z3006,Z3006⟩⟩,⟨⟨Z904,Z4231,(R (R Z7266 u10 10) u104 104),Z904⟩,⟨(R u88 Z1643 88),Z5322,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2516 113),Z5777,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6684,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z1116 u24 24),Z4466,Z7532,(R Z1116 u24 24)⟩,⟨Z1858,Z5427,Z1858,Z1858⟩,⟨Z2662,(R Z6010 u68 68),Z2662,Z2662⟩,⟨Z3319,(R Z6813 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R (R Z7009 u70 70) u104 104),Z35⟩,⟨Z1375,Z4700,(R Z7723 u28 28),Z1375⟩,⟨Z2215,Z5555,Z2215,Z2215⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6400 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z550,Z3830,(R (R Z7157 u64 64) u71 71),Z550⟩,⟨(R u93 Z1499 93),Z5248,(R Z7832 u64 64),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),Z5676,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3035,Z6579,Z3035,Z3035⟩⟩,⟨⟨Z941,Z4262,Z7313,Z941⟩,⟨Z1712,Z5347,Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z5808,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3206,(R (R Z6722 u68 68) u70 70),Z3206,Z3206⟩⟩,⟨⟨(R Z1170 u24 24),Z4519,Z7554,(R Z1170 u24 24)⟩,⟨Z1930,Z5453,Z1930,Z1930⟩,⟨(R u49 Z2682 49),(R (R Z6070 u70 70) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3382,(R Z6844 u68 68),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3679,(R (R Z7040 u10 10) u71 71),(R u1 Z99 1)⟩,⟨Z1400,Z4730,Z7748,Z1400⟩,⟨Z2242,Z5584,Z2242,Z2242⟩,⟨(R u49 Z2901 49),Z6444,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3868,(R Z7183 u10 10),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1535 93),Z5268,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2420 109),Z5714,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3055,(R Z6604 u104 104),Z3055,Z3055⟩⟩,⟨⟨Z985,Z4327,(R Z7370 u104 104),Z985⟩,⟨Z1801,Z5372,Z1801,Z1801⟩,⟨(R u49 Z2586 49),Z5863,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3258,(R (R Z6748 u10 10) u68 68),Z3258,Z3258⟩⟩,⟨⟨(R u88 Z1236 88),Z4546,Z7591,(R u88 Z1236 88)⟩,⟨(R Z1975 u70 70),Z5478,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2757,(R Z6150 u71 71),Z2757,Z2757⟩,⟨Z3465,(R Z6866 u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3722,(R Z7089 u71 71),(R u1 Z200 1)⟩,⟨Z1454,Z5208,(R Z7781 u64 64),Z1454⟩,⟨(R u12 Z2262 12),Z5614,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2976,(R Z6522 u28 28),Z2976,Z2976⟩⟩,⟨⟨(R Z776 u71 71),Z4195,(R (R Z7239 u10 10) u28 28),(R Z776 u71 71)⟩,⟨(R u93 Z1590 93),Z5301,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),Z5745,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3091,Z6639,Z3091,Z3091⟩⟩,⟨⟨(R u88 Z1033 88),Z4383,Z7496,(R u88 Z1033 88)⟩,⟨Z1828,Z5406,Z1828,Z1828⟩,⟨Z2626,(R Z5976 u68 68),Z2626,Z2626⟩,⟨Z3302,(R (R Z6778 u64 64) u68 68),Z3302,Z3302⟩⟩,⟨⟨(R u93 Z1287 93),Z4579,Z7623,(R u93 Z1287 93)⟩,⟨(R u39 Z2035 39),Z5508,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2783,(R Z6207 u10 10),Z2783,Z2783⟩,⟨Z3531,(R (R Z6895 u70 70) u71 71),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R Z6965 u70 70),(R u65 Z21 65)⟩,⟨Z1348,Z4676,(R (R Z7708 u28 28) u104 104),Z1348⟩,⟨(R (R u42 (R Z2162 u10 10) 42) u46 46),Z5536,(R (R u42 (R Z2162 u10 10) 42) u46 46),(R (R u42 (R Z2162 u10 10) 42) u46 46)⟩,⟨Z2835,(R Z6370 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3794,(R Z7139 u71 71),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1487 93),Z5233,(R (R Z7814 u64 64) u104 104),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z5658,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3015,Z6563,Z3015,Z3015⟩⟩,⟨⟨Z908,Z4239,(R Z7272 u10 10),Z908⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5327,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2521 113),Z5781,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6696,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u88 Z1125 88),Z4490,(R Z7539 u104 104),(R u88 Z1125 88)⟩,⟨(R Z1868 u68 68),Z5432,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2669,(R Z6018 u68 68),Z2669,Z2669⟩,⟨Z3337,(R (R Z6830 u28 28) u68 68),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R Z7016 u70 70),(R u1 Z41 1)⟩,⟨(R Z1382 u28 28),Z4706,(R (R Z7731 u28 28) u64 64),(R Z1382 u28 28)⟩,⟨Z2223,Z5572,Z2223,Z2223⟩,⟨Z2868,Z6414,Z2868,Z2868⟩⟩,⟨⟨Z556,Z3850,(R Z7165 u71 71),Z556⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5254,(R Z7836 u64 64),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5693,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3042,Z6586,Z3042,Z3042⟩⟩,⟨⟨Z954,Z4274,(R Z7344 u28 28),Z954⟩,⟨Z1751,Z5354,Z1751,Z1751⟩,⟨(R u113 Z2553 113),Z5812,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3211,(R (R (R Z6731 u10 10) u68 68) u71 71),Z3211,Z3211⟩⟩,⟨⟨(R u88 Z1175 88),Z4532,(R Z7560 u64 64),(R u88 Z1175 88)⟩,⟨Z1940,Z5459,Z1940,Z1940⟩,⟨(R u113 Z2714 113),(R (R Z6100 u64 64) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3434,(R Z6850 u68 68),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3688,(R (R Z7049 u10 10) u71 71),(R u1 Z103 1)⟩,⟨Z1407,Z5194,(R Z7758 u64 64),Z1407⟩,⟨(R u42 (R u12 Z2246 12) 42),Z5589,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R u113 Z2934 113),(R Z6496 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3876,(R Z7205 u10 10),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),Z5274,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2456 u46 46) u64 64),Z5720,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6614 u104 104),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z992,Z4350,(R (R Z7376 u64 64) u104 104),Z992⟩,⟨Z1815,Z5378,Z1815,Z1815⟩,⟨(R u49 Z2590 49),Z5867,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3263,(R (R Z6754 u10 10) u68 68),Z3263,Z3263⟩⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z4551,(R Z7605 u104 104),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u39 Z1984 39),Z5496,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2769,(R Z6164 u71 71),Z2769,Z2769⟩,⟨Z3491,(R Z6871 u68 68),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3737,(R (R Z7096 u28 28) u71 71),(R u14 Z264 14)⟩,⟨(R Z1462 u76 76),Z5213,(R Z7793 u64 64),(R Z1462 u76 76)⟩,⟨Z2285,Z5622,Z2285,Z2285⟩,⟨Z2987,(R (R Z6532 u28 28) u64 64),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4203,(R (R Z7243 u10 10) u28 28),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1594 93),Z5305,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2497 49),Z5749,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3095,(R Z6651 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u29 Z1051 29),Z4404,(R Z7513 u28 28),(R u29 Z1051 29)⟩,⟨Z1832,Z5411,Z1832,Z1832⟩,⟨Z2645,(R (R Z5988 u28 28) u68 68),Z2645,Z2645⟩,⟨Z3306,(R Z6797 u68 68),Z3306,Z3306⟩⟩,⟨⟨Z1307,Z4584,(R Z7631 u64 64),Z1307⟩,⟨Z2044,Z5515,Z2044,Z2044⟩,⟨Z2787,(R (R Z6230 u10 10) u64 64),Z2787,Z2787⟩,⟨Z3538,(R (R Z6903 u10 10) u70 70),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R (R Z6987 u28 28) u70 70),(R u65 Z25 65)⟩,⟨Z1353,Z4684,(R Z7712 u28 28),Z1353⟩,⟨Z2199,Z5540,Z2199,Z2199⟩,⟨(R Z2839 u103 103),Z6380,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z513 12),Z3806,(R (R Z7144 u64 64) u71 71),(R u12 Z513 12)⟩,⟨(R u93 Z1491 93),Z5237,Z7823,(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z5662,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3026,(R Z6568 u64 64),Z3026,Z3026⟩⟩,⟨⟨Z927,Z4246,(R Z7279 u10 10),Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5334,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z5787,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3180 u64 64),(R Z6707 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u88 Z1136 88),Z4500,(R Z7543 u104 104),(R u88 Z1136 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5441,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2674,(R (R Z6026 u64 64) u68 68),Z2674,Z2674⟩,⟨Z3352,(R (R Z6834 u28 28) u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R Z7023 u70 70),(R u65 Z70 65)⟩,⟨Z1386,Z4712,Z7735,Z1386⟩,⟨Z2233,Z5576,Z2233,Z2233⟩,⟨(R u88 Z2875 88),Z6424,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z560 u76 76),Z3857,(R Z7174 u10 10),(R Z560 u76 76)⟩,⟨(R u29 Z1507 29),Z5258,(R Z7845 u64 64),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),Z5698,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3046,Z6592,Z3046,Z3046⟩⟩,⟨⟨Z962,Z4296,(R Z7349 u28 28),Z962⟩,⟨Z1761,Z5360,Z1761,Z1761⟩,⟨(R u113 Z2557 113),Z5816,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3233 u64 64),(R (R Z6738 u68 68) u71 71),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u88 Z1183 88),Z4536,(R Z7579 u28 28),(R u88 Z1183 88)⟩,⟨(R Z1948 u46 46),Z5463,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2734,(R (R Z6128 u28 28) u71 71),Z2734,Z2734⟩,⟨Z3454,(R (R Z6857 u68 68) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R Z7061 u71 71),(R u65 Z130 65)⟩,⟨Z1411,Z5198,(R Z7769 u104 104),Z1411⟩,⟨(R u12 Z2252 12),Z5602,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2947,(R Z6506 u28 28),Z2947,Z2947⟩⟩,⟨⟨(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),Z3880,(R Z7210 u10 10),(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46)⟩,⟨(R u29 Z1565 29),Z5280,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z5724,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3082,(R Z6624 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4360,Z7389,(R (R Z1015 u24 24) u28 28)⟩,⟨Z1820,Z5384,Z1820,Z1820⟩,⟨(R u113 Z2604 113),Z5872,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3294,(R (R Z6758 u10 10) u68 68),Z3294,Z3294⟩⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z4556,(R (R Z7611 u64 64) u104 104),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u39 Z1993 39),Z5500,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2774,(R Z6178 u10 10),Z2774,Z2774⟩,⟨Z3500,(R (R Z6877 u64 64) u68 68),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3758,(R Z7101 u71 71),(R Z321 u8 8)⟩,⟨(R u29 Z1468 29),Z5219,(R Z7800 u104 104),(R u29 Z1468 29)⟩,⟨(R Z2293 u76 76),Z5641,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z2995 u106 106),(R Z6538 u104 104),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4211,(R Z7248 u10 10),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5309,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2508 113),Z5755,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3099,Z6658,Z3099,Z3099⟩⟩,⟨⟨(R u93 Z1076 93),Z4418,(R Z7517 u28 28),(R u93 Z1076 93)⟩,⟨Z1836,Z5415,Z1836,Z1836⟩,⟨Z2649,(R Z5995 u68 68),Z2649,Z2649⟩,⟨Z3311,(R Z6801 u68 68),Z3311,Z3311⟩⟩,⟨⟨(R (R Z1330 u10 10) u28 28),Z4599,(R Z7691 u28 28),(R (R Z1330 u10 10) u28 28)⟩,⟨(R u45 (R u42 Z2084 42) 45),Z5519,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u39 Z2801 39),(R Z6252 u28 28),(R u39 Z2801 39),(R u39 Z2801 39)⟩,⟨Z3563,(R (R Z6910 u10 10) u70 70),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,(R (R Z7000 u64 64) u70 70),(R u65 Z30 65)⟩,⟨Z1357,Z4694,(R (R Z7717 u28 28) u64 64),Z1357⟩,⟨Z2210,Z5547,Z2210,Z2210⟩,⟨Z2846,Z6388,Z2846,Z2846⟩⟩,⟨⟨(R u12 Z519 12),Z3823,(R (R Z7150 u71 71) u104 104),(R u12 Z519 12)⟩,⟨(R u93 Z1495 93),Z5243,Z7827,(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z5670,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3031,Z6574,Z3031,Z3031⟩⟩,⟨⟨Z932,Z4251,(R (R Z7291 u10 10) u64 64),Z932⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5339,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),Z5804,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3196,(R (R (R Z6714 u10 10) u68 68) u70 70),Z3196,Z3196⟩⟩,⟨⟨Z1160,Z4514,Z7548,Z1160⟩,⟨(R u109 Z1917 109),Z5449,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2678,(R Z6052 u70 70),Z2678,Z2678⟩,⟨Z3372,(R Z6839 u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3656,(R (R Z7033 u64 64) u70 70),(R u1 Z89 1)⟩,⟨Z1392,Z4723,(R Z7743 u104 104),Z1392⟩,⟨Z2238,Z5580,Z2238,Z2238⟩,⟨(R u88 Z2884 88),Z6432,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z564,Z3861,(R Z7179 u10 10),Z564⟩,⟨(R u93 Z1527 93),Z5264,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),Z5708,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3050,(R Z6599 u64 64),Z3050,Z3050⟩⟩,⟨⟨Z980,Z4308,(R Z7362 u104 104),Z980⟩,⟨(R u39 Z1770 39),Z5368,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2576 49),Z5856,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3242,(R (R Z6742 u68 68) u71 71),Z3242,Z3242⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z4541,(R Z7583 u28 28),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R Z1971 u104 104),Z5471,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2750,(R (R Z6138 u71 71) u104 104),Z2750,Z2750⟩,⟨Z3460,(R (R (R Z6862 u64 64) u68 68) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3716,(R (R Z7084 u28 28) u71 71),(R u12 Z156 12)⟩,⟨Z1443,Z5204,(R (R Z7775 u64 64) u104 104),Z1443⟩,⟨(R u42 Z2256 42),Z5606,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u42 Z2962 42),(R Z6514 u28 28),(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z3884,(R Z7220 u10 10),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1569 29),Z5284,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2474 80),Z5741,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3086,Z6631,Z3086,Z3086⟩⟩,⟨⟨Z1024,Z4368,Z7491,Z1024⟩,⟨Z1824,Z5389,Z1824,Z1824⟩,⟨(R u113 Z2614 113),(R (R Z5960 u68 68) u71 71),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3298,(R Z6770 u68 68),Z3298,Z3298⟩⟩,⟨⟨(R u29 Z1266 29),Z4572,Z7618,(R u29 Z1266 29)⟩,⟨(R u39 Z2001 39),Z5504,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2779,(R Z6194 u10 10),Z2779,Z2779⟩,⟨Z3510,(R (R Z6888 u70 70) u71 71),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z440 65),Z3762,(R (R Z7122 u28 28) u71 71),(R u65 Z440 65)⟩,⟨(R u29 Z1473 29),Z5223,(R Z7804 u104 104),(R u29 Z1473 29)⟩,⟨(R u45 Z2304 45),Z5645,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2999,Z6544,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4216,(R (R Z7256 u10 10) u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5313,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),Z5759,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3103,Z6674,Z3103,Z3103⟩⟩,⟨⟨(R u93 Z1088 93),Z4432,Z7522,(R u93 Z1088 93)⟩,⟨Z1840,Z5420,Z1840,Z1840⟩,⟨Z2653,(R Z6002 u68 68),Z2653,Z2653⟩,⟨Z3315,(R Z6809 u68 68),Z3315,Z3315⟩⟩,⟨⟨Z1337,Z4604,(R Z7698 u28 28),Z1337⟩,⟨(R Z2133 u106 106),Z5526,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2815,Z6276,Z2815,Z2815⟩,⟨Z3569,(R Z6950 u70 70),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R Z6961 u70 70),(R u1 Z18 1)⟩,⟨Z1345,Z4616,(R (R Z7705 u28 28) u104 104),Z1345⟩,⟨(R (R u42 (R Z2158 u10 10) 42) u46 46),Z5531,(R (R u42 (R Z2158 u10 10) 42) u46 46),(R (R u42 (R Z2158 u10 10) 42) u46 46)⟩,⟨Z2828,(R Z6360 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3773,(R Z7133 u71 71),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1484 93),Z5230,(R Z7810 u104 104),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z5653,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3009,Z6556,Z3009,Z3009⟩⟩,⟨⟨Z905,Z4232,(R (R Z7267 u10 10) u104 104),Z905⟩,⟨Z1645,Z5324,Z1645,Z1645⟩,⟨(R u113 Z2517 113),Z5778,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6686 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z1117 u24 24),Z4470,Z7533,(R Z1117 u24 24)⟩,⟨(R Z1865 u104 104),Z5428,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2663,(R Z6012 u68 68),Z2663,Z2663⟩,⟨Z3325,(R Z6814 u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R (R Z7010 u70 70) u104 104),(R u1 Z36 1)⟩,⟨Z1378,Z4702,(R Z7725 u28 28),Z1378⟩,⟨Z2217,Z5556,Z2217,Z2217⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6406 u28 28),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z551,Z3832,(R Z7158 u71 71),Z551⟩,⟨Z1500,Z5249,Z7833,Z1500⟩,⟨(R (R Z2381 u78 78) u106 106),Z5677,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3037,Z6580,Z3037,Z3037⟩⟩,⟨⟨Z942,Z4270,Z7315,Z942⟩,⟨(R u42 Z1723 42),Z5351,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2550 113),Z5809,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3207,(R (R (R Z6723 u68 68) u70 70) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R Z1171 u24 24),Z4520,(R Z7556 u64 64),(R Z1171 u24 24)⟩,⟨Z1931,Z5454,Z1931,Z1931⟩,⟨Z2705,(R (R Z6072 u70 70) u104 104),Z2705,Z2705⟩,⟨Z3384,(R (R Z6847 u64 64) u68 68),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,(R (R (R Z7045 u10 10) u71 71) u104 104),(R u1 Z100 1)⟩,⟨Z1402,Z4731,Z7749,Z1402⟩,⟨(R u42 Z2243 42),Z5585,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u113 Z2921 113),(R Z6446 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28),Z3873,(R Z7184 u10 10),(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28)⟩,⟨(R Z1552 u78 78),Z5271,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2421 109),Z5715,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3060,(R Z6608 u104 104),Z3060,Z3060⟩⟩,⟨⟨Z986,Z4328,(R Z7372 u104 104),Z986⟩,⟨(R Z1812 u103 103),Z5373,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2587 49),Z5864,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3259,(R (R Z6750 u10 10) u68 68),Z3259,Z3259⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z4547,(R Z7597 u104 104),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5480,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2762,(R Z6154 u71 71),Z2762,Z2762⟩,⟨Z3467,(R (R Z6868 u64 64) u68 68),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3724,(R Z7090 u71 71),(R u1 Z207 1)⟩,⟨Z1457,Z5209,Z7783,Z1457⟩,⟨Z2273,Z5619,Z2273,Z2273⟩,⟨Z2979,(R Z6524 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4196,(R (R (R Z7240 u10 10) u28 28) u104 104),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1591 93),Z5302,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2492 49),Z5746,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3092,Z6643,Z3092,Z3092⟩⟩,⟨⟨(R Z1039 u68 68),Z4384,Z7497,(R Z1039 u68 68)⟩,⟨Z1829,Z5408,Z1829,Z1829⟩,⟨Z2628,(R Z5978 u68 68),Z2628,Z2628⟩,⟨Z3303,(R Z6793 u68 68),Z3303,Z3303⟩⟩,⟨⟨(R u93 Z1293 93),Z4580,Z7625,(R u93 Z1293 93)⟩,⟨(R u39 Z2036 39),Z5509,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2784,(R Z6210 u10 10),Z2784,Z2784⟩,⟨Z3533,(R (R Z6897 u70 70) u71 71),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R (R Z6970 u64 64) u70 70),(R u65 Z22 65)⟩,⟨Z1349,Z4679,(R (R Z7709 u28 28) u104 104),Z1349⟩,⟨Z2189,Z5537,Z2189,Z2189⟩,⟨(R Z2836 u103 103),(R Z6372 u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3797,(R Z7140 u71 71),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1488 93),Z5234,Z7818,(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z5659,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3018,Z6564,Z3018,Z3018⟩⟩,⟨⟨Z920,Z4240,(R Z7274 u10 10),Z920⟩,⟨(R u88 Z1650 88),Z5329,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2522,Z5782,Z2522,Z2522⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6698 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1128,Z4492,(R Z7540 u104 104),Z1128⟩,⟨(R (R Z1869 u68 68) u104 104),Z5433,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2671,(R Z6020 u68 68),Z2671,Z2671⟩,⟨Z3339,(R (R (R Z6831 u28 28) u68 68) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R Z7017 u70 70),(R u1 Z42 1)⟩,⟨(R Z1383 u28 28),Z4707,(R (R Z7732 u28 28) u64 64),(R Z1383 u28 28)⟩,⟨Z2224,Z5573,Z2224,Z2224⟩,⟨(R u88 Z2870 88),Z6416,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z557,Z3854,(R (R Z7166 u64 64) u71 71),Z557⟩,⟨(R u29 Z1504 29),Z5255,Z7838,(R u29 Z1504 29)⟩,⟨(R u45 Z2385 45),Z5694,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3043,Z6587,Z3043,Z3043⟩⟩,⟨⟨Z957,Z4276,(R (R Z7345 u28 28) u104 104),Z957⟩,⟨Z1757,Z5357,Z1757,Z1757⟩,⟨(R u113 Z2554 113),Z5813,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3228,(R (R Z6734 u68 68) u71 71),Z3228,Z3228⟩⟩,⟨⟨(R u88 Z1178 88),Z4533,(R Z7563 u64 64),(R u88 Z1178 88)⟩,⟨Z1943,Z5460,Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z6114 u71 71),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3436,(R Z6852 u68 68),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,(R Z7054 u71 71),(R u1 Z104 1)⟩,⟨Z1408,Z5195,Z7759,Z1408⟩,⟨Z2248,Z5593,Z2248,Z2248⟩,⟨(R u113 Z2939 113),(R Z6500 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),Z3877,(R (R Z7207 u10 10) u104 104),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1556 29),Z5275,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2457 u16 16) u46 46),Z5721,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6615 u104 104),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z993,Z4351,Z7377,Z993⟩,⟨(R Z1817 u103 103),Z5379,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),Z5868,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3291,(R (R Z6755 u10 10) u68 68),Z3291,Z3291⟩⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z4552,(R Z7606 u104 104),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u39 Z1986 39),Z5497,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2770,(R (R Z6166 u64 64) u71 71),Z2770,Z2770⟩,⟨Z3493,(R (R Z6873 u64 64) u68 68),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3739,(R Z7098 u71 71),(R u14 Z267 14)⟩,⟨(R Z1463 u76 76),Z5216,(R Z7797 u104 104),(R Z1463 u76 76)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5624,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2990,Z6534,Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4206,(R (R Z7244 u10 10) u28 28),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1595 93),Z5306,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2505 49),Z5750,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3096,(R Z6652 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u29 Z1056 29),Z4406,(R (R Z7514 u28 28) u104 104),(R u29 Z1056 29)⟩,⟨Z1833,Z5412,Z1833,Z1833⟩,⟨Z2646,(R Z5990 u68 68),Z2646,Z2646⟩,⟨Z3307,(R (R Z6798 u68 68) u104 104),Z3307,Z3307⟩⟩,⟨⟨Z1316,Z4586,(R Z7632 u64 64),Z1316⟩,⟨Z2047,Z5516,Z2047,Z2047⟩,⟨(R u39 Z2795 39),(R (R Z6232 u10 10) u64 64),(R u39 Z2795 39),(R u39 Z2795 39)⟩,⟨Z3540,(R (R (R Z6906 u10 10) u28 28) u70 70),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R (R (R Z6991 u28 28) u64 64) u70 70),(R u65 Z26 65)⟩,⟨Z1354,Z4687,(R Z7713 u28 28),Z1354⟩,⟨Z2203,Z5541,Z2203,Z2203⟩,⟨Z2840,Z6382,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z515 12),Z3811,(R (R Z7145 u71 71) u104 104),(R u12 Z515 12)⟩,⟨(R u93 Z1492 93),Z5238,Z7824,(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),Z5666,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3028,(R Z6570 u104 104),Z3028,Z3028⟩⟩,⟨⟨Z929,Z4247,(R (R Z7282 u10 10) u64 64),Z929⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5335,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z5788,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6708 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z1139,Z4507,(R Z7544 u104 104),Z1139⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5443,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2675,(R (R Z6028 u64 64) u68 68),Z2675,Z2675⟩,⟨Z3353,(R (R Z6835 u28 28) u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,(R Z7027 u70 70),(R u65 Z71 65)⟩,⟨Z1388,Z4715,(R Z7740 u64 64),Z1388⟩,⟨Z2235,Z5577,Z2235,Z2235⟩,⟨Z2877,Z6426,Z2877,Z2877⟩⟩,⟨⟨(R Z561 u76 76),Z3858,(R Z7175 u10 10),(R Z561 u76 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5259,Z7846,(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2395 45),Z5700,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3047,Z6595,Z3047,Z3047⟩⟩,⟨⟨Z967,Z4298,(R (R Z7352 u28 28) u64 64),Z967⟩,⟨(R Z1762 u106 106),Z5363,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2558 113),Z5853,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3234 u64 64),(R (R Z6739 u68 68) u71 71),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z1200 u71 71),Z4538,(R (R Z7580 u28 28) u104 104),(R Z1200 u71 71)⟩,⟨(R Z1949 u46 46),Z5464,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2743,(R Z6132 u71 71),Z2743,Z2743⟩,⟨Z3455,(R (R Z6858 u68 68) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3708,(R Z7064 u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1412,Z5199,(R Z7770 u104 104),Z1412⟩,⟨(R u42 Z2253 42),Z5603,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z2957,(R Z6508 u28 28),Z2957,Z2957⟩⟩,⟨⟨Z724,Z3881,(R Z7211 u10 10),Z724⟩,⟨(R u29 Z1566 29),Z5281,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2468 80),Z5738,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3083,(R (R Z6626 u64 64) u104 104),Z3083,Z3083⟩⟩,⟨⟨(R u88 Z1016 88),Z4362,Z7390,(R u88 Z1016 88)⟩,⟨Z1821,Z5385,Z1821,Z1821⟩,⟨(R u113 Z2605 113),(R (R Z5954 u68 68) u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3295,(R (R Z6759 u10 10) u68 68),Z3295,Z3295⟩⟩,⟨⟨(R u88 Z1249 88),Z4565,Z7612,(R u88 Z1249 88)⟩,⟨(R u39 Z1996 39),Z5501,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2775,(R Z6182 u10 10),Z2775,Z2775⟩,⟨Z3503,(R (R Z6880 u64 64) u68 68),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z406,Z3759,(R Z7103 u71 71),Z406⟩,⟨(R u29 Z1469 29),Z5220,(R Z7801 u104 104),(R u29 Z1469 29)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5642,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z2996 u106 106),(R Z6540 u104 104),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4212,(R (R Z7249 u10 10) u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5310,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2509 113),Z5756,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3100,Z6660,Z3100,Z3100⟩⟩,⟨⟨(R u93 Z1077 93),Z4422,(R Z7518 u28 28),(R u93 Z1077 93)⟩,⟨Z1837,Z5416,Z1837,Z1837⟩,⟨Z2650,(R Z5996 u68 68),Z2650,Z2650⟩,⟨Z3312,(R Z6802 u68 68),Z3312,Z3312⟩⟩,⟨⟨(R (R Z1333 u10 10) u28 28),Z4600,(R Z7692 u28 28),(R (R Z1333 u10 10) u28 28)⟩,⟨(R u109 Z2121 109),Z5520,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2802,(R Z6262 u104 104),Z2802,Z2802⟩,⟨Z3564,(R (R Z6911 u10 10) u70 70),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3619,(R (R Z7001 u70 70) u104 104),(R u65 Z31 65)⟩,⟨Z1358,Z4695,(R Z7718 u28 28),Z1358⟩,⟨Z2211,Z5550,Z2211,Z2211⟩,⟨Z2852,Z6392,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z522 12),Z3826,(R (R (R Z7151 u64 64) u71 71) u104 104),(R u12 Z522 12)⟩,⟨(R u93 Z1496 93),Z5245,Z7828,(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),Z5671,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3032,Z6575,Z3032,Z3032⟩⟩,⟨⟨Z933,Z4252,Z7307,Z933⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5341,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z5805,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3198,(R (R Z6717 u68 68) u70 70),Z3198,Z3198⟩⟩,⟨⟨Z1161,Z4515,(R Z7551 u64 64),Z1161⟩,⟨(R Z1920 u103 103),Z5450,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2679,(R (R Z6060 u28 28) u70 70),Z2679,Z2679⟩,⟨Z3373,(R (R Z6840 u68 68) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3672,(R (R Z7035 u64 64) u70 70),(R u1 Z90 1)⟩,⟨Z1394,Z4724,(R Z7744 u104 104),Z1394⟩,⟨Z2239,Z5581,Z2239,Z2239⟩,⟨(R Z2887 u104 104),Z6434,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u12 Z574 12),Z3862,(R (R Z7180 u10 10) u104 104),(R u12 Z574 12)⟩,⟨(R u93 Z1530 93),Z5265,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),Z5711,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3051,(R Z6600 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z982,Z4310,Z7363,Z982⟩,⟨Z1789,Z5369,Z1789,Z1789⟩,⟨(R u49 Z2577 49),Z5858,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3245,(R (R Z6743 u68 68) u71 71),Z3245,Z3245⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z4542,(R Z7584 u28 28),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5472,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2752,(R (R Z6140 u71 71) u104 104),Z2752,Z2752⟩,⟨Z3462,(R Z6863 u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3718,(R Z7086 u71 71),(R u12 Z161 12)⟩,⟨Z1446,Z5205,Z7776,Z1446⟩,⟨(R u42 (R u12 Z2257 12) 42),Z5607,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨(R u42 Z2965 42),(R Z6516 u28 28),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R Z750 u13 13),Z3885,(R Z7221 u10 10),(R Z750 u13 13)⟩,⟨(R u93 Z1580 93),Z5298,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2477 80),Z5742,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3087,Z6632,Z3087,Z3087⟩⟩,⟨⟨(R u88 Z1026 88),Z4378,Z7492,(R u88 Z1026 88)⟩,⟨Z1825,Z5403,Z1825,Z1825⟩,⟨(R u113 Z2615 113),(R (R Z5962 u10 10) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3299,(R Z6772 u68 68),Z3299,Z3299⟩⟩,⟨⟨(R u29 Z1267 29),Z4574,Z7619,(R u29 Z1267 29)⟩,⟨(R u39 Z2031 39),Z5505,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2780,(R (R Z6202 u10 10) u104 104),Z2780,Z2780⟩,⟨Z3512,(R (R Z6892 u70 70) u71 71),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z3763,(R (R Z7124 u28 28) u71 71),(R u65 Z441 65)⟩,⟨(R u29 Z1474 29),Z5224,(R Z7805 u104 104),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),Z5646,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3002,Z6547,Z3002,Z3002⟩⟩,⟨⟨Z883,Z4219,(R (R Z7257 u10 10) u104 104),Z883⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5314,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2513 113),Z5760,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3104,Z6676,Z3104,Z3104⟩⟩,⟨⟨Z1091,Z4446,(R Z7523 u104 104),Z1091⟩,⟨Z1846,Z5422,Z1846,Z1846⟩,⟨Z2654,(R Z6004 u68 68),Z2654,Z2654⟩,⟨Z3316,(R (R Z6810 u68 68) u104 104),Z3316,Z3316⟩⟩,⟨⟨Z1341,Z4608,(R Z7699 u28 28),Z1341⟩,⟨(R u42 Z2139 42),Z5527,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z2817,(R Z6292 u64 64),Z2817,Z2817⟩,⟨Z3570,(R (R Z6951 u70 70) u104 104),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R Z6962 u70 70),(R u65 Z19 65)⟩,⟨Z1346,Z4620,(R (R Z7706 u28 28) u104 104),Z1346⟩,⟨(R (R u42 (R Z2159 u10 10) 42) u46 46),Z5532,(R (R u42 (R Z2159 u10 10) 42) u46 46),(R (R u42 (R Z2159 u10 10) 42) u46 46)⟩,⟨Z2831,Z6366,Z2831,Z2831⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3774,(R (R Z7137 u71 71) u104 104),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1485 93),Z5231,(R (R Z7811 u64 64) u104 104),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),Z5654,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3011,Z6559,Z3011,Z3011⟩⟩,⟨⟨Z906,Z4235,(R (R Z7268 u10 10) u104 104),Z906⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5325,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2518 113),Z5779,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6688 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z1119 u24 24),Z4471,Z7535,(R Z1119 u24 24)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5429,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2665,(R Z6014 u68 68),Z2665,Z2665⟩,⟨Z3333,(R (R Z6817 u64 64) u68 68),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R (R Z7012 u70 70) u104 104),(R u1 Z38 1)⟩,⟨Z1380,Z4703,(R (R Z7726 u28 28) u64 64),Z1380⟩,⟨Z2219,Z5557,Z2219,Z2219⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6408 u28 28),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z554,Z3843,(R Z7159 u71 71),Z554⟩,⟨(R u29 Z1501 29),Z5252,Z7834,(R u29 Z1501 29)⟩,⟨Z2382,Z5678,Z2382,Z2382⟩,⟨Z3038,Z6582,Z3038,Z3038⟩⟩,⟨⟨Z943,Z4271,Z7325,Z943⟩,⟨Z1735,Z5352,Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z5810,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3208,(R (R Z6725 u68 68) u70 70),Z3208,Z3208⟩⟩,⟨⟨(R Z1172 u24 24),Z4530,Z7557,(R Z1172 u24 24)⟩,⟨Z1936,Z5455,Z1936,Z1936⟩,⟨(R u113 Z2708 113),(R Z6082 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3432,(R (R Z6848 u68 68) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3682,(R (R Z7046 u10 10) u71 71),(R u1 Z101 1)⟩,⟨Z1403,Z4732,Z7750,Z1403⟩,⟨(R u42 Z2244 42),Z5586,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u113 Z2927 113),(R Z6448 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3874,(R Z7202 u10 10),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,Z5272,Z1553,Z1553⟩,⟨(R u109 Z2424 109),Z5716,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3066,(R Z6610 u104 104),Z3066,Z3066⟩⟩,⟨⟨Z988,Z4332,(R Z7373 u104 104),Z988⟩,⟨(R Z1813 u103 103),Z5376,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2588 49),Z5865,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3260,(R (R Z6751 u10 10) u68 68),Z3260,Z3260⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z4548,Z7599,(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u39 Z1981 39),Z5494,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2763,(R Z6156 u71 71),Z2763,Z2763⟩,⟨Z3488,(R Z6869 u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3733,(R Z7091 u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R Z1460 u76 76),Z5211,(R Z7786 u64 64),(R Z1460 u76 76)⟩,⟨Z2274,Z5620,Z2274,Z2274⟩,⟨Z2983,(R Z6528 u28 28),Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4199,(R (R Z7241 u10 10) u28 28),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1592 93),Z5303,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2493 49),Z5747,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3093,Z6647,Z3093,Z3093⟩⟩,⟨⟨Z1042,Z4386,(R Z7500 u64 64),Z1042⟩,⟨Z1830,Z5409,Z1830,Z1830⟩,⟨Z2633,(R Z5980 u68 68),Z2633,Z2633⟩,⟨Z3304,(R (R Z6795 u28 28) u68 68),Z3304,Z3304⟩⟩,⟨⟨(R u93 Z1299 93),Z4582,(R Z7626 u64 64),(R u93 Z1299 93)⟩,⟨(R u39 Z2038 39),Z5510,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2785,(R Z6218 u10 10),Z2785,Z2785⟩,⟨Z3534,(R (R (R Z6900 u64 64) u70 70) u71 71),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R (R (R Z6984 u28 28) u70 70) u104 104),(R u65 Z23 65)⟩,⟨Z1350,Z4680,(R (R Z7710 u28 28) u104 104),Z1350⟩,⟨Z2197,Z5538,Z2197,Z2197⟩,⟨(R Z2837 u103 103),Z6374,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3799,(R Z7141 u71 71),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1489 93),Z5235,Z7819,(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),Z5660,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3021,(R Z6566 u64 64),Z3021,Z3021⟩⟩,⟨⟨Z924,Z4242,(R (R Z7277 u10 10) u64 64),Z924⟩,⟨(R u80 Z1651 80),Z5330,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2523 49),Z5785,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3158,(R Z6699 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u88 Z1132 88),Z4495,(R Z7541 u104 104),(R u88 Z1132 88)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5437,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2672,(R Z6022 u68 68),Z2672,Z2672⟩,⟨Z3341,(R (R Z6832 u28 28) u68 68),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R Z7018 u70 70),(R u1 Z45 1)⟩,⟨(R Z1384 u28 28),Z4708,(R Z7733 u104 104),(R Z1384 u28 28)⟩,⟨Z2225,Z5574,Z2225,Z2225⟩,⟨Z2871,(R Z6418 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z558,Z3855,(R Z7168 u71 71),Z558⟩,⟨(R u29 Z1505 29),Z5256,(R Z7839 u64 64),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z5695,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3044,Z6588,Z3044,Z3044⟩⟩,⟨⟨Z959,Z4280,(R Z7346 u28 28),Z959⟩,⟨(R Z1759 u106 106),Z5358,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2555 113),Z5814,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3229,(R (R Z6735 u68 68) u71 71),Z3229,Z3229⟩⟩,⟨⟨(R u88 Z1179 88),Z4534,(R Z7565 u64 64),(R u88 Z1179 88)⟩,⟨(R Z1945 u46 46),Z5461,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2720 113),(R Z6120 u71 71),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3451,(R (R Z6855 u64 64) u68 68),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3691,(R Z7059 u71 71),(R u65 Z128 65)⟩,⟨Z1409,Z5196,Z7761,Z1409⟩,⟨(R u12 Z2249 12),Z5598,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2942,(R (R Z6502 u28 28) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),Z3878,(R Z7208 u10 10),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1557 29),Z5276,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z5722,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3080,(R Z6616 u104 104),Z3080,Z3080⟩⟩,⟨⟨Z999,Z4352,(R Z7382 u64 64),Z999⟩,⟨Z1818,Z5380,Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z5869,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3292,(R (R (R Z6756 u10 10) u68 68) u104 104),Z3292,Z3292⟩⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z4553,(R Z7607 u104 104),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u39 Z1987 39),Z5498,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2771,(R (R Z6168 u64 64) u71 71),Z2771,Z2771⟩,⟨Z3495,(R Z6874 u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3741,(R (R Z7099 u71 71) u104 104),(R Z270 u8 8)⟩,⟨(R Z1464 u76 76),Z5217,(R Z7798 u104 104),(R Z1464 u76 76)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5638,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z2993 u106 106),Z6535,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4207,(R (R Z7245 u10 10) u28 28),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1604,Z5307,Z1604,Z1604⟩,⟨(R u113 Z2506 113),Z5751,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3097,Z6654,Z3097,Z3097⟩⟩,⟨⟨(R u29 Z1057 29),Z4414,(R Z7515 u28 28),(R u29 Z1057 29)⟩,⟨Z1834,Z5413,Z1834,Z1834⟩,⟨Z2647,(R Z5992 u68 68),Z2647,Z2647⟩,⟨Z3308,(R Z6799 u68 68),Z3308,Z3308⟩⟩,⟨⟨(R (R Z1328 u10 10) u28 28),Z4587,(R Z7688 u28 28),(R (R Z1328 u10 10) u28 28)⟩,⟨(R Z2056 u8 8),Z5517,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2796,Z6238,Z2796,Z2796⟩,⟨Z3542,(R (R Z6907 u10 10) u70 70),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R Z6994 u70 70),(R u65 Z27 65)⟩,⟨Z1355,Z4690,(R Z7714 u28 28),Z1355⟩,⟨Z2205,Z5542,Z2205,Z2205⟩,⟨Z2841,Z6384,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z516 12),Z3813,(R (R Z7146 u71 71) u104 104),(R u12 Z516 12)⟩,⟨(R u93 Z1493 93),Z5241,Z7825,(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z5667,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3029,(R Z6571 u104 104),Z3029,Z3029⟩⟩,⟨⟨Z930,Z4248,(R Z7285 u10 10),Z930⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5336,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z5802,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6712 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z1146 u70 70),Z4510,(R (R Z7545 u64 64) u104 104),(R Z1146 u70 70)⟩,⟨(R u109 Z1905 109),Z5445,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2676,(R (R Z6036 u10 10) u70 70),Z2676,Z2676⟩,⟨Z3357,(R (R Z6836 u28 28) u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3653,(R Z7029 u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1389,Z4716,(R Z7741 u104 104),Z1389⟩,⟨Z2236,Z5578,Z2236,Z2236⟩,⟨(R u88 Z2879 88),Z6428,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z562 u76 76),Z3859,(R (R Z7177 u10 10) u28 28),(R Z562 u76 76)⟩,⟨(R u29 Z1509 29),Z5262,(R Z7848 u64 64),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5701,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3048,Z6596,Z3048,Z3048⟩⟩,⟨⟨Z971,Z4300,Z7355,Z971⟩,⟨(R Z1763 u106 106),Z5364,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2574,Z5854,Z2574,Z2574⟩,⟨(R Z3235 u64 64),(R (R (R Z6740 u68 68) u71 71) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u88 Z1228 88),Z4539,(R Z7581 u28 28),(R u88 Z1228 88)⟩,⟨Z1956,Z5467,Z1956,Z1956⟩,⟨Z2748,(R Z6134 u71 71),Z2748,Z2748⟩,⟨Z3456,(R (R Z6859 u68 68) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3710,(R (R Z7067 u64 64) u71 71),(R u12 Z150 12)⟩,⟨Z1440,Z5202,(R Z7771 u104 104),Z1440⟩,⟨(R u42 Z2254 42),Z5604,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u42 Z2958 42),(R Z6510 u28 28),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z3882,(R (R Z7216 u10 10) u28 28),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),Z5282,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2471 80),Z5739,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3084,(R (R Z6628 u64 64) u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u88 Z1020 88),Z4364,(R Z7391 u64 64),(R u88 Z1020 88)⟩,⟨Z1822,Z5387,Z1822,Z1822⟩,⟨(R u113 Z2612 113),(R (R Z5956 u68 68) u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3296,(R (R Z6760 u10 10) u68 68),Z3296,Z3296⟩⟩,⟨⟨Z1254,Z4566,Z7614,Z1254⟩,⟨(R u39 Z1998 39),Z5502,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2777,(R (R Z6190 u10 10) u28 28),Z2777,Z2777⟩,⟨Z3505,(R (R (R Z6884 u10 10) u70 70) u71 71),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z421 1),Z3760,(R (R Z7106 u64 64) u71 71),(R u1 Z421 1)⟩,⟨(R u29 Z1470 29),Z5221,(R (R Z7802 u64 64) u104 104),(R u29 Z1470 29)⟩,⟨(R u45 Z2302 45),Z5643,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2997 u106 106),Z6542,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4214,(R Z7251 u10 10),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5311,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2510 113),Z5757,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3101,Z6668,Z3101,Z3101⟩⟩,⟨⟨(R u93 Z1082 93),Z4426,(R Z7519 u28 28),(R u93 Z1082 93)⟩,⟨Z1838,Z5418,Z1838,Z1838⟩,⟨Z2651,(R (R Z5998 u68 68) u104 104),Z2651,Z2651⟩,⟨Z3313,(R (R Z6805 u64 64) u68 68),Z3313,Z3313⟩⟩,⟨⟨Z1335,Z4602,(R (R Z7696 u28 28) u64 64),Z1335⟩,⟨(R u109 Z2122 109),Z5521,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u39 Z2803 39),Z6270,(R u39 Z2803 39),(R u39 Z2803 39)⟩,⟨Z3566,(R Z6946 u70 70),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7003 u70 70),(R u65 Z32 65)⟩,⟨Z1359,Z4696,(R Z7719 u28 28),Z1359⟩,⟨Z2212,Z5553,Z2212,Z2212⟩,⟨(R (R Z2862 u24 24) u64 64),Z6396,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z524,Z3827,(R Z7152 u71 71),Z524⟩,⟨(R u93 Z1497 93),Z5246,(R Z7829 u64 64),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),Z5674,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3033,Z6576,Z3033,Z3033⟩⟩,⟨⟨Z934,Z4256,Z7311,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5342,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z5806,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3202,(R (R Z6718 u68 68) u70 70),Z3202,Z3202⟩⟩,⟨⟨Z1167,Z4516,Z7552,Z1167⟩,⟨Z1924,Z5451,Z1924,Z1924⟩,⟨Z2680,(R Z6062 u70 70),Z2680,Z2680⟩,⟨Z3375,(R Z6841 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R (R Z7037 u10 10) u71 71),(R u1 Z91 1)⟩,⟨Z1395,Z4726,(R Z7746 u104 104),Z1395⟩,⟨Z2240,Z5582,Z2240,Z2240⟩,⟨Z2893,Z6436,Z2893,Z2893⟩⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u16 16),Z3864,(R Z7181 u10 10),(R (R u12 (R Z587 u10 10) 12) u16 16)⟩,⟨(R u93 Z1531 93),Z5266,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),Z5712,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3052,(R Z6602 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z983,Z4323,Z7364,Z983⟩,⟨Z1799,Z5370,Z1799,Z1799⟩,⟨(R u49 Z2578 49),Z5859,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3246,(R (R Z6744 u68 68) u71 71),Z3246,Z3246⟩⟩,⟨⟨(R u88 Z1234 88),Z4543,(R Z7585 u28 28),(R u88 Z1234 88)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5475,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2754,(R Z6146 u71 71),Z2754,Z2754⟩,⟨Z3463,(R Z6864 u68 68),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3719,(R (R Z7087 u71 71) u104 104),(R Z164 u8 8)⟩,⟨Z1448,Z5206,Z7777,Z1448⟩,⟨(R u42 (R u12 Z2258 12) 42),Z5611,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨Z2968,(R Z6518 u28 28),Z2968,Z2968⟩⟩,⟨⟨(R u80 Z756 80),Z3886,(R Z7223 u10 10),(R u80 Z756 80)⟩,⟨(R u93 Z1582 93),Z5299,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2480 80),Z5743,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3088,Z6634,Z3088,Z3088⟩⟩,⟨⟨(R u88 Z1028 88),Z4379,(R Z7493 u104 104),(R u88 Z1028 88)⟩,⟨Z1826,Z5404,Z1826,Z1826⟩,⟨(R u113 Z2616 113),(R Z5966 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3300,(R Z6774 u68 68),Z3300,Z3300⟩⟩,⟨⟨(R u93 Z1281 93),Z4575,Z7620,(R u93 Z1281 93)⟩,⟨(R u39 Z2032 39),Z5506,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2781,(R (R Z6204 u10 10) u104 104),Z2781,Z2781⟩,⟨Z3527,(R (R (R Z6893 u70 70) u71 71) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z446 65),Z3764,(R (R (R Z7127 u28 28) u64 64) u71 71),(R u65 Z446 65)⟩,⟨(R u29 Z1476 29),Z5225,(R (R Z7807 u64 64) u104 104),(R u29 Z1476 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z5647,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3003,Z6548,Z3003,Z3003⟩⟩,⟨⟨Z894,Z4220,(R Z7260 u10 10),Z894⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5316,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2514 113),Z5774,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3105,Z6680,Z3105,Z3105⟩⟩,⟨⟨Z1095,Z4451,Z7525,Z1095⟩,⟨Z1847,Z5425,Z1847,Z1847⟩,⟨Z2659,(R Z6006 u68 68),Z2659,Z2659⟩,⟨Z3317,(R Z6811 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z1342,Z4611,(R Z7700 u28 28),Z1342⟩,⟨(R u42 Z2144 42),Z5528,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2818,Z6350,Z2818,Z2818⟩,⟨Z3572,(R Z6953 u70 70),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37013 ok37013)
