import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s28321 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408183) (lf 6789149506826970382372) (lf 155653)) (node (lf 105014031999119) (lf 810733703155580956) (lf 105014031999119) (lf 105014031999119)) (node (lf 1035945575462789314) (lf 963886876812034132) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 123709958095064) (lf 1107962482066194444) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 13490004103) (lf 3244397) (lf 8781623057767711047736) (lf 13490004103)) (node (lf 59926403964965) (lf 864777998329970718) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827885064449117683724) (lf 137998775877654) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080992019110461640) (lf 9002749776382260445198) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013707411) (lf 1008911876090257472) (lf 9076870055333542608976) (lf 12013707411)) (node (lf 34638441930791) (lf 8855301942174068244526) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632900) (lf 1044953871208480856) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 7305793440084505690132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759301653) (lf 7084360455804573614104) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074909) (lf 1080963974583681078) (lf 4094074909) (lf 4094074909)) (node (lf 123709622509781) (lf 7305649318299359805448) (lf 123709622509781) (lf 123709622509781)) (node (lf 8389533793) (lf 8707836062781040951318) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1089541) (lf 3211591) (lf 8560172045895129923620) (lf 1089541)) (node (lf 6509830173) (lf 918820091125661724) (lf 6509830173) (lf 6509830173)) (node (lf 48933703852101) (lf 698136016694919176) (lf 48933703852101) (lf 48933703852101)) (node (lf 8929278100447367282850) (lf 8707754992490189996044) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5167620109) (lf 3539327) (lf 9002902928456405270596) (lf 5167620109)) (node (lf 11142328850567594852366) (lf 8855401012569777553438) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854109071898132620) (lf 127553751547936) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080994218402152652) (lf 8560181040999756775438) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 99516339626131) (lf 112158508154947) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 8855446057362144362542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406084) (lf 1108019656671526939) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986667575) (lf 8707908119275567382548) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092911641) (lf 864774699795087384) (lf 48932092911641) (lf 48932092911641)) (node (lf 4228309039) (lf 954868682440998976) (lf 4228309039) (lf 4228309039)) (node (lf 614427) (lf 7674728314962298044424) (lf 614427) (lf 614427)) (node (lf 3293449) (lf 1098968476816801824) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3359055) (lf 8781713118765142343716) (lf 13221601413)) (node (lf 99517413499013) (lf 1080949680932519964) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514274869385) (lf 1130531058946473992) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 9076861010750892507148) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154239499) (lf 900805692213452828) (lf 9003074065242245660740) (lf 3154239499)) (node (lf 131954281660588) (lf 864785694911365164) (lf 131954281660588) (lf 131954281660588)) (node (lf 62127843434573) (lf 1130512369261789222) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317913796782) (lf 8781713106670514438158) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1237015) (lf 131954482577520) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 900818889976905780) (lf 12953526453) (lf 12953526453)) (node (lf 135804250415315) (lf 5534689829625983565832) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986815065) (lf 6789140491931134230550) (lf 7986815065) (lf 7986815065))) (node (node (lf 972861642219094152) (lf 963853891463200792) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575609) (lf 109959484915784) (lf 12953575609) (lf 12953575609)) (node (lf 9224371956932425629850) (lf 8781587002582412951560) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 1107986671322202144) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3539287) (lf 7969876246530466807864) (lf 10134560903)) (node (lf 1515685) (lf 783713205037154334) (lf 1515685) (lf 1515685)) (node (lf 7969930299079227113608) (lf 1130538755796418572) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 891790796242812942) (lf 15638257863) (lf 15638257863))) (node (node (lf 2214715401) (lf 86869740642334) (lf 8781713137456840015942) (lf 2214715401)) (node (lf 64324987297813) (lf 963864886579478572) (lf 64324987297813) (lf 64324987297813)) (node (lf 131955422757064) (lf 891820483057057819) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192107241) (lf 936830091722489876) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782161559) (lf 7084261376612771282968) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564851) (lf 864791192469504054) (lf 1564851) (lf 1564851)) (node (lf 9076770979996205891734) (lf 8559964864919107715080) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056435) (lf 9076626829067826954262) (lf 2056435) (lf 2056435))) (node (node (lf 85837127663781805736280076) (lf 711654511353249820) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907840344261) (lf 8855392030659290234956) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054863) (lf 9076897037348888281096) (lf 6376054863) (lf 6376054863)) (node (lf 3162407) (lf 1044949469739221024) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 7969741127546529169444) (lf 1106053)) (node (lf 999903581552459926) (lf 7527136358968959959068) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035945575395639430) (lf 1008923972597448790) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 843877) (lf 7305739392490930634764) (lf 843877) (lf 843877))) (node (node (lf 13490135177) (lf 3539315) (lf 9003056044246666379320) (lf 13490135177)) (node (lf 11068532865973856059404) (lf 900806795214782494) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306155323595) (lf 1130512368188047382) (lf 130306155323595) (lf 130306155323595)) (node (lf 15772246187) (lf 8560117990604973473806) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 107215269625920) (lf 9003056061838852423768) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 900815588220796974) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771155) (lf 1130538760896692312) (lf 134704738771155) (lf 134704738771155)) (node (lf 8389566517) (lf 9076680871163843870740) (lf 8389566517) (lf 8389566517))) (node (node (lf 48930482233367) (lf 7084369463003828371480) (lf 48930482233367) (lf 48930482233367)) (node (lf 8389107741) (lf 7822338327135587500096) (lf 8389107741) (lf 8389107741)) (node (lf 119311441666201) (lf 7305658325498614562824) (lf 119311441666201) (lf 119311441666201)) (node (lf 794689) (lf 9003056025554968707094) (lf 794689) (lf 794689)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 9076689887159191650340) (lf 4630585349)) (node (lf 303139) (lf 918820094212669468) (lf 303139) (lf 303139)) (node (lf 48933166948361) (lf 1130485978969063432) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258181) (lf 9076734909961325903884) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049483) (lf 864774695835664408) (lf 8707800059272789360708) (lf 95118293049483)) (node (lf 12819226767) (lf 1008893186271871006) (lf 12819226767) (lf 12819226767)) (node (lf 44535523106831) (lf 138005084799008) (lf 44535523106831) (lf 44535523106831)) (node (lf 1067481769849749676) (lf 8781587005880947834894) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108525703317) (lf 8322138179) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362543159) (lf 1080959576537169966) (lf 4362543159) (lf 4362543159)) (node (lf 65426915254343) (lf 6789032397843495747592) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928259766) (lf 738672804677025814) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 84628054252200188107194376) (lf 8855337958876459368472) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341871) (lf 8855446067257749012544) (lf 8523341871) (lf 8523341871)) (node (lf 1810635) (lf 8781532959386884407304) (lf 1810635) (lf 1810635)) (node (lf 3408145) (lf 936839987327189024) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1105927) (lf 3490127) (lf 7969930279830390702118) (lf 1105927)) (node (lf 10847144912192639614982) (lf 7527046288075924013086) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107668906183) (lf 1107970729612066824) (lf 128107668906183) (lf 128107668906183)) (node (lf 15369543845) (lf 7969660050658608447502) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863667727) (lf 963856087936163868) (lf 8707800060372300988486) (lf 43433863667727)) (node (lf 12282405043) (lf 900814491796176940) (lf 12282405043) (lf 12282405043)) (node (lf 7583965263) (lf 1130537658029604902) (lf 7583965263) (lf 7583965263)) (node (lf 131407344877742) (lf 9076897040647423164430) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832447000599) (lf 10939777148) (lf 47832447000599) (lf 47832447000599)) (node (lf 864792845495992472) (lf 1008905279020580916) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804250415303) (lf 7305577260705321746440) (lf 135804250415303) (lf 135804250415303)) (node (lf 958553) (lf 7969732112650693017622) (lf 958553) (lf 958553))) (node (node (lf 1269787) (lf 1008889887871205400) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 954873080621727816) (lf 614467) (lf 614467)) (node (lf 8389369941) (lf 8707836055084459556872) (lf 8389369941) (lf 8389369941)) (node (lf 3522845) (lf 1044942872669356064) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 7674737348549831868472) (lf 11208351879)) (node (lf 15637880997) (lf 810734802801426462) (lf 15637880997) (lf 15637880997)) (node (lf 8560262142083443753096) (lf 1130531059349127182) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781959) (lf 1062927584633028622) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435924489) (lf 95665833664558) (lf 9076897071433748742214) (lf 5435924489)) (node (lf 101716973625493) (lf 1080958476891324460) (lf 101716973625493) (lf 101716973625493)) (node (lf 7718215763) (lf 1044942876092203076) (lf 7718215763) (lf 7718215763)) (node (lf 16175194345) (lf 1098959680723746836) (lf 16175194345) (lf 16175194345))) (node (node (lf 100615985488007) (lf 8264852997332330070040) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466539) (lf 900819989488533558) (lf 1466539) (lf 1466539)) (node (lf 48934106603593) (lf 9076473698983914684424) (lf 48934106603593) (lf 48934106603593)) (node (lf 115457101795695841518534718) (lf 8560172038198548529174) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 121508719730837) (lf 7895981168451274506268) (lf 121508719730837) (lf 121508719730837)) (node (lf 7822338331541218279556) (lf 1080976069211586636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6375989279) (lf 8707502790911056789516) (lf 6375989279) (lf 6375989279)) (node (lf 3326247) (lf 1044953867785797664) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 7674674287159932289060) (lf 1138823)) (node (lf 2214846493) (lf 8855301932278463594524) (lf 2214846493) (lf 2214846493)) (node (lf 57729259987013) (lf 117656200904790) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892581) (lf 8707691942095406694412) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3219847) (lf 9003083065844430651448) (lf 11476770955)) (node (lf 12684992653) (lf 918821193724297246) (lf 12684992653) (lf 12684992653)) (node (lf 130306155323589) (lf 1130538756467507222) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930637) (lf 9076626824669780443150) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46732801155093) (lf 918844280247222339) (lf 9076897081329353392216) (lf 46732801155093)) (node (lf 135802102669463) (lf 963865983540903982) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510599237829) (lf 1130537662458789992) (lf 121510599237829) (lf 121510599237829)) (node (lf 134706416615636) (lf 8707754996888236507156) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 18143619751945) (lf 819738703521300504) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685058221) (lf 963875879145553984) (lf 12685058221) (lf 12685058221)) (node (lf 123709622395033) (lf 7674674271766769500168) (lf 123709622395033) (lf 123709622395033)) (node (lf 3293443) (lf 9076897045045469675542) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 8781587017975575740452) (lf 4630683653)) (node (lf 1368227) (lf 954848891231698972) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 1130494775062216712) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 9002983962463372509196) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835717) (lf 954846689523949592) (lf 8560262135479863541828) (lf 112711552835717)) (node (lf 12953444525) (lf 86869875327006) (lf 12953444525) (lf 12953444525)) (node (lf 61028197523471) (lf 138005219033120) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574799) (lf 8707836058382994440206) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108525670533) (lf 116556554731587) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825639449) (lf 819754096684089396) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 9076428662987640897544) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 891795194289324054) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094462601) (lf 918817895189413912) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575583) (lf 1080969472141819968) (lf 12953575583) (lf 12953575583)) (node (lf 1827019) (lf 7969885227341442498568) (lf 1827019) (lf 1827019)) (node (lf 3195157) (lf 882806686598234144) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 8707836071577133973542) (lf 4764803079)) (node (lf 1368229) (lf 774706005648179230) (lf 1368229) (lf 1368229)) (node (lf 128107132035269) (lf 137998104789004) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 7674521152677973508110) (lf 7047274535) (lf 7047274535))) (node (node (lf 86871016292486) (lf 810734798842003486) (lf 8560262136579375169606) (lf 86871016292486)) (node (lf 16308953267) (lf 7896125292435443646508) (lf 16308953267) (lf 16308953267)) (node (lf 6510223433) (lf 1130517868027969592) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946257) (lf 7969669061156398088212) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 87421443301523) (lf 7084252369413516525592) (lf 87421443301523) (lf 87421443301523)) (node (lf 516139) (lf 1080962874937835572) (lf 516139) (lf 516139)) (node (lf 118211661586583) (lf 8781316786604770230280) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852466233) (lf 7674593214670058078230) (lf 7852466233) (lf 7852466233))) (node (node (lf 1302683) (lf 6346391615862070296604) (lf 1302683) (lf 1302683)) (node (lf 1663171) (lf 8855446071655795523656) (lf 1663171) (lf 1663171)) (node (lf 8389369885) (lf 8707908112678497615880) (lf 8389369885) (lf 8389369885)) (node (lf 3473695) (lf 936857579513495584) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 7969930289725995352120) (lf 13356032135)) (node (lf 1908873) (lf 819742002056183838) (lf 1908873) (lf 1908873)) (node (lf 13758980235) (lf 1130494775867523092) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 6125057700878335901710) (lf 1908841) (lf 1908841))) (node (node (lf 10035389081661311385608) (lf 900819985864613942) (lf 9002983999846767853648) (lf 10035389081661311385608)) (node (lf 6936804533563976614036) (lf 810743598894448686) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 1107993270875504708) (lf 16309215443) (lf 16309215443)) (node (lf 16175145169) (lf 8560027921910960783380) (lf 16175145169) (lf 16175145169))) (node (node (lf 7895918115861830975622) (lf 8264916047727113371672) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056347) (lf 100064014483510) (lf 2056347) (lf 2056347)) (node (lf 5973401673) (lf 891787497707929608) (lf 5973401673) (lf 5973401673)) (node (lf 1040497) (lf 7674737329858134196246) (lf 1040497) (lf 1040497))) (node (node (lf 990895282651873428) (lf 8264925057125391384604) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630279) (lf 1080981565829988430) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 738667307118886924) (lf 14967038111) (lf 14967038111)) (node (lf 3506477) (lf 1108004263508508704) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 8781478931584518651940) (lf 1204363)) (node (lf 6509830175) (lf 7822320292945868685340) (lf 6509830175) (lf 6509830175)) (node (lf 44535120453641) (lf 131949852065904) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990887) (lf 7969876222341210996748) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 3383707) (lf 7969885260326791331908) (lf 13624500363)) (node (lf 1433647) (lf 86869740732446) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 138001057775648) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 8707745986390446866446) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 83418980840614172431630340) (lf 109959619084355) (lf 9076897090125446414440) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 95665967972398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771093) (lf 1108015258624950299) (lf 134704738771093) (lf 134704738771093)) (node (lf 134705476960436) (lf 8707800032884510294036) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 48929945329673) (lf 7896071238244798824472) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592311) (lf 105561572622400) (lf 4362592311) (lf 4362592311)) (node (lf 761939) (lf 8781478916191355863048) (lf 761939) (lf 761939)) (node (lf 3547567) (lf 891802890870751264) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3440973) (lf 8707836070477622345764) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 8855446047466539712540) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99135754527527676485861384) (lf 1130512367248523272) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443580645) (lf 9003056020057410568204) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891447050372) (lf 83571339976728) (lf 9076770969544670511172) (lf 918828891447050372)) (node (lf 1581229) (lf 810742499248603180) (lf 1581229) (lf 1581229)) (node (lf 100949364644900102929465358) (lf 1062939682415673380) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 61030076637231) (lf 8707908115977032499214) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 7822230220957885309074) (lf 123153624596547) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107974297) (lf 864790092957876276) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511405016791359471638) (lf 8707502788712033533960) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986913337) (lf 1062931982679539734) (lf 7986913337) (lf 7986913337))) (node (node (lf 119307280490633) (lf 83571205849112) (lf 119307280490633) (lf 119307280490633)) (node (lf 864796144030826654) (lf 918844283468480584) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2056403) (lf 9076689871766028861448) (lf 2056403) (lf 2056403)) (node (lf 3375385) (lf 1044936275599491104) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617434119) (lf 3359063) (lf 9076861025044543668262) (lf 2617434119)) (node (lf 1368201) (lf 7895990176750040891422) (lf 1368201) (lf 1368201)) (node (lf 128106595131529) (lf 1130531059214909452) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 738668406630514702) (lf 7986798631) (lf 7986798631))) (node (node (lf 783713206178758790) (lf 918821190502998046) (lf 9076770970644182138950) (lf 783713206178758790)) (node (lf 33538930286629) (lf 94566322126892) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085556937) (lf 1130533261190987832) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584194665) (lf 738671705165398036) (lf 7584194665) (lf 7584194665))) (node (node (lf 100615985504407) (lf 702645113075236888) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548467) (lf 864791189248278582) (lf 1548467) (lf 1548467)) (node (lf 135804116066455) (lf 6124994647185017716744) (lf 135804116066455) (lf 135804116066455)) (node (lf 7047159865) (lf 7674674279463350894614) (lf 7047159865) (lf 7047159865))) (node (node (lf 18143888187405) (lf 711654508266242076) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 1080973870188331080) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832804045) (lf 8781713103371979554824) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 1071965570347876384) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4899151881) (lf 3178857) (lf 9002947957855609290808) (lf 4899151881)) (node (lf 11611234443) (lf 7822284265248361283614) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 1062934734143586324) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 7674584203072756809742) (lf 16175145191) (lf 16175145191))) (node (node (lf 1225023081257467912) (lf 105558351306816) (lf 9003056057440805912656) (lf 1225023081257467912)) (node (lf 9002857884217955877012) (lf 819750798149206062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610181) (lf 1062958374113345606) (lf 64327403610181) (lf 64327403610181)) (node (lf 111830139851395719213236274) (lf 7969822183543728963604) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7896026205551422750854) (lf 8264925054926368129048) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575917) (lf 963870384271835190) (lf 4362575917) (lf 4362575917)) (node (lf 48933972287513) (lf 1062924286098145288) (lf 48933972287513) (lf 48933972287513)) (node (lf 8523751489) (lf 8560226081394077073430) (lf 8523751489) (lf 8523751489))) (node (node (lf 86441664234464075638292494) (lf 7379508363183486566428) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 98530627489893313900199942) (lf 123153758814286) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025179345) (lf 972854491231813644) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522863) (lf 1108015258624950304) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 7231871364596804927524) (lf 155655)) (node (lf 122606218043535) (lf 810733703289798684) (lf 122606218043535) (lf 122606218043535)) (node (lf 963880284776317062) (lf 1080980467123880020) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 123709958095056) (lf 6789140486433576091660) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 10268778629) (lf 3285391) (lf 9002983986652628320312) (lf 10268778629)) (node (lf 59927477723173) (lf 7527172388865490616350) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114947084) (lf 1130494776001740822) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 9076536752677232869390) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161191059) (lf 1080969471201927232) (lf 9076897076931306881104) (lf 14161191059)) (node (lf 31339772698647) (lf 864786794288775214) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762089264516544363790356) (lf 1130531064315183192) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 7674728321559367811092) (lf 2007157) (lf 2007157))) (node (node (lf 48929945346069) (lf 7379508360984463310872) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107765) (lf 100064014860342) (lf 8389107765) (lf 8389107765)) (node (lf 119311441764505) (lf 7674584199774221926408) (lf 119311441764505) (lf 119311441764505)) (node (lf 8389533761) (lf 8781623039076013375510) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 872488965) (lf 3227975) (lf 7674737337554715590692) (lf 872488965)) (node (lf 4362346521) (lf 7822338307344378200092) (lf 4362346521) (lf 4362346521)) (node (lf 57729796874309) (lf 1130481580922486792) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876069) (lf 9002902897670079692812) (lf 1876069) (lf 1876069))) (node (node (lf 5167751181) (lf 702645109250031640) (lf 9076689904751377694788) (lf 5167751181)) (node (lf 11745452175) (lf 963857189998084126) (lf 11745452175) (lf 11745452175)) (node (lf 8707854107422429315212) (lf 138004279394336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994218402152620) (lf 9076689875064563744782) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117108525670547) (lf 112158642372675) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 1008901982364893230) (lf 1515577) (lf 1515577)) (node (lf 8117540287063797563540) (lf 1108019657007087732) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69826975031351) (lf 9076843000750429503508) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 48932092846089) (lf 900803493592891416) (lf 48932092846089) (lf 48932092846089)) (node (lf 4228309023) (lf 954868682575216704) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608356753915930) (lf 7969876220142187741192) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326217) (lf 1107975676205760544) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3408207) (lf 9076861023945032040484) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 85770363699228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013063) (lf 1062934733338279944) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676901) (lf 666610812324053006) (lf 15906676901) (lf 15906676901))) (node (node (lf 3154370575) (lf 918820090991370268) (lf 9076861041537218084932) (lf 3154370575)) (node (lf 3691421747) (lf 7527172396562072010796) (lf 3691421747) (lf 3691421747)) (node (lf 5436465229) (lf 1130522264866586662) (lf 5436465229) (lf 5436465229)) (node (lf 1080995317913796782) (lf 9076861011850404134926) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 47830433718291) (lf 131952335110256) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115288703129) (lf 7822338320538517733428) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441748119) (lf 666607513789169672) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986815033) (lf 7231862349700968775702) (lf 7986815033) (lf 7986815033))) (node (node (lf 7969822186296669536392) (lf 963853891597418520) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115624304824) (lf 109959619133512) (lf 106115624304824) (lf 106115624304824)) (node (lf 1810525) (lf 9002947931467330224136) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 891820483057057824) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3211609) (lf 8560172056890246201400) (lf 11208302727)) (node (lf 1351817) (lf 7084360459103108497438) (lf 1351817) (lf 1351817)) (node (lf 8560226109437932765320) (lf 85221680873486) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 936826793187606542) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435940873) (lf 86869874860062) (lf 9003074066341757288518) (lf 5435940873)) (node (lf 93091568025198314593337364) (lf 8855446056262632734764) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131956429430984) (lf 1130512371275055172) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192107217) (lf 972858889278324756) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 100615985488019) (lf 7379409281792660979736) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564843) (lf 7896107283534492270646) (lf 1564843) (lf 1564843)) (node (lf 9076798002144061472918) (lf 8707538817509052563464) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056427) (lf 7305793441184017317910) (lf 2056427) (lf 2056427))) (node (node (lf 85837127663780156267462668) (lf 711654511487467548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 112713432342661) (lf 954875279510765644) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604055) (lf 639588115048153100) (lf 8523604055) (lf 8523604055)) (node (lf 3211559) (lf 1071971067906097184) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 8560036937906308562980) (lf 1138821)) (node (lf 999903581552459918) (lf 864776895597117468) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1646665) (lf 1008923972731666518) (lf 1646665) (lf 1646665)) (node (lf 827427) (lf 7674674273965792755724) (lf 827427) (lf 827427))) (node (node (lf 900803497552822404) (lf 3252619) (lf 9076843020541638803512) (lf 900803497552822404)) (node (lf 11611234445) (lf 900806795349000222) (lf 11611234445) (lf 11611234445)) (node (lf 114912724082829) (lf 1130531059885998102) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234301610) (lf 8707691943194918322190) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 105564056043584) (lf 9076843038133824847960) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 8855337970971087274030) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307530389) (lf 1062977065811017832) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852433461) (lf 7674737328758622568468) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759301641) (lf 7896026202248525037592) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559221) (lf 918839885421969472) (lf 12953559221) (lf 12953559221)) (node (lf 123709622493385) (lf 8707610875103090622472) (lf 123709622493385) (lf 123709622493385)) (node (lf 3187075) (lf 9076843001849941131286) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3375433) (lf 7969930278730879074340) (lf 2483134469)) (node (lf 319523) (lf 1080949679992717340) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 85221278220296) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 8560262104693537964044) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479093899) (lf 900803493190197272) (lf 8781587035567761784900) (lf 112710479093899)) (node (lf 16040452239) (lf 1008893186406088734) (lf 16040452239) (lf 16040452239)) (node (lf 61028331806735) (lf 135247849324571) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994217999302828) (lf 9002947934765865107470) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 117108257235077) (lf 8456355907) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655833) (lf 95665968349230) (lf 3825655833) (lf 3825655833)) (node (lf 48934106488855) (lf 7674476113383164837896) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805928128694) (lf 747680004065984534) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 84122774184073) (lf 900803496679899160) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341855) (lf 1008911877969543232) (lf 8523341855) (lf 8523341855)) (node (lf 2056413) (lf 9002893888271801679880) (lf 2056413) (lf 2056413)) (node (lf 3440913) (lf 972868784883023904) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1006706695) (lf 3539279) (lf 8560226090190170095654) (lf 1006706695)) (node (lf 12282355879) (lf 774706002561171486) (lf 12282355879) (lf 12282355879)) (node (lf 119310502125705) (lf 1130538755527983112) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892455) (lf 675618011578810382) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 1080949679992627228) (lf 8781587036667273412678) (lf 96217938911371)) (node (lf 12148170899) (lf 900814491930394668) (lf 12148170899) (lf 12148170899)) (node (lf 5436448841) (lf 1130538757541249062) (lf 5436448841) (lf 5436448841)) (node (lf 1974385) (lf 675621310113693716) (lf 1974385) (lf 1974385))) (node (node (lf 47832447049751) (lf 8456732739) (lf 47832447049751) (lf 47832447049751)) (node (lf 516157) (lf 954862085371232308) (lf 516157) (lf 516157)) (node (lf 119311441649815) (lf 7969660047360073564168) (lf 119311441649815) (lf 119311441649815)) (node (lf 958521) (lf 8560027923010472411158) (lf 958521) (lf 958521))) (node (node (lf 237595) (lf 1080947481775046680) (lf 237595) (lf 237595)) (node (lf 680003) (lf 8265105225299742343240) (lf 680003) (lf 680003)) (node (lf 6241820701) (lf 8781623031379431981064) (lf 6241820701) (lf 6241820701)) (node (lf 3359007) (lf 1062957271447273504) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3473755) (lf 7969885253729721565240) (lf 13355835527)) (node (lf 15637717129) (lf 7896026205547059920926) (lf 15637717129) (lf 15637717129)) (node (lf 1663051) (lf 1062934733740933134) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 1071934784021987342) (lf 16577781927) (lf 16577781927))) (node (node (lf 5436088333) (lf 900818886352986164) (lf 8560262142076933308496) (lf 5436088333)) (node (lf 134702591025317) (lf 1080958477025542188) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 1130531062973005892) (lf 14430150867) (lf 14430150867)) (node (lf 16175194321) (lf 1107966880112705556) (lf 16175194321) (lf 16175194321))) (node (node (lf 118208171532423) (lf 8855148807692109463576) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466523) (lf 918834387863830582) (lf 1466523) (lf 1466523)) (node (lf 5973401685) (lf 738665108095631368) (lf 5973401685) (lf 5973401685)) (node (lf 1040509) (lf 8707745990788493377558) (lf 1040509) (lf 1040509))) (node (node (lf 121508719730829) (lf 8855211860285916020764) (lf 121508719730829) (lf 121508719730829)) (node (lf 8412634141899923931268) (lf 112158642765900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523603999) (lf 8781289767206029213708) (lf 8523603999) (lf 8523603999)) (node (lf 3375405) (lf 1062968266563715104) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 7969822192339821985828) (lf 1204359)) (node (lf 2214846489) (lf 864776898684125212) (lf 2214846489) (lf 2214846489)) (node (lf 40136939708425) (lf 1080987064193646688) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 9002839847275296391180) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3416479) (lf 9076870042139403075640) (lf 13624254603)) (node (lf 15906218125) (lf 963857187447881758) (lf 15906218125) (lf 15906218125)) (node (lf 114912724033677) (lf 91269867290656) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930605) (lf 7305793436785970806798) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46732801187861) (lf 109956397858883) (lf 9003074085033454960744) (lf 46732801187861)) (node (lf 135801968418967) (lf 1008901980485697582) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510599237781) (lf 1130538761970434152) (lf 121510599237781) (lf 121510599237781)) (node (lf 134706416615604) (lf 9076689878363098628116) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 31338296188949) (lf 7527136356769936703512) (lf 31338296188949) (lf 31338296188949)) (node (lf 12685058205) (lf 1008911876090347584) (lf 12685058205) (lf 12685058205)) (node (lf 8265118743802991411352) (lf 7969822176946659196936) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3449251) (lf 747687700647411744) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 3539273) (lf 9002947946860493013028) (lf 4630814725)) (node (lf 1400995) (lf 954848891365916700) (lf 1400995) (lf 1400995)) (node (lf 57730333745161) (lf 1130504670667014152) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564517) (lf 9076770938758344933388) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552966797) (lf 963853888912908312) (lf 8707836088069808390212) (lf 112711552966797)) (node (lf 1581231) (lf 8264925065921484406828) (lf 1581231) (lf 1581231)) (node (lf 100949364644900102929465414) (lf 1130504672546062372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574767) (lf 8781623034677966864398) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136348821) (lf 116556688949315) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543129) (lf 7822284277342989189172) (lf 4362543129) (lf 4362543129)) (node (lf 103367511432038939215151174) (lf 639585916024897544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974965) (lf 936831191234117654) (lf 974965) (lf 974965))) (node (node (lf 119307280507017) (lf 918817895323631640) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292335) (lf 105561572999232) (lf 12819292335) (lf 12819292335)) (node (lf 2056415) (lf 8560181037701221892104) (lf 2056415) (lf 2056415)) (node (lf 3277077) (lf 891813885987192864) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543626759) (lf 3424597) (lf 9002983976757023670310) (lf 1543626759)) (node (lf 12416508069) (lf 7084333437505344225310) (lf 12416508069) (lf 12416508069)) (node (lf 114912455598217) (lf 1130494775330652172) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927751) (lf 7969669057857863204878) (lf 7449927751) (lf 7449927751))) (node (node (lf 95667109314694) (lf 819741998096760862) (lf 8707836089169320017990) (lf 95667109314694)) (node (lf 1482805) (lf 918828890305691692) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 1130522266074546232) (lf 7583965257) (lf 7583965257)) (node (lf 7584211049) (lf 8559964871516177481748) (lf 7584211049) (lf 7584211049))) (node (node (lf 100615582834835) (lf 7379400274593406222360) (lf 100615582834835) (lf 100615582834835)) (node (lf 1007679) (lf 1080962875072053300) (lf 1007679) (lf 1007679)) (node (lf 135804116164759) (lf 9002677715489687502856) (lf 135804116164759) (lf 135804116164759)) (node (lf 860249) (lf 8560036930209727168534) (lf 860249) (lf 860249))) (node (node (lf 1269907) (lf 6641539521041959993372) (lf 1269907) (lf 1269907)) (node (lf 1728707) (lf 1008916276016054344) (lf 1728707) (lf 1728707)) (node (lf 15101305045) (lf 8781695088973470040072) (lf 15101305045) (lf 15101305045)) (node (lf 3490079) (lf 972886377069330464) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 8560226100085774745656) (lf 7305658333200028598407)) (node (lf 15637880969) (lf 7379562407478526738462) (lf 15637880969) (lf 15637880969)) (node (lf 1053954476615417994) (lf 1130504671472320532) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584161865) (lf 6789140487533087719438) (lf 7584161865) (lf 7584161865))) (node (node (lf 1225023080049508360) (lf 100064014393398) (lf 9076770976141740277840) (lf 1225023080049508360)) (node (lf 9002857885867424759972) (lf 7084369475098456277038) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929188018558074372242) (lf 1130538759554515012) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1085498367919587536) (lf 7231952420594004721684) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7896026205551489900690) (lf 774702707113295896) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9224227824150015983770) (lf 954863184882860086) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 48934106505241) (lf 936823494652723208) (lf 48934106505241) (lf 48934106505241)) (node (lf 1040481) (lf 7969885235038023893014) (lf 1040481) (lf 1040481))) (node (node (lf 990895282651873420) (lf 8855220867485170778140) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 47834058006599) (lf 117656066375758) (lf 47834058006599) (lf 47834058006599)) (node (lf 1843297) (lf 828739301008474124) (lf 1843297) (lf 1843297)) (node (lf 3359023) (lf 1062977062656868384) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335435) (lf 3293509) (lf 9002839860469435924516) (lf 1335435)) (node (lf 2214830105) (lf 8855337961075482624028) (lf 2214830105) (lf 2214830105)) (node (lf 57730333745223) (lf 129752774959212) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892547) (lf 8560172032700990390284) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 8560181070686570725444) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 86869874950174) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 107762541953056) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016382146554406048989228) (lf 8781532962685419290638) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 83418980840616371656237060) (lf 112155421147203) (lf 9003083094431732973676) (lf 83418980840616371656237060)) (node (lf 9076653869361651925142) (lf 8855401021365870575662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206597) (lf 1108015261108060268) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 9002947938064399990804) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846101) (lf 8265006119719660945432) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592303) (lf 7896161332227578953792) (lf 4362592303) (lf 4362592303)) (node (lf 761931) (lf 9002839845076273135624) (lf 761931) (lf 761931)) (node (lf 3178761) (lf 936838887815544864) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 9076770951952484466724) (lf 13221568645)) (node (lf 12148121765) (lf 1008892086760243228) (lf 12148121765) (lf 12148121765)) (node (lf 114912455614661) (lf 972862740790706184) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 9076842996352382992396) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828892453707914) (lf 711654507528044572) (lf 8707908145663846449220) (lf 918828892453707914)) (node (lf 1974445) (lf 819749698503360556) (lf 1974445) (lf 1974445)) (node (lf 100949364644900102929432590) (lf 1130537657895387172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438291503) (lf 8781695092272004923406) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230218758660702340) (lf 123153758814275) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526455) (lf 7822320306140008218676) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038939215052822) (lf 8781289765007005958152) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974953) (lf 1071939182068498454) (lf 974953) (lf 974953))) (node (node (lf 119309428007061) (lf 83571340066840) (lf 119309428007061) (lf 119309428007061)) (node (lf 1581121) (lf 918844283602698312) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 7969930263337716285448) (lf 1728667) (lf 1728667)) (node (lf 3408153) (lf 1062950674377408544) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 9076897053841562697766) (lf 4764917767)) (node (lf 1908903) (lf 8264925058224903012382) (lf 1908903) (lf 1908903)) (node (lf 128107668971721) (lf 1062934733606715404) (lf 128107668971721) (lf 128107668971721)) (node (lf 6912794663) (lf 747675606019473422) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739465) (lf 86866653634590) (lf 8707908146763358076998) (lf 1006739465)) (node (lf 31339638464533) (lf 94566456344620) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178579145) (lf 1130534360702631992) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695761) (lf 828743699054985236) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171548823) (lf 702645113209454616) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548459) (lf 7822284278442500816950) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061571270) (lf 6789077433839769534472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 7969822184643240591382) (lf 1024123) (lf 1024123))) (node (node (lf 85835946946058649289785356) (lf 7822131141761518780444) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 97926681115941660810297348) (lf 109959619510344) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832803997) (lf 9003074032256896827400) (lf 14832803997) (lf 14832803997)) (node (lf 3227941) (lf 1098987168514752544) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205143286557491204) (lf 3211625) (lf 9076734934150581715000) (lf 9740205143286557491204)) (node (lf 8633859947400709554314) (lf 8265006123018195828766) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 1130537656821645332) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145189) (lf 7969732108252646506510) (lf 16175145189) (lf 16175145189))) (node (node (lf 1204243) (lf 954868679756505152) (lf 9076843033735778336848) (lf 1204243)) (node (lf 9002857885867424645268) (lf 864786791201767470) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 1130538759688732742) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 8560117993903508357140) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 783709906368053272) (lf 1253401) (lf 1253401)) (node (lf 4362575901) (lf 8855446061760190873654) (lf 4362575901) (lf 4362575901)) (node (lf 5973385241) (lf 1071931485487104008) (lf 5973385241) (lf 5973385241)) (node (lf 1024113) (lf 8707800033984021921814) (lf 1024113) (lf 1024113))) (node (node (lf 86441664369572614550798358) (lf 7527082315773431414812) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 98531217785703672605851654) (lf 131949717749838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890961617) (lf 1044912086343483404) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375413) (lf 1099009158747635744) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155659) (lf 3391803) (lf 7305658340891777351716) (lf 155659)) (node (lf 855771350710796430) (lf 7896026204447548293148) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1035937878814244998) (lf 1080980467258097748) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123709958062288) (lf 7674584201973245181964) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 110511187370117) (lf 3482023) (lf 9076770962947600744504) (lf 110511187370117)) (node (lf 59926403915789) (lf 900806792127774750) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 1130504671606538262) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 7305739393590442262542) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 105564056027200) (lf 8707908156658962727000) (lf 12013723795)) (node (lf 65424767508519) (lf 864786794422992942) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 1062968269717995608) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 64329148440629) (lf 7969876226739257507860) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 18143619768329) (lf 810731501045317656) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094009373) (lf 900825486912454720) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509769) (lf 8707601867903835865096) (lf 123709622509769) (lf 123709622509769)) (node (lf 925793) (lf 9076770944255903072278) (lf 925793) (lf 925793)))) (node (node (node (lf 1409359877) (lf 3260743) (lf 7969885242734605287460) (lf 1409359877)) (node (lf 6509830169) (lf 7896125283639350624284) (lf 6509830169) (lf 6509830169)) (node (lf 44535120437257) (lf 1130484879457419272) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726437) (lf 9076689873965052117004) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217805837) (lf 711652308504789016) (lf 7969930296323065118788) (lf 42334217805837)) (node (lf 11745419407) (lf 963857190132301854) (lf 11745419407) (lf 11745419407)) (node (lf 8707854109071898083468) (lf 129752774836256) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855504637150434525356) (lf 8560226076996030562318) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 86321931657349) (lf 117653516173379) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558581) (lf 1008901982499110958) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406036) (lf 1130538762775740532) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805189939383) (lf 9076861015148939018260) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 84628054252200188107210772) (lf 7822320290746845429784) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341879) (lf 963875881695756352) (lf 8523341879) (lf 8523341879)) (node (lf 1827037) (lf 8560172030501967134728) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 828753594659684384) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3440975) (lf 7969822193439333613606) (lf 13221666949)) (node (lf 1368103) (lf 7084324430306089467934) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 1130533257969762312) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 6051198666989325418510) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301854223) (lf 85767142006812) (lf 7969930297422576746566) (lf 5301854223)) (node (lf 7717953587) (lf 900814488709169196) (lf 7717953587) (lf 7717953587)) (node (lf 62127843434569) (lf 1130531060959739942) (lf 62127843434569) (lf 62127843434569)) (node (lf 131957436268718) (lf 9003083042754686468110) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 30238650343447) (lf 131949851967555) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622745) (lf 8855355988668131672116) (lf 12416622745) (lf 12416622745)) (node (lf 122610110881991) (lf 6789068426640514777096) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986683961) (lf 7305649325995941199894) (lf 7986683961) (lf 7986683961))) (node (node (lf 972878684850667656) (lf 8855446045267516456984) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 565315) (lf 8855392028460266979400) (lf 565315) (lf 565315)) (node (lf 6510321741) (lf 9076734907762302648328) (lf 6510321741) (lf 6510321741)) (node (lf 3473693) (lf 936856480001851424) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 9002893914660080746552) (lf 13355786375)) (node (lf 1908901) (lf 7822230222052832739358) (lf 1908901) (lf 1908901)) (node (lf 8560262138234951729288) (lf 1130504671069667342) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 972855590743441422) (lf 16577847527) (lf 16577847527))) (node (node (lf 5436088335) (lf 94566322036780) (lf 9076861042636729712710) (lf 5436088335)) (node (lf 101716973740181) (lf 1008900882853265452) (lf 101716973740181) (lf 101716973740181)) (node (lf 1080987069898653896) (lf 972885282054144068) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175194349) (lf 1044916484389994516) (lf 16175194349) (lf 16175194349))) (node (node (lf 118208171532435) (lf 7526983234382605828120) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564827) (lf 8855337975369133785142) (lf 1564827) (lf 1564827)) (node (lf 9076798001593970114710) (lf 8781325793804024987656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566573) (lf 7674728322658879438870) (lf 8389566573) (lf 8389566573))) (node (node (lf 103914386137229) (lf 7379472334386467536924) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377247941) (lf 963882478765523020) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376054815) (lf 6051171644292049518604) (lf 6376054815) (lf 6376054815)) (node (lf 3260711) (lf 1098992666072973344) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 7231952429390097743908) (lf 1204357)) (node (lf 8191210140077751713934) (lf 7822284264148849655836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120453701) (lf 1080981566635507798) (lf 44535120453701) (lf 44535120453701)) (node (lf 843843) (lf 7969822179145682452492) (lf 843843) (lf 843843))) (node (node (lf 1006739467) (lf 3449251) (lf 8781713129760258621496) (lf 1006739467)) (node (lf 11611185293) (lf 8265060166213724373022) (lf 11611185293) (lf 11611185293)) (node (lf 112713566560397) (lf 1062934734277804054) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 8781478919489890746382) (lf 1941613) (lf 1941613))) (node (node (lf 29139004497941) (lf 105561572532288) (lf 8781713147352444665944) (lf 29139004497941)) (node (lf 101717107957911) (lf 900815591307804718) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470319301) (lf 1130533264412213352) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329169461) (lf 7969885233938512265236) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 48929945346057) (lf 8264961083723387158552) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559213) (lf 918839885556187200) (lf 12953559213) (lf 12953559213)) (node (lf 123709622493337) (lf 7231952413996934955016) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195139) (lf 9076861016248450646038) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3408201) (lf 8560226089090658467876) (lf 4630618117)) (node (lf 417827) (lf 85770363322396) (lf 417827) (lf 417827)) (node (lf 57730333810761) (lf 137997836353544) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693637) (lf 8707836057283482812428) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049477) (lf 918817891968114712) (lf 9002947964452679057476) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 1080950780309930014) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197556295) (lf 135250333057056) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 9076734911060837531662) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 963886874261880899) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953542169) (lf 7084369478396991160372) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426915254295) (lf 8707493781512778776584) (lf 65426915254295) (lf 65426915254295)) (node (lf 1112522164304265398) (lf 828744798566613014) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094462613) (lf 900803496814116888) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575607) (lf 1008911878103760960) (lf 12953575607) (lf 12953575607)) (node (lf 1810587) (lf 9076680864566774104072) (lf 1810587) (lf 1810587)) (node (lf 3457297) (lf 1044926379994693664) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543577607) (lf 3244369) (lf 8707800042780114944038) (lf 1543577607)) (node (lf 12282290311) (lf 8264916051025648255006) (lf 12282290311) (lf 12282290311)) (node (lf 128106595147913) (lf 698136016963354636) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 6051207674188580175886) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911367) (lf 85770229014556) (lf 9002947965552190685254) (lf 96217938911367)) (node (lf 16308936883) (lf 918828887218683948) (lf 16308936883) (lf 16308936883)) (node (lf 6510223437) (lf 1130511270958104632) (lf 6510223437) (lf 6510223437)) (node (lf 62129856946281) (lf 6789077440436839301140) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84023517438318590189256710) (lf 13087260796) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 499763) (lf 954862085505450036) (lf 499763) (lf 499763)) (node (lf 135804250415255) (lf 8559955857719852957704) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852597337) (lf 9076536757075279380502) (lf 7852597337) (lf 7852597337))) (node (node (lf 253979) (lf 1080947481909264408) (lf 253979) (lf 253979)) (node (lf 1614019) (lf 963880279742267464) (lf 1614019) (lf 1614019)) (node (lf 8389369933) (lf 9002983960264349253640) (lf 8389369933) (lf 8389369933)) (node (lf 3408159) (lf 1071964470836232224) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 8560181064089500958776) (lf 11208417415)) (node (lf 1515657) (lf 8855256897381701435422) (lf 1515657) (lf 1515657)) (node (lf 5302231115) (lf 1071934784021946382) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 1098956382188863502) (lf 15503777959) (lf 15503777959))) (node (node (lf 5436088329) (lf 98964502765620) (lf 8707836094666878156880) (lf 5436088329)) (node (lf 134702591025301) (lf 94566456721452) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309199059) (lf 1062957274601717828) (lf 16309199059) (lf 16309199059)) (node (lf 16175177961) (lf 6789140490831622602772) (lf 16175177961) (lf 16175177961))) (node (node (lf 118209782210711) (lf 711652312329994264) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056371) (lf 963870381587415094) (lf 2056371) (lf 2056371)) (node (lf 48934106603545) (lf 828737101985218568) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523849841) (lf 9002893895968383074326) (lf 8523849841) (lf 8523849841))) (node (node (lf 846763051944411276) (lf 774704906136551452) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8412670170696942895236) (lf 1080980466318344270) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101321431) (lf 8707529812508821061644) (lf 15101321431) (lf 15101321431)) (node (lf 3391789) (lf 1071975465952673824) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 8560118002699601379364) (lf 1335431)) (node (lf 35736342749209) (lf 864776898818342940) (lf 35736342749209) (lf 35736342749209)) (node (lf 48933703852103) (lf 1080987064327864416) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990885) (lf 9076626823570268815372) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3506557) (lf 9076897063737167347768) (lf 11476787339)) (node (lf 130303739076749) (lf 1008893184392675358) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 101158828113947) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722466349) (lf 7969876223440722624526) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 83417800140907063963435012) (lf 954873077803057219) (lf 9076861061328427384936) (lf 83417800140907063963435012)) (node (lf 135801968320663) (lf 1080959575597367342) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771141) (lf 1071986464089030764) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706416484532) (lf 7969930269934786052116) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 48930482233365) (lf 864774696573861912) (lf 48930482233365) (lf 48930482233365)) (node (lf 12684992669) (lf 1080969471202017344) (lf 12684992669) (lf 12684992669)) (node (lf 977398781112287384) (lf 8560117987306438590472) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3482023) (lf 828752495148040224) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 3375437) (lf 9076734923155465437220) (lf 9463472261)) (node (lf 1466531) (lf 963856090486456348) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877828) (lf 882790748243132424) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 8707908114877520871436) (lf 6778560549) (lf 6778560549))) (node (node (lf 774704907278172292) (lf 1008895936929988632) (lf 8781623064364780814404) (lf 774704907278172292)) (node (lf 1974447) (lf 7527082324569524437036) (lf 1974447) (lf 1974447)) (node (lf 100948774286038799349235726) (lf 936838892849070116) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856700463) (lf 9002983963562884136974) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 6641530511650192507012) (lf 117656066375747) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288719541) (lf 8265006135112823734324) (lf 106115288719541) (lf 106115288719541)) (node (lf 103366625961301253300994070) (lf 6051171642093026263048) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913385) (lf 972859988789952534) (lf 7986913385) (lf 7986913385))) (node (node (lf 119309428007063) (lf 1008889885857792024) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819292319) (lf 918844280381472840) (lf 12819292319) (lf 12819292319)) (node (lf 1826971) (lf 8707754990291166740488) (lf 1826971) (lf 1826971)) (node (lf 3162391) (lf 936849882931986464) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617368583) (lf 3473749) (lf 9076770953051996094502) (lf 2617368583)) (node (lf 15637733541) (lf 7379481342685233922078) (lf 15637733541) (lf 15637733541)) (node (lf 128107668906181) (lf 1130504670935449612) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 9002686725987477143566) (lf 7449927719) (lf 7449927719))) (node (node (lf 95668115988618) (lf 864777994370547742) (lf 8781623065464292442182) (lf 95668115988618)) (node (lf 31339638579237) (lf 918828890439909420) (lf 31339638579237) (lf 31339638579237)) (node (lf 7584096337) (lf 1130531062167699512) (lf 7584096337) (lf 7584096337)) (node (lf 62129856913489) (lf 8707538824106122330132) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118207768879251) (lf 8264843990133075312664) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558540946620442) (lf 98964503232564) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804653068487) (lf 9076464691784659927048) (lf 135804653068487) (lf 135804653068487)) (node (lf 860217) (lf 7231952421693516349462) (lf 860217) (lf 860217))) (node (node (lf 1269899) (lf 7084261378811794538524) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 1008916276150272072) (lf 1613893) (lf 1613893)) (node (lf 15101305037) (lf 9003056017858387312648) (lf 15101305037) (lf 15101305037)) (node (lf 3522847) (lf 1044943972181000224) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122313) (lf 3162467) (lf 8707800052675719594040) (lf 1122313)) (node (lf 1044936279761125512) (lf 7527136360068471586846) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1679437) (lf 1130512368053829652) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 7231862345302922264590) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1225023081257484300) (lf 900825483422752832) (lf 8707908152260916215888) (lf 1225023081257484300)) (node (lf 9002857885867424759956) (lf 8264961095818015064110) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 1130522267014070342) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 7305739396888977145876) (lf 1990771) (lf 1990771))) (node (node (lf 7896026202252887867526) (lf 774702707247513624) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548349) (lf 8855401025763917086774) (lf 1548349) (lf 1548349)) (node (lf 5973401625) (lf 972852292208558088) (lf 5973401625) (lf 5973401625)) (node (lf 1040449) (lf 8560181045397803286550) (lf 1040449) (lf 1040449))) (node (node (lf 1302559) (lf 783712105525526556) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 117656200593486) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332287299617) (lf 891789696731185164) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457327) (lf 1099005860212703264) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335443) (lf 3342661) (lf 9076626836764408348708) (lf 1335443)) (node (lf 35736342732825) (lf 900805695703154716) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933166964745) (lf 698134917183275016) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892515) (lf 7969885229540465754124) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3473791) (lf 8707755023276515573828) (lf 1155085)) (node (lf 61026049777679) (lf 954849990743326750) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 108862053597216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873101) (lf 7674737325460087685134) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 86321931657363) (lf 954875276826345539) (lf 9076870070726705397868) (lf 86321931657363)) (node (lf 9076626847213796245654) (lf 963865986091106350) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330671253) (lf 1108015258960576620) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800663) (lf 8560262109091584475156) (lf 8523800663) (lf 8523800663))) (node (node (lf 31338296188937) (lf 8855301930079440338968) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362592287) (lf 8265096213702441074752) (lf 4362592287) (lf 4362592287)) (node (lf 778323) (lf 9076626821371245559816) (lf 778323) (lf 778323)) (node (lf 3211529) (lf 972867685371379744) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 8707908128071660404772) (lf 10000375941)) (node (lf 12148056197) (lf 1008892086894460956) (lf 12148056197) (lf 12148056197)) (node (lf 119310502125765) (lf 1130522262853320712) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241445) (lf 8781713105571002810380) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453707908) (lf 774704902311346204) (lf 9003056050843736145988) (lf 918828892453707908)) (node (lf 16174817453) (lf 8265006130714777223212) (lf 16174817453) (lf 16174817453)) (node (lf 1712209) (lf 1130504672680280102) (lf 1712209) (lf 1712209)) (node (lf 69826438094895) (lf 9003056021156922195982) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7822230220957683957892) (lf 131952335093872) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288719513) (lf 8855337974269622157364) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038389123694614) (lf 9002650693891923230728) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974937) (lf 1107967979624333334) (lf 974937) (lf 974937))) (node (node (lf 119309428007049) (lf 8265096191712208519192) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543137) (lf 963880277192065096) (lf 4362543137) (lf 4362543137)) (node (lf 2056395) (lf 8560226073697495678984) (lf 2056395) (lf 2056395)) (node (lf 3424537) (lf 1071957873766367264) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 7305793459875714990136) (lf 4765048839)) (node (lf 15637880999) (lf 8855220868584682405918) (lf 15637880999) (lf 15637880999)) (node (lf 119311039013001) (lf 1130533258238197772) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040927463) (lf 828740400520101902) (lf 16040927463) (lf 16040927463))) (node (node (lf 2214715405) (lf 963857187447791646) (lf 9003056051943247773766) (lf 2214715405)) (node (lf 64325255864357) (lf 8855392013067104190508) (lf 64325255864357) (lf 64325255864357)) (node (lf 132506252353741) (lf 1130537659237564472) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584161873) (lf 882786895388737556) (lf 7584161873) (lf 7584161873))) (node (node (lf 100615582834823) (lf 6346391613663047041048) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548443) (lf 7896071254737473241142) (lf 1548443) (lf 1548443)) (node (lf 8191327264458147414166) (lf 7305586267904576503816) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040507) (lf 8560117995003019984918) (lf 1040507) (lf 1040507))) (node (node (lf 85837127537679366701088780) (lf 8264852999531353325596) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 97926681115943859833552900) (lf 1008918473160114252) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14832738461) (lf 9076861008551869251592) (lf 14832738461) (lf 14832738461)) (node (lf 3260709) (lf 1107994367903711264) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10268778631) (lf 3309929) (lf 8560262128882793775160) (lf 10268778631)) (node (lf 1417261) (lf 8855301933377975222302) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 1130538756333289492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241481) (lf 8560027918612425900046) (lf 15638241481) (lf 15638241481))) (node (node (lf 1543675923) (lf 963875879145463872) (lf 9003074071839315427408) (lf 1543675923)) (node (lf 1499191) (lf 7822284274044454305838) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 1130531063778312272) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662547) (lf 8707691946493453205524) (lf 16443662547) (lf 16443662547))) (node (node (lf 18143619768341) (lf 783709906502271000) (lf 18143619768341) (lf 18143619768341)) (node (lf 8389140541) (lf 1008906380545622070) (lf 8389140541) (lf 8389140541)) (node (lf 5973286937) (lf 1098953083653980168) (lf 5973286937) (lf 5973286937)) (node (lf 1024097) (lf 9076734915458884042774) (lf 1024097) (lf 1024097))) (node (node (lf 86441664369572614550798350) (lf 810733700068573212) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 98531217821732469624815622) (lf 131949851967566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976714764496) (lf 1062926485121400844) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424565) (lf 1108016358136594464) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 7674593222366639472676) (lf 77978150488493595035746308)) (node (lf 999886538786652302) (lf 819740902544556060) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8486466154191170060422) (lf 116556689277012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709823844560) (lf 8560027917512914272268) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 13490004101) (lf 3539313) (lf 8781695115361749106744) (lf 13490004101)) (node (lf 11068316684945203691532) (lf 8855337962174994251806) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912724082885) (lf 1130511268676403222) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 7969822180245194080270) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 105561438314560) (lf 8781695132953935151192) (lf 14161207443)) (node (lf 34638307581975) (lf 7527172397661583638574) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530437) (lf 1130533263338471512) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389566549) (lf 8560172037099036901396) (lf 8389566549) (lf 8389566549))) (node (node (lf 31338296188951) (lf 8264952076524132401176) (lf 31338296188951) (lf 31338296188951)) (node (lf 8389107757) (lf 900825487046672448) (lf 8389107757) (lf 8389107757)) (node (lf 123709622509721) (lf 9076536749378697986056) (lf 123709622509721) (lf 123709622509721)) (node (lf 925761) (lf 8707908120375079010326) (lf 925761) (lf 925761)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 8560181053094384680996) (lf 2483101701)) (node (lf 6510092321) (lf 8855355975473992138780) (lf 6510092321) (lf 6510092321)) (node (lf 57730333745221) (lf 698140414741495816) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852597349) (lf 9002947933666353479692) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017453136196747268) (lf 864780748853870616) (lf 8560226106682844512324) (lf 81000834017453136196747268)) (node (lf 16040452263) (lf 8855446048566051340318) (lf 16040452263) (lf 16040452263)) (node (lf 61028331806791) (lf 130852286480416) (lf 61028331806791) (lf 61028331806791)) (node (lf 1080994218401956012) (lf 8707800029585975410702) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 99516339658901) (lf 131948912164931) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655861) (lf 1080959576402952238) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 630578716770140168) (lf 1761367) (lf 1761367)) (node (lf 135805928259798) (lf 9076897043945958047764) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 84628054252200188107210760) (lf 8265042148516679974936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228243487) (lf 963875881829974080) (lf 4228243487) (lf 4228243487)) (node (lf 1810643) (lf 8707745983091911983112) (lf 1810643) (lf 1810643)) (node (lf 3375377) (lf 891803990382395424) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221798021) (lf 3457359) (lf 7674737338654227218470) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 7379472335485979164702) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614601) (lf 1130537656016338952) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 6789068429939049660430) (lf 16443547813) (lf 16443547813))) (node (node (lf 5301985295) (lf 954848888547205148) (lf 8560226107782356140102) (lf 5301985295)) (node (lf 7717969971) (lf 8855337969871575646252) (lf 7717969971) (lf 7717969971)) (node (lf 5436465225) (lf 1062940781927301158) (lf 5436465225) (lf 5436465225)) (node (lf 131957436235950) (lf 9076870019049658892302) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 47830836387863) (lf 131954482593904) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526425) (lf 918833288352202804) (lf 12953526425) (lf 12953526425)) (node (lf 122610110881943) (lf 7231790284410349322248) (lf 122610110881943) (lf 122610110881943)) (node (lf 958569) (lf 7674584207470803320854) (lf 958569) (lf 958569))) (node (node (lf 972878684850651272) (lf 1008889887736987672) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 581699) (lf 954873080487510088) (lf 581699) (lf 581699)) (node (lf 6241820749) (lf 8560262102494514708488) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 972885277557686304) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 9076680890955053170744) (lf 10134610055)) (node (lf 12416491657) (lf 810734802667208734) (lf 12416491657) (lf 12416491657)) (node (lf 8560262142083443769480) (lf 1130517865209397262) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 1044913185855111182) (lf 16040911047) (lf 16040911047))) (node (node (lf 2214699017) (lf 864786790463569966) (lf 9076870049835984470086) (lf 2214699017)) (node (lf 103916265447573) (lf 1008900882987483180) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 1130522266879852612) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074449) (lf 1062930883167911956) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118209782145171) (lf 711652309242986520) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056383) (lf 900819989354315830) (lf 2056383) (lf 2056383)) (node (lf 1777753) (lf 9002686722688942260232) (lf 1777753) (lf 1777753)) (node (lf 114852565098911132447113276) (lf 7969876227838769135638) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121506572181645) (lf 7527046286976412385308) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412670172896167502018) (lf 1080976069077368908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523604047) (lf 6789041407241773760524) (lf 8523604047) (lf 8523604047)) (node (lf 3309863) (lf 1107999865461932064) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 7305739405685070168100) (lf 1335429)) (node (lf 18144022470681) (lf 8265006121918684200988) (lf 18144022470681) (lf 18144022470681)) (node (lf 48933166964805) (lf 1080981566769725526) (lf 48933166964805) (lf 48933166964805)) (node (lf 106994141370981130044981282) (lf 8560117989505461846028) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3187075) (lf 9076861034940148318264) (lf 9597722763)) (node (lf 15906218149) (lf 8855355976573503766558) (lf 15906218149) (lf 15906218149)) (node (lf 121510062301381) (lf 1130537656955863062) (lf 121510062301381) (lf 121510062301381)) (node (lf 59930564993069) (lf 9002839848374808018958) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 46731190542357) (lf 107215269642304) (lf 9076861052532334362712) (lf 46731190542357)) (node (lf 135802102669479) (lf 900815591442022446) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 1130534363923857512) (lf 117112149942421) (lf 117112149942421)) (node (lf 134706483601589) (lf 8560181044298291658772) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 48932092846103) (lf 8855256894083166552088) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559197) (lf 954868679756595264) (lf 12953559197) (lf 12953559197)) (node (lf 119311307448473) (lf 7305739390291907379208) (lf 119311307448473) (lf 119311307448473)) (node (lf 3219847) (lf 9076870023447705403414) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 8707800041680603316260) (lf 2483200005)) (node (lf 1351843) (lf 8855392004271011168284) (lf 1351843) (lf 1351843)) (node (lf 48933703852041) (lf 1130493675550572552) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693605) (lf 8781623033578455236620) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093893) (lf 83568118751256) (lf 9076734940747651481668) (lf 112710479093893)) (node (lf 1433773) (lf 1080950780444147742) (lf 1433773) (lf 1433773)) (node (lf 61029271330887) (lf 135248185573408) (lf 61029271330887) (lf 61029271330887)) (node (lf 62129856929839) (lf 8560262105793049591822) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 99516339626117) (lf 1080980466318344259) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543157) (lf 819754096549871668) (lf 4362543157) (lf 4362543157)) (node (lf 65426781003799) (lf 8781280757807751200776) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805122822326) (lf 882787994900365334) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 119307280507029) (lf 8265060162915189489688) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953575599) (lf 1080969472007602240) (lf 12953575599) (lf 12953575599)) (node (lf 1827027) (lf 7674737322161552801800) (lf 1827027) (lf 1827027)) (node (lf 3522833) (lf 1107976775717404704) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 8560262118987189125158) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 8855211861385427648542) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311039013061) (lf 85221546655756) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274567) (lf 6789077437138304417806) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206178758790) (lf 85770363232284) (lf 9076734941847163109446) (lf 783713206178758790)) (node (lf 12282388627) (lf 7822338316140471222316) (lf 12282388627) (lf 12282388627)) (node (lf 7583965261) (lf 1130512370469748792) (lf 7583965261) (lf 7583965261)) (node (lf 7584211053) (lf 7305586274501646270484) (lf 7584211053) (lf 7584211053))) (node (node (lf 84023517546404981246148614) (lf 5829873772398985314328) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499755) (lf 963869284625989684) (lf 499755) (lf 499755)) (node (lf 135804116164807) (lf 8707529810309797806088) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852597305) (lf 7305658333195195957270) (lf 7852597305) (lf 7852597305))) (node (node (lf 1286299) (lf 83571340443672) (lf 1286299) (lf 1286299)) (node (lf 1630403) (lf 963880279876485192) (lf 1630403) (lf 1630403)) (node (lf 6241755165) (lf 9076770936559321677832) (lf 6241755165) (lf 6241755165)) (node (lf 3440927) (lf 1107993268392067104) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3539291) (lf 9076689898154307928120) (lf 13355901063)) (node (lf 1908921) (lf 819742001921966110) (lf 1908921) (lf 1908921)) (node (lf 15772262603) (lf 1130493676355878932) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 1107963581577822222) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1224996691770441736) (lf 864791188510081078) (lf 8781623070961850581072) (lf 1224996691770441736)) (node (lf 134702322458773) (lf 810743598760230958) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 1130533261996294212) (lf 14295916691) (lf 14295916691)) (node (lf 16175177937) (lf 7674584206371291693076) (lf 16175177937) (lf 16175177937))) (node (node (lf 6715326495144419672198) (lf 711652312464211992) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056363) (lf 100063880265782) (lf 2056363) (lf 2056363)) (node (lf 6510288983) (lf 882780298318970888) (lf 6510288983) (lf 6510288983)) (node (lf 8523849793) (lf 9076680872263355498518) (lf 8523849793) (lf 8523849793))) (node (node (lf 990878240020267148) (lf 774704906270769180) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172895966150788) (lf 116556554731598) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321375) (lf 6789077436038792790028) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 1098997064119549984) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 8707691955289546227748) (lf 1597575)) (node (lf 4362346527) (lf 7527172387765978988572) (lf 4362346527) (lf 4362346527)) (node (lf 57729796874311) (lf 123153759043680) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925351) (lf 7305793435686459179020) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 3539325) (lf 7674737355146901635140) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 1080950779504345118) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 101163324604448) (lf 121509793800333) (lf 121509793800333)) (node (lf 59930162339885) (lf 8560172033800502018062) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 83418980840616371656237074) (lf 109959484866627) (lf 9076870068527682142312) (lf 83418980840616371656237074)) (node (lf 7010591510958326464662) (lf 95665833754670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307415701) (lf 1099008061853302892) (lf 119311307415701) (lf 119311307415701)) (node (lf 1103514964915290292) (lf 8560226080294565445652) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759285257) (lf 7822284261949826400280) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 105561438404672) (lf 1564735) (lf 1564735)) (node (lf 778333) (lf 8707691939896383438856) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 882795691481792544) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 8560262117887677497380) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 963856090620674076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99135164195684672269221896) (lf 1130511267736879112) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709733) (lf 8781695091172493295628) (lf 15906709733) (lf 15906709733))) (node (node (lf 918820095354028164) (lf 83571205759000) (lf 9002983993249698086980) (lf 918820095354028164)) (node (lf 16174817455) (lf 8855247897879028072492) (lf 16174817455) (lf 16174817455)) (node (lf 100949364581849158054887438) (lf 1130517866685792292) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 69826438324271) (lf 9076770939857856561166) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7822122132367603810436) (lf 117656200593475) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639157) (lf 864790092823658548) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215151126) (lf 8559928836122088685576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913369) (lf 1044917583901622294) (lf 7986913369) (lf 7986913369))) (node (node (lf 101715094446217) (lf 1080947480969461784) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819226783) (lf 8855355999663247949896) (lf 12819226783) (lf 12819226783)) (node (lf 1728715) (lf 9002902895471056437256) (lf 1728715) (lf 1728715)) (node (lf 3277079) (lf 972878680487821344) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764852231) (lf 3539285) (lf 8707908129171172032550) (lf 4764852231)) (node (lf 1515687) (lf 783713201815928862) (lf 1515687) (lf 1515687)) (node (lf 119310502109321) (lf 1130511268005314572) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798663) (lf 9076473702282449567758) (lf 7986798663) (lf 7986798663))) (node (node (lf 95668115988614) (lf 900806791725080606) (lf 9002983994349209714758) (lf 95668115988614)) (node (lf 29140480991253) (lf 1080958476085739564) (lf 29140480991253) (lf 29140480991253)) (node (lf 101553901350691461298487368) (lf 1062950677531951160) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584211025) (lf 9076473705580984451092) (lf 7584211025) (lf 7584211025))) (node (node (lf 87421443301511) (lf 8855139800492854706200) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564861) (lf 7379562420672666271798) (lf 1564861) (lf 1564861)) (node (lf 122609976533143) (lf 675614713043927048) (lf 122609976533143) (lf 122609976533143)) (node (lf 729145) (lf 7305739397988488773654) (lf 729145) (lf 729145))) (node (node (lf 1286173) (lf 7526983236581629083676) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 1080973870054113352) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101304989) (lf 9076842994153359736840) (lf 15101304989) (lf 15101304989)) (node (lf 3178789) (lf 1062958370958917664) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1677795335) (lf 3195235) (lf 8781587028970692018232) (lf 1677795335)) (node (lf 3154485291) (lf 864777995108745246) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 1130531059751780372) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789404873) (lf 7305649321597894688782) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1225023081257484296) (lf 918839882200670272) (lf 8781695128555888640080) (lf 1225023081257484296)) (node (lf 9002839869819446395028) (lf 819750798014988334) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 1130531063107223622) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986913395) (lf 7674674278363839266836) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551489900678) (lf 783709903281045528) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575925) (lf 963870384137617462) (lf 4362575925) (lf 4362575925)) (node (lf 5973385289) (lf 1044909887320227848) (lf 5973385289) (lf 5973385289)) (node (lf 8523751521) (lf 9076689879462610255894) (lf 8523751521) (lf 8523751521))) (node (node (lf 86440483642843358226989070) (lf 7084360458003596869660) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 47833655336967) (lf 123153624596558) (lf 47833655336967) (lf 47833655336967)) (node (lf 6510223393) (lf 936825693675978764) (lf 6510223393) (lf 6510223393)) (node (lf 3506479) (lf 1108013059601661984) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 7674728330355460833316) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 900805695837372444) (lf 4362346525) (lf 4362346525)) (node (lf 57729259986953) (lf 1130480481410842632) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 8560181039900245147660) (lf 1990891) (lf 1990891))) (node (node (lf 3020136461) (lf 3506559) (lf 8781541999571487998020) (lf 3020136461)) (node (lf 11142112669538808283150) (lf 954849990877544478) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707800064226900869260) (lf 138002668584992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823949) (lf 7969885230639977381902) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108257235091) (lf 1080976068271767619) (lf 9076897092324469669996) (lf 117108257235091)) (node (lf 9076653869361651826838) (lf 963865986225324078) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 1130538762238869612) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800631) (lf 8707836061681529323540) (lf 8523800631) (lf 8523800631))) (node (node (lf 48930482233353) (lf 864774699660869656) (lf 48930482233353) (lf 48930482233353)) (node (lf 8523358271) (lf 8855392024062220468288) (lf 8523358271) (lf 8523358271)) (node (lf 680011) (lf 7305793433487435923464) (lf 680011) (lf 680011)) (node (lf 3260681) (lf 1044925280483049504) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074117765) (lf 3539277) (lf 9076843009546522525732) (lf 11074117765)) (node (lf 15369412773) (lf 1080949680798302236) (lf 15369412773) (lf 15369412773)) (node (lf 128106595147973) (lf 1044920334828765192) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 9003074034455920082956) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 864776894858919964) (lf 9076843027138708570180) (lf 1171471)) (node (lf 1974465) (lf 864785694777147436) (lf 1974465) (lf 1974465)) (node (lf 44535523156041) (lf 1130511269750145062) (lf 44535523156041) (lf 44535523156041)) (node (lf 131957436268774) (lf 9076842997451894620174) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 7822230220957885309060) (lf 131949717749827) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416639129) (lf 900818889842688052) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 9076437670186895654920) (lf 119311441748167) (lf 119311441748167)) (node (lf 974905) (lf 6125057705276382412822) (lf 974905) (lf 974905))) (node (node (lf 828746454143238280) (lf 8265105198911463276568) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11806208975238779568160) (lf 1080973869248528456) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1663131) (lf 8707800026287440527368) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 1098979471933243424) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3473751) (lf 7674728341350577111096) (lf 9597689991)) (node (lf 15637733513) (lf 783713204902936606) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035209) (lf 1130537656284774412) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 882783596853854222) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435940877) (lf 1080950779504255006) (lf 9076843028238220197958) (lf 5435940877)) (node (lf 64325255864341) (lf 954857687324721196) (lf 64325255864341) (lf 64325255864341)) (node (lf 132506252353737) (lf 1130538758749208632) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992464) (lf 891794094777696276) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118207768879239) (lf 6420178589958019465240) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056381) (lf 864791192335286326) (lf 2056381) (lf 2056381)) (node (lf 9076798002144061571222) (lf 7969669054559328321544) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007731) (lf 8781478923887937257494) (lf 1007731) (lf 1007731))) (node (node (lf 85837127663781805736280084) (lf 8855148809891132719132) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111747322053) (lf 112158508171340) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 9076870015751124008968) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 972891874627551264) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110511187370119) (lf 3342697) (lf 8707836081472738623544) (lf 110511187370119)) (node (lf 24741897609229) (lf 864777998195752990) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344237589254090412032012) (lf 85222217744406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175145161) (lf 8781388847497343172622) (lf 16175145161) (lf 16175145161))) (node (node (lf 10134659219) (lf 1008911880586788928) (lf 9076861048134287851600) (lf 10134659219)) (node (lf 31339772796967) (lf 8265006131814288850990) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 1062963871671484496) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 9002839851673342902292) (lf 16577880275) (lf 16577880275))) (node (node (lf 13745439023113) (lf 6715425574329711493144) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074925) (lf 1080963974449463350) (lf 4094074925) (lf 4094074925)) (node (lf 103971162662587912732344344) (lf 1107960283042938888) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1024065) (lf 8560262110191096102934) (lf 1024065) (lf 1024065))) (node (node (lf 86441664369572064459407374) (lf 7822230220953321111580) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 127008023060679) (lf 8456732750) (lf 127008023060679) (lf 127008023060679)) (node (lf 1013431976714764496) (lf 1098955282677235724) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359031) (lf 1108019656671526944) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p28321 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23c00f4fa780323e9a8bfc0b50c0e00640ea8fa68e5f1bec38b472b8e5618643974a4d92e2084c5264ba985722ea28a9c1d122a617024e2d17f138a08644b5517f84260894553424f8cd6093a4abd1d10436255c108896a9753115c229860501120aec47fcba9044e08944aa48b5879a174c2ea83ee914f22d41138225114d22d647f8223116926863b58baa92ab267c3b589a08c0f45fc4aa46058c0e169430248a19142202e1aa88151015488e390871d132148861e6864507de176c28f912092ab487c4aa821112d1487e109821b13b948761e686492366048c1f74961a43a487c113821912c1487e90e8969042e266a90ec213044a088c53d4b35862215724ccc999044e26fa4decb35243a089c4e389870e1a26f290ec993099a266a59ac22504462e7459a870d1755486e0e781f2827f04fc11382250442254290cc5ef0bfd253e90c8223042e087c4a75219a43225441088960a433084c10d89d4a42f023c05b521583aa073c05b470189da1c02909c08f01a109e61198279003d48461828248a41f196c906c3c707f5482e905874f0e9a4212905d0950eb24442714c0ed1c5148261e3805d07f9481e16483729a6f039469b52058e721cdc83e5203808a04da900c6c70f3547fe083854309e51f663ec91fd91221e728fdc6c710f147e640f888f0f3547de009801901a147d666e82db18f5214e4468852a3e70f3422b803b07d947c631087610dfe17028f7c3c507b147b6447881ea3d708a411b51e980c2022a766c191030a067476651e78cba1a0237ec7610df947961e2862908460f6237ec6fd0b81478e16d862b005e08e28f0c0ff026d02ee05d800b017905661da8158a3bf17641ef849ca3bb07341d1814503f5476e0e683a7019207f28ecc1d104111206240859b0909475e2f281cd0426051c0fc91d58a6e474e3c987cea3a3255c10989dea39f1dec3b58c14a39b0ec48e5caab0eda2a9a3c0c225044225643c08956a393472410d8faaa39328ec51cc77b147145fe11282210432253a7d5c9c5138e1db44e44ba99f562eb45d4876d17553eae7d58c150ede304a7d5c7790f06305a09fc13f12aa087c4cd413f8436088c50741398272003409f478f808a0fa23c6c0070f1e1e327d4c093091602e2204c06f08113e9e0ba808f04091ef644687bc88130f3c2ac866908113cae31d83e681af013402780510096012407380d71cc23cc47d382a504b63f54795866b1fba1d0c12b8fb29e57096c7ea823104ae093c7d983150e863f7263fc62b046d035e073804d009e012c02483cf1f5231fc7258f2b054a19b406b840922fe17c41da82089f53039c074804f009601247d58e631f520a9412d917f04ae3f8418a8fb50e863f9a7d5c0e7009e012c0248fab0cda467412b91cb2392096c8e68e66a39719b412b919d054a472c8e6ce650eb239728cec3cf2339472e152825b1ccd47268bf866d079e035c0b68408a38f1bac362451b8a92101a286c50d0a3617028e2c5d90941470e1648318a383011409d51bfa37e41c4839874120f546fe8df90eb0e8a43ea8dfc7590e8643ca8dec2df206546ee00c8170a37309f416051b781fe05d28dacfad1d7e3adc3ac8e909f5b3eb475787431d0d3eb63a287411d113eae02491a31f5a3eaa8d1c3cf23453eb602491a11f5a0f3c8db84090cd246d28dbc04923423eb42ac91b58e823eba8d9c3cd045e011c00f51b189d6170224ac641092a0f9a8d7c43f233d46b6320849507dd46ae24886ef09c146a6324804707d5206e438881aa34f22443ec51a58df61cb28d1c54b0886100a8d0c445233f19848ca519d8a96110c203519b8a921cb28ccc1d50135465e1e78402a32b0f3c2025193879e464a89ec4b50f2a1f42423d13d108d464e3368404a32308c4127518f81fe05ba8c6c4d90bfd1f1e2eb87c6a3170e540f851898262048c00f412b823e04ac00f41f18bb607c28c3c5d90a4546163349183879e10228c0c3cf0cda10228bfc2310cda093a8bec5d509b212723d2c88b0f4945d60e791749083226442047b391061eca440c88b110145ee37d8710a2f3175424e51779122206242cc89910b11e563ca88468fdb224c3f647938f2621728bac38f03e545ce40d88710fbd218e40c889110c544a62ee91288ffb1ff444687c2a2e32064448887aa2df07440ea80d0a2db197c340516b8c721c4c30c8680a2d318443945167a2ce1d343a78fb6a2cf3ee43a88fe8a2cb3efc7f787591fe9458e30c861f0d7d458630886130d7d457e3cb8894a2bb1994394515b86420da41565159846608d41b951578e6e1cd47f451558f2a1eb407a47c191261f028a9c107041145461e883d30b81453e16182e2a29b139c29b40b18162090414b514b8d260a228a4c1cb0ba2077a8a3c393228b049c890514383e607bc1c9813aa28304b40e3415983a20564104513f8c721a0243ac64507d91fe63eb86c7911e1f82362c6c50c2e1b1a06ac0d50022035a3ccc7990ff11e2e3c588750c1d44f6442889ca27705740e25139854222743fac8850fe91fce44c87f2a26f03fc00f513583a2082a899c4eb0a4944c640787cb91321f2a897c89f0fa721cc3e9512d86b20c62895c60f10f2223c43a5129839e02cc3e3c39503e51e5e3cb87c6a24f072c04f81e1224b03d4891c7c111261ea20f8c1cf025207c2890c1cf03e1) (q (ReplayFast.packedGroup 6 0x1e7e1e2863109f20f6a1fcc3c703ea20943cf83f900f6031463392131cf1158e16987168ac315842d785629c9301c48c94e4789d6157a71cc4fb07b538c6322851523e521d61e688749c2701340a7800100f5383603d8e09830a3e6a6f7c3091369319e01380231c092f761e383fd029a229c4124ba98cae14c41fe4a8d90fa293603d89c590e21e8218fc66900ca101a18ec31d06c20c7a4dfc035244926f611491e2936b08ac4b849af8a96101a4cec00d001205ba4ccc00902e1264e115824712f3480403d49718ca201641244969879e10024b0c22b01fa06041818249029e23fe3f288a791061eda17dc06b08090bde17d835905ed1fbe2e987818bda17fa38cc15b0be2157a38ac1290bb61492355c54908011a9e228863b0d011a1e0bb8edb03323eda0bbc19703463b8a0b9c177002605ca303cd431afa0b846b545c58b8a3b8c7db81811e6917162e28edb031e3b2a2e2c19b03063cb22b7c0ff02690f862e9858b0bfd082e38c86150e29082635586130d4d07ce300845d0c0507ae44287ee83d31c243858ba0813707bc07f914280370204043808908a6116422084571752006c13682630c0a026c15f838f0c0d026e1ae8357079a04fc4b088a70136081410485a50be21e040f480d3056a23fa0f4c13f03de00648a1851f03d203ac87841e99c72383470485c51bdd026e09f8393114e25841ae835b06ae0f340f581f301fe007c0f4809b0b62082a0f4c20303d107ce09f83cd03de176c2ee91ad07de191487880eb137a38c470989711c7d07ae09f8393114e25841af835d06ae0f340f281eb03e61a1c10541f392c217c410181f312f215bc1f0902b12d23c522b7d231133215bc4c9499b90f2223c4c3c7e1103e091c063920e8adf15bc4c3832f1335264e9188ef7202215bc4c382e1099a41e24bcc0e512f217d44c981950342391a4c9c9c713921dbc4cd498d84ee0a824bcc3e11cf639244b4c19305b6261c11389808f030d741ac81e50f01259632482428f0316bc101808f0212007a343c08f003e02e4246915283d30f3407f81e9012e007a0f4c39306be0d740f4813b0a1f143c2e046078f0247222fbc08f0169135637d8712899b1bec3228712890b0d741ab85ef04151206240899d042e25aa00dc45308ae181400d44818426088c53e43e19d0e039483841f3a37e03948da40bd817a07ca192c0ff02e10c4e2648bdc83e73a1c744874d1d1d02f605e87590e9e3ad205eceaf0ea23af200dcba908ae110422c8453079a0204043808900ea09b4131825903e60c9405e80b5027e181c1f0848d0932006c0ea808f01220acc1d882bf040a082c2d985f106e645fc362831305a21a2c3378620864b07cc1e681cf09020c9415983b7114e474424282050416169489080ff003e02ac91084d4890b073c1e6808f054602e400f8373092e0404890432583e6102c91481cf079a121426684970156448419282c10762081410580ff0b66456400f4325839e0afc453801f01fe04841028207076a17c419285f712d2061c4cc868712ca0c0c82449699e8e39447bc8f511ee208a4315922f00ba0f1c33a8879111e1f8440f8247018e0fea4b2c52b0606411a343c98d044e26222fbd07120d23d642e2c52b03122662192c0e5064a3a1c7428e4f0bea14ac0c489be864b0c9472983bd0bee061c4cd4325834217d44c3898d064a266a266c0b92442171415f84d506c20bcc87880e5099a48ac4b28e8d1d6639fc3438ec492cb039437289651d0e1d4c744496592ca1d5475749658eb225c475c4777906e224c421468785ba06844c344cd844e0894266899289ab024400d81cf079a13522e2c0b90122006c91081cf079a0b041d884d5840a082c8e885f106e63e9c18991bf01ca3eb49058ebe890b073c1e686cb05820ec4102820b0b4a16cc2f8912122b203fc00f81750156024426a8373062646fa240c96105660afc2408961138a12147d582190eee25ba242c213044a47345544481938a489c1ea8481092e1a1c890448192f202745469075090a08640618a4d135e03cc34a87af0902205441f4485951a25944b4895d0b8a1a544da8484951b084c1128a8d149a133c34a8481136b20dc44987a901e6031c4da497992f2084c1128a5a92f325e410c895e97bb031c35a8ea8936b26d4112821912cd26d675389b489ab132426a84cf17b91a1e4e281cf079a12640558e8b0d8a1a1c63384c909aa41d4753c2131529319e87790eb0d9a43b2343c1a120ea1a1c63390770d9a431c753904aa0ef43248268ea789620a744bb4c678eb243da343cea71d4a319c36691591d521a1c00f5075899213544da4e8ba0ea039474486db1d1541d6668907320ea4564366801f20ee1a1e08083730d0e09ea0f9d2350c0e073c0f9523583a207cc09f923387620f0a918c1a1032a3bda71cce391c621d3c7154e398eb21d4471c41f3879a07cc2ed85dd235a488487880eb246248cc706874d1c2548ce07592330e9e38fa919c9710e9e38c2918ce0f1c5638d44b8c1a10bea25c44e38699135d43c687890f921d61d44839522f8c9e19448234237845200ac1428236a1e348bc878874f20e148be3ac874d20f148b607f813aa45748ac11189b513921af44bc522b97262eb435e8afea453023c0695227811e033a912c08f017147460e785ab0b664484104820b01fe) (ReplayFast.packedGroup 6 0x1dc209901f0c76102c34082b52452125a823c25b20591ae628b86b890072264401835480ef01dc82380651b06464e035860ca0f319848c95047a05a01dc1379046a0931bec393504784e2408c6c191cd20220124823806d00ce401c73c90712092196c1e3899300f60a6414e87a30f4240c440688710dd2197441487e707fa32dc83a8527206a0bf4361861f0e59411e838901100923d1c83c9047200d41e60c59078a36f194c258920ca2b318e48bd507980f64804729504780d21832729c30320e932d60dc8979806e022a03bc0770f6b360c138902c8caf0f3c330844d0809182e2f786028a370f341f644498bb607ba1fcc6130d850c169138e788403223c3da4077a05a0fe410080771e8e0c34729407787f2080465a901104ba401c28d903500ee1124182451b996a40440bd851b205606640c68eef1e8e03fc2ac831102e90806137901104020fe4224865704b601ec80387a110e21f9c8238cb71e8e40d42248661079e182c3048559080e10fc80f863120661bec39682fd062a401c02789790491411e30586091f370c0c124454f879a01042a743f987f2394c0bd82010c4641248088f9b01ce06140c88e051e8e3bbc07f9047007a1ae409d901f05da478a823c5170a32478c80f502f8a9a0c440b94ea985da146438b4e0d85460dca1fcc3f92045261e17382e506e50fe6100860904b609bc803901107f2014403d879b111e261c73c9047011e125a65bc22b236d32d60c581a31e8e0c3481547e181fa053a100c2010caf013c12d9006892f38140738f9a860b1964115830904921f84447879b00f6062c65a42018402408c2248497206a096c80386590456195c7a3830d20563e6c0cf807b0f4221c43f38249060a32d613790108caf1964115830904921f84447879b1c190c3633083cf0619112633083cf00524562186c449135d0aa630d861d003d08060288497206a096c8038ba91e8e0aa424b903500a2096c8038ba91e8e08ac32b8cb7196a3e6c07080e71cf23814047904700f605ec0ce819120223bbc01e81e501fe0804817882684030f1c1fe8ea90a4e0804069817505460c341b9504784561e84817c8710fce091c75fc29901a53aa61e383fd0a4e46ec0684ba9878e0c245d490750c1f3afc413460d9cf203847cd449784de404424b90792045125e24b826f2022096c803804f0c1a183c1fcc00120e20aa41fc902a8c1f013c823460d8f3a1e8c3d08891101a21c443b88290fce183c907454f89320faa24bd02f04b6401c0278ea92046146c815849720f23e6c808819f0c1a01ea24bc3cf0cbe32dc65a80210052319c80f863b087e101c1f5854f0aaa123624b848d0b8141e628d9078a32718ec8c951fd8a9e17021fcc3f91e8d3aa612d9007009e40bc13790111d5247f481581a300f600041fc82a91e8d0fe60d1865b009e0c0c295814f17ba1edc44183f8a3fb40bc12d9007009e3aa4137901120e2411e824807a9d531e84754887105fa411a28dc3cf0cbe112428d51e38c6240ca753c0511d4d47462d88602a39b41e48084e539ca640aa8e4c51f05da1c5a8dfceef03223e6a8dbc659242146b634286a4a32710fc340504b878a00a41ed50478fce41d23cfc1ad236d1b86370865d0d85183e32d822b048e0a641e3860e8d730f34825460f8cbe411c30f86f50c1e1ae481886e10d851cbe41286a08c1b1e7444888190c1a467c21f901f078a00a41ed83d90f3e13ec39784f508f640cc77790351c0a0bb4184803d1e8e06b4916472f878a1cba306c04f04561e743d0889110e220643f382490c1a196481a919f087e407c397c02907b61e7c27d872f20660bb4777517f8f821f328acd01f087e101287bd1fd103143c6014879e8e5f00a41ed879f09ea40cc31c872ea0f31d5c8155077845619641848248a097011482550758456196c1245071804200a40128eef203e145c1e6863b209711541f65049833a3e6a754c65f0cb608ac1e3879d0f461e847548891101a21c4374887710521f9c81890470d061bd43075047878e08ac32d824907fa0bf4293872c9d53196c11583c70f3a1e8c3d08891101a21c443b88290fce0ff4123852705323aa27d6c8271d7e091a754c72d0c3e1bd4361860f0d0640c2753c3c70cae14a41fe429185223e6c7538fad1b060194811841b1d513eb6070841f1cf201ac8114ea785223a9c6c187531d5340ac71890330e9e09b48084ea79f3640bc02480e11cf201a40358067200e48bc8118ea9111e21e47534ea9878e08ac7a387e1103e25c46f783fd05fa40d4546c5270e55261e11589869337002400b86450a2a0fb2148d02f0092407c4cd8d83005210ac7cd80e11cf201a40358067245e408c7a38ea9030a2a32145c29105160dca7d3d17710413d463a390329e2b1464176813a9337407c032902300be39e40319007245e40bc024899a9def1cec81a4ebf90e21f9a75ec6030b62126a4cdc22b0822266c754c4111d4f1b6433a46c18c3e1b02745c293017211d424c901f00520f62744c009002218947444e8585263a12744d02f0c520a4c80f8e85893202e22a3c61f0d91150e2a385430b8139fe8f688789ca7067c7cd42a99f36009477780ff0052407c1e68c67004232dc65a80e11cf2023c00f8235046607941b982010552489a0f2c29103ca17da727c22b0ca2183a412c61f0e21))) (q (q (ReplayFast.packedGroup 6 0x224e02789928137073c04d488d839e450a445c385224d143e332850e9113194c7a84885808e4872439c387229521c68b3916490bb0f3442e486f83763c52435c05d175121a602e8e5290931cd49024815845231fa112c225243d05de0ce817683bf072c0ef41f7839a07da0fec1cd03f91d9e3ad8766847308a411c41e1839607820f1c1cb03c5076e0e581da83bb072c0ee43dd878a0f720ffc1cd03fd07ee0e681fa83f307340fc43fd878e0ff2123c22b048d1da63ae87688f43109c3d047d5902a1f523e4c8150f911ebe40a87ae907b21cc424480d90e620f23d1c80d0f45001e4388006904f21c4413483b910a20ea418c88510611eb644287ac905f223441748079126201a3c8c8930f2120de44988369013226440447ff91321ffa426c88b10991be644486f88b4721bc2d1486790d2168a432c86b0b45202643285a2900f219c2d1435590120d52402c80706a91e464028354800f1e4400349718c3e1a8a4b2c65b00ba12a49064449839e11224b0c66712d11fbe2c087ee91ff017483a431f879e0c7a448c41d1d4d0bee1e782fa911f08bc4b247018ec21c0211bc62f046d0f4e1e991fe91070174907487f8bd2476a3c7c3cd0f1d21de03791a2892b0f3424a47c7879a3caa239c06f233909ee0e787c68213074c0844233846609ea1e8c3d108e507b60e781ec83df073c0f74243845e090a1f4c3cd07d10fbe1e683ee8d171d8c3454407879e101a279c3d309e5081e0e88206841b0744106420583a208121f5c3cd07d50f9e1e683e68f6b19a43da486d879a46a242ec49307d5207e1b4836306312066275855a8fd3054400f44038b460d54201886c8f6f0164115896111fe25c23cfc4270f3d1e86018879e8d57006405a44fd8cce465227bc44b079e152418f440390e62022200c2d302750fee40687e887db169c2ad4077a42209b403b43dba3f619d21ecc1750032034a182c09701a50a4601883c710f621e4448888f1032207c1ec83db07fa0fec27e84f70bc211b42d1885d0a6d092673f867480ef360c03b8249081610ac20f8433203e408c81583cd05220124027804d200e3d1c33689ae8523360c03b82490856407c1e684332056107c811840b0522145c02283ed0c22191481984010a9241c2148cd8300ee0924215901f086640ac20f902308160a442a583cd23990a466c18eef0f4201dc12484332056107c811840b1e8e03f40bf82910a4e152481a8305029e1edc44187e5136a3924803429180ee360c12484332056107c811842b203e102c201806b133639e481986270521100e03b8d830492107c811840b0856407c1e684028a9f19a435542918522036c320854f1c091e868088d830492102c03b842b203e107c81184330f4240aa428c89310a11e861e680770e9e1d0c81990351336152433484068f3f0f143148e3884930924900902a8e5b0f1c8f1430f8cd60c3c8d246fd8dfa170408384f28d5f0a94914451d80e24602287c6c10e4d13fe28e850e860b0c2427f424980ee09248dd83048493360c9088249009e13fe12b9006849301dc77b8249060a1abc7a3806f2422360c33483111f5a319a124c3050d5e3d1c03792111b0601dc3ce87a11d162244438900710321f9c115865104920bf43cf8eef004a40bc037879f1dde01dc33487b5234a10f4819901f0c4e13fc37ac3c507b51abe37a90351b06484435780770e6a40cc704807b18ce009430c86111d523bba37acd830d5e0c143348e0918cd1abe18283cf00ee1e743d187a111222034438887710fe1f9c7459007045619446f78247136a40d417e8669234a1cb481986f50c4e19d48169031053a1abc73c8e4f00d60f148c984069d17095c9084e898da619d2633c305079e360c03b807b00520094633901f1dde10f428b878f080e1264744829097bb08ac1244315845619447cd430580ee0c54182854d1ded0c167a38d832046014490880770c9e0f1c18a852707fa209c43887e704ae401c11582471c120a6403b864f078e360c02883fd103e223c3cd88211122206403d80210002319c5ee8e8b03ea030c1824315a05e0c5490883110e553eb63cf91be9ea308ac8db829d1f590c568119211062a401c7a38d831c123d1c91092111b06014403b807b005200947a8901ea44301dc3d088710fce26d417e872aa05b01dc332902c862b0c3c395424f80da08c418a824e9d17360c03b80111d123a2c148521180ee1d5480852018ea601da8fec025033201ea8f1c52b07f947360378402a39314cc8dec5a310bb21744468868a377152477b5193887a407a838c7352069411e03381749ea33bbc7a886fb0c8a4722817d0350e7601da816d1a51ea1258607e8183029d15562aa91fc861b01bc186450b8a1617023dac3cf00de1564203449780b22582202c3cf080901de24b902d0cc201dc20583cf0f6a101603284048f6b360c24b9193092e01dc205919f2059125e3da902f092e408c03b8413203e102c20e902b133640cc3a59010892f125c817c26f20591ec60da902e8c1b006406c4497a39a40b424b82711b05125e8118077205a104c80f861d092e183235cc5150b29187631d86b8892f408c8239007205a01dc209901f0c764044838805d08163bbc0cb91bb0c3a197c81a8cb70fc622443d88497079a010404783ed003e13d428a80fb237a04628ddd023205a) (ReplayFast.packedGroup 6 0x91c75f8299053a3e347d68ec29cf7394c6ee80270fce271403d840b1cf640048724e7b9ca6377473d84130082430a800ce531bba198417d8f2a9f5b019c9144fa19ca637740ce8ff89f3f0a644d74f9d9ca603b46ee4f99a1fe394c6ee8f9381da3fe27a6c1911ff13d2e7298ddd01ce3fe27a4c44505f53d1621f83ea9cf7394c6ee840b0832104c73d4f2b9e563b0a7a1ce531bba06147fc4f419d863cfe7298ddd1e5703847fc4f29836647a2124c24924193bc68f791710ce93bb602f808f1c053b6601882db04713afe02c830317b93aa62828ea790a6219a741c5a50abd3a063089194900320048874e7f8b5e17fa73ec4fb0de939ee87f90c30c76217273bd1a7064e08e273ad1a70471195e03286569ce711d42704e718f661f72729c271222a09b4727c755211d393609383930bba44824dfc0330c5619d443d9177234e47bc8f5847504fa26fa71cc6d3223938261559228880300cc37a823909ea1002400c74d223d0b5e3ce879b234e1b1c11c91eb048e2f741bf82d704ee0e843c888010615129602791fc893f127c2d484a4936b1b1c70188ff003226d2701c65b00ba1b1c75f82469be33cac4c24513876a0c6a285c5130a15006e12c801a8e5b016c3964c7f85920bc25d4c51f07dd1e363328e0889a311dc8f2431580b20c52060c3af0785006e138801a80a7174c291401b89a20204205807704da006c0298e7d20164054060902708961e3481b40c189522ea2029c26d0182006c268807700a609b43aa900080a709b4205865100a61d548068c7f201e394c4b24c7f8102112c809878da30a38e2029c05304da102c22084570f1a403c80984a910d6222473c901d20320bf4332874d234a406a3c6c053062a1f9c413896518fd006e136801b1cfa03063aa8e72803709b4268840b00ee006c7a58f3f1e8219440608f4512ca47b443c878d1c8a3d0a3c6c4570eb23d22060c26d010246147a6401b84da13440408089010e102c03b8df11c06006c7269027201640841e384a900ae25941158e4f1cf2208441482fd07f605d412380fb01fe3bc401880c10f19393603b8e4d200a400c25480570c9e4834729d1ed10f23912726c0771c9e1d54807900d095225943148e79104247b417e917710f205d4777801901fe1b6c776901700620a4c8f784750171391636e8eee8037380c6f884d11c8a006c7cf4e4584da02040448087081601dc726900f200212a432789651cf247b417e887902ea00647428e45202d393622b8e4d0eb24022726c45701020224043840b00ee393c3ac90250952259473c91ed05fa21e40ba80191d0a40e4722c6250db619d2701c26d09a2112c7019013081238e2701c0771c0603947cf4e078baa126a701c7590e86102481d4df184da01dc6f8875501be380a6f8c0df1c0d26d617e817489a309642684985805a39fa268c27109a1183e5ee860f07f917d60a483fc89a317d473e89b509a201dc7268e71130a39dc328805904da39cc18a87e7104e0ff42958e7b17521b1c43c8f931c8a00dc2648eef0cea39d43118bbd8a2e146a4c2c31f1d061d0c1368e728beb404426889b500ee09b47948bbd09523b62268c0771ca6134473880631326097c75444d1936a394c726807709a217d475390071be218747228e311d0239dc32d82731ce60bdc0c082df092e0fcc4c24ea79d5239f4753831f1c623a0c39a8e8086430d5c1904f978c760faa745ca770eea2a6a729c2711ca5393e328865b204d17d603b90311d1639ec80384151ced13462fa8e4f202226d426882591c9a39c403b8e77037239140de8e731f2609c473e4f938cb6016c18a874f17521f8c3638e8122ee21e47188e750062130677784c123c9393e2fa901109a226d412c8077037a2ef403b84a91c9e3b660728f9517523e4a727cf2900ed2f2e1c79120977b03947cc45f5a0222ef473b89b51c9a39ec29584d100ee39642fa860517952ef680884d1136a01dc79480e51f3a2ef47cc4ba9860639e2268c07709a240446f880e51f2e10347cc44d180ee13445d482711d512ea603288991f592d2632f904889a3404426881b91c9d13468088ba9006a01dc81881bd1c620bdc729863b0a3616340728f991db23e547d084a905be13445a44f2981ca3ca2729c0772022394c0728076a0670b3c0845031a022393e03b80e51c9d40be7d383fca05b148c2db849ca05716c42ff4bbd895214ac5de4f4d9e963d043a18f4ca04717bc103501f8a3e21d2808c065232d38e671c901d0e824052803c06511313eb673e8e8b037a38c4739874f1d013e6e23891989ea30ecc8ad4ba9975201da6f8ce77081a39d24dac077136a00d45d4cba91cb2037c6f84f2ba2e23bba4dac06100ee26d4795808a9e8f3bbc314803110f645dc37a4f2b836239cc0728f949e2b193c9064ef78ca2091a777c6290ce93aa673e84171ced3a9e73e84231ce93a2e73d842d1cf939e64418c678c1e23fa4dacc6704e201844da8e789cff11e48f249af935e220a71cc7451c7139e67ce87591f3d394e7cf84171f31393e7ce84151f3138e63ac903e9c13458c3934e05a2c2479a6f2c3b51b0717bc89a4c6784e2319a63fc7592049319e0308077011606cc0728e7b0eb239f20f7c5d703dd2ea607280eb1bc926d60d9808a935f20a41fd8246932719b420348998cc2101a37ed1510df9)) (q (ReplayFast.packedGroup 6 0x1dac5eb4f8d90a61402450c8a10ed13d3e3b58be89e87175c5e54e718bda39c27a0d01508f9394e729847e9e4b0dfc2e380a503c7044c0f14e7b8ba61802738c5810c011e663cc884a9ca720ec3e24e4f8cd21012720caad1c131dac5574ddd8f821eea6c4c795096935662eb91749a3b175c90d4d1980de465a374c3ad067a0f0a357c7ad0fa11ab635686af00ba016c6ac46af8d5a362402c8d5c8d5b013402780511e9d158e027841d0cb601ec8fc83fc889b06ac192427f889a401a0f3c03d027a073c0f385c0804300847a08e4f0ac638e4872827f0cb639c213fc27f1f1a00847a085631c724394727825b04de1abc82c908f0f361b1c434427f8dd23e4c7ce80211e82158c71c90e51cf6393c05f86ad1a32347403386af0f3a1e6c8d386c723d608e41bf825b04de382482c908f1c8223fc12382d504fe0c0479f46e98dd23c947c985630c6a18cc8619019223d1abe3578f9d1c9e09bc7a1908e8dd3393c374826f211d1ba63578f931f3a00842b18e7b1c9e394c6ee82db032e01ec3ce91a70472188c32e86e90d011abe0108f410ac638e48728e4f0cba394c3578ddc9f273e647274e8980ce44da2b1ce4f0ac61154887840b1cf63a247c98f9d9c9e394c6ee80271f3309948214f4b8cb6091a744c79b0d8e393c2b1845121fe10fc8728f410042394c6ee825b04de416484788691f1a019c74445639c9e19fc33e840b004219747a08e531bba430c01482ab04de099484790430c6a1b0c30f8f430f3a45dc8d386f5201608e427a8563223d3d0e73d8e531bba3e8403d4e7ba006393e88a8e4f1cf60984821460d80ce18340bc4e7ba22a3d0405f80210d5a394c6ee8d191a3a009c73d90e500a2107c7a5806920b23e647a1807a9f3318ac013879d0f36469c363881504723bdc1bf82771e993d0e7a080671e863e327a5d0091e8238240104e7b9e8200840358f4b1cf53e4e7298fad1bb9035e06b807a9e9b19440278ef717ba0b0c1d08f3f85421fd44024f2b80d648a2761c03d01713a260748e7b9c123902373c4c9099e1b9a71cc06b09f91e7e01291fd21ee1e7a307c52705fa183a706c79510c9347e324844f10b92ef637486c4910b187c38b47d990061fac14446c18c321b02373d1ef1f4e220a0a6c64902991abe20c841321fe430c353c6e70d4d155e3ec8238880318d420044af90b614ca256c04107d111ce21e8bbc85d3155c8c142918c92011c1f74201805201ea0f2c0ff05d204ea0a6c0470a35008601090088233151429f85c0804339ec88a8e531bba00842058431083e10cc21590ff21ca443c861804109260a4443683e90c461844322904309ea145c239911f004e3c947c682e102fe03f4080c119047100867298ddd0042012c761804f20b201243574021804239ec88a8101208618ac256911d0c9a394c6ee807b138a21f474440219ca637740108f9321fd008601090e51ca637747fc819f030a443c43b8f8c820312b47298ddd02023c940a68ec30096079403d819704c2423a0f2c14d110a3b0a0a6c1011e4a00fc11784ad004243941e78e7b222a394c6ee808f00d6007c07d921303ea12bc68f807b0f361b1c10081e50a4e05940a68f8c9a3f394c6ee804d009e3e3482c8165230112be7298f4d1bb9040601090e51e7e040476141e580d6034c8c182990cda12ba080c03f079e08bc035808f003e040468f8d1b2426034c1db81e51c1922167298ddd009639ec88a911d0f361b1c128905910030a7477b44ad804243947298ddd004e00a482190c30c923e64148c43b10b900867298ddd00a2447473d91150c9a346468e84ad0042010401e90c31e4a18a440086751e8e21f427d89c5052221be0bf807a900339ec71c9114895f3bdc82c44ad9ca63774795911d1cf644543268e531bba023c7fc8f9d21fe200425680270052009482190c31e4a1924249885d242e113c442910f00ce1cb47c644ada23a394c6ee80511cf644543268ff91002483425784ad07fa3e7487f809d1a3234744378f25032201ec3ce9177234e405c8618493242e489413e8395102a448482185db0c920fba437d11d1cf644543268e531bba01447fc880107fa483425784ad1f3a43fc047809d1a3234744379025221e407c861901722ee21ec3698eeea03f113c80f50178c52405a812ce531bba014488e8e7b222a19340cf872d00f63e343cd806701a6380c152905890df44747298ddd00a239ec88a864d1ff2200490684af095a0ff47ce911f10de1d34887486f9cf6445488f862721fe027468c8d1d10de21ec8bb90172186124c227901d8a2e1e3a437ce7b222a447c313911d0c9a3a22400cf9d21fe394c6ee8051223a39ec88a864d1052209c3d1887d100201ec0ce81850322067c8478f8d1e4a443c07f886f223e189c74448019cf644547298ddd004e00a4012904321863c94324849310ba0fbc227851f1001092632686d5094e092280dc63b08a2217280cc045203d2176020885ca02f1bd48f785c709ce120c80ac83b10c93d1631d8f44a02701c48d7500b85ba402a807c06f233d403631a91ee9e9319847a4500b8c6608e27d6cfad00f539ee73d90099e963902802c2c90635400e7298ddd009e39c612d9058823339c408c50018caa091a7d6c19f1ff139ee137908f1f42447412d90590caa394c6ee804f04ca410c137908f1cf6) (ReplayFast.packedGroup 6 0x5c2228d0b039233b431a803308160dc42df81d30b6a16ec3ce9177234e1bd48f78239102a13d416981e70146316a133c5ad19fe005c2228d0b088634140e48ced08161e7c025c0490096478a0eac1d50072310c01f923b18b507560ea82651a15075600b85ad19fe0754621845d1a0a099c15441d5a476316c0e781d5247107262d68cff06d616b467f801708a6310c2278d05061e31e40cc81c9197207540e991b3004610ec67c805108a2342c327840b03a201ec3cd86c723da48143968527191a01b466388ff05fa09840e38172861f072465c80470b5a33fc00b844f1a0a114468581d3039e1d3468b82d78a3e48020e4c5ad19fe005c2298c430046072463c80450b5a33fc00b84531886008c2288d0b089e341416b874d1a2d0b5e0e48c790b5a33fc00b84511a16113c68281d3039e147c09e82ed05531d6466b41c98b5a33fc00b845318861144685862b087633e4028864f089e34142058c1b039247f43cd874d0eb21d048f68d1719ae346c902872d0a4e0b5c1878cc6802f16b467f82a90012005c67691e51a2a31ac035805f00ce33e46218c8d083e10746858d05203618ec30e899b18b6146c63c8d1704ca008c27a80fd02fe32e4080c63305c2040268ac01719da16b467f92151a2a316a1b5d21518b5005e0e891db0552002400b85ad19fe0d941b591cd188610ac20984291a1633e468286611f3e01bc378826f227e335c18b8d170e721a0468d861523354736154806519f210441388d0a85530aa462d916f18d6345606e8ca489fb191490742a9a39a342c2d68cff03a2485467682a9006a310c21591da8553473468585ad19fe48bc67c84fd1a2a19341e7921519da18a40e981cf03aa0aa405a8f9f003e0bec13e8cc7045e31ac65c8055053a00cc90e47f98ff247aa917d1cd1a16074491791daa42b010490a522f8b5a33fc20f8411188633b401a9215892648528e6c5ad19fe07448d0827119f2310c91782711886316c8b791cca47b104c906523b81ce3292917d01b19da104c8ed45ad8b5a31ac0728ca49f3f074c0ea823100e2007a2d6c5ad1f3d487690e91ea9f3f45bc0348cc703a23e7c15580d49f3f33e432d805d22de017c621841903a234542538f9f01a916b69178c5b097a16b40ea81d100d60abc06745ad8b7e073c2d681d5017602d4020849aa4730a3405a522fa45e03a4621522f81be48bc63546d58caa1b546f8c4231be148de2c8858712d148d62f581fc81b3002406c52318c4a19d2917c05f22dd48ae0c6852b0ac548860e781d1129d47e6320803b08a647e2370c6850dc1487e3b58ac8a41f113c907521d8ff2091a895c043225548462278491241f14541f3520580a20ff2900c2ef027947fe32091f8a3f7190422791f989220faa8f3c0512273068c03d42a983a607541544ac3a27208da4f2c9e501422b0a8f2c1d123b5478e8b78c6aa3b709ec65251cd81b631aa8dfc44309f946ee23d842b23dd44e63ef89c501ad1a9e32e86a68fc301340bf87e0844f051c0fc4219844e086234fc0a503c11a7634e869f0c4105ae2ed8097011e17041af921a82cb05940b5801ea2570bbc89c46978d2e1a3c89551b7876a17c40b691d88e2f18643088716a35b17c40ad8206a3531c741f98533234b12d43ca885e93ab17c40ad91d884430e1404f81e08433088410c89d4a2cf429c6de8413218d1b8e37191aca25744ac33a514789ce15b428251398c8e090a792c12908912f161c98f2484f709ec5e28b84a0e3139c4044bd384960c725e8c5d70c052f1610b910e96cb1dfc5ed4b3d8252148a585c71d22392b1e2eb9146943717b42c385fe84f7443c8389167234609ea402c7090e162f1a3fdc6bd22721da2171c2e317a61dac5ea42e38ee61df45ed427b84f60afc563427b85c60afc13d821917a109ee15f8b3d0716084413d8a1a85c746941bf81cd057e0acc585821101860e9c13b8a1b071e07c42eb86e9178a44845ec8b6502161d742f582c310060d5440287fb0fa61fd40ff829f17ae0c0c38682e2a34b086415f8bd0a3471dc48c0519d871e1ba2897c5eb07561c8c897519387160d0c1e1518584ee032415051278f6a264c18c4f25824e07b23ccc2a10f3212e244bc3851e4a1c343e48897224d221631f88850d4946063bd8bdaa2eb0e2c1e1512f82961da489781fea2cf459c4d691718ed626aa8b3c213221d4596150915b8fa61fda8a8c38b0dd1443e8878a889ce3174c738514b871e0f0a8a2c3ad06760f0a8a1c277051144de25e9114a24f1a642e68766a23f11b4241511d89ce15ac29b51158bda180a838d071151241c4887c76b151543fe11d82f0a1cb1e5425c50c38b621282847c6410a3541d61268316a0e3085c838427b8bae451208ec5d704f6448401e80a9023a007a838c2b9170941662c38604a08719141f5503f8bae44825c2cb870ed62e12084c4ef021140ee3e48856a0731dec5ec50358bd203240ff5031824e0bd2815c23b05e54096275855c96c71c7c5b1501f8bda161c3005017a0561282804c7070e122cea803cc47030a323a801c5ef02b122863ae8723058622827fcc6650e4d3eb633489688a5f03242f4875d0d7a12e4421884b0f2a201c3ea889d03fe14bc3b44fa78bd2052c1f9913d03fd3e767ce84b29f4304340ef4f9d908e1da2099c13322413e6634c8a3e9f27)))) (q (q (q (ReplayFast.packedGroup 6 0x4400c81790a96162438884e50d822a547348e671cb639847318e6b0c4a22223e2c5e70ff51aee44f87688d6f3b641b091928b4345548ed8b7c89071abc0774355806e04da163c2890fb21fc42d0880d09050a1e033816e845b01042fb420d96422c8a0f5c20d03d6283c3ba8a3c83d7083408d8a39157a2b8c8e6809f070a072c16981eb21e21dd45d541eb87521d7413b87bf0f8a1f043cb87f310061eb40f5881105420a7c11680ef05120a1c35d86b7009e18bc01382390fae1b1c5ee82c706aa24043c54ae3841a2af40638b9317f21dbc5fb4abda4b62bfa51ccabd15ca1dbc57349f188ee345a106ca3913e105b62f8816d041928ee334872894730ec48ba49f193e2046c52d82bf147228ec5548c171826030c91a87cb15c527c61c5811b13e20f0a57ac6b524612aae261888a954f2aac3b88aa68a6f1c84273856b029614da571c7a7249a03d251cc79114b6472c51c8277013e43c43df87c50f9607ac8aa887318291e465728ae70eda2b8a17fc7cd0fa21e443fa82fe93e30eb44f84a5b874e0ea45554a3b95ca027c51d49f196462bd452d89f116260e8c924528582820692282c8510a09323639084e70bca3232941d12301f137766ee81a8a4ff172c93f52818b960dec93fc10f03bd49f60879146a4eb0d841e1526f81420772932c3890731452693a87ce9c9703547254bad8712452208dc11b175a49bc932527b89ce323293cc4111b5d49de1648316a4eb1ef40d35273a3b2019c89a5271806a022a937c2bd239d2c9632f872896432c843b68b2496f72dec3b68b7ca4db3fac7f686cd1fd14946360925085970b2c1b94d3d9a7a1d9469c4bada4ca1dac5d6526b80c205d2934cc130ee2305a933c00d02e9499608d82b91755498e01b82f6a0eb05a483a514d8ada4532930c1410419497e3ba8c16a3bb17ac8ee525d898e03da92dc77f1645046e3ba811aa4b303142f48c78a4af05d492ac2cb01fe0bc2929c1eb0fa145963599164a4a31994398524f8f4e1ea442087c10972166c0f0524d89922fda925c4c923ce03145595249a2fe479a90ac4c901e9046e3bf8c16822f06d48ec40018236000408b50c38b4a430a8aac5eb24291fa60ab87e8956745543e849f1956643c44f85247898e0fcc25a40cd874e07f2065c0cd0195478e06183a723c549160f587c4a487093c13a5241a44e0024912523fa26a023c907523d8e220bd291dc121025e007a8f2c5cd0d324792238c471241d0fe630883f88197032c00f5153a3b2454c0ba52398946113c250523190fe0e9c8b24ec3a2423b0c90d522f807e17da90ed21b224200f49125215818607f2818d03105f1484634d88810fb52a5654a8b13018a296a54ac0c3018e2a52907d1d9226a019c069520ba2620efa900c04107dd47fe00c8174a3fb0f7c24d4233812a08ca8f3c0c50bd207f28f2c0a3223f130c88f502f8d3240ba59ec58f1679478e2f281fca3b7030c0a281f6a3ab0ed41b951cd982e46ce3bf8bac82670e4c09951a5829617940fd51398b6e126a878c5d1044140c61b48296a05f028c144502b901a1fc2289c2c90a2540361c991209f4f0e8c7d346e789a61b9a627c411189d222620b88889f431944918416b839e05aa7cfc04f22713d2e20e91e6958700ac5614249882e09224f0c63313c13bde028923c844f17941134ed9872640c2742c3811f41035e01180d69cfb0e4481544a588661292400c04f10011d7e0208e848df31d7c37c4d1b870a1a7a62dc38918b5345e019900c9a2b01747a54d0b885243c2174c66705d11136030844c8267176c0994473808a11ca2a7c3cf0a9d34161d88d8299ff482c39a87430e82420a67cc38f03e10a563218294975319145d4499380e2264a447c047111d33b61d889d48d3f173c34f4cd78bde16343004cc78b92043c1c481de9973175426e85fc994b0de41df46978d2a1a5a1ccc5cf073104761ca811c991b47540fd4c7983fa1abc07b4c6b8bca051c0fd4c5b8ba207821ccc0a103c10d561cc8277077e0d5417fc2ff053d0a5601f82950485313e01486290c9e313c03d879d0f3645dc8f686f50ad64812627c64f005218a42bd8575205e1bd2626c5e109ce469429a4c43809e3bda60ed177234e10025d4c0451751306e01986350de929362a4872a8d7f199c35f472f8c7e1cba025c04b189e036c63149e185c208e24d7c6412421222602e82488f3f00248ca43db87b6091a133c05d04cd16fe02e88888b5b00cc31a91ea8a3f11448ff42a9844a065c52687de84cf196c4d742258c6a3b620eac62923dd074e21d91fe8393307406e8c2a836f2e543ba8bfc809703840738c4c802f005c2d68cff0096310c2238cf908be342c327845d1a0a102c0e981d1036e205c8f6872d0e82323468d875900c2335c18881b102dd06de00b85ad19fe012c621845f1a16117468281c919da075465c86350066102c0e981cf0dea39f427a8c79006e04dc0db82a88097012c67c8051039233b40ea8cb90066005c20581cf03a2099c03d851f044a329228fc17b002e16b467f81cf03a2137c652895706d7086c109830f8ef62782133c1d51972005c0e48ced0c6a00cc205879d22ee469c37a823909ea0b4c385820b1a2d012e0e48ced03aa32e40198017081616b467f84431a0a012c133807b033e3292133c26718f2075465c85ad19fe) (ReplayFast.packedGroup 6 0x318606b807b0e9e31840128d25051a44ac63e449784c61ab4132836d06ce0c5c3378497060630a4645872b1912107c308864b0ec216cc2dc85270aba0ff441091770e9e323c388851509ea321c314904a892f192c13282630b6616e45ee87e50fce229c4e288270e56149c2ae92bd19ee322461c8497031631d4709840b08564aec67152bd84c60ff42058c25083e322c9518497029a145c63b4c258816098c6208c290822125c61b8c252577145c0a652b9989633ec2098cf299eb30c46608413197d21ae65e8c85199e21ac66f4c3da57230f467a841319cd4ae695c8c37083a338a95cc40f085230e295bc55d0e554ad63a78d2493bb1924239421984322772959c54b1a314ac65af876b16c14abe3948ccaa55b184439352ab8ec61d8411783cd0c921882954c74f19914a9e327865119814a9639a8cdca54733dc675841318814a863229132a53f04dc8c9813ca53b1d1c6bb43db8ca20f6a94dc5eb075221fc35e87d30d754a66087879124fd07ae06481eaa52f17bc1d891d8a52b017c04552098cb64822329c6530f152f860c48d5a95bb2b7434c8be0a52717b48125291834235e2571c01315c545ce019900b22e60f72947c38b24b60f0a899c5d30b0244ca946cbad22fe07ea945c66112d12bd60648af483ff0eac0ff526f8e3a14ea29bc5e50a6d2cf62e7926e8bb7176c59e4c4f80a2313a7a5c0271e951c061bd8700a4c30854930434d87460d32944c38f2465335e2e98cd693c300bc4f042e980de0ba2943c02700ed46a62f391a8936b019c4da452f875614ba893c06f224d2bce1d28af2a50b368c2118dc6a5070bcc80c82f0a4f70d5c18d4701870a1c02934c51505e934fe07680e51a7d499e6e280e11d5949861ce8c6a819b030c06651db80de101a05ac011001202d224cc49923b540c681883e8a48348f46d192411b8d077e1c281dea4b70d841ab82f2a49b006400680b8a493040c09b470187122afa166c2cd0e01491621590a485430744150523ba476448291ed23d2162104c8685241882236c291ec41f0856426291ac14d05ed209643683e70f1e191417b46a98c7e209435452278c76146a90bca1501422e32818c0472061281638f8a0493a302844e8470f9fc23f943a78fb48e031c3c38040d980160362900d0c521d6107c6dd51ff9f2a0a147dd51f18c820f9a8edc6412401037e72e8fb501be37ca8ead1d523b637dc06d8d72a3b7037c0718d26a3ab398c6f180e91a65473e051809f13ad40c61c88041008a40c21b4c36906b60be28e6c61909e5472e30c86110e21195632a84968fff0bd437d86b78d6e48f23dcc01123fd0b1e13b82c68d3f004c004813c869b17940a581fe814b029434a869e861706943dc87bb0ffe1f04185834d24fd46ce2ba91b1828e1f646355149828e4522705c6470e250aa601482a8850f019c0b840cf819e0a1a6c8c6d30d9e3ae20f6c0ad024a07b2694cd9101d603b46944d919c16039c6c851a585863cfa83ac035242d2036005880c81a3002c00480d0819f006400980ce94f70d1c1e14a0f8bce031c83a41e38702172c0f149dd941e087c10b89dc941f283c1088a7a914309dc4505175868245d28c7c0a125060e624d0c3a5134131e60618c78a2ab0ea48aa5187957a49c28b2c66923e111c62d88470a23f117465a50758d7a30527d5c3830ecd151e30c85469db3002c00c813a9c9b45fc8f14e3b8032004c06947fd8ffa3a12223c447011527564ea872a9c2b006400680b69c1f006405b49a18bc6268260bc6b3225d305623684c30971304e8e7926886a3159c9424289a496222c07a83510b361e9c3d488410fda12e4367828897f303141134bf78df61ca25e2c5cf223d2e4e330862096fb1ad425c416d876a05b234fd143248a1a7a3c8c7910f8522861d086b30bc622820fbc3a703ed2dee1c085cb0226077a591c03702692c861d191a49627184438948958c721c4a3cbc8950f2e3a1257fc10f1a852b9e55e926701712b96909806b00be118a571c009026d2af6008800901712aa62f583ab03f52a9e1d59234952b0e2c08dc335078503061068341041a046c1c580c094b709ac17b4a3d87be461a51cc05f2425190e32186a293431c8c3b449018c2e1a8a0b4c16902c6007a44fc89f1c2a1d3c71d489f8e721cd470748118bb246c2406c00901a51fc6005920e8237046c106c7f10419046e1a0811a8ff702fc93047f18ed646ca14fc6fb22d21c420fbc7cb0fe607dc14f8141048a0c5a3ecc7cf0f231ef40d246b785e2191c17a45a18f5e03e22c4c3b50631046e08d91cd023616243b7820c8b13046c4d044e58752031c35e85e7098611b43cc42ff876a41d2150c2c923a9083692f8baa83d709dc57a41278bca15b493d411b857e07ac1c9923302361e440938b231552305c609827714b6030c272412783d60e4c91982bf239607ac1c982bf024e1adc1068fab02361e4417f83c2841b0afc5904127857e07ac1c99233154e049c08d81eb07260afc3c8820d05420f0a272d16522a90a86061923314b609dc1d685a10fa21fd415082ff182e1acc60942ffa466296c1d685a1018609dc0e6817b0eb60e1c5bd814505fe39747968067244e463c0f64127857e3eac08d82bf03d60e4c91981270dd233e47268bc523260824920836105e2191c11e826504c6094405c81bf038e)) (q (ReplayFast.packedGroup 6 0x21043df494d8eea1dfc4a64b9389be1812546ca8d1a5e03846f54a8d81ce037469d4a3b8c8609ea297c46d098614ba4a3c0dd01c234b20e4cd3901ce37a2025d16f0096072461049419476251c4a04a3b8ee2251c4a646a3a2521a8a4eec5ed0ab5251e3bd876b128d275630d8f3492cb17b42ae490f8bde24262eb8600911f48f420e84330852426a437c40f08363692435c4271b6520063588fe28e63043c7714711885649e2356c2c9072243fa34dc0c5154d19ae1db91d88ccb042c5d646598f86214c281400183b2064c0004647809a191a2fac6c723da17d45ee4647804e062c03d46438bde1802313d00313a90f3e31683ce8c37186c798852d1fb9186e29585291e79183e29190430a4917de2e985fe8b7f00cc37a45bd8b6616ac301455f809e0f6a252c9090ed6243a1fec2ab0d89015e02b84a91e290f3e0168710879b139c753914686e31a0c366869a84a300a4268401984a200620f2c66b0e4d010e02181e484771d8451d422f8e8e311a06bc6290856412a01fc73500410066130826501ae006411d87630ec208bc01f8371079e18843238d11079a156439343cd8e72344a1b8c26501ae00fc9558cc504c633dc951837107f900fe1e680d704ca331411d861b0c220ff43348665007e31640738ca2807f343c67b8263007e0a3412184a518d216fc20584192546217467e44a5851a00fc1af85ab045e019c047923b0bed0ff606b826500321cfc68943cd81ae098c1328c4086e3196c02e87610e4e183c39442d78ec61d841e78b92847f00fc1469224808f011c16b40d78eaa006611d8263186632f400c8ccd255608fc66783710cc2199c66f8cd519b616f4955866719b6198466a806f008e0f3411783fd10f221f436389c5100231942af8cd30866129463980ff003e023c62a80d7033e32622afc06f0a9610f48cb44978a2a472a1fed2ab0cc2335443583fc847f08fc1328cd4847f006466692ab0c96098c6198cbd009e08ec20f8497047e33441fe88790d8e47b4123896505323194033922901d231521fed2ab0c9619d43138cdd239614543a98cd2847f107c3b1823f1f42336414786ef0c8508fe20f804f10f221f436391ed138a091c1fe82990a4e471c66d85bf18ca019c4da922902f6035c62a4019997a098c619823b047e333c32d841304ca33542af8cdb0b7e319435680670826196c027887910fa1b1c8f68e03138a23fc1fe801904020bf4293817b02e9157e31482631866104c32d8029009e125c33a83db10f621e414c917723da075478a84c3238e334224bc6cb0abe1b6466c423f8ec61d8411783cf047e335431e8b92847f32f411d826318660dc466f8659079e10ac11f866719b6125c356ceef0b7b1b2c366855f19b1125e027887d138a080464c819f01da334c43b8cd0847f1d8c3b0822f0c4208fc54643718ec2156433487268477098c3b0836706da0c5c1328497186632f466a8c85009e19443568cdf10de08ec66685bd10fa0dc44e28ccf040219a40c687310a92334a2dec7611dde1b2c2af915d184a33621b8c651009e21e443e86c723da271447f83fd0292080211dc2631866099466a886f0ca2013c3b185bd06e216cc2d5822f079a192495591650cca333c66d823b10f221f436391ed138a23fc1fe872d1e2a052466984a701ae334468f8c5484774aac3328cdb0b6608bc1e685ab0ec616f41b8864922ca333c02382631866099466a886f0ec2277466e888f0476382a4eec6510c4e1d34444867519a6334436691fb19b1223e44785b3045e0f342d587630b7a0dc43249165199e0d7c1b6912b18e600949158cd30a2a1ffa437c42b083e3334667866925551ab61318497186632f40278c8504ca33541af836d1bde1f9c4e286ad10de102c219842b083e334c6668ccf13ba223c934814c90df1cd466e912b18e600944374a8d8ec21cd47058cdc8d5b099424b8cd5197a32146f787e322ee098c61982bb051e0a3466c8c55151a3334356886b881610cc0a68cd30a2a4a92356c625197a32146f786c710f21c6c328886b0cea1ab4612c6cd19b52a36011862523751c4623d91ee892f1cfc24b46bf8a2a1c422afc7630abd1ab63b186be8abf0a3c321449784ca0db41b3831704c61d8424b855f1476312a2afc3cf0ec616f43b083710b6616ac117855f198a320c665804d031619a48b292ab0e62191c65f8549199208046618a8d0f39157e027855f0cd2344c648831503161f9c4e2820119e631842058433029a342428a92b4840310ac100455f809e0f3c3b18761045e4aac31086470d5a4ad439885490ec216cc2dc87290abd1ab635687611916344c6758d1103161cc4014807b0a921e746818a8da2ee342a356c7610d5a344c67587310852152468146ad8ec210cc2158cf32336339a24bc26506da0d9c18b82630ec2125c95586ad257233d49518c3d0e624a9c2938a8d083e10ac6714a8d84c6309461c46ad8d5a1d84546872918952a366298c311519314e3b08729192130c6181818b186221a418a8cf698631d843f287e7114e2714709807b0a4e00a43988cf2951b1d84957449784c61ab4132836d06ce0c5c3258497198a30c46418cc11996107c629879b23da2a341fe4c538316107c06b807b18a600941468c7122564aa224bc2630d5a099424b86651a26312c6488cfb083e0c540c587e7138a) (ReplayFast.packedGroup 6 0xbea444c7551f8119560718e6e804b0094304c2711afd00960128e6f0ac701d406d8e01203632ea012c02500d23ebc07e826984ca3e8a012c6091f4600947f88455029a14547ff82690e963f02012d1af004a3f7212ac0e91fcd00963048fa304d635fc12a8faf1dd6066401285672456158c20e8f3d0a4e013c03d879b04d2071c4da46099dd6182412d8fae8c1318247ee8f490abe3f9a304c2711afe00bc31d8cad1962157c7f386f12036114470086090caa10747f88889004208dc3eb86c71a2a0a6427180d30bf2002c6ad488988a246aa32ac04f00f62b0c3cd80211c06002c28f4609832e04061378fc081fb09c46bf80270c760024033806b1e7a3f749158ff108aa18744cd851b1dd63ffc27a817f01fa04022afc4411fee09c46bf826f1f82157c2058419085e3f747f888991c7218742a585271ffa3bac32a8f3c8abf11047fb82711afe09bc7e08889004e013c03d879d0f36469c36391ed20163ffc3048eeb203210fc7ee8e031a2a220c047855e8c1311047fb826f1f8209c46bf8027009e222403d879b23da1e748d382db04721824317889300420a6437690791fba220c2538e129113068c0cb8ff10c3a3baa370d2291c01157e14c84a71c023ff456186e1004111067538e01011e1d7c01086db0abe35fc220842d1fe209b47188e771f81110602f80410ca218ac33a887b10f2469c3638eed1fba1104045826d1f8226f475f8e748abf3a9c700808f0ebe008436d862b017e32ac657802708623e842af887b10f20a648d386c7102a08e414182811e9a22247958fdc9d4f3a240748d7e9d1309b47e087591fe238c473bc74f1ffd39d677581ab1e79384e3708ffc9c171d4c7f84def84da1d647e04deb81d20aa47008cc51dd537a62e6846d0b45377600491969abf162c26f85fc9ab70fac28d8d4b891e121c28385c08b27170408c85f90b253506006800902e934fe2f1926e99fb176467e43e38bba0f8a646c3a3191921be20e886e86e318941b8471188461c42382c5810e09324610e9280835b174c6484043835a010a02bc41700ad07fe2f581fe985f00646174d39a4e6454a697c571235122861bf88a095cf1ee45734d25a3e240c2639c39318e5340e2f0924692870e1c81747c587521f1249ecd03127a1dac4a14d038ef6340a653c5910c09324e6498c63053a329a68fc50707a50a5e37782969a2739348784ce7866e339a4a4c7750efe2522688c5850c0932360a58c8c9a1f050429a4d0b8aea3322684c57b2531076e04f81da9a071dc44a44cfd89b647f22c4c21b1dd108d62118ef0832b064c6a0417782ee06540cf81a11a8905de0bb8d930326352a0bbc17703223be2118c231046a06140c88ed0846b08c46a5817d1abd08c60ca819f0312350200ec19d030a3d6a00ac231002a007411a81710b1205d24a3c5d5202d07264a381c899f7031490a4cc98bca051c6644cf78b8e14ba67ac4d90c0924164828775129133ce6ab818f1ae933ae1ab831699cf092c8e14ce390de367a05bc011001202da3c8c791175932362b58c8c99bf1d6c2e4880699bb3f047db87411f71336e23f859f0a0533661db8d82984330841cc4cd58bc2131c25dc3f30975334e6698b7e8a5f07342974cd38ed62e02666c38f0bae3474666912099a349ac0068f28999b4a5c6628d048ff3451c3fc8c6a999715ec1999298894b17bc6c184a523b1332610a839d0fb31f640fd4127828e049a3fcc8530f9d0216013804f0ff22f7203fc08500fe007a662c08f007a1292661d13506ae486a660c02f0cea3d1c43d81111ce932fe0bf8ab88b7f18d455c90f70b7d32f6035919699773f9c73780e31afd32ce69f926683c303bc89181e0893b084493243e387c602bc24e47058bda2062318c631078a16b411c87050d2d1b36314864d0d9a11ec77844a5894a3a22639c4a5247505a625281688fd312943f440cb894a032a08ec4a502390596252816482571294095469d894a1a72637c4a5231109e625282788c431294310401f894a007a4f8c42513e1194e1e3865297eb1944027802717ea2f74637832b00f531be3158e770f392fd6027862b004e1f8c3f391a7138a08e4198807a97e30a4c91246b9a32a185c1e841b5836a113c27e86b9091e121c2a14b478a2e47025a2c03b07d12ae6013804d00f508ee2d985b904764ada266c20b099a148a55bcab9168a2ad43488ab6968b1a643498b4495732d1c55c869516a12c7e00c8b1f196632ec16f8c6e963f47d416e82e118e50f6e14c91b880ab0a7402a83da8d7f1d8432286be96372fc45fa8b1b0d622c7a5fac6bd0d6a303a5f8cbf516221acc5f84c99806e01840d5808a900b20148048b3e992313ac2c08520991f323c7968d6d02fe3b6a647cecd1a8a05f46ad4999801a2662642c5311fa525067f18c851fa112964a084a499173ebc7fe829d1cdd32261c2927e990f0eac6354c858962398a36bc6d70dba1b4c88046d7a1f61b5c88b4c83882e10c46cf4941857e2502351c26f07851a8635186a0929b0ed48ec44a5929a129263ed20b24c131e60878b3c814b0e1405241fd956607f263ac68d0dbd31c620f8da098d349fc0878ddc982b031c60a4c65821a0692630c3a718f1314e3e580cc819309dc0649230987b0afc60942f587160b2419a82f498630eb418b4c2585f206ec1794c21982a))) (q (q (ReplayFast.packedGroup 6 0x1f8c0128fcf005e35fc0078ff70eaa3f041018eef0dba1b4c7f38ffd238e08ae0078ff705320a9c6218fae8407003c71c8ff6805f00bc02341b5a2ee469c68b8c1b0b5a11d427a827d0d5100be017810184c63e8a017c00f1fee00bc7ee81010fc609b46f78fc11fe20c540da4101804a3f3c019800f1fee45dc8d381d5102a11d413e8101040608240104203801e3fdc0128fcf0c5200cc8d38239102a45dc60d81d50ca208ac03a83c5040504060078ff7004a3f3c01991a7102a18a411c917718360754328822b00ea0f1408080210407134434b847b0c6213a416285a10df10406365800f1fee19440128fcf0c521b943778ffd1fce1b5402a8e01137e39ba07ec0251f9e00cc0078ff70ca218a4410882722ee469c43e81d51836205411c8eef08ea13d413e869505a61c2c3658021110a3ffa017c0251f9e00cc0078ff70c5209b47e0802f104220a48d383fb04720c9c47f402fa412149c0078ff700ba3c540128fcf1bde3fc41368fc10066194401787e30d8e45dc43c81d509823bbc23a8fe70d961382017c00f1fee23fc18a82fd1e7a00560d98cd0801f1824080826904b63ebc02780251f9e00a46558caf0c6a00bc1548eeb001e1e743cd9177234e1b1c8f68d17183616b411c900b0b8e0b5416c80151fce03f47a48fdd1a2a23fc904888304ee0c040e9c4e70bc211b420140fd9ffe18e413e80251f9e345c23a8c1b23da1b1c12d8faf0c6a08ac1e28cab195e39bc03686e300420f3c140868f1c022af48d08fdd0cb63454904878b0536139c40586f880db3ebc7fe8c8b200100560128fcf1a2e11d407489f11c02008401e8bf10ca9003e12d8faf009e00947e7802f05523bac191802900ea3e7c323807b1fe23cf40bd80ff061a3f740368fe7197637ac0078015183a149c410920880db00947e786350de2116c036823920160b4c7ff913f0a321c5a036c7df103639cc68b402f804a3f3c2058413084a3f747f386610de244fc3a58ffe804b00bc7fb80250c11011e12c8fae805f00947448d7e804b00947d1802f04ca3fda012c02f1fee00947ee843f20263ebc02380fd233d011e737802f0ac63fda012c0251f5e00bc12d8ff6804b00940178ff70c3a3fc420e8047004e18ec0228cad196248ac32d8f3d00da3f9c80d84510a3e121c700851b004213fc3178237050a2b0c3eb808502f61b1c17e80db1a2a39bc14c8203019d01b60138025005e3fdc30e806d1fe1011e0138025005e3fdc30e8ff10c7601147a283eb1fba11447f380471f5e01b69158f3d01c639bc033855e808f00940178ff70c3a3fc40228f451fba2ea47ff804304ba3f02021c633004e3d2c16e8556805f0094017804717523ffc021844f04a9011e02380439fce010c7d780e31cde01a41244047805e102c012844f092612447f88e010042011c7d18ac302f606341738f3c808f123c249802f089e0f7c0218faf00ea0094022824904a6004c03681c5111a04da021c02f08160094328804703a61e743cd91a723da0a341ef8371089e10ec24984911fe23f7470080210e5a08dc79e80431f450dc6023840704c23e8a146c02f004a2ea47ff874d1fe2145c22782911fce0dc47d141d3809e00bc2058075004a0a347d1802700f605ec0e9844f1fe2063479e844105cf03fc02283df0926123c44691e0851b0984023c02f081600947e08bf51f46011c1738e01051a44ac73b4047804a1e6c36383150e9e3cf47ff80ff175244ac894804685cf008c20580e91f3e3f9c2278ff0849300bc1248ffd054e095c7e087591fe2113c7f380e31cde03a4370424985ce3f741248ff10eb2095c7e0444197522262124c051005e009428b844f1fce092407486251c02126401042e7805e10f4705402f804a40647ff874f004a40647ff802f1f46053428b8254805f3f047098fc1004a40647ff825504da35fc027865105ce00940228cad196206ec28b878f211e00840e9802f0926121c247810301fe38042c98f3d046e2b0c7ee85f50fad0b9e0128cad196209b46bf8433083e10c47f88fdd1fce06ec28b802f0f1e040c243848f0b2509563a68ff083a73f9c2208cba805f011428b8b470f1e04dc1738493091e486a012c02f1f8200943aa8ff6836b4acc79e402f804a3fdc71c8e131dd609847d1826d1afe013c12a800b00120104700802f1ffe27843eb86c7048e036c14c80d31cdd00be12a80411c0209847d1802f04da35fc7018eeb195a32c40e980e9197e3f9c0da8f3c83a700947fb862b0f3a27148d3887d03a619d41f7c6dd1fcd09561368d7f1c060fbc7008ea71ffe191428a851b089e09521f7c2611f4600947fb826d1afe0fbc3a38ffe87df00947fb8e030c8a14541f78493080f3f9c1b8c4410ca900be1308fa3005e09161368d7e805f102c0128ff7048a380c027841f08623f747f3802f0016002402091bf1c02074c3eb86c7048e0a640698c8a83a7380c77589e1046e3ffc4d78020805f380c6568cb103a60084017827d050a380442e84930c2212b455e8fa90a220464203402f83a600840128ff71dd600bc1228e03195a32c440a87d70fb61b1c4408247053215147fe8c8b06e2224c23a861107d5151637586670d8625a430985451ab53a9e0128e758e8e3fda71cc6511c27095c7d74e039fe200944dec7531fed26d67248fae91331d347ff48938876) (ReplayFast.packedGroup 6 0x179c49b894b19da4994260c21b117112de1e283c70792238446f88e3094b173434886b10bce11f43bb84b2891f091424788cf0d62232a23cc4791251123e1e283c70792091468288cd119602fc2e68691096e1ddc23e4443878e0f242f4913d23cd0ff61e583c70e3a14f21fdc771124d0f3e80a847e85af0b5c1fe84bd09b2137c1fd8443091e1dbc1e7448f8eda247a221c3fb124625143c183ce880f17940e683cb079215b466f844286e30f2c1e387230a790b5e16b860506e20f1c1e484bd125217a406284b510961f54203437184260dc223bc1cd07960f242f28575100e110e42d82c486e30dc422182d70c0a33d425e84df08ee17a423cc77b124d11de1e7891f0eda248a1e7c75b039a0f141e583c90b9a202441a847d08fe1a4404e89031ab20f3a221c3710eb60b5c0e683cb073a181467a84df0f06249c48f85e91bd2085c3ea91e6888317548c64371916e24a44a582d706e2181426c84df124224fc2e785c7119a24c467c8779120d0dc63ae85e905ae07341e583c7079221943ca8605097a0dc221fc5c30c01101e553894a87fb0b5c30243fb8bd217ac49543cf879e0fbe2e885cd11850f3e3ad81cd07960f242d188650f921e541e6891b093a23121e6c3c707920dc606284b4864f362443243159f1a1f0a183c2eb0bd222ba16bc1cd0ace16142c5859105ae22cc45885e5116e0bae2e482d485cf22fc2e5810f0a050b5e2c2858b05ae214417385670bca0b1443087d5028e0bac49883018ed624ca175c1cd07960f2466f82131552252a173c567078a0f2c496893505b31c1c2e4850085af162c2c2856710b60b5c2cb82c5125a172449a42d78b16161416b85e90bca249216bc85b0ace0734162892d126a0b561e283cb07921d6c3838f8d10cd0b161e583c7028e14d2154c4bd0c090a6e1c59206852b0a5406380c3152d0a5658a80c514b908361068789041a1df43b98bb285270f241e58806851f16642cb871d0a6504061ef858f0bb204a42ed8101205a13bc2768201015601fc33b8468851b0ca4195832713010a2e92d927683a700f4707813682d317bc0b491d88053196c31a80290b7e2ae43ce879b22ee469c36391ed1a2e16b411c88ff1a2a481477b85c706fe09dc161830703a50a0624891f084d309dc272425d84ee4794815894284ab0e5490d42539fb214a47f6425184a2094c4a981131349094e0868111143109464fc8983021e2cea017c02f198901fe017807e849300bc2524245805e333211fc02f05ad08ae0178c7282d300bc0b44203805e1fa2065c02f019505960178164825700bc0954201805e1a720eac02f18dd0476017811c836b00bc310401f805e007a02cc05920ed040667e85b71479032635e80c881fb17bc5e840d78bae286a02bc721001d01562e98d5e805f24f415f802e809f1c7c007402f805e2412023c4dd0c0500be4a4876b121500962c28780801f003c7fb8889001e3fdc0128fcf005e10ac122402f801e3fdc444800f004a011c0178fe71f9e35fc0148ff70406015443d887d22ee27140ea8251130a11d40108e01099e013c65d4055801e009401782031fce3f3c7228ff6805f00947e7802f001e3fdc02a8fdd0c9e015c8bb887b1dde03f426c806d8d961e146094057801e3fdc0238d7f004a3f3c06b802903aa171c23a80551fba0144036807b0c9e18a46558caf01fa19d443c91ed00ae481423684e70bc2219c3c9911d0e8e05fc1e640fd808e35fc0078ff70d961b4c1298ffd0fae1b1c11586c480db003c7fb80551fba193c01280471f9e35fc014879d138a45dc8d3887d03aa09747774055805e110c02a40578c9e3bda02acff1001e26f2023c0251f9e003c7fb862900aa00840368fe70db611dc023823500660402023c00f1fee19440234055805e003c7fb81b504c63e8c02a8ffd04b23ebc07e800f1fee1944372802f04023ffc3a68ff108963f7402b83fd1cdd08063728685004a3f3c019800f1fee18fc36e80251f9e003c7fb86291de237c423a8e0105261a9202ac0251f9e098c7d1800f1fee18a4326820100da3f9c6f88e01137e39bc02a804680db00bc007806d1fed080600786d31fed06d67f3806d88ba382a027c0251f9e003c7fb8629009e08fc5f882011f4600f46608eea805f003c7fb8889004a3f3c0078ff704d200bc6bf824922ee0a2c010806d005207548d382611f4616b434c8bd680db00947e7824922ee0a2c01083cf1c0209547ee81b5050209a40078ff7005e35fc01481d508ea18a433a88790d8e1bac3aa8fc1009e095c15d82b500da2af4914428b836a1bbc1458fff001e3fdc0128fcf005e35fc014824922ee075423a80d709ea1cba145c00f1ce90a06007828b1fed06d60078ff7004a3f3c0178d7f005209248bb81d51fce11e42688e0100421d543a38fc11ffe0a040da8fa2851719444da428185d60a52134c00f1fee0fbc0178d7f0492469c0078ff7004a3f3c014917703aa097623a8253801e094c7fb4255801e3fdc0128fcf005e35fc014824922ee075423a80d709ea469c314864f04aa3ebc6278ff104ba3bbc1348fe704a71d1c36c86d31ffe00847fe863f04a61b8a134c0290dcd0976327805110f221f48f689c5240a0804293817b0b2909560078ff704ae2222129c0251f9e09f414785ad1f4502e614580b8809f013c709424990f6)) (q (ReplayFast.packedGroup 6 0x245a1fec3010e3a178c16a83cb078e245c49888e10ae20eac29988610ee21f5449f84dd0c0a163445b820f841e31aa1a9c3010bc6072c16a929702820d4c1fe85c30ba2217c418849d0ace139448b88b7086e12f430544e58ba21634498449d8b86341405f82d507960f2490c84bd122e34bc494443f875a2a521e7c0f90b1e0b5447a88fd0ae20c521a9c75d07960f242f191bd07f90c563ae83cb078e0f242f1871d23910c1e3ae85e309d10c0607c82e78ed624d208dc3ad02350aa62f68bd081f30aa42c385810ace03e41e7831505ce24744568437105a214416c892085cf0c541e782e70552161c2c08567078a0f2418088b1086e20b441b8307118e356404e847f0b9a24c2183c3c5079202842e7847e86030b9c1548567078a0f2c2e3843f10aa140c0858f4306a60c04183443f862a0f3c17382a90b0e159c1e283c9106220ec21b847f013a02846ac88a2862b0f3c07c82e70552161c2c0856705aa0f141e48911115624542e38917062a0b64460885509de35621e7c2d501f210fc1e78910887f03e426584c7123503e6154858101f210fc4978771126510fe2ea80478bda011a07cc2a90b0e159c07c843f062a1dac45c443f81f20c1c42b87c910aa20c415485870ace0b5448b88b7086e086c2698c89127e0aec47243078b960aa42c38567078a0f2c281810f116d03e607c82a90b0e159c16a88a311820c1c21b882d10a20d4e46682d9878a0f2c16c430785aa03e446084c7118903e62ea85ed06a60c1c1738d59013a091415485870ace0b544708917116e084c07c43cd8bd20f32183c2e70baa2f2c08582450552161c2b383c5079617242818855106244dc24e843f086e0734183449d8b920b5413d88d7039a0c9e193891286a712f430142e78b1e0b5447a835305cd110e2c782d511ea0d4e26388f885cf163c47c82a90b1e17b41a988d505ce12748db88ef121a110c38f91d90a9a003a24ec58f09390b9e2c7835311aa0aa42c388a90b0223ec2b391b711de0b9c24ec5e712190b9e2c783c507960f1c1e484431b0602fc25a8843108a127442882e6893b163c16a85d7120e17242af4443878e0f241cb83b7121a239c38f86bd1f390d4e15485870b1e22a4109858f0c9e2432193c3cb078e0f2422180c50bd20d4c19342a98552163c323849c89830f141e583c90b9a18fa24ec58f0552243221fc8a50afa10da1e7c4c312250aa62f689090552168c26085ed05aa0f141e483cf1a0a33b405f8e71087e1274050847f107e1ebc3e480f118b62cf432c88b6893b0f141e388c1118e228c03c85790a890f3e21f849d0eba13941e788bb0756110c32a43cf878a0f2c1e481cb01420f3a24ec8e3119e12744a5465588ea0fbc462892911b612761e283c90142394c24e45a38bda18042ea89230bda18042ea89210eb6175c46181cb1ce224742e184c107960f2448d85e70526168c3e687c90d36331c32a466786121eda237c46f0369196603c88c1021e2452327c3ab088518c61e283c702f615f403c8544898317b448484c089df20ec04e847e898318c42f6858f05aa0f141e583c9087e13043ae84ef117e23d447b81cb0996028423f88351012179c47c44ef898217b4318843f0c9e072c10d82110caa02843ae83c507960f2427788650c0a20ec25e847e89df179c27784e48cab236467688ac8c9f1304326c76b119913062c7890d119e13041088ced11c5191e3b589068c7f1a447a04633839623121f7c3ef119a173c49046318bda1882260c4c1119d13a61e583c709d118962ea86428a7b14f449b46218baa1802304c9350ae6245a2edc8b9125623cc48c91b7076a24dc2f085da8bff20c421b45db87960f1c1e48573086e20ac4208859096a1fec29a45bf92d2465c308800907d516de1f581ac89cb17ac27245a18aba19a417d459987d20f9c0048e808a8b35d47e385451fa5110e06284428b27182c47144af852612ba21bc3c5078e01e421b458f8eea1dfc4a545638c260f422afc3c507960f1c41788530a06042c0888191201a10dc47545578e56003a07cc079078a0f1c07c8437105e1eaa2a2c03b00ca022a288cddd07d10b5e0e5880685ab0b5c26f82d50a22251216ac78705a90b5e30282d50ace162c2c882d70eea22e416a8933078a0f2c2e5810f0cb2324216bc2d70a22238c07e88ce8a7b23cc02bc72b00ad14463ba82d489df33b445744e98526216c29a43158ba20f141e5831489a3213c2804479a07649fa180c5d1078a0f2c383850085ab11e416b83cb078e0f2416a830111c2252c12292970bde1d74466814107c2072c49885cb0c0a159c2c289350bc646f469f430189a20c0430285d1078a0f2c2b385910ed622e418ac70704360c54663430189d217bc1f0830089d30b5c3b588e289cb179c46d44d185ae1dac25bc8e3048a233a16ac47905ae241c48688d511f20b5407e88be85ab179c3ad8479078a0f2c1e481cb0ba2202441a82d511ee130c25b42d58ba2072c16b88d50bde17542ff83e10ace0b5447d44b7814211fa252c859109d11e616b84bd09b2137c23c448f8b16180223cc3c5078e0f2423c8907121a23dc47c84a5120511e61e583c7079211e424788d91242248c48f82450eb6179c35888c30966072c2e88e0c891f0f141e383c9096e341424780bf0b9e028423f8835107e21043e484b50bc2) (ReplayFast.packedGroup 6 0x3042052c2f513820b9c1e682f517ca029455183cf05662c72180c4c3018a0c021e7cc1122aa1f443ca8a0f17e5029617a8be505ce09146828a35017e173c05282b117e62aac57040a585ea2f941738245146a2c7460883cf15c2029415f8c0c879f0bd415e877118190f3610d8213146a091455143c5818a0f141a5924a85eb1dfc17a42d580f2497207cc2d50a35001e07c800687971c7c5b643c98d5605c21e3cb63179d0f162f48c2086e317243868faa86a7448c078432784ee250a18dd12518b50bd617a82bf0ef61dac607431588a21482183c0c3018a2c42180cab3154d0bd63b58ba682d30e4c0b442eb8ba23a12173c2e718161dac60442e78efa1dcc60842d98e3e29aa16bc3b719b247640a880ca82d3175c68e9121007a0ed40b4808f1b050b5600684f2858b175426e860a852719141f3428f8d6a0e9c8c2420f821a0cc48a740af815602bc00f410189b6040207cc20f01f20a3c49d41d583aa1122147c0f90ed624e2107c77301f2252c3be893a81f303e4107893705260a3c10782d7058a0d4c16a83c70792246446784b7071e24ac0628fa7189a23cc0a386e911710a4e107835305aa0a4c2b48918851f0a3c149c20f07dd0a3e107828f0bca0a4c16c82e7028e22e2173c2c5041e0a3c14985e505b2052c47983ad02820d4c2e581cb067a1ba41ac894b07fa0c6a16cc3530b96072c274875b12950a4e2b58352851f0d4c16a829311ae15ac147429386a6083c2b488e3051f083c16b82c506a60f1c1e48d05252e02fc0a08c4d1255083e1628353078a0f2c3ae83010bc60a3c0e585cb079a213c10782930ad20c1c25785030a020504391810b02261c0c94b88d305ea2342149c5e30eba0a4c42d82c506a60b5446b929702820c1c1b8856d11e2400c455420f8602178c3ae8353051e172c0e582930f9a0f343df82c505aa07d41d5820f05b209ec4558b2116f623c48a888ea85b30a3c18083530b96072c2b48314851f0c042f1835305aa0a3c16c88c1118a15a41e782d511820b141e488bb086e341442f80bf0f2a340a16cc2d90baa0a3c18085e305ae0b141a982d5078a0f2c1228bcb02160bac46b856905ce140c45285ff10a90bae16282d90baa2f2c085828f06020b5c1a982d5078a0f2c0e683cd109e140c2b3856914760c9a16cc28f0602178c16b82c506a60b5416c82eb1222230c2b485d7048a0b9c46c840711590bae14783010bc60b141a982d5078a0f2c1fd81cd05d620d441c885910a610dc2eb82451796235c08585690a0510de162835305aa0f2c1e388c1117615a4687929685d70b5c16283c5079211f423f869105d50fee14783010bc61d7416b82c5078a0f241e684c1106a11f423f82eb8d3202746ac88cb057a22f216cc2c5078a0f2449088cd1ab2091404e88e108fe07341e68834851f0d4c2e485c712420b141a985c9051e24a42e183010bc60b5c1e484dd119a182c89482b711c2239447483ab018a1af413b8798851f0fec18082d906a617242f182d7078e0f24147885f0f2a12cc358893e85b30d4c2e482d50ad2245a147c301078e0a3a16bc35305ae172416a8917098e24a216bc2d505ae127448c42d7897a18142b3835305ae180c2ef85ef05b2238c0e682eb12950b6625e82d70c0617bc2ef86050ace0d4c27a80f905aa0b642ca82e7086e072c18a443791760f3e0e6831485cf0b141a983c507960f1c5e5838f02161ba4281884f10b20f3429981cd0e46234a16cc75d06a603e41e583c911ba0734433885305b224d216bc0f9079e0b9c2ea84bd0c0a159c1e785d705ae0c521e7c5d5079e12fc49143fd8eb61c6c25743cf8baa132c48d42d78396230c25f8632858b0d4c07c858f05aa0f2c1e383c911ea23f42b482c5115224343ae85e3079e23542f7900311de1c8c299885b07fa12f407e8603117e170c16b43fd8b1e23e42c7890d01f223f416288a9079e235480188ef06a60b5447a856907960f1c2f187230a661e4c44d89a110be1e541e484b50d7a02fc66c88e6879f110c2c788f901f223f448682d511ea0f2c1e480c51a5d0f361e583c90eba178c40442c586a603e42c788fd05aa23d42b482c510be20c42218436858b03e42c788fd121a178c1a982d511ea15a41e583c7058a14d446a8141029217bc1e7435386a6163c486835307fa1394467894b0ba60f34302858d117203e449b875b0ba211dc2c943cd92960f3445c84bd03961d6c2e884ef19ae238a277c0f9126e0b5448c8571078a0f2c1e383c90bca12bc404882b0e7610d21e6c3cd05aa246410d8630879b0b5407c817b097a17e4277882b1082086c29e82fd0bb624ac1e688e289df0b5448c80f9126e15cc25e8436895f0f2c1e384ae89cb0d4c49943fd86a60ff44998cf90bae075c16a84e50c02181425b88b91232177c25e8573058a17fc42f44e5826633e42eb8bcb03ae03e416a83c5078e146428b84b7117223b44a581470e123db468c90a087fb0d4c1f7c0f9126d0d4e18083fd09de13941a983ef0a8a1dac49845458ed633e407c82d511c222dc304871d0ee20eac162893f0f260adc44d892911d21af43b444ef86a61932272c35307fa091432643fd8b1e191a1f7c0f90bc617ac464824511b90f3e4a688ee86a7072c2c78353079e174448343538602075c0e5849d0ae20c541f783530ed60ff224ec2d50ed6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x210c1fd41f9818a03d607a86af03f121ee030817090f30d6493d464f82261d6c327482b8e3a1c845b04205a32e346403582048407080c103475b821a0444506470d8eb61c3475444b38b3e12ca1c0c82b07022972405c647101502b60568b0507422d823fcc2310ff112ee2f084ba90df172c93e486b8bc62c2a281c5670a05217e1098bf890a30e7442f4029882600a2227c44f1ab515868b6856080ff01fc89d801e870320ac1c04837906e214466d48678736297a432c69317d51a5e19f869690bf0eac1d38b048213054c08448458e16440a421c71d0e42281a354c71d0d5119363268ad4905f1c1c50646778cee473c524455d905e2e7a298c00f1e6614c47e8404f8aba1cac4c5804f13850a1e8fb82868e33490438c888f10de21aa41dc41921a115e60c0857890732fb40878a2a905f2e3c3588ba2847b08f4931455d8a4e1cac911800e89e313c42ae482b90561af435a8aae90572a6c3598a969053186458948278142027c55a481b8e0e27fa40cc80d2529191e35e864683c71c740f1480784ee201a40ac72116e1202e35a8b9890131c845c148078e461f12237cbff0d6a306210ac39d04290806100846e893f0e9c81a4215842a31f2237c49f238a0f9423747df8a061f7a190c3590641200e006800902f11fee6cb8fbb03223bf2281c7fb0a061bfa3fdc421085a10bc6d247f99dc63b2c0c68d428fd336f4900841b1b5d1f7e9428dba8fb301141f547b780de05c23cec0ff24051e660a285eb0fb11e2e6a0856e826b002409a478987561c7409347858e3a1f1208fc35919d50426167811f02111e0e3c1819d030e35923c1cd99030a3d7a262c1450656342225dc4c5097514de1998d0a869b14dc8e9834c896b12d48d6437986f221fa3bbc583103117ce2f9872c8eb31ddc4e745f38be61e0c3b587588a7b14f44bb80c512bd1d6637382bd0f061b9c15b875912e51e0e37382b7137625f44e7825d057a25d23c0c6b1225d1df64b6821112b11b9e37389cd0ef31dac4e547778ef627323b9c5e120e11dbe3b589b88eb325ec13489b88e831dac4b645258ba61492396c72d12a91cbe06892948e5b1dfc3ba89ce864f455492983268e53003c8ab8fef0e823fd237fd0a721d610a46de45e78dfe179c4be4719a482223c671411392a2265c08989808dff1ad435989ba8df303144db46e78ef6273c3b889ca8dc71b8c4fd811114451b8e086810f16851b8637087be877f0cb41bb83be86f344c41bc839b077d1b8642c914c8dbb29dc1f98a728db72d641f98b568dab049c39987f88d9b0cd463f46c986960e62361cadd18051aae39082d48d531c8453846a58292051c38e8a708d3b293c34c8aac8d2f092c13a468f8d2a3e62344c69918311a160a2832b0fb119de05189d08beb17d41e846758d221a545284659866231922fac68906e515ce51589f30d7a29021c0ca570d62298202dc05b0be905de0bb8572841f0e04107429b875a0a6a32ac3b319cd18a61a0820a846b18a411a45f58cb617d2327c10f16651936575869115d9191e3598b948c7f00e404546338cc2156a318ccff221117662ec83e50a4518263c287730efa3062278c4f10ac117fe33d81b48be726c43b589b28be31c2c54e45e78d6225da0eed17f03b9176e30a916889e313c439445a389d617342d1808a8b9b00ec01b85228b47018403290248b431334292416f933a02dc0b7455f8186157a29ac5a1018614d22d0ca9b018e29820b7ce0f02dd164e0e38ba908c9163e807855a8af3062c6a145738d0e350c6b6819b1ae9157e0628b168a8b02dc938453d8186031c4b34535818a2c62281c433084e3682277c0d51cc6130627784c114ed13be06280c714a502c61c880b089d3169c89c44e587ce191469244db89d6156c0378e468983030c57d44b582b617c42d0871886fb0df41bd8a42805b00b421386cc895f399406d8df8851b12d414684ae896b0a3425a44b7962e031452f44b586660cbc4bf44af93120cc459641e983d22cdc3838b32873f169c7414165a2ce1c446389096815b0e7c1d48af2815302a40568164888f0194223449d81163ca402f820684f30d8c939827888ff17cc10643ef9c9e391a1e7c013001204ea1e6c0e11b950c1e37982b50d910bd635a898c85cf1bfc08384f283c72e9c38f8b5c8397303c38f8b74814b029417a847f15c20b9c1e683ef03962a8c0f18a35095e084424e8c1083c72a8c0e68ac7056e0e3c5a78b1d18221ba45f9830706fe09dc1d3875d16ee1af48d241cb85ce0f341f780a505ea11fc57082450762400c1628cd7146a464c5bb83cf18022d3c0f182c30f7e072c257c2b71639072e1c281cb04ee0e84401875d182112760648bf288ff0fbc15e83cc87df0bd41f7447d8c2a25c223bc0b724251126108800e88871644220443783e23c94203c357247d07b61ca81ec87fb0d1c94443fb940a28da183c30714b2031c54942d985b22a921e7c3cf014602844f443cf95a2027c51242d586563d82052c2f507de0b9c17a89c105aa029415b83cd85ea0fea16ac223079a2e92052c2f5079e0bd458e8ba507fa2a8c60880a517e6032415e8ae0814b0bd41fe8aa3163a30448aa87d10f5a030c05289c105ce30345f980d50d8a0b5418984d917990ff617380a505ea0b141fdcc0d0ee23042052c2f5014a0fbe5d283cf8eea) (ReplayFast.packedGroup 6 0x360c0b5824880a30fa4256803b1a5500a66b68f951f4a09d40148fb100a2016c03d8e5c80b73e546b6808500b63ed2042c37f017e009c64b8c950832220c1338e791042208c07483a1234e21346f98041011e1d7c7dd862f23d608e413e827705060b0c9128f3f08ea1b4426b40519ada3e547d2827500523ec403d8e5d00a2016c1558fb5094e3ef203dc0e301b63ed480d8df280b71bc422891ab010901466b6880d00a237cc0748fb50de2114428f808480a3406c7da84a7177a3ef2014c65b00a2009c20983d91cba00a468b8817103a1b1c8f687a3048e23fc904807b05320bf4293817b00b638ec8238f2c80530f6472e80290d8e47b447f82fd08264824293865b1dee11d42618fb50de2138422d8fb71122155a014c4130c6a0144013879b0fae205c03d85ad04721bd4051827d022237cc0148eda87b3104c31a8051004e125c37a91ef08ea0f643cd87d700f6036c2d6823902f637cc13e8111249a3b6c01e840087b3196c02883d8892f196c028881707b31b1c8f68247018e3bda014c03d0826325c64a9225005e11d47968d170052016c40b40859f2a3eec3178229203637cc8ff82370fae02147df863b0d021a9c32f8fbd001e1a0c37b8652810b406c6f98d6d010a10747db8497227d021680c8d6d00a2196c11b87d70d8e091c14c91ed0c5e021417e8ac32412036c0bd8177191e149c72e899b07b1140e2eb900c899b186c642800e88ff1e1c575444383d2085c201c40314ca1c1c53344038e1217c21fec3fd080510de2eb8069080f407c05244038c6233fc844874522310ff6381884919fe442c3a8908a815f1774057801f0d5e486a1cdc49309590e563ef8503072a1bfc21290b0872b10c4922437785720d3603480a5041a161c2f68908865f2d443b88b5483771dfc0dd42d78bde0b5a0f8c1ab062d01a603482b303e10c0e3a3910a858f1dec5c142c18b222e4a101c2b503db07b43bf852e83e307c43b5877b0efe01a415a8bb083e301a415a81ed83da1dc43ba8bae83db2ecc3c38c18839b1dd4557406980d20474563815d15e21dac577415d823a01a40ae81ed19f20914563919d0ed607320f6c069023a05748ce8cf9048a2b1c5338b2f10ce2d2a0e6ca69169a219c598415d82ba1dfc0ae811d00d22b1c3b58b3882bb0474563806902ba06ee3ba8b5482bb2b1c59b411d86fe30f410640c186fe0302080cadd0d261a44567406982020574034811d0159055e81191d906ae487208ec5d7048a17bc160890f035e408c8ec835701fa137490e40ad8bae17bc0f78407224101a608080ad02ba175c12290030bde0b4c1ca811d231607b4890801102ae080c034806b0efe149c395820b03d220ac82d8f9121d214ac888859103761b6c181909482bb04041fe820c815b04040ae8245015a11fc58140ad8202057480185ef015a07340f884dd1972110c2c6877505a6082c293872b17062ffc5ed8c070e42131c42241f1815a1dd4080815d015a07c41cd83772006149c39585ef15da2e0c5f5872104ee0b0c5ff85e108da10dc169820b180e139c38585c71a42348c20141f18bae400c1ca918b22421dd4169820b0a4e1cac5c18c07065e1c842b5870b222206ec84a41cd82ba0404122890f01fa1644160912909c102b60ae8101048a400c41580ad1766178c5cb80c70d7a1da444e87f50f2a263460a8abf22522e2a0aec37f24be0dfc08083fd17550406163877f02020afc1a641098ed614d2080c2c702021dac54041018fee0d3416382d3039a21cc06a84c102021c3443e41018b1a175c09484dd020232e42d785d90e2a1334084871310561864756800f1d6e1e14202827b082a3a8a084cf2503e204a408480af02ba0704031832090e70b1c439887d8ed62c12439c34d0fee0b1c0e682d303d2082c061870d09ba181406a85911cda3aac13d84c7107b1dac5cc470d8ed62e34560825d17310736163918b039a1dac5d141cd858e1fdc3b585c909ce175c1ca9121021644a42f281cd171a15ac386846d17311fde1a68781857e08321a6c34d058e1e042afc76b16510d36163834d0f0238221a6c55f069a0b1a3c0c77b058d0d3667c877b069a1dac602434d81860e3c1a686e919a5157e163852f8ef61dac5d844bb8ee22e8a189c27710e50b1e163831308ff1dd45954313858e0ddc197877515620e6c10b920b23c50b1e29782bf058d0bd60a587231cad0b1e297838f10fa1e0443e852f058e210c894838f0dd20354362888505ea2ab4528847f14de31b445042f5910a1b141d4855f225e2dbc55d8b7f06260bd426c87f716ce20f425d47859966003a163c52f071e21f41638781964e297c3748af70abe1e0458b42c790fa14bc4218d59013a33e41c7875d07521e145488aad153a171c26786e914de0b0c15c8a510cea0b1a3c2c87d0a5e33e41c780c30dd21e14442912f16d633dc5b748858d661af45fd47859806305c5b9452f90fa14bc8948a7f16062afc06182770f0a2e5a297c87d14fe2c0c5c5852f23162afc1348b968f8b09dc3e2452f97162e842e3852f172d22063b88a7c90ff2ff42698bc290fb2ecc1c78cf90dd22ac45958c071706219e061834c90870dfc60946478c8e2c043588afa88ff11fc52f46af86b63e6a304c39d10cd12de25b847f818e030c54c437f88fe1822163c37f058d11fe15f847e87f7)) (q (ReplayFast.packedGroup 6 0x17bc30085d30c420a7c2a082bd09c11506036881d017637e43a48dfe86a30b8c18085f313560d44282c2c50ef626a21a8c3010f7e1f2c4b183511359097673882e284a30b8c1288e7104b90d4634d89a284bb09741a8425185c60b4c180806d027209441a8820b0e123ba21a8c2e305a60c04036835104a204e410588051dd10d4617185d300da1ff43e187bd0f7e1f2c18089ab021a0cc428285ef252e0d44300450597b62a2418089ab05c6321c2a043a381422f12180c653057e0e8c738858719da09ec28287df06020d0c342829f001e1c7c4484685a51e09944384301874633b413d86530b0e39c41058805060114161d6833d0dd210fc0b083590416071418b825f10e10e8e15f83d9064f468c7c943019fde1d5c1a38fbe80db01b42f887fa84bb1dac1ec40c99ce20f62036c7fb048a443c03687fb05c6091413d83c70bda18842c085870ace1f7c7a1810b074603245ed89ad17921c1c2e4832b028a1a140d2859d0a0a1eea064c7df074601b43fd82e3048a09ec1e385ed0c42161c2b38f43021617ac342917080db01b413d82450ff501b63fd82e3048a356404e806d056e0af443980c9160e2c3c1808b08819301b415e80c917762f6c565825d17850326122806d056e0af443983270192487a193cbb517820c9c562406d80da09145438bb705c62f646ac809d06022efa036c06d0ee21b2c2eb83d909c24452399d1dd0fbd0c0e39e87490e660c0a39ec79122321cf488447918e761d4c88845419ce22f32295c5410b2909460858f4304a10f6644483d90ffa2f3c44789ad0aea224c44b8b41021a0cc42958a8b028e1e445ed452b911e26b444b8b4106620f643fe810d179e15d4449852b252e1e8c5ed4897912610fc1e34893911e26b41ec821b0ff9223e444889304f6223a449c52b048a0ec43fe8bdb11220af41628acb19ae464c5dd8bc9112e2d02448d18117b1223e1ec87fd179e0f1c2958bdb20062a2c81c82bd056e2b2c6898b0e91132f6c3bf8b8687b32f3c03489ad11120f641e3488984f6088c1228b8687b30f642f88b86910713ec4fd457989f6288c04f8ace832b323c0ca81870af121f62d8860090e72a1452a8a83151609a4523481d903a27923fec7fd1439032e06582a305423502422c14d25051ff63b58a1e8fbf2d9c3b58b688fa70fac95083e8878f1cac00783c70e3a1c845b447a382821e42366c38b0d990dc65bd915f06e10dce2eb81ef224249c402f848484f3211428f41c18b0e0702016cdf31f723edc7de8fbb005a3ec204cc09906e5083e3fe820e8433025c2854159876a0a848ec816304f104fe09f815904311a9635292228f271e4c3e987a30fbe36c2404c71d1011219e3b8877b156121963858a3090c706146a7484d8272142c73d48498c2a4ab2422c7090e16300a41dc76b0bb1208e3b58a9e90431ccc007481d84fa13ec04f8a168b6f20742db475b97161dac5c6464f8c9e1d6c4fb481d835a0114899475f8a3e04343af48178db21b4c6ec480b86820bc23fdc3d917091fe66178c1f050a3112014c0291f6517fe33c85fe8fef3c4c0c88db88feb17ec2a143ed87da180227dc0a101461c321bfc4fb06fd1fa65c480a114191ab619b86ac8fbf1f4c20b8dc68fa71e4c3d1842d082a36ca3d1c431085e20ea3c9c7e9240210cc20e90c68897112c80846478f26191c5d847a19fda35ec0c68f3a831f3cec7f6818f1f791e763ce81a1030e3e0a3ced08103123d7a3cdc5a71cfd1c460be8f5c8463145c3ce41a38fde009428d41658f3605943888c8282ff3ce46bc817f1dcd060e11881828333068c79a41838ff2060c0bf81991e69060e6ba81831aad03e630c80f88f3705943cd8425081a36ca3cdcda50832426a0e6c78703991e4e323880b16091ca618887288ee716a48e844d18ee61342252c4a522991da67a78be68a6f043c29b475f8a3e04445174715887e147a0b5c72302d51ace35986b516e1078e0f1882b174d0f2e38e83ca8e271dec5f546658ef62ffa321c77b0ee22ffa10ec21d06f6332a25ac4b50b4e190a2b6c2110bca478c63087cd00ea1f0433281c6865b15b4196448f8ba6123a196c32d02223322386c9ed0ed627ba381c6ff15d21dac57546ff8ee21dec57642cb82022b7a065c1d105460b2c06546f5899e463a2afc6f50566157c3b88b2a8def203494f46f58ef6157a0cdcded1c22066c71641c9839235e46fe80db1cd11a2630889008abf0afc159855f164d06566478689032a355a344c1971d9a3b2a326c64d0d121a5443246898d122fa236dc9e70d2628a233ac67514921a4c548469d8d3a2a3a347c9eb0d1e289a35dc147029229b2357c36d00320bc232dcd791a5a03ac6df4245848a194e15f88428c631e0c7de461b8ff6186c6bc81931a9d186e0cb819d1dcd17c61c791448aff1cfc007445988b200ec28d437f884e1e84431837f0afd17761bf8b9c8bb30dfc4e4456b86fe271a297c37f134d14ae1bf8bd483b70e140ed451f96a61dac5a842218422088226bd1cb227d12ce50980a11715125e3ba8ab08803278c10f8a8087b31dd45b242c38586284a1d0c77f15610b0e3b58a1485073cd41438e6484cf084c108899f069a284a124c7cf0f2634fa0b5c5e10ed2226c44e87930f2a12cc29940e98b0a17b422040858fa617ac35d407b86fe03f45d5405b8bde) (ReplayFast.packedGroup 6 0x1dac53f466d870e19ca21cc4390cd915a62b482170e791d2626383c71fa11cf61088a0a893f13dc24f47338e66106c20790be8e67442c20890b88e471c8438e8b808e331c647e484131fa91c6620f842b1f851c5e6fa841f1bf51be60f1821f07f51b862078dac8da7087c4ef463189160f422e4c5ed1021165e30884048a6703540698067252d127e4c9831c880f002428d428f893e0a3a1e4c7830c6235ec0c58f3a84931d5484941ff94e21db4537418d8956129c12481fe821335b47db818d1e5902d64cc80b50791039608484b6803701dc00d80e501da038c72c40e59ad6039469a42218ba20844726822082bb175c0ae840683c3030c07781e10f4e165c629450190462a72119c61f0465102e633840a897f13648ef404784f601b4023882c886b283413d8a13105e17242b384e70a02213c42a883110b2139c13d8567141612fc2f083c7086a1cec29946c9871a1ba2357c21101e11a763ba8a9e8a5f02ec297469b8d363f547f4840f1f911a6e34d841b084e3f0a34dcfd308223f1a342d01f073f169c1cf8e4f12c903c605080c5098603c43d387a90f961f0433ac6c923cd10e61088438870f087c1c34673870e085c4eb466d941a085c4ed46598422085c41782668c1f174c307464f882e104485645a9a06e409c20790208aef0e7c80f45718b5221f22b4ca77043e276221cc21f14f1102e205920c80db10e40364435886a01b2214c42900d910ae215806c884f109c03644cb899601b2263c4c700d912fe25f806c89a715dc036446f89a601b2212c42500d9108e211806c885f10bc03644698ae201b2219c56900d9107e20f806c883b1074036441b883601b220cc41900d9105e20b806c882b10540364413882601b2208c41100d9103e207806c881b103403643f787ee01b21fac3f500d910c6219806c885b10c4036434f885a01b20fcc5e903f104c623487a080b704c402d4113869e044a22ac88508dd0ade22a82b68c830e2c405407b848a01ea2a9c17b244108c60d7823082bb0a640ae42e78aa60b9a2fac35f0d5d116631d84588b3b1dd43bf8bea86f3166c1bc87750efe2caa2cdc77507431dfc5ff43798eea166c1bc83a08b371dfc576458fa0224a2c1ca457d8c761f6209ac013026915364cc856e88431084036449fa2b6127a29ece4709d6163a29cc5391aee3f840718e668a7314e475280e11b7914e60768d36899b28441088a7c870f29d41088a0885eb13344ea42b78be616343e342a985520adc3678d911ba2036c71a42b79ba63aec06d8e368553205c36986d91d82036c71e414b8bea170203cc46505d613645d4404f80f201b2023c5c7106d00962f98387004a13743bc8771070d00961c38771004a0e1c29c82fd048a011c4b582a9014a05cc391814b0e563df2023c025070e14e417e85f3225209142eb82b7008e035429e80a502e63944391814b12ce25743e2895e804b0914012853d056e1be44b54025870e14e42f99129048a175c012896b12ce257415b804712be201c0524025870e14e417e85f3048a175c012806d098e26dc15b804701aa02940b9872b05e900961c3853905fa35642f982450bae00940528173009e1cac911814b01da0bd451c8d68870f17cc8948975139e0afc4e686931ab20e1c12282b312de02744be91430fd61fcc14789ba8a7314e42f889908a731dc429c45418ede26ea29cc38f057e14e229dccd500d914e68a2898e8a5f082433b8dfd0a0b19d434e41a3916a068a038c66d00e217b48c144e9904e220a262c193030e3b4a0b8c06124d637940b844a9838e05dc2f9446988d2067c0c48d6488d33e0c0c28dca88cf19cc03644638e2e46521f6c3ed14290fce1c0814716350e561ca846900d90fb60878ba287b321448d8402589b200921ebc64123e50f1e1f9806c86a315d432c434f82f6193a193ceff1f7e06446cd43019a8247a2175c4670f2601b20b2c46302ca01b2171c71900d909ee1eb806c84bb14ec2ce853884a315f403641a58dc249fa066c50709d101b603687fa819312a47ec406d80da1ff418080c9019a032403687fd0436032413d83010be614144d540cd843614ba064c2e3019a032416283268193032403687fd034a2ee468d82b915910696064806d0ffa316c40e82bd0ef601b43fe9265176d033612880c900da1ff40d282eb021a076c56480cd05622c32066c251019201b43fe81a505d63a142e78bb916f62f1c2cb859b0662043488782e3074e030c06691b30fa22f343ca85810bda1fbc65c84bd17ae2df45e041a5834a2cfc3b58b4084a30c044d6830122e106960d2910f04a21dac18089ad00da1ff40648251198e2f22128c0c9060201b43fe89ab178e49fc644834f15920ac458682bd17ae2bd45e041a5887e09741e340c987b2069406482e2834b06941a8825100da1ff41ec8a8b17b62d045e48389087e13143ef43d9834a0d4412887bf0f961dac59f8a89087e1cca193c327112106961a887c30f7a0b8c2f783d90c0618142e981a487b30b8c12883510f861ef41f681a51ce20f641e3843f0ed62cfa0d2c56705c64a5c0a0830100da1ff42ca91b70a9a1f7c007832b0e3e06940878bc887db0b8c3df8251252e05042f788590c02174c1f683d9078e0294435843f16750fb617185ef0c02174c682854107da3d2417d8621a3960c0a2a0c2e3236e))) (q (q (ReplayFast.packedGroup 6 0x3bd42098ef28cfb3adc39c8eb48cf70cc44fb463d8a0a08441098353025217ca31cc8591f8918de33d884310d609bc427863d0c7618dc31c867b0cfa184470281ed04e2157c440804f0dce4a3c30292370b1a159443188370d9e09e2440cdbf1b8637043b2845489f310a42b38881081e13e46c091731b1d1d463a88429083a3f0a440c88311011a4e69d8eb308523a6a021c295053a030c0638693008522462ea88930a6521ae33d867d09c613842ea863b0c6e22444358893056614ca449c097011e128a448c67d0cf6381431b863904de18f413881ed0abe0acc44846938d26292a448c4e31a0a0394947889108aa3b143a58e8c912303943bd876b1a7a147c557804f0e12137c7368ec5086e08442b9488f836622264cc8f28910b364c830841320d5220e4418dab081e36da441c41d08524282440d0b721ae104c6e6487d809e1b9a439c873214a368420e909690e721cc2148413218921ce6d7840f1b75218e43190a8906f20dc855486b8cf607b2432c5551f59218e86484131b7d21666b984131fa121566b784191f85213e33e846f0cf6210c31b84bd0c7619f426587690baa3af234ac695081a10646d34695a13a10946da44ab8956129c73046918d222f7c34a8ad8908f1f6427f839f8c220e7c0089194907b35bc2118d7690773c5c3a38f1a851f10947e441eb83d6061c14748378826109486548319b9643bc21684250832441c85a907921a920b64168dc8905f102428e8318905b106486948278ee22e62411c849060520767d689611a323d42408cf691eea104c6b045658aca43346e184132159202e87a84251ba1201e211842b1b7d010e886908d2082376487080432235201685a909f083a36a23fec88115011fee386869914111fce4328a008f471e8c3f9841b083e37223f9cdb50862434a3f5cdb90856428a3d1cdd1220a107486d47799af23f2c2098fd68e7b1ca46e48da7084e3742394c729216610c485d4729885610a488246918d261a4456647238ed22fec34c8ad6813302642e046e38dc636d46e4840f1b4d1b8e37190b3083a4272371c4290826434a36dc425085e42ca347c4a90f1e0e5232bc44b0a81181e2f390ba8acb159485084191b5515962128778892b044c09c81e91dfd072e39181ca87cb107c6b9439f8c260f941e843538d1e1c3434a86da82ff05fc1a9819102fa358a1a9c8631da90aae39e8d7284d7043c08889d2821b28c4086823d9696043c500416782ce0f9c3228b4523e21924371804f0996370c6df805100ee1d9405082e11401059e1f3864502f647c40278b45095a1924371813902ce349c3038d791afa02843b28a0082cf05ec1118113057e1382078cd75083635c2060c4cb0dc500e606085d5027e17cc06c82230ba603c42fd816d066e00e45a2854104d6059c17b91590fe500e619b85490a9601944bc808b200a00e41ab8c7e82db167426587ea81e303042ea813f0be6036411185d301e21f1c1f3878f168a20943228729030503c606085d5027e17cc06c82230ba61594078869b009e046c2238405066e472c11e411b9aee1e8c6ba40f18182175409f85f301b2088c1cf804f04a235d206cc13f023603648db843f129d036621f80f10182175409f85f30ba603643e382511f8e17ec7e284cb0eb5036607880c10baa04fc2f985d301b217ec1288fc7168a013c6ba40d9887e46dc06085d5027e17cc2e9860503da013c06c8d6f0a8209b42a4854b04b20c7206cc3e9092a12b45a286f323aa0aac06c40f1887e03042ea875b0182174c08d85d50fbe04fc2f9827b009e132c1a980bf02da14040788b8e8acb1814060455b8efe156a145c76b07d9097e19b8a5a82cf04fc06085d3023616942d3825f06aa0cdc13581670aca4564145455b8eea301a1cfc13f0182174c08d85a50b4e0e7c32b81670ab61d641aa915914b51fce63f835704be470a3f4cf1f032641fa19ccf67030e418209fc0c10b0e058419c839f0389030608d85a50182194c09f47598b4a169c3ac45418a821fa47e4840d1fa91fa621184171f8518868cf862123291df67d98fb108223ee208dc5d70726046c1064759966a156a1a8c7bd06a11d06839905f082241a235ec4111b1d179e213840f21b515ae76c8ec28a833f447e284111fc10b162f986e70ad60b1401284df0a82179c052871d0d7a1df494d82b312f51af63b584de8bcf137c2f986e70ad60b143a0456b907615aa29dc6bd018e2684423853a8bb31b644ab44df8e5a0c6e18d82bf13990c6e2f385d9004a256c4b782110d9626ec18d80c512ea0ac426f431b8bb200944ad82110992031404f831b139d179e2ec85f3058a1d6226fc0d50d8a179c735439989be1e021c4c83d172d0d4e5d08a0d0fd20e241a983988fd7013c6b947df941a09ec50447bb9f663ed420c8d6c8f47109c6b747a188d202923cac7951d2a3a7c2088eae8f2b1e5474984271d411e56207841b1d2d1d466b8840f1add1d163a887450e6e3a3a3a8cec90ea23a423c9c7931c56387c2078e1a8f271e4c70c84111c391e4e20d84271c2d1d0e8e583fc8da7003c66e87450e863fa2034c0690149133626682170da51e4613d866c8f0736b42068db88c6342bc86784131b89024e04986308e7b3f842158fc48e331c6439e47799b6e10346e1476f9cc2107c733473d9ade35dc2088d708ce7) (ReplayFast.packedGroup 6 0x1d842a285ff052e13ec62c875518a906ee0f687630ec217fc1368121804a016c09181ed040a3104090822e822f0474102802500b6048c2d983670b56407c2c6820b05da07b426e820d014a06ec0de8117185a110c62341bb823a163410581bb185a311c61983bd03d106ee08e858d041616cc1b381b903662c7c8ec81bb03d2298c21a821119510bb61b38a7a840b0d9c176820514f607b2102c11d05da16ac80f82bd004a016c09184dd057e0aec08e820d0b1a082c2d98367017613ec6288c5f18b207a4221841f077a045c1028cce85db047417685f309ba1b9a176c02500b6048c02742bd86ce0af435181ec824704742c8845d0b16116c26c820b0be604e409182ed18ee1d1c63d42ed8322328c3a38ca88247082c1aa405b86ce016c1cc82f280b7047400c836d00b60be409184dd024230941e485f282470be4091805b06ce07b41e1919305da1b9c1e4c04f06ab08bc62042f986ce0af4179d17503d90af63b187610bfd048e2fa826f06da006417c805b024219040f641218576047426e86bf004a02ec15f820d09f6307c62c842b18ad016e02d8cb504da17d202dc02500320db4009826d0bea0bcc0dc851906a9009608e805b158e009408e805b158e16ac90d85b306ce048c8ec812101de07b426e804f03fe30b415d918683ff088c10983ae82430e6409081ec8247047402d8ac70b56448490d8367005e360c0918585073205cc21f81ec8247047402d8133158e16ac90d9121007a1d8c3b0839b0b2a3ca42a580ef03da013c2ff83a680b704742d5912106ce16e421b81ff00b6048c2c0858b014a009415e887b0f6e03bc08e8437004a013c6168c390446084c36e4025804a047215ec11d03fe162c2c080a506ce16ac89085b900b610dc90d83c90262137415e9187057604c21d7c67315010af608e81ff0b16013c2c080a506ce16ac89085b900b6486c6148c2d028e088c09883af157a0abc15e80d50982308a1d7c11d0b5644840ff858b0b02013c6148c2d030e30cc28b919704de0e9a0ffc11d086e16ac90d9121007a16cc1b383cf245a447c8ec83af0b0a136410580a50be607fc20183c9828e084c64043af823a16ac90d9121007a10dc91683cf223e04741d78025804a1cb21d7c20b0b660d9c8ec81ff0806013c1098c2c874f30e46208411186d0e5e2de811c871f40fc08e43139eca3dc42088f78839b07343fe42e388ca0b8a0ffd00719510666209906c83171d446ba8fd308263f1a0a5c5d1111503be32980f5004a356404e82bf018e0ae42af813b0426030c1d3853b01de1e9c3d487cb0fda479c56d8bfd06262ffa09dc2bf048a04c64338e40824317c409080a50ca603d40128d59013a031c2af81310186084c24191e282630acc09080f5048a05cc3298025057e04ec3628381029609b4098413b824203d41228173014a194c01282bf018e162c0c5813b068218a413684031acd062e0a481ff0d7504ee122865302421cac07a8173014a009415f86ab14e21dc466941218ca6175c43140f5886e194a063c653018e10dc01240c78bae013c43185f1009e05ec6ac8f43007a01d412281cf024203d4302858b078216f406391f701aa04ec1518986818f0afc3958173014a1e14352826f0abe0acc3148539018e1cd472a40f5809e04842f88075056605ec26c818b073212f412281731ab202747a191c70332242409885df07020fcc10980f5033f0a5425b876d0a69066601e858b068204ea0c5c19f1ab104862f8817b048a05cc0278d591e8600f400e858b0316048409d819909b2067e15c924c831717c40bd824502e600742fc819882433d0c090804f0be205ec1228173003a162c2b382bf014a042c03a838f033e13cc30a861f0d42062c22d916307860f241cb83af07020fcc10991b10eaa3cda0c5c72b02f605cc03a818b001e072c35282b31e663ce436086d10791067e7a18d59007a175c1c781cf03320f0c1b385c105723ea20ccc5f102f609140b9872b014a062c00786a505663ccc0718e4a831703b40c2819d1eb100760c5819f0039062e03a810903160662063c72b0d8a0a5429a80c707961b5a2c1c2130701157604b808f22f914ee2418aa689770e1437a44b5869a10e20b5c5dd20062d6c5c784bb098e12d45cd83c708d22e8c1d2853b02d62bf415a855c896b12ec2ee8587096912ee2c1839909762e7a2c1cca70bb9138e7d4854286ff4194844908306fe3bfa106c59d0eb504fe0b0813f0b0639c444d820c827f22740b0888109c6161c21b901f0aee07040e28759027e1c9434f919489c71e04271488182c2220444c820c914342dc86b84112211227682c820d20b2194a44dc33d038a226619e88978dd2096408f48938c3a06fa3cbc42f082a10846cf46378c6e45b23b3c7970ecd220e5718cb49103161c342468189f62b3404f8a2089a30184340443389ce10cc268486b9b1e365420888588f3b474c12e440b9e623cdc2088f2e80bb0174205433988220ce20c7c5850b220b14396414b8f3a063a04cc0990295218e2f685850c011a5634a886282af175c2f7815690b3363482e841f20c513fe243804509fe489a340c5d3011635042c085a28c0f18dc34045e790b2179c303841b2139216685991050822434a421c46f09961da20aec84302ba02ec3a58fbb1b2e039c708484f86a6084428248379a8a)) (q (ReplayFast.packedGroup 6 0x104473344b19f9a3f0c2588e5e89f33b7c2088edc8237046c27c842b08623f1a2dcc6610c0d14262dd85b90a121bf2316c5c106da00961af802487970f2c40a462994de1dac538460f84360b0a305c0690df216340c546058c0a182c211840d21b9182e85084172179135e26b8f168433105c7b441d583de08640ea4605a1f2193c8664305a19e43ec20890ae823307442c591d900d632f41db83050231168e01b84468b0b373c885841f21b114a64cc91e889f313e408d43ef881e0fba27ccfe908523f22078c0f11fd214a47ea40f181e210c420f8fd289af3c2c2088f028843160422e85a2879b1084307423790e61e5c439875b1b4610346d840438eda010c0f6422da44e116402281c683171c7410b404380861db432e865f04de09c413282b90566157c0e2818b045a1814314815b09ae1a2427080d5079a0e040618674845b010c138818b04de0acc15c82650eda197411b822d09f21a241e644f99086138443943cd900a1b8c31684750dae13e41e68692845b08b48b54237856609c41378043046e1db458d84690e7e2212116d1412395010e32f876d0cc61974308826f04e2099415c82b30abe071c80c87d9008a0be491386890c0a33e405286830c161614116804308d220c2021c45508d21d1402186748d07197c02292270c0a029432e86110fb2157c159827104de08dc3b6866320361a0a370c21107011a0e31280d50c5e072c12987210d65094e54682528c5f45141d6912c899b15a410b86b1099908de31787630cbe08dc13886e11b7108de3d4876d09c21ea4317865d0cbe1a0c3db901b046e09c469847b784e2377a341c26504e2361a317c7630f52197432f8429083a439c851901b1c4a099481487b7046f11d424880210d0618bc11b82850d9e48423dbc7a90eda13823b1c65f04e2373c86c87a9082642e480d87631c651ea632f87a90f6e436420c82711b9d1ede3d4865f082a10bc1388db88f53197c87990cf083a09c46e2476d8de20bca3b1c0e7001d1d6e4398419084a42623a2d05520a61ce482245978906117c179455d8eda3c72207c55d20fa103c831455d87e210443b1440189061d6c179434d8b02120c37a834d0112020c24183eb07d2165c2ae42178802085c1088a1487df1d14836434d84e20fbc1a6479b8da62fdc438429da09e441c14e8eae87df09b41f7434d84e202240418483086e1e442ae85e7069a056c34245e78112120c34d82bf19da0ae4104884f0bcd1e462c084830deb0be41b643ef89060fbc04486f487df0224241858109d6014c0d583ee869b09c404484830d3616041a6879108724264868846704f619b42f784cc8f230d342694561890615823c0c79108711d6e31382f909c118a62418629057e18ca3a2d05d084e41aa210c421069e1d12210c75b082a108484d475b8eb6429a3b9cf0d1e0a104478e476d8eda103c2138f0e8edb3c1c20d8f008ec7418420d905c86ff0dfc3ab88a08ec342c4830874f216d099e1338a7e8eb7103c86347458c1e106c2139096834718ec0d1467d89921da233ac7450cfa3a1a1d1c3a3106a20fc3e587c90ce918ce2c086070c6e18ca3acc4eb00a51d4627d820c870f10e43ef827b070d1d0e2ac83fc89a7134c21c47258b021432382c6690e851bd62028e4f0e851b76883841121a9183e30790a52132105c858460f8c1e431420890ea8c1f103421190d08abb1b4427581ab0c1d04762ae811c8daf224408e415782ae0472268c4d1023907060e0811c831f063c08e4437886e0472342c68502391b46949811c8aef15dc08e44bf897e0472307c60f0239014e029811c8b93172408e46258c4a0472299c533023901c6038811c80f301e408e42b7856e0472074c0e9023905c60b8811c8d8345e408e46bf9c0e0472292c525023915c62b8811c8d571fd408e46a38fa6047206bc0d7023916de2db811c8d43213408e437386e604720b4c1690239068e0d1811c8ca71dcc08e46298f360472247c48f0239189e80f811c8a07140c08e42c185820472056c0ad02390b5e16b811c81fb03f408e461f9a220472220c4410239015602a811c8c17251c08e46058e0a0472301ccf50239180666c811c8bff243c08e41ad835a04722fbc5f7023917f6313811c8bf73d0c08e45f9a52e04722f8cd05023917be65c811c8bdb335c08e45dd8c1604722ebd23702391756563811c8ba7286c08e45bd9a3a04722cecd59023916466c1811c8b1b400c08e458ba04604720f7c1ef0239161e3f7811c890b121408e4585a43204721f0c3e1023907ce0f9811c8b0317b408e453b8bf2047226ec581023913662c6811c896f162c08e44838b0e0472232c585023911762e9811c88b7164408e44358bde04721e4c4dd02390e9e26c811c86df180c08e436d8c0204721b3c5fd02390d562fd811c862b175c08e42f98baa0472179c60502390bb61e38994857b1dfc4dc429793ba0472102c205052e37142118dd6852f10ac21290fa845f184428d4205a17e36b421690ae8377105c20f8dc4824739c408e4121823a16ac2d980250c01045e44a831480b7086c1a94025823a04841b382bf004a016c09181170dce08141e1826d185a084c09892971a0a09bc2d982b305721c0c43b923f101a0e9c8fd87f8824306ec15e8120837704740dd802500b6048c0f684dd041a045c00c876306de) (ReplayFast.packedGroup 6 0x14ec1aa807702f6120c26c82b70792121c30380f90c5901de012861d01c201dc15b40e18c3a14ec00b83c9090e352c2ca86ab02fe1b9a026c63b2036005c62e8e21083a38b429d83550c3a113c6fe8ded001a064415b83c9090e352c303862d0c32347c27985610dcd00fe011803f009a09bc3d1404d9b2e038401f80230dc61e8c08c83c90dce008c01f86e30f46046424383c9029e35e46ec8d97188a36d425e8017038e08b40969019009a04a42e48ddb086a029426683c704ca3614159855f05ba0e0422a856d13f9053e011803f0f461a9c37141198afa12a2070c03f25223722026c4ff0af900fe01180e10a12374401f804d0dce0d5401180e11ba235e46da84370c4e02941e3846714561d5410f8d97068e2e52070c6f104de038207dc0a5058a0bb2026c04d1ba209bc0268dd10de203866cb86370e7e008203bc26f0c3501360118db5002e19c4284804d07920afc80e817f00ee137405280b7878e08c203bc3550a760fa41f3800b0c2a184c68f805987a218b2026c04d102e008c338850902f60d5429d8c451b6a005c2708493090e352c2e0806b02fe353c0f786ab10720f1c052404d804619c4284817b06aa14ec6228017009a138424984871a96170402c817f00d70114081888d249101668b183d2809b008c3388509007f0f2427e87471bb5008e01183d5007e1cf402680591ba2153c39d802080b34acc2158ff31a1a0d5429d80e101ce3ae471a806b0232484a026c03f0046201c405403fa516160433082fb233e005c0e4803f06da14fc1b78607007e002431682bb1f5100fe18a82f9016d00ae265820c8047013401580fb007e01dc1178e4920ae005c0a785d92566153c7c38021061201643f187e5234e229c11f85270b0214fc26e87e1091a05347908e35207a11cc01186230c2208e48ca82d3079d08fe0a780170a0e43d465e80e31d71053e724905705f2005c882842f21ea121c0a78021047e3464052852d1f0d08fe00b85270b0217042a88f87061201643f288a70fc21cdc7909019222508be03b804d005603ec00b928b233e002491385c9090e161a03bc02b217619840268675005642ec33082fb1d3200fc07190a8809b00ac07d803f002e01dc85d928b201e08bc854804d0db508be37884e080ef16fc2c080770d46002c00491950d7218441f3850d0b6d03ee6868cef0c7608fa026c48309ca17ca01fc02b1b4e374431d8661007e1e7c1f5403f85f218ec62280172516467c2c080090a3613742e4848706cd00ae00b804d1b4e31140158dc9069e36fc01f8ddb2032353c11782f9090e053c72480211b1603ec29385810b8215443338d62845f191414983eb001600242df86b90e49053e17c848710c903ee0528d190a5a358a01fc02b0e9a3722015c03f0a9600ac80e817f0a2100ae01f84dd029a3614315854b1ac61524010853f0b02311400b848d1a5a39240158d8b00b21f8c8d3823905a61cd46ed899b08c500fe2038515007e376a026c543009e013203bc8470f1d01362168431009a43b403b85bf197a124c75880db1c5901de218842d009a43b468380170b0201dc22e84eb0b82121c1cf83eb0016002435c40778b323924828839b1c5a16042938d07002e0be424385c10aaa15440108f81061201643f288a70fc2036c78f8eb1008a08bc17d404d885a005c28885070bb2193c29384dd0a92152c0a680211ef601dc9438e49009a18ac826830900b21f8c3f291a7114e08e43f0814f05a63c6407d8b468c9f005c2888507080e145487e803f8a9e00fa203d197080e25a22ecc48309b2175c8cb84078c22101a288c5f309b2120c288450786aa14ec24385070c5a14fc2cdd19712d2004c8e64543885a19c439490a90a86166c2f983c90dcd166e33887291f96120c65e80e11d31150e95984e48a13142485d8da7083e4272284c64f085610446da44e59ed63f2c0c28da68713115c5a24369882209b43aa8ef2850b0a1420b84231e010a16787840d1e0d08c62cd83888377094486c80b1001e187478987f7032609cc83740b1837602c4118800f050a10441b4826d20dd0da60c381930cbd0a161369067030e064c32e42818e6643620ddc0b104a205ec01d81bb011601847c2826d04a242140c3800e837702c41188e31037643a4136874f20dd06ee05881bb0462105c007828104da41ea140c03b030e3ca47be41bb816238c401d823106aa3ca40dd817b00764a542c5808b002647e4010800f07362d1444683c90bb106ee00785170e8e3c9c0be8f90816308c4128858502ce02c43f58411083e36b20b3c1bb1b7210b486740b1801e02c428a85170fee107c34140b18162013c6dc40b1850200840a6839b001e107c6258c491a62361c36c82850d1201146aa81ef02fa07646b4870d016213940b340b1808a14ec1aa8487079217042a1875f0a120da40584689883e21d4341c7471bc108c6128817b2216437c3418dd70826106485f90fb06aa003c0c281911f163c8c1188517008a03fc1cd888c8d07003c3448f8b19323c8c0c986828d13003c0c3868384da422a20dc6831b72106c6eb4683883a10c486f46758792181a32fcf7719323c4a32ecf6f19323c222a9c36506ba0f0c2a946318c621e0c2128419214511360c981871e1a11347b9450788ba14ec283862c8c9f436c2098dd089f313e477245bb9cc2)))) (q (q (q (ReplayFast.packedGroup 6 0x1a6a0a7c5d509a61e048588755068a4182075c14f058203ec24182e301c203ac0af87b50c4103ae24184370aee07040e2866901d646520a7c0fb09060b041a683f10a4e05ec34281ab0362103c3a5837e81f71bc444e40eb868a1a7a070c48308ba13ac29082c1027e1604070853d0df62c92070c48305820384073c7590da2326417140e189061d64096845d09d6148441482c1027e16042029195047e0e54008815f09b60f2411d84d50ac6155202cc0eb01ce3712026c04d00b2062c22d84d9090603ec15f80a5029e05ac1f483e7095a0024305884902ce012c070416b8906116c26c80a500d2182c118820d078e06e413d84b502d61dfc3ba821f148506e684d90a30e8e21248bd90a0829f120c052806908b6136495985d70bb2465c7d68cbd0b36185c008858b0c160f443368439029e09ec29d835519e218b207dc2bf0906029402c860b08b64a2c0bd82b7031601a426c80fb0e56163419f821681f7116c3788630816f03ec14740598316116c26c8483016e175c2ec91972516166c1f28617002209e429d83550792016205bc1b909060afc052845b037a038405b8c9c837b062c20a404d831601320dcc45b03161c6437880cd819a18e20c5c4830316112c26c83c9071214ec0de82bf014a06cc034845b037247641828217842e19b421c85690eba11b42e3827b078e4174670874b08650c1618284830316112c26c83c907120afc37783c90906029422d80b71bea3f0c7eb847b041906e618383050906062c22584d907920e240de82bf014a06e4034845b06c20d5c1cf872b109216341d980d5070e1ffc8bd83bd041a08c41e384b11bea11ec7eb43bd8cda10e42b4844304f60f1c850439f860a120c0c5844b09b206f405281b900d2116c37883c9057e0aec1ab836104c60bc4105820d046213ec1e3889f1c450e1e377818a860f1bac0c543058906062c1e48069057602ea0c5c4830896062c15f845b060e0c1421a836f05f200aa182c48300d2116c1828483014a0e7c00743078316120c15f806908b61cac2c6840d060b131c2b4418b890606f422d84d90896062c105830504e21062182d1f307ae11643088613060d062e0dc81bd08b613640c58e312469062e26c845b090606f4225818b239619e420c418b89b2116c2418069037a0afc052844b036606e41c383050ca61afc37684192092062a182c82506090e1e21a91d906c20d5c13182f0860b02dc7e89069212e0ef41c3418b8a82062c182441980ee1d2c302404d89060f240528415009a0e8615f860a809b0f241d084150906029406b845b09b2053c026872b057e163410b856908720f1c2638775219a19643838a7e809b0f2417c863102ce489c376804c829f116c24185d9029d10561f282bf081b120c052845b0e9208c21f2c45b090617649458118873f1c741cf43a189b2082c1a2845b07920afc24184d9239641244b482f9014a0e84305863110ea177406887848743120c26c91cb2092116c4b4857f0f750e7e22d874907422e621a7c45d0bb90c4e15e8309857e08c2176c4c30cf90af615e84c3099e2fec3b58bfc85bb072c00742bd8ed213243bd8bde81af035c03442ab89da1bec29240fb81f610642168fd482330aac08c883c851f3f441f28fe0850b3dd46ae842b1ec509e66508c9b082210ac64e844b185508f635d8b75028a2a8210cc43512990656189819504323d8a0f7cef51df6104477941118e3204440c8819310d5067601d849c8083010402281ee832b108c2068f74823f096408f91448223065495988370e3206746a68d4708223522086c23d05a60444086421984320c4a132c3c7009e35c211fc23f04ca34042148ce884cb10c42158ce4847f30fc61d8427186908be2b9822f0ee228b2117c6b10d6a27d2116c77b1011059e0b390fb1bae106486f4205850a135a0bfc5650c621d94404415d8592264c8939276829f4a2c7d6820482531af46c64119855610b414741038a9e1c6207dcd77082e35c207cd29d1af903b6111821b0ff6284a03bc0770e81033642a840d084a35c203bc077081a108c8364077a0c6105c82e403f862a0dba011c2f906dd008610582791aa5005e01f802300421a5400b87c705f2489c026c0410099005e010801700ee106420e90ed09b2013c26e80a5078e0af407d4077802e008c01090c901da3f5a026d0c306dd005e0108dbf098e01340118695007e36d420a882d0c3a311400b80770082489c06684dd09b2123421a82311af20b142fd82130436276203bc0210cb5013601180210d2a00fc7cb80410cb500fe0108023007e36d46df84171ba100fe01f842d0832436a01fd0f5083e4322010c023002e00fc01087a30a12013407c80770be503e607c84930206039c7104103883e039c71a406b804a0d5429d901d008a145c2498487089e18b430a806b0206120c279404d81f20d5429d801702f60644026901d0a2e124c243806b0c5903e67eb841f1fe503861e4807786aa14ec24184d907ce0fa430a8613001600341e884f30c590136790841f1e2100863788023009a1b8c03b8483014a10dc26c8779007e181c31b86630042182c1a382b90c5e157c15991cb03960fec070821102ba219c36b85f080ef00fc03b887c81c3430420990e280ef00fc1e4804f0be5013601f8023009a01dc0738fd7083a3faa03bc63b002e) (ReplayFast.packedGroup 6 0xeb403f869b04b20534156807908d21b743b0407f85a200ec28d825903e20aaa03ec0ff007a037403e81250b1a1caa03ec13d01fe0274021803d01ba40441a3804d00fe00ec28d8487092205348cc878d00861a2c0da82ab00fa04aa0a6c36306b60f0a06ec13d068e053436980dd236905363128124827b09c40214117876217f207fc04d09c101fe3ca869b01ba1e4a022ce2d109e37e2021c347008600f403f81c51a320b8c0e3804501fe40641598275049e0ff207fc649029a04b415c824280ff010c07f82eb074e0b8c03f812d0686464c148859324b501fe021803d00fe16342f6820b0e560c0a03fc571008603fc17583a705c600f40348117067a1b2437481c7038a02ec1ad804502a601fc8cc81258566035208bc03d0e56010c07f82eb074e0d1c2c983fc81ff0d1c07f4095812a0a8c29940ff807a147402181c7038a03fc03784092306012c0bc85ed0e09012e1d6831906b21ba2021c12500860cf41d686e906b2096c18c40438096010c301804b022d010e02680430c0d045e01e812500d20ae415980bb068e07140e380a505e603fc01e8069009a471c08b85f1076217b437b41178c1a062408b8253001d0496092858d007a0bcc034871b009a18dc1d382b301aa0ae42af80bb0412471c0e4864d0a0a045c94d86910e45049601e872a822f2a3403cc6e1045d016602c800e8097012c22282f2809719840268606807b01342008079090600f422e812d0b0e13ac2228451022e0a5c37d81ac807b0d1c02680e9007a0ae4104403d857200f42d38626807b227424180790b2e07140aa81c701d206742c0804b017600f47d485d503cd012e03c8483009a165c0e381c502be050408580e9033a33b42c085710b3a049432683530a0a012c1d585eb0422170494681fb0b8606a40ee4125856603540e44079886e01e4092834d07e2120c2c0845d025a13ac3bb86d103561682092c079069a0fc43c885e70f222d14229889c8247035c108840280f30d1c03c40d78fe61c2440d40798f22048c026848301ae04b40d881c700f20b8c148928e8247013424180d7025a06c41ff81c50ab205840af81c707fa0bbc0dc40d78246120c0e281c701fe06742c0820b027a167406b8377024a3ea40f382e707f904f610580ff027a01143a182e283730acc8c8827483631384347419d8b5604842e941898e5608bc1c0844916361c8438e81cb0d662be2096c04d025a0d0c0f6412d89b204b4026914103da464c1b082630c81055e184866517f9042653b8b8f0f122e42079c0f30ed62fba079c76b0f122a62078c02d05e502b6179801d015a0944078818908be1d4c7ae40f1803a02b412882f308be1d4c7dc40ad97c20422054c0ef013700b40f6402f89c200b61cc804d079217cc02780f3005a17fc079802d005e0ad4056402f815200bc15a880c805f02a402680f3005a048421a81d1079200bc15d8156805f0c54033802f03aa026a054c04d01e600b418a8435079218042c58cc30b2202b41da803d01e202a415d8ae68153048418a81d10152138a078c5ff01e503b61b9803719324a542c5402d8732013437886eb0dde0afc076826d04c60ad440c819d009a0e641e4854501e610d42f9836d040e1644242845d19320d841da8b4505e20a34078802c833b03cc21a804d079217cc1cc819d040e164424292b319320d841da82f109a20a34078877c81db0e643778017057e01341e485f3057602ec07641a9835213ec04f8a28835313ec569418b886a4a540458207002605c2090c35f024103b607687511a4d03ce15a82bf079206e40d48a5314ea06f40798a4504d22a02079c399009a0f242f981b90352294c53a84c1037a013c0c58315097a095404e80f30f4e21045078a80835306c41e481b9073201342f9804f044612f407b87ad1026062c3d587bd04a20ccc3bf81a9021618241df850314cd06f674581b9857e214402683c90be6084c1cc804f097a4964118418b81ca062a0d8c7750a69064626e84208317062c02683c90be60e6425e804f057619dc34082bf0426214492c418b809a062c06a804d079217cc1cc804f1bc61514699418b857e253a0c2c5bb1cbd05260a381490c5105ae0c2817d1aa9059e6b481911dad056e25b82f281e3082c10d822301e1053e02685f3031e17ba08dc70118d103ee0f48215080503c633d849481c317443b3408587560214643405980b238a4698404d8582013407d86f1029e038407d80f11f5a0f242df901102360afc3058469221642e42158dce829f038405240f181c20294078814f01c201a434d82bf0c1615a4234813f078e4344395833f0eaa0fba078c0fb07920384078803b07d61914411414f8b1a0384395815b029e0e8434d414f81e203ec1e4814e82b703c407d83c9027e053e2f68b44827f1ccc14090a3084e437a078c0e1027e02942c682bf0e56053c30580f0827f038405280fb05c611a40ad83c721a20f24070813f0e76053a0adc0fb07920b8c43680e1027e053c1e5871d0d2e0cfc06a85352369053e20d8584827f21b4424872b0fb21a5c19f9243038503ee02682f281d7131c11840e18b02120c2f782c101c2048c1f382930f8e04fc24185db0605038607080eb2396082c07d82c1027e120c2c08167029e056c8d682fb09e1053e15f80fb113a0f2407084830582053a0b3c11b080a)) (q (ReplayFast.packedGroup 6 0x9429d8355005a002413683c106820cec00580151a7211c427040158bf6010c16281730e5602f2005c043058a00d4012853b06aa1654052800b0a1634e40e7854d01da309c142841f1021002e0218595006a00b403f8017001609142ce848b0c79002e01a804300fe005c162800b0db20294016805b0f1611c40768810801701fc00b8043005a02a402d847112ad002602182c50b2a0024088851900161d5400a407f805a1224104401590b210ac094400b801636540cc885880171d2c03f4009806a010c162855305720acc29d859504c600dc004800b001b0054794888f076a1fc2005c4c50e2207ba004c03500860ae41628263056600b408b800b001201840c5811f0eaa119c11e8f568017010c01a8595058a154c01b808b0016003409681ef02fa034c7ab412d8326061c0698ece822f00d4021859505720b142a98263006e0acc0168411022e04b40c98368825b00d4021808b001a002c2ca82c50aa600dc0f7817d1eaa034e0698170822f0b1400480610316047c3aa8467047a3d5201bc0250a76010c88f80370a32142c9478fa90b3a04d203bc09b006b00d4095812d218e05943aa826d00ed00d60b283cd022e223c0ca8043006a17cc09e80a5028e073209ec13d006a045c1e680430be616540b288890676065403b8181040a146420c413d806a045c1e680430be6059400a8195047a1dc40768aa5028a2de208bc3cd00860d3c2ca4035879a010c2ca845d0bba00d2076c0430e561a94058403581da059401a80430ca61b04052927100c206540a3813081db010c0b286e7006b013408b803503160afc09e804d01da045c938805f057e00b409580eb1d3a0ad40724117805a045a09ec02d009a253c2a0412d898e0c22095c0a5078e0c22091c21b0426278a05ec12b0179019e1c585f90be2019c92b41198e3a14d208bc6530d8103fe1d3802281f33eb42a7858106cd03d62f280c510be475c3e8859f21c90376384870b0ee2301a06dc21b01ad02f60b581668127118411b404b8096022615f820c80f31654179404b80961da2035c20917c615e40808dfc80971dc43894043807600f602681ec8077013401e803b08b601e4021804b01fe09c432b404b80860d1c03c803b08b600f402581b304e201ac3be811f0e5615fa035c3470076012c0d9807908b600f465e849f063e01ac007404b807614ec1aa804300f20d1c22d84d9007a01340258719132632f427082792566153c4b085d70b360c7400786170c5a02f40e580930551012e01d84bd068e01e407a845b007a013431b825b001e0ae402581cb07f601ac05f80a51012052c37f406b81ea00f41fd855f057201342f881cb014a202437f82210261010e1a38079056600ec22d84d9009a05ec021812106aa14ec06e806b0c0e381415b92270c3a096c30c855f090e06fc40683d319261702035c03b09b2116c1a3807d01f2082c06e807900d617e41d892b30bfa2084044406b8076136422d8043068e01f407c820b01ba0e6c03c82b3022e0d7403581bf2566035406d41178076136422d8043068e01f407c820b01ba0e6c03c82b3007a0f0c374836500d606fc30692b301b503e61c5884481b703e438b80db0edd037601d84d900f20d1c07a82b3007a01340d9845923e638c42fc889707f2062408b87471ff5010e01d84d900f20d1c06e84591c62010c38740dd81ba00ec22d80790bb20d1c08c40dd82f600ec26c845b00f2037417c836f086a17641a3803d009a06cc05b8637244e096c02588028233224c05b40ff819a16e408c40dd856e0e2428880b680f3013401d84d908b60acc03c85f9076217c421a81d1068e0f0c15c835f01ba0be423885c1101a0f4c30a847d0a361b5a06ec03b09b201e41d891930416013415c803d08b616342fc81b30bfa02940bd8209002e037418682b709c205fa06ec04d00f20ec41a382b90076136422d85f90366082400b80f506a6464c55b80bb1086082c0d784e1107634a40ec82df1c4d01e609680ff068e00ec22d804d00f2181c331804a80f300ec096834701fe136407a843f0246082c159804d0d8a01e406e8755212104b607f80f5056600ec26c803d009a143c424917b01aa01e421f8123033e3b1207fc0f5007a04ac096803d068e03d4159804d01fd04b615980d5007a00ec39580f502560acc22d804d025a38140c4819f1d8d04b601e80f5068e0acc026811682570fec10881258d520b6208bc72b0d8a062406e40ff8e561b140c4824881bb421c39f9116817b14ec244862c81133fd47ed841f01f101fe86e90bd08263752021c04d0076116c263887f08de1dac5fd403b85e600ec044804280fb0d6493a403b81fe1894026813d007600f40219011014a01a409282b3022e00f409e86451092037201dc03d008604f407f9011014a01a41a3807d00fe163409282b3009a045c01d851b092204b44148469017a1b1414a846724da01e488341178d8a1a6c3ca8079052a119c234910680ff01f409e82b300fd03761a383fc80ff010c12c803d20220134362872b0cdd01f601e813d01fe0294034804d00fa01fc06e811710ba0acc3628625031211a47174117808600f48088069027e1a6c3c983fb006a0844354843507620b5c91f40dd80860d1c03f8259009501fe01e80a50086045c092803d202204f40348347009a1e3439587272092) (ReplayFast.packedGroup 6 0x396c72f80270986194411a4011886a16948fb80d1111a1264572400783da000c0038581086a26640b98311050e0c8c052802d05e60cdc15a818f041648b41c7837501f6004400781191cd9004621a81fe800f001c1d385a50b62128405980ab09360f8c1918581014a10d42d782f30ace10f422b81ed056a063c12b80d500e602bc11583492066042c0ff837907b20eba003c09b000e0cdc00185810b4a09bc12b81ed056a0aec37985471ff20c842b59120800f10d42da85b30b4a0d24281839305ca04bc2de8007045602444c382030771001e21a8011157a0abc1dc8082800709b42d280490a7612dc00180f90b02029421a872d046207fc13240038006001c02484b70a761604052843500de03ac39681ff0a6101be25b853b0b0201c465e881d086a03ac39681ff01ca398a001c007009212dc29d8581014a10d41a480030266253c07581491e65012604d82f2800f09bc2c0806f0092001c1ef8d190119012621a853b096e4acc02480b680df10d42f9806f0a7612dc95981ff016d01be00384350b022664037864507d6022c046406f8b0210d42d78525064a01bc046c09b05d5001e2c084350b4a16bc291800705c5022e21d82f280a7160421a85af00a605dc2298528810716d42d980b881030e2c2f88095054101fe00985f900c61a946ab8341003901de0568fb680d3010c2ca406380c6004c0a480a480c700ec0b9872b0aae0afc00982b30d8a160c7c74061854e0a9428e805f928212ac0648e6a80bb00b4026894f016e068c0664049806e0ebc3ba803d8446137a01bc2130e5900d606284c71cc5007e0438081003d00ce27584dd02f6013c1288467032218cc6e340318bca051c2ba810f0b961b541a5800b25321ce40d240258e560b7200bcaa10e3a2aba00ac48706aa14ec0218d4b0a5618b2009c03b058900368a48226801306dc3c38826800b0014009804d001a137c15f8008801b004c15f876b000a004c026800d0012267a009c013002a07b401d86e70656334a00ac0130ee21dec0f6803b06360cac5c14013800a00548db886703da00543b8803b06360c8c1d6914b00260ae42af870d03d628b2009c00503da46dc00a877100760c6c19183ad2296048c198877b16aa0ae416480130e0500560f68005236e04c401d8005236e0c8c1d6914b12ae003400a873f002e157c94d8a2a802f0014006801500761b9c8db8323075a452c4ab873f0572157c8aa929b0f9a1f0456b809f070a076c0cb81e0802b0c8c5d8803b063646dc1d68331155e452c4ab851f14820ae41648aeb0027157c13b809f070a030c0f081f7032e1efc0ed400d87760ccc3ba803d09bd001600281ed000a00ec162832b0662003438a87710ef610fc5aa400d99a61dc4163400b88f221ba003c06f064900163aa874b0eae0014026873f06461cac42482bf0e5a001c19983310ed62e9459b8013002a099c53f800d0f1204ac5d084b7001500561648ba5086a0ed40b48a130436005402a917b174239f4437810f0b962afc42b87c903bd0056095804f02ba36cc86880011c624372009c2c9174a01345a4867f0256013c00683b505fe05746db897904bd00361338a7f028e1e74643400b805a43ac88483090df641247fc8669220e129c8684005857e0134396800b0e961cfc191833306560cc495880070ed62cdc5d28ba10caa178c58183a9001a05a42898a1302820012006c267024e29fa005c04d057e00342f9820d005a1d5c39f8755001604ac02784cb21f6433c13f8dc4801b0134396833106560ccc3ab873f0eaa0c8c00392b10ed62cdc005804f001a19e488580b10896375a006c12b059a00b4100800d063a470c8ed83b521b2223c6dc400d825600b4026824d132649c40dd8630801719fc25b910a8013001c3b5832b06662d7c0f680070ed60cc41998b37005a187c0168581066603641b7400786620cac1998b611672001c2c081ed005a0dbc30f8038800f0ccc1958b6106622ce45d3800903da001c5d9400986660cac3ab874b0e7e1d540f68ba716c20024005814704322a02005cba704ba04ac33f8f7f1f163e2425b86fb20922e8c0f2864b229a3d4c2f0805c801300b45d3814104ba04ac0ad8ba3229a17841844007805a216c43087c10faa001c50a80fd1502217c184400784362eb4878810b0d5a2b02002c4a510dd000e021872c8003002417180a504da0fbc000826308d20b8c13683ef19321d54171804312f2017c3ca8063009216a486890b11efe413c1148635006621a43f187e722ee469c2d6823904fa0b4c1e784f507ba11d42f9918702861e4c04680068003003401a800b014a0024171802d0eaa15743d090d121620fdc1e383f5000616a416d82250fae1f6c3ee86c70f4a1ecc12c904f000a32dc4348bdd05023dfc17e8061060201a4041869b000238ac00981510ad1004e14c801f011e494414e4005a1a23454827400384c60b8a000c031005a0764000811504f6000c002824707b6029a006c00905c609b400683ee80170024171803b058a09b41f7800b001b1a6c0d081930ee5002e00482e3007609b41f782c5193217e434d81a1030e3dfc19c844c801300d4021859500ee0ae4004871904da098c005911f0a3200dc009928f039e2c8a005c009006a1c64136877d00860b14159853b09f20604006840a801300d402182b30572))) (q (q (ReplayFast.packedGroup 6 0x74c63c801d1be61f0c33f846510a637ec052874f228d00e600182bf0052002c02685ef0966074c6fc400780160afc013828b000600b400b800b00520afc958804d004e00d419b803906de0be404481d30142001a01cc029006f005c00582bf2562013401a8337000a3b6a01ac1390226082c0f48ee880530afc001802d007e000c0168023009a002c30785f280171dd43bf8003001600b401f8a428017000c014837b043e00d40a7805501e2119405287750ab6002c29b821d0e0e05044a68ab0806b000c014821f03ae00b402680370b0e00d41b385ef007217cc09c82511dc603047ef4035805200dc8db802d0b0e087c1bd81d7077601342b380410be60ccc0278c690d3a00d401e804300ca18fa021c041005a00dc2c3803d009a075c44183bb043e00a48db85f306660dec2b3804f18d21a7401a854b0a9209b47da8edb10f231fc060403d805a087c026804102da17ca01ac02d061200f401a4041800600b4011403d809a1cbc068805c806f00b4015c00306de0bcc22e80688053005c3ba877f1705009e001802d0049005e15f8016803b013c13d84cb00a23f1200bc2fd002e0074111802700ae0292013c003005a00fc0168017003a088c194802701e2119402785670b0e0df43bf855b18d2290a013c775002d0076026872c802f01343968003003a005c016801b004b11741b7401d80060bf4016871f03c6161c5d1857b0c3e013c39d836f062a0be41f69217171a00ac023401b97461dac5d040178af613d419582fd005a005c052801b001e0a7c00e87071f7e3fbc7f28465149a013c7ed8d7d082e09cc7fa401d800600b400b80a5003615ec1958bb3074a007450985cb021e009453f8027028219ac2c58b03017e0aec08d8abf009e222c23284410f8a0c4a013c10f061500961d28798803b000c01f401b805a086c109801b142601ec133401b8ed600b450a80fd1501005e00182fd0a4e1cac007821b007e0b0a009c013002e28fc3b88a42802f005c1698013021a082c01d81390e16162200bc2d300260434105803b02722f8c6018a310662173c10d80dd041e3bfc19d8b728027004c00b801b0572040200dc21b07061c24070401780261dec517401380261dec3b58a408027086c1b8804b0d320ae438140118d8a35446a1821b045d000e2c080030026005c109803d0021005e2c080a5007a006c2c08003086a009c02180170a7616040018013007603bc00e80250b8a04e421f872b00fe168c17a4025800603bc29d84bd0b02004c01d84350bbe26640b991e1075a05dc34383c30a520e341d3855f18c214ba00ec53b0b02000c009803b086a00744cc817300a610fc2b7401d800601f429d8581002600ec2d285af003a01dc67985cd04b2111c17a8c310e55005e00d85810006004c21a8025028e00a40208037001e1dc400b40378282000c00d8581002610d43c68037009203541f982951cd501260018581075a010c03e8061062d010e19d80028083006c21a8771152d00de26488008053000c01d8581086a1a9403140258036000c2c08435004a009e38e8062804b000c01d8581086a0094143802723aa03bc15c80b4804f000c01d8581086a0a1c1d6801b002614a443d833b059e20bc15986c500be0bcc25b80f2804b00946ab80030676047a012c2f30b02000c009804f018e01d401d8435096e10fc09c8025032e0ae419d8c8f016a0a1c06f4025800600ec2c084351dc23b2c07182871c85006e2c08003002610d400d8031006e159c014803d155e00940a3885f087e1f3c28f87bd0662009c0d380c7148100f615f8002806f160405282f3003600c42c08003002610d40168aaf028e03142ba80030076160421a828280630c245fe401b8036055a014c5810149006e00d80c500060acc3658003086a03543628e6b0d6a157a013c85f028e0d443e7401b8d96004621a81308013027c1c28288800f00146f940038086001c0048309018a001c01b80028013004400380c50011004600880038036000c0028e5c8023004421a87710901006e21a820301a9004626f80070426000c00d80050021006e15a800709be084c2c080a5028e000c21a8027003605cc395802906663cb2014cb6110560b52013c00709be084c001843501aa1b1429a80270c8e39aa013c3330021006e002800709be084c2c080a5028e16c4013801b0e360abc0148bb115822e6426480c503f200348eb809d0146013c2738b8d097e2e8a014c39d24c21f2c4078ca508fd009e26f85810aea029200dc3b30006160421a824b17a6195440f831913320a1c15682cf055e4584174887b048600a2003c003086a001c54084df007a0ccc00882b50399004621a80d50a6a3972001c0110006001e21a87750ce5000e001843500221404003894f0b0202944f18a8109be0dec0058707092d004621a8007129e000c2c080a50022137c00d8a33142a0cb46468a03066e281a00dc581014a00c45d1877f180d0046024853b0ace004421a8007129e000c2c080a50e3a003c3d88775031e051c0428109031a3cca008c09b0b02000c03c40078b02000c003859503da00b400884070b1d00462c0859504da024c1758041244d001e0f682bb0006001c0f6802d0cfe0044179818f086a07fc33f8309005a1b2c19185810dca09b415a825704c2017c29c837901ca006c21e84ef1a66) (ReplayFast.packedGroup 6 0x3601f800d009e000c007819304de3672006c005009e01cc005801b0bf6000c6a1821b001a00fc1fd8d54801b01cc0048005014a006c00185f1197a013c6a483c71a86086c2fd8d4d08ce00a2002c00d00e6004400484dd0762006c2fd800522ea01fa002c005009e006c00180731a8a0d04010400d80e6004426e804f003617ec00187710ef6290c603821b15fd0026039801b0bf605ec0068011001601cc00980090022002c00d800300e6013c6a180051ada0d04012801909ba1402009c46500310046004800b00e6006c2fd800302f6060c008803d02de010c22e85010af6004c33b805d0089004e004801100861174280857b0006006c005818302f601cc2fd803d02de0ac4067801304360c3c02f40118c4a01cc15c8003003605dc03985fb0022001c05d8341002d004622e80428017002c22e800300e6010c25b804f06760acc00880051ad90046039804f003617ec001821b002201dc02681931b31002e00a800b003e00141058073003617ec001832701ae086c76d8f9505c200c200fc33b00e500560058073003e46dc19d80730572000c039801b02ee01a42f885fb245e00e40038016801701cc00f91b70bf217c40e8801b02f60e2c19a86cd059217d414d800b002a08cc35b401f800a01cc00f833b00121404012801b004e086c76d40278012140400d802500e617ec4e9870b04163bfa012c00900e6006c2fd826a803f10fc039401b80e605ec00f8025003607442f883b1003a021404b82b300c90096004813b00e5007e00f8073071648cc00d401f868201ca00dc0090125000e0048003012500660318009024900361b5805e800700640398003048a003403c8006801b0be4030400380e617c40bd803700e617e4001800d02f603a43dc85f1056614ca006c0730bf217c40b1800d0c06007c22b811c801b01cc02085f0800701cc2fc85f103a205ec006845d00620e2c1a0826324aa006c033800309d6161c00f8121012e015200dc5f90d9a3264040812102b50036006801980e617c40bd8036801b01cc2f8824520ea0ec403785f900ea05ec04391e100620e2c15c834104c609c402e925518fe0bdc0ba91cb08ca1e6c006819b0fd215ec2bc401780e6082c122805d00e213a46fe80db1c7d0036039824500b601f4006807d011601ac25d8090802b0e4400c8241010500362bd8730801307d400480d5056601ca004c051004e00240068015074e0124050803b02f608440eb80c5002e01e46f181d31c86043c00d401780a2009c004800d002a0e9c02480a103ae031400b8025057202ea012c0051bcd005e004800d002a0e9c028803b03ae005c003834100ad005e03c800c802b01441088027018a005473180230129005601181f5004e0024028821103ae02640248477014237da006c00900760144013804f0d5e012417c8047007605ec0fa8027001a1cbc0048051009e1abc02482f9098e084401280431856005c6bb873b001e00540814017807605ec0fa800d0e5e00140288211009e09bc6b6400d8076013c01380510422031469980510076013c01380090d5e012417c8047000a002402880270076013c357804905f2131c10880c5004a010c6318e5d00a609cc39d800f09ee00540c24009806a009c3b8877b00960be400680090dfe005c35a82b11655005e01a804b004e132401d80c50bd200cc04e808f1096221c41984b908d600b42338251009e1b7c036868d07aa005a016c0270bd2031426480350096023c42584b908d6221c019809d0076026c301802d0e7631d2047c03b00a2084401380c50faa1ebc42f80f7014a03a40274033804e13240288211018a17a40fe8cfb0696493a004c0270992014410880c50bd20022006c771000a0144108803b0f0e05ec0eb8027018a07d402180470ace0e9c233804f001a0294019805323ee0344397813707da350a029c03b009e01441088027018a397473382731a6500ee01d8072806b01441088027014200d436783c4807700ec047405180e603bc04f80510ed6014a04fc7710ef6290a04dc0270c0603a42b380f5014900c604d877b00ad006e2ad801a804f190c013876b0061004e2578d74800f001c0094011800e0042019c0070065026e003832e808b001c022406b800e01aa010c0070041026600382ec812b001c15e4093800e04c202dc00700b5024600382ca8007000c268408f800e1b9a046c0070395022e00386c28113000c04c408580061a82041c00302b101fe003875e80fb001c1a9407b8006352a03cc003091d01de003822e80e7001c0f64071800e2ada037c00324e50196001920e80c3000c0f9405f800e255a02ec0070411015e003851e80ab000c2e04053800e28fa028c0071481013600386c48093001c3b4404780060dba021c00306d9010601d803785662062000c037000100fe0038636807b000c37a40238006008a01cc00301fd00de26e80e6806b08441d1402d85f248e2014c3091455009e1848bfa804b048464f401d82420e5a00bc2f90945002e1db80ca800f000c016803f009a0afc396800b057e0b0c001802d00160afc0038017021e00945d04017800600a40168017003a17dc1f084dd009e04ac6a1844b1dbd00760148037002f000c0168017001600a415f92b1009a009c01a83370046001c15f800b174215ec01c85cb005200b40268b8b0966)) (q (ReplayFast.packedGroup 2 0x42328175020a041c3dc84b703a2006c2fd812106aa0e9c0038e1500ca0224158838b002d000e011801100021194005872b02f601cc00483b100de17e40ba80a5003617ec0018e15001e0162000c073001217c4008800500d232f40068001005600740e8807b005d003600280a500160034007c22d0119) (ReplayFast.packedGroup 0 0x3b000601cc00485f9001605ec1d8806f0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28321 : (runProg 6 (evenMask 217) (s28321,get4 s28321 0) p28321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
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
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h60 h64 h72 h80 h84 h88 h103 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28321 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,Z7490,(R u1 Z5 1)⟩,⟨Z767,(R Z5125 u126 126),Z767,Z767⟩,⟨(R Z1812 u103 103),(R Z5841 u126 126),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6944 u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u84 Z177 84),Z3813,Z7714,(R u84 Z177 84)⟩,⟨Z1102,(R Z5267 u127 127),Z1102,Z1102⟩,⟨Z1947,(R Z6236 u80 80),Z1947,Z1947⟩,⟨(R Z2675 u124 124),Z7092,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4535,Z7813,(R u65 Z440 65)⟩,⟨Z1365,Z5538,Z1365,Z1365⟩,⟨Z2157,Z6630,Z2157,Z2157⟩,⟨Z2942,Z7248,Z2942,Z2942⟩⟩,⟨⟨Z568,Z4980,Z568,Z568⟩,⟨(R u29 Z1506 29),(R Z5704 u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2269,Z6797,Z2269,Z2269⟩,⟨(R u64 Z3278 64),Z7378,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z7525,Z35⟩,⟨(R u8 Z792 8),(R Z5157 u103 103),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1829,Z5958,Z1829,Z1829⟩,⟨(R u113 Z2521 113),Z7004,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3886,Z7738,(R u8 Z262 8)⟩,⟨(R Z1172 u24 24),Z5299,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1974,(R Z6326 u80 80),Z1974,Z1974⟩,⟨(R Z2781 u126 126),Z7139,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z491,(R Z4615 u126 126),Z491,Z491⟩,⟨Z1412,Z5577,Z1412,Z1412⟩,⟨Z2183,Z6701,Z2183,Z2183⟩,⟨(R u60 Z3009 60),Z7278,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z584,(R Z5011 u127 127),Z584,Z584⟩,⟨(R u29 Z1564 29),(R Z5736 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2310 45),Z6840,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3357,(R Z7408 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,Z7557,(R u65 Z68 65)⟩,⟨Z926,(R Z5189 u127 127),Z926,Z926⟩,⟨Z1848,Z6008,Z1848,Z1848⟩,⟨(R u113 Z2554 113),Z7029,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z303 8),Z4151,Z7760,(R u8 Z303 8)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z5463 u127 127),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2033,Z6416,Z2033,Z2033⟩,⟨(R Z2835 u127 127),Z7163,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z512,(R Z4716 u126 126),Z512,Z512⟩,⟨(R u84 Z1450 84),(R Z5616 u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2218,Z6748,Z2218,Z2218⟩,⟨(R u60 Z3060 60),Z7309,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z613 u80 80),(R Z5045 u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u88 Z1637 88),(R (R Z5766 u103 103) u126 126),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2328 109),Z6859,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,(R Z7442 u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,Z7690,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R Z5234 u127 127),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1866,Z6096,Z1866,Z1866⟩,⟨(R u113 Z2604 113),(R Z7073 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z358 8),(R Z4247 u126 126),Z7787,(R u8 Z358 8)⟩,⟨Z1327,(R Z5497 u126 126),Z1327,Z1327⟩,⟨(R (R Z2079 u72 72) u103 103),Z6533,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2867,(R Z7194 u80 80),Z2867,Z2867⟩⟩,⟨⟨Z548,Z4926,Z548,Z548⟩,⟨(R u93 Z1489 93),(R Z5662 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2239,Z6773,Z2239,Z2239⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7351,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z695,(R Z5071 u126 126),Z695,Z695⟩,⟨Z1750,Z5798,Z1750,Z1750⟩,⟨(R u45 Z2393 45),Z6881,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3498,(R Z7462 u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,Z7494,(R u65 Z19 65)⟩,⟨(R Z773 u80 80),Z5139,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1817 u103 103),(R Z5855 u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2490 49),Z6983,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3841,Z7720,(R u84 Z187 84)⟩,⟨(R Z1119 u24 24),(R Z5275 u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1953,Z6260,Z1953,Z1953⟩,⟨(R u113 Z2726 113),Z7122,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z455,(R Z4548 u126 126),Z7820,Z455⟩,⟨Z1380,(R Z5543 u103 103),Z1380,Z1380⟩,⟨Z2165,Z6648,Z2165,Z2165⟩,⟨(R u60 Z2959 60),Z7255,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z572,Z4991,Z572,Z572⟩,⟨(R u29 Z1510 29),Z5718,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2277,Z6809,Z2277,Z2277⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7385,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,Z7537,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5163 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,Z5968,Z1833,Z1833⟩,⟨(R u49 Z2525 49),Z7014,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z281,Z4079,Z7743,Z281⟩,⟨(R u88 Z1182 88),(R Z5305 u126 126),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1984,(R Z6340 u80 80),Z1984,Z1984⟩,⟨(R Z2785 u126 126),Z7148,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z498,(R (R Z4643 u103 103) u126 126),Z498,Z498⟩,⟨(R u60 Z1420 60),(R Z5583 u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2197,Z6720,Z2197,Z2197⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7293 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z591,Z5017,Z591,Z591⟩,⟨(R u29 Z1568 29),Z5743,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2315 109),Z6844,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3393,(R Z7415 u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z88,Z3686,Z7605,Z88⟩,⟨(R Z960 u20 20),Z5213,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1852,Z6022,Z1852,Z1852⟩,⟨(R u113 Z2558 113),Z7046,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z320,Z4167,Z7771,Z320⟩,⟨(R u93 Z1281 93),(R Z5471 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2040 8),Z6440,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7170,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z522,(R (R Z4730 u126 126) u127 127),Z522,Z522⟩,⟨(R Z1462 u124 124),(R Z5627 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2223,Z6755,Z2223,Z2223⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7313,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z618,(R Z5050 u127 127),Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5773 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2335 45),Z6864,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3458,(R Z7447 u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,Z7697,(R u65 Z126 65)⟩,⟨(R u84 Z1030 84),(R Z5246 u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1870,Z6148,Z1870,Z1870⟩,⟨(R u113 Z2615 113),(R Z7077 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4415 u126 126),Z7794,(R u8 Z366 8)⟩,⟨Z1347,(R Z5504 u126 126),Z1347,Z1347⟩,⟨(R u45 Z2089 45),Z6546,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u88 Z2873 88),(R Z7199 u80 80),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z555,Z4932,Z555,Z555⟩,⟨(R u93 Z1493 93),(R Z5671 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2244,Z6777,Z2244,Z2244⟩,⟨Z3237,Z7356,Z3237,Z3237⟩⟩,⟨⟨Z716,Z5096,Z716,Z716⟩,⟨Z1760,(R Z5813 u127 127),Z1760,Z1760⟩,⟨(R u45 Z2397 45),Z6896,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3506,(R Z7468 u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,Z7514,(R u65 Z24 65)⟩,⟨(R u8 Z779 8),Z5144,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1821,(R (R Z5862 u126 126) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2506 113),Z6987,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,Z7727,(R u65 Z226 65)⟩,⟨(R u88 Z1135 88),(R Z5283 u126 126),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1962,Z6288,Z1962,Z1962⟩,⟨Z2748,Z7126,Z2748,Z2748⟩⟩,⟨⟨Z475,Z4555,Z7830,Z475⟩,⟨Z1396,(R Z5560 u103 103),Z1396,Z1396⟩,⟨Z2173,Z6664,Z2173,Z2173⟩,⟨(R (R Z2993 u124 124) u126 126),Z7260,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z576,(R Z5001 u127 127),Z576,Z576⟩,⟨(R u93 Z1531 93),(R Z5726 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2286,Z6831,Z2286,Z2286⟩,⟨Z3325,Z7395,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,Z7542,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5176 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,Z5980,Z1837,Z1837⟩,⟨(R u49 Z2530 49),Z7019,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z292,Z4095,Z7748,Z292⟩,⟨(R u88 Z1229 88),(R (R Z5312 u126 126) u127 127),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1996,(R Z6344 u80 80),Z1996,Z1996⟩,⟨Z2795,Z7153,Z2795,Z2795⟩⟩,⟨⟨Z503,(R Z4667 u126 126),Z503,Z503⟩,⟨(R u60 Z1429 60),(R Z5597 u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2209,Z6729,Z2209,Z2209⟩,⟨(R Z3051 u127 127),(R Z7298 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z599,(R Z5027 u126 126),Z599,Z599⟩,⟨(R u93 Z1582 93),(R Z5749 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2319 109),Z6849,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3413,(R Z7434 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,Z7613,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R Z5220 u126 126),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1856,(R Z6044 u80 80),Z1856,Z1856⟩,⟨(R u49 Z2579 49),Z7060,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4203,Z7776,(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),Z5475,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2048 8),Z6504,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2843,Z7181,Z2843,Z2843⟩⟩,⟨⟨Z539,Z4910,Z539,Z539⟩,⟨(R u29 Z1474 29),(R Z5648 u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2230,Z6760,Z2230,Z2230⟩,⟨(R u60 Z3068 60),Z7324,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5058,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5779,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2339 45),Z6869,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3464,(R Z7453 u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,Z7705,(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R Z5257 u127 127),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u109 Z1906 109),Z6184,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,Z7082,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z375 8),Z4475,Z7800,(R u8 Z375 8)⟩,⟨Z1354,(R Z5520 u127 127),Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z6562,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2885 88),Z7209,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z560,Z4961,Z560,Z560⟩,⟨(R u93 Z1498 93),(R (R Z5686 u103 103) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u60 Z2250 60),(R Z6784 u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z7362,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨(R Z720 u80 80),Z5110,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1765,(R Z5824 u103 103),Z1765,Z1765⟩,⟨(R u109 Z2421 109),(R Z6932 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3533,(R Z7472 u80 80),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,Z7518,(R u65 Z28 65)⟩,⟨(R u8 Z786 8),Z5150,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1825,(R (R Z5871 u126 126) u127 127),Z1825,Z1825⟩,⟨(R u113 Z2512 113),Z6994,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,Z7734,(R u65 Z239 65)⟩,⟨Z1148,(R (R Z5290 u103 103) u126 126),Z1148,Z1148⟩,⟨Z1969,(R Z6308 u80 80),Z1969,Z1969⟩,⟨Z2754,Z7132,Z2754,Z2754⟩⟩,⟨⟨Z483,(R Z4587 u127 127),Z7840,Z483⟩,⟨Z1408,(R (R Z5565 u103 103) u127 127),Z1408,Z1408⟩,⟨Z2178,Z6681,Z2178,Z2178⟩,⟨(R (R Z2998 u124 124) u126 126),Z7267,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z580,Z5006,Z580,Z580⟩,⟨(R u29 Z1554 29),(R (R Z5731 u103 103) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2298 45),Z6835,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3339,(R Z7402 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3674,Z7547,(R u65 Z64 65)⟩,⟨(R Z907 u20 20),Z5183,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1844,Z5996,Z1844,Z1844⟩,⟨(R u113 Z2550 113),Z7024,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4119 u127 127),Z7752,(R Z296 u72 72)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R Z5441 u126 126),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2001,Z6382,Z2001,Z2001⟩,⟨Z2803,Z7158,Z2803,Z2803⟩⟩,⟨⟨Z508,(R Z4703 u126 126),Z508,Z508⟩,⟨Z1442,(R Z5607 u127 127),Z1442,Z1442⟩,⟨Z2213,Z6743,Z2213,Z2213⟩,⟨(R u60 Z3056 60),(R Z7302 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z606,(R (R Z5034 u103 103) u126 126),Z606,Z606⟩,⟨(R Z1604 u127 127),(R Z5759 u126 126),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2323 109),Z6854,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3432,(R Z7438 u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,Z7625,(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z5229,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1860,Z6080,Z1860,Z1860⟩,⟨(R u49 Z2590 49),(R Z7068 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4219,Z7780,(R Z352 u103 103)⟩,⟨Z1318,(R (R Z5486 u103 103) u126 126),Z1318,Z1318⟩,⟨Z2067,Z6516,Z2067,Z2067⟩,⟨(R u64 Z2851 64),(R Z7188 u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z544,(R Z4919 u126 126),Z544,Z544⟩,⟨(R u93 Z1485 93),(R Z5655 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2235,Z6766,Z2235,Z2235⟩,⟨(R u60 Z3072 60),Z7345,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z682,(R Z5065 u103 103),Z682,Z682⟩,⟨Z1735,(R Z5785 u127 127),Z1735,Z1735⟩,⟨(R u109 Z2360 109),Z6874,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3489,(R Z7457 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3793,Z7709,(R u8 Z159 8)⟩,⟨(R u93 Z1076 93),Z5261,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,Z6214,Z1937,Z1937⟩,⟨(R u84 Z2661 84),Z7087,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R (R u8 Z379 8) u24 24),(R Z4523 u103 103),Z7805,(R (R u8 Z379 8) u24 24)⟩,⟨Z1358,(R Z5531 u127 127),Z1358,Z1358⟩,⟨Z2150,Z6582,Z2150,Z2150⟩,⟨Z2916,Z7241,Z2916,Z2916⟩⟩,⟨⟨Z564,Z4974,Z564,Z564⟩,⟨(R u29 Z1502 29),(R Z5697 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2257,(R Z6788 u80 80),Z2257,Z2257⟩,⟨(R u64 Z3273 64),Z7371,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z746,Z5117,Z746,Z746⟩,⟨Z1787,(R (R Z5831 u103 103) u127 127),Z1787,Z1787⟩,⟨Z2466,(R Z6939 u80 80),Z2466,Z2466⟩,⟨Z3543,(R Z7481 u80 80),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,Z7491,(R u1 Z9 1)⟩,⟨Z768,(R Z5126 u127 127),Z768,Z768⟩,⟨(R Z1813 u103 103),(R Z5848 u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6948,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u84 Z181 84),Z3823,Z7715,(R u84 Z181 84)⟩,⟨Z1113,Z5268,Z1113,Z1113⟩,⟨Z1948,Z6244,Z1948,Z1948⟩,⟨(R u49 Z2682 49),Z7093,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4539,Z7815,(R u65 Z441 65)⟩,⟨Z1368,(R Z5540 u126 126),Z1368,Z1368⟩,⟨Z2158,Z6632,Z2158,Z2158⟩,⟨Z2946,Z7249,Z2946,Z2946⟩⟩,⟨⟨Z569,Z4981,Z569,Z569⟩,⟨(R u29 Z1507 29),(R (R Z5707 u126 126) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2272,Z6798,Z2272,Z2272⟩,⟨(R u64 Z3279 64),Z7379,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,Z7531,(R u1 Z36 1)⟩,⟨(R u8 Z794 8),Z5158,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1830,Z5960,Z1830,Z1830⟩,⟨Z2522,Z7006,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z263 8),Z4051,Z7739,(R u8 Z263 8)⟩,⟨(R u88 Z1177 88),(R Z5301 u126 126),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1975,(R Z6328 u80 80),Z1975,Z1975⟩,⟨(R Z2782 u126 126),Z7143,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z492,(R Z4619 u127 127),Z492,Z492⟩,⟨Z1413,(R Z5579 u126 126),Z1413,Z1413⟩,⟨Z2184,Z6703,Z2184,Z2184⟩,⟨Z3018,Z7281,Z3018,Z3018⟩⟩,⟨⟨Z585,(R Z5013 u103 103),Z585,Z585⟩,⟨(R u29 Z1565 29),(R Z5737 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2312 45),Z6841,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3359,(R Z7409 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,Z7559,(R u65 Z69 65)⟩,⟨Z934,(R (R Z5192 u126 126) u127 127),Z934,Z934⟩,⟨Z1849,Z6010,Z1849,Z1849⟩,⟨(R u113 Z2555 113),(R Z7038 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4155,Z7761,(R u8 Z308 8)⟩,⟨(R u29 Z1255 29),Z5464,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2034 8),Z6424,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R Z2836 u103 103),Z7165,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z516,(R Z4718 u127 127),Z516,Z516⟩,⟨Z1451,Z5618,Z1451,Z1451⟩,⟨Z2219,(R Z6749 u80 80),Z2219,Z2219⟩,⟨(R u60 Z3061 60),Z7310,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z615,(R Z5046 u127 127),Z615,Z615⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5767 u103 103) u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2329,Z6860,Z2329,Z2329⟩,⟨Z3454,(R Z7444 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3726,Z7691,(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z5236,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1867,(R Z6110 u80 80),Z1867,Z1867⟩,⟨(R u113 Z2605 113),(R Z7074 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4251 u127 127),Z7788,(R u8 Z360 8)⟩,⟨Z1330,Z5499,Z1330,Z1330⟩,⟨(R (R Z2081 u72 72) u103 103),Z6536,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2869,(R Z7195 u80 80),Z2869,Z2869⟩⟩,⟨⟨Z550,Z4927,Z550,Z550⟩,⟨(R u93 Z1490 93),Z5666,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2240,Z6774,Z2240,Z2240⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7353,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z696,(R Z5072 u127 127),Z696,Z696⟩,⟨Z1751,(R Z5800 u126 126),Z1751,Z1751⟩,⟨(R u45 Z2394 45),(R Z6886 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3500,(R Z7464 u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,Z7495,(R u65 Z20 65)⟩,⟨(R Z774 u80 80),(R Z5140 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1818,(R Z5856 u127 127),Z1818,Z1818⟩,⟨(R u49 Z2494 49),Z6984,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3854,Z7721,(R Z189 u72 72)⟩,⟨(R u88 Z1124 88),(R Z5276 u127 127),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1954,Z6272,Z1954,Z1954⟩,⟨Z2731,Z7123,Z2731,Z2731⟩⟩,⟨⟨Z459,(R Z4550 u127 127),Z7821,Z459⟩,⟨Z1383,Z5547,Z1383,Z1383⟩,⟨Z2166,Z6654,Z2166,Z2166⟩,⟨(R u60 Z2962 60),Z7257,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z573,Z4996,Z573,Z573⟩,⟨(R u93 Z1527 93),(R Z5723 u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2279,Z6813,Z2279,Z2279⟩,⟨Z3318,Z7386,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3652,Z7539,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5168 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1834,(R Z5970 u80 80),Z1834,Z1834⟩,⟨(R u49 Z2526 49),Z7016,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z282,Z4083,Z7744,Z282⟩,⟨(R u88 Z1184 88),(R Z5306 u127 127),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1987,(R Z6341 u80 80),Z1987,Z1987⟩,⟨(R Z2786 u126 126),Z7149,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z500,(R (R Z4647 u103 103) u127 127),Z500,Z500⟩,⟨(R u60 Z1423 60),(R (R Z5586 u126 126) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2198,Z6723,Z2198,Z2198⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7294 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z593,(R Z5019 u126 126),Z593,Z593⟩,⟨(R u29 Z1569 29),(R Z5745 u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2316 109),Z6845,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3394,(R Z7416 u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3688,Z7606,(R u1 Z89 1)⟩,⟨(R u84 Z967 84),(R Z5214 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1853,Z6024,Z1853,Z1853⟩,⟨Z2575,(R Z7053 u80 80),Z2575,Z2575⟩⟩,⟨⟨Z340,Z4175,Z7772,Z340⟩,⟨(R u93 Z1286 93),(R Z5472 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2043 8),Z6444,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2840,(R Z7173 u80 80),Z2840,Z2840⟩⟩,⟨⟨Z531,(R (R Z4731 u126 126) u127 127),Z531,Z531⟩,⟨(R u29 Z1468 29),(R Z5636 u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2224,Z6757,Z2224,Z2224⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7314,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5052 u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5774,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2336 45),Z6865,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3460,(R Z7448 u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,Z7698,(R u65 Z127 65)⟩,⟨(R u84 Z1031 84),Z5252,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1871,Z6150,Z1871,Z1871⟩,⟨(R u113 Z2616 113),(R Z7078 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z368 8),Z4431,Z7797,(R u8 Z368 8)⟩,⟨Z1348,(R Z5505 u127 127),Z1348,Z1348⟩,⟨(R u109 Z2110 109),Z6548,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u88 Z2876 88),(R Z7200 u80 80),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z556,Z4933,Z556,Z556⟩,⟨(R u93 Z1494 93),(R Z5678 u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2245 60),(R Z6779 u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z7357,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨Z717,Z5098,Z717,Z717⟩,⟨Z1761,(R (R Z5816 u126 126) u127 127),Z1761,Z1761⟩,⟨(R u45 Z2398 45),Z6897,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3527,(R Z7469 u80 80),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,Z7515,(R u65 Z25 65)⟩,⟨(R u8 Z782 8),(R Z5146 u126 126),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1822,(R Z5864 u126 126),Z1822,Z1822⟩,⟨(R u113 Z2507 113),Z6989,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,Z7728,(R u65 Z227 65)⟩,⟨(R u88 Z1137 88),(R Z5286 u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1963,(R Z6298 u80 80),Z1963,Z1963⟩,⟨Z2749,Z7128,Z2749,Z2749⟩⟩,⟨⟨Z478,(R Z4559 u103 103),Z7834,Z478⟩,⟨Z1402,(R Z5561 u103 103),Z1402,Z1402⟩,⟨Z2175,Z6668,Z2175,Z2175⟩,⟨(R (R Z2994 u124 124) u126 126),Z7263,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z577,Z5003,Z577,Z577⟩,⟨(R u93 Z1532 93),(R Z5727 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2290,Z6832,Z2290,Z2290⟩,⟨Z3333,(R Z7398 u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3660,Z7543,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5177 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1838,Z5988,Z1838,Z1838⟩,⟨(R u49 Z2531 49),Z7020,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z293,Z4099,Z7749,Z293⟩,⟨(R u88 (R u84 Z1232 84) 88),Z5426,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1998,Z6360,Z1998,Z1998⟩,⟨Z2796,Z7154,Z2796,Z2796⟩⟩,⟨⟨Z504,(R Z4671 u127 127),Z504,Z504⟩,⟨(R u60 Z1432 60),Z5601,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2210,(R Z6733 u80 80),Z2210,Z2210⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7299 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z600,(R Z5028 u127 127),Z600,Z600⟩,⟨(R u93 Z1590 93),(R (R Z5752 u126 126) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2320 109),Z6850,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3417,(R Z7435 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3710,Z7615,(R u1 Z99 1)⟩,⟨(R u84 Z1017 84),Z5224,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1857,Z6052,Z1857,Z1857⟩,⟨(R u49 Z2587 49),Z7061,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4207,Z7777,(R (R Z349 u72 72) u103 103)⟩,⟨Z1307,(R Z5479 u126 126),Z1307,Z1307⟩,⟨(R u8 Z2049 8),Z6508,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u64 Z2845 64),Z7182,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z541,Z4911,Z541,Z541⟩,⟨(R u29 Z1476 29),(R Z5649 u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2231,Z6761,Z2231,Z2231⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7326,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5060,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5781 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2356 109),Z6870,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3465,(R Z7454 u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z139,Z3763,Z7706,Z139⟩,⟨(R u84 Z1035 84),Z5258,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1920 u103 103),Z6192,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 Z2645 60),Z7084,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R Z4511 u127 127),Z7801,(R (R u8 Z376 8) u24 24)⟩,⟨Z1355,Z5521,Z1355,Z1355⟩,⟨Z2133,Z6564,Z2133,Z2133⟩,⟨(R Z2887 u128 128),Z7238,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z561,(R Z4964 u126 126),Z561,Z561⟩,⟨(R u93 Z1499 93),(R Z5691 u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2251,(R Z6785 u80 80),Z2251,Z2251⟩,⟨(R u64 (R u60 Z3270 60) 64),Z7363,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨(R Z721 u80 80),Z5111,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1770,(R (R Z5826 u103 103) u126 126),Z1770,Z1770⟩,⟨Z2435,(R Z6935 u80 80),Z2435,Z2435⟩,⟨Z3536,(R Z7474 u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3639,Z7519,(R u65 Z29 65)⟩,⟨(R u8 Z788 8),Z5153,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1826,Z5935,Z1826,Z1826⟩,⟨(R u113 Z2513 113),Z6995,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z3883,Z7735,Z244⟩,⟨Z1165,(R (R Z5291 u103 103) u127 127),Z1165,Z1165⟩,⟨Z1971,(R Z6310 u80 80),Z1971,Z1971⟩,⟨Z2757,Z7133,Z2757,Z2757⟩⟩,⟨⟨Z485,(R Z4591 u103 103),Z7843,Z485⟩,⟨Z1409,Z5573,Z1409,Z1409⟩,⟨Z2179,Z6682,Z2179,Z2179⟩,⟨Z2999,Z7269,Z2999,Z2999⟩⟩,⟨⟨Z581,Z5007,Z581,Z581⟩,⟨(R u29 Z1555 29),Z5732,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2299 45),Z6836,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3351,(R Z7403 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,Z7550,(R u65 Z65 65)⟩,⟨(R u84 Z920 84),(R Z5185 u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1845,Z6002,Z1845,Z1845⟩,⟨(R u113 Z2551 113),Z7025,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4123,Z7754,(R Z297 u72 72)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R Z5452 u126 126),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2002,Z6392,Z2002,Z2002⟩,⟨Z2805,Z7159,Z2805,Z2805⟩⟩,⟨⟨Z509,(R Z4707 u127 127),Z509,Z509⟩,⟨(R u84 Z1444 84),Z5610,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2214,Z6744,Z2214,Z2214⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7303 u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z607,(R (R Z5035 u103 103) u127 127),Z607,Z607⟩,⟨Z1606,(R Z5760 u127 127),Z1606,Z1606⟩,⟨(R u109 Z2324 109),Z6856,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3433,(R Z7439 u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,Z7630,(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z5230,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1861,Z6082,Z1861,Z1861⟩,⟨(R u49 Z2591 49),(R Z7069 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4223 u103 103),Z7782,(R u8 Z354 8)⟩,⟨Z1321,(R (R Z5487 u103 103) u127 127),Z1321,Z1321⟩,⟨Z2068,Z6520,Z2068,Z2068⟩,⟨Z2852,(R Z7191 u80 80),Z2852,Z2852⟩⟩,⟨⟨Z545,(R Z4920 u127 127),Z545,Z545⟩,⟨(R u93 Z1486 93),Z5656,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2236,Z6768,Z2236,Z2236⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7346,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z692,Z5066,Z692,Z692⟩,⟨Z1736,(R (R Z5788 u126 126) u127 127),Z1736,Z1736⟩,⟨(R u109 Z2362 109),Z6875,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3491,(R Z7458 u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3794,Z7710,(R Z165 u20 20)⟩,⟨Z1091,Z5263,Z1091,Z1091⟩,⟨Z1943,Z6224,Z1943,Z1943⟩,⟨(R u84 Z2667 84),Z7088,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z406,Z4527,Z7806,Z406⟩,⟨Z1359,(R Z5534 u103 103),Z1359,Z1359⟩,⟨Z2151,Z6596,Z2151,Z2151⟩,⟨(R u113 Z2921 113),Z7242,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,(R Z4977 u126 126),Z565,Z565⟩,⟨(R u29 Z1503 29),Z5698,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u60 Z2258 60),(R Z6789 u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z7372,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z747,Z5118,Z747,Z747⟩,⟨Z1788,(R (R Z5833 u103 103) u126 126),Z1788,Z1788⟩,⟨Z2472,(R Z6940 u80 80),Z2472,Z2472⟩,⟨Z3563,(R Z7483 u80 80),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3591,Z7492,(R u1 Z12 1)⟩,⟨(R Z771 u80 80),Z5132,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1814 u103 103),(R Z5849 u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6951,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z182,Z3830,Z7716,Z182⟩,⟨Z1114,(R Z5269 u103 103),Z1114,Z1114⟩,⟨Z1950,Z6252,Z1950,Z1950⟩,⟨(R u113 Z2708 113),Z7119,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4546 u126 126),Z7818,(R u65 Z446 65)⟩,⟨Z1369,(R Z5541 u127 127),Z1369,Z1369⟩,⟨Z2159,Z6634,Z2159,Z2159⟩,⟨Z2956,Z7250,Z2956,Z2956⟩⟩,⟨⟨Z570,(R Z4983 u103 103),Z570,Z570⟩,⟨(R u29 Z1508 29),(R Z5715 u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2273,Z6801,Z2273,Z2273⟩,⟨(R u64 (R u60 Z3281 60) 64),Z7381,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,Z7532,(R u1 Z37 1)⟩,⟨(R u8 Z795 8),Z5159,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1831,Z5964,Z1831,Z1831⟩,⟨(R u49 Z2523 49),Z7007,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z267,Z4055,Z7741,Z267⟩,⟨(R u88 Z1180 88),(R Z5302 u127 127),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1976,(R Z6330 u80 80),Z1976,Z1976⟩,⟨Z2783,Z7146,Z2783,Z2783⟩⟩,⟨⟨Z496,(R Z4627 u103 103),Z496,Z496⟩,⟨Z1414,(R Z5580 u127 127),Z1414,Z1414⟩,⟨Z2185,Z6704,Z2185,Z2185⟩,⟨Z3045,Z7285,Z3045,Z3045⟩⟩,⟨⟨Z588,Z5014,Z588,Z588⟩,⟨(R u29 Z1566 29),(R Z5741 u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2313 109),Z6842,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,(R Z7412 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,Z7581,(R u65 Z70 65)⟩,⟨Z936,Z5211,Z936,Z936⟩,⟨Z1850,Z6012,Z1850,Z1850⟩,⟨(R u113 Z2556 113),Z7039,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4159 u103 103),Z7769,(R u8 Z309 8)⟩,⟨(R u29 Z1261 29),(R Z5465 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2036,Z6428,Z2036,Z2036⟩,⟨(R (R Z2837 u103 103) u127 127),Z7167,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z518,(R Z4719 u127 127),Z518,Z518⟩,⟨(R u84 Z1453 84),Z5621,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2220,Z6753,Z2220,Z2220⟩,⟨(R u60 Z3062 60),Z7311,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z616 u80 80),Z5047,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5770,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2331 45),Z6861,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3455,(R Z7445 u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,Z7694,(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z5240,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1868,Z6128,Z1868,Z1868⟩,⟨(R u113 Z2612 113),(R Z7075 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z362 8),(R Z4363 u126 126),Z7789,(R u8 Z362 8)⟩,⟨Z1336,(R Z5501 u126 126),Z1336,Z1336⟩,⟨(R Z2082 u72 72),Z6542,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u88 Z2870 88),(R Z7196 u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z551,Z4928,Z551,Z551⟩,⟨(R u93 Z1491 93),Z5668,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2241,Z6775,Z2241,Z2241⟩,⟨(R u64 Z3169 64),Z7354,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z714,Z5092,Z714,Z714⟩,⟨Z1755,(R Z5805 u126 126),Z1755,Z1755⟩,⟨(R u45 Z2395 45),Z6887,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3503,(R Z7465 u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7512,(R u65 Z21 65)⟩,⟨Z776,Z5141,Z776,Z776⟩,⟨Z1819,(R Z5858 u126 126),Z1819,Z1819⟩,⟨(R u49 Z2497 49),Z6985,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3861,Z7723,(R u1 Z195 1)⟩,⟨(R u88 Z1133 88),Z5280,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1957,Z6274,Z1957,Z1957⟩,⟨Z2734,Z7124,Z2734,Z2734⟩⟩,⟨⟨Z471,(R Z4551 u127 127),Z7823,Z471⟩,⟨Z1389,(R Z5549 u126 126),Z1389,Z1389⟩,⟨Z2170,Z6656,Z2170,Z2170⟩,⟨Z2965,Z7258,Z2965,Z2965⟩⟩,⟨⟨Z574,Z4997,Z574,Z574⟩,⟨(R u93 Z1528 93),(R Z5724 u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2281,Z6829,Z2281,Z2281⟩,⟨Z3319,Z7390,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3653,Z7540,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5171 u103 103) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1835,(R Z5972 u80 80),Z1835,Z1835⟩,⟨(R u49 Z2528 49),Z7017,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z290,Z4087,Z7745,Z290⟩,⟨Z1200,(R Z5308 u126 126),Z1200,Z1200⟩,⟨Z1989,(R Z6342 u80 80),Z1989,Z1989⟩,⟨Z2787,Z7150,Z2787,Z2787⟩⟩,⟨⟨Z501,Z4651,Z501,Z501⟩,⟨Z1425,Z5587,Z1425,Z1425⟩,⟨Z2199,Z6726,Z2199,Z2199⟩,⟨(R Z3049 u124 124),(R Z7296 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z594,(R Z5020 u127 127),Z594,Z594⟩,⟨(R u93 Z1580 93),(R Z5746 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2317 109),Z6846,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3395,(R Z7417 u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3691,Z7607,(R u1 Z90 1)⟩,⟨(R u84 Z970 84),Z5217,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1854,Z6030,Z1854,Z1854⟩,⟨(R u49 Z2576 49),Z7054,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z343,(R Z4183 u126 126),Z7773,Z343⟩,⟨(R u93 Z1287 93),(R Z5473 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2045 8),Z6496,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2841,Z7177,Z2841,Z2841⟩⟩,⟨⟨Z534,(R (R Z4732 u126 126) u127 127),Z534,Z534⟩,⟨(R u29 Z1469 29),(R Z5637 u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2225,Z6758,Z2225,Z2225⟩,⟨(R u60 Z3066 60),Z7318,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5053 u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5777 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2337 45),Z6866,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3462,(R Z7449 u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,Z7699,(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z5254,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u45 Z1873 45),Z6153,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2617 113),(R Z7079 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z371 8),(R Z4467 u127 127),Z7798,(R u8 Z371 8)⟩,⟨Z1349,(R (R Z5508 u126 126) u127 127),Z1349,Z1349⟩,⟨(R u109 Z2115 109),Z6550,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u88 Z2879 88),Z7204,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z557,(R Z4935 u126 126),Z557,Z557⟩,⟨(R u93 Z1495 93),(R Z5681 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2246,(R Z6782 u80 80),Z2246,Z2246⟩,⟨(R u64 Z3266 64),Z7359,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z718 u80 80),(R Z5100 u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1762,(R Z5819 u103 103),Z1762,Z1762⟩,⟨(R u109 Z2409 109),Z6912,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3528,(R Z7470 u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,Z7516,(R u65 Z26 65)⟩,⟨Z783,(R Z5147 u127 127),Z783,Z783⟩,⟨Z1823,(R Z5865 u127 127),Z1823,Z1823⟩,⟨(R u113 Z2508 113),Z6990,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,Z7730,(R u65 Z232 65)⟩,⟨Z1140,(R Z5287 u103 103),Z1140,Z1140⟩,⟨Z1967,(R Z6305 u80 80),Z1967,Z1967⟩,⟨Z2750,Z7130,Z2750,Z2750⟩⟩,⟨⟨Z480,Z4563,Z7835,Z480⟩,⟨Z1406,(R Z5562 u103 103),Z1406,Z1406⟩,⟨Z2176,Z6674,Z2176,Z2176⟩,⟨(R (R Z2995 u124 124) u126 126),Z7265,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z578,(R Z5004 u103 103),Z578,Z578⟩,⟨(R u93 Z1534 93),(R Z5728 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2292 u124 124),Z6833,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3335,(R Z7400 u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,Z7544,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5181 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1839,Z5990,Z1839,Z1839⟩,⟨(R u49 Z2532 49),Z7022,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z294 u72 72),Z4102,Z7750,(R Z294 u72 72)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z5434,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1999,Z6370,Z1999,Z1999⟩,⟨Z2797,Z7155,Z2797,Z2797⟩⟩,⟨⟨Z506,(R Z4687 u126 126),Z506,Z506⟩,⟨Z1440,Z5603,Z1440,Z1440⟩,⟨Z2211,Z6734,Z2211,Z2211⟩,⟨(R u60 Z3054 60),(R Z7300 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z601,(R Z5031 u103 103),Z601,Z601⟩,⟨(R u93 Z1591 93),(R Z5753 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2321 109),Z6851,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3422,(R Z7436 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3712,Z7616,(R u1 Z100 1)⟩,⟨(R u84 Z1019 84),Z5225,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1858,Z6060,Z1858,Z1858⟩,⟨(R u49 Z2588 49),Z7065,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4211,Z7778,(R (R Z350 u72 72) u103 103)⟩,⟨Z1309,(R Z5480 u127 127),Z1309,Z1309⟩,⟨(R u8 Z2050 8),Z6512,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2846,Z7183,Z2846,Z2846⟩⟩,⟨⟨Z542,Z4916,Z542,Z542⟩,⟨(R u29 Z1483 29),(R (R Z5652 u126 126) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2232,Z6762,Z2232,Z2232⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7343,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5062,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1712,(R Z5782 u127 127),Z1712,Z1712⟩,⟨(R u109 Z2357 109),Z6871,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3467,(R Z7455 u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z7707,Z141⟩,⟨(R u84 Z1039 84),Z5259,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1924,Z6200,Z1924,Z1924⟩,⟨(R Z2651 u20 20),Z7085,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R u8 Z377 8) u24 24),Z4515,Z7803,(R (R u8 Z377 8) u24 24)⟩,⟨Z1356,Z5527,Z1356,Z1356⟩,⟨Z2136,Z6576,Z2136,Z2136⟩,⟨Z2893,Z7239,Z2893,Z2893⟩⟩,⟨⟨Z562,(R Z4965 u127 127),Z562,Z562⟩,⟨Z1500,Z5694,Z1500,Z1500⟩,⟨(R u60 Z2252 60),(R Z6786 u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z7364,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨Z724,(R Z5114 u127 127),Z724,Z724⟩,⟨Z1773,(R (R Z5827 u103 103) u127 127),Z1773,Z1773⟩,⟨Z2453,(R Z6937 u80 80),Z2453,Z2453⟩,⟨Z3540,(R Z7476 u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3641,Z7520,(R u65 Z31 65)⟩,⟨Z789,(R Z5155 u126 126),Z789,Z789⟩,⟨Z1827,Z5954,Z1827,Z1827⟩,⟨(R u113 Z2514 113),Z7002,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3884,Z7736,Z247⟩,⟨Z1167,(R Z5296 u126 126),Z1167,Z1167⟩,⟨Z1972,(R Z6314 u80 80),Z1972,Z1972⟩,⟨Z2763,Z7137,Z2763,Z2763⟩⟩,⟨⟨Z486,Z4595,Z7844,Z486⟩,⟨Z1410,(R Z5575 u126 126),Z1410,Z1410⟩,⟨Z2180,Z6683,Z2180,Z2180⟩,⟨(R u60 Z3005 60),Z7272,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z582,Z5008,Z582,Z582⟩,⟨(R u29 Z1556 29),Z5733,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2302 45),Z6837,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3352,(R Z7404 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,Z7552,(R u65 Z66 65)⟩,⟨(R u84 Z923 84),(R Z5186 u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1846,Z6004,Z1846,Z1846⟩,⟨(R u113 Z2552 113),Z7027,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4131,Z7756,(R Z299 u72 72)⟩,⟨(R u88 Z1242 88),Z5459,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2030,Z6408,Z2030,Z2030⟩,⟨Z2807,Z7160,Z2807,Z2807⟩⟩,⟨⟨Z510,(R Z4714 u126 126),Z510,Z510⟩,⟨Z1445,Z5613,Z1445,Z1445⟩,⟨Z2215,Z6745,Z2215,Z2215⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7305 u80 80),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z611,Z5037,Z611,Z611⟩,⟨(R u64 Z1625 64),(R Z5762 u103 103),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u109 Z2325 109),Z6857,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3434,(R Z7440 u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,Z7688,(R u1 Z104 1)⟩,⟨(R u84 Z1024 84),Z5231,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1862,Z6084,Z1862,Z1862⟩,⟨(R u113 Z2602 113),(R Z7071 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z355 8),Z4231,Z7784,(R u8 Z355 8)⟩,⟨Z1322,Z5490,Z1322,Z1322⟩,⟨Z2070,Z6524,Z2070,Z2070⟩,⟨(R u64 Z2857 64),(R Z7192 u80 80),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z546,Z4922,Z546,Z546⟩,⟨(R u93 Z1487 93),Z5657,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2237,Z6770,Z2237,Z2237⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7347,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z693,Z5068,Z693,Z693⟩,⟨Z1737,(R Z5791 u103 103),Z1737,Z1737⟩,⟨(R u109 Z2364 109),Z6876,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3493,(R Z7459 u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3799,Z7712,(R u84 Z175 84)⟩,⟨Z1095,Z5264,Z1095,Z1095⟩,⟨Z1945,Z6228,Z1945,Z1945⟩,⟨(R u84 Z2670 84),Z7089,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u1 Z408 1),Z4531,Z7809,(R u1 Z408 1)⟩,⟨Z1360,Z5535,Z1360,Z1360⟩,⟨Z2154,Z6608,Z2154,Z2154⟩,⟨(R u113 Z2927 113),Z7243,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z566,(R Z4978 u127 127),Z566,Z566⟩,⟨(R u29 Z1504 29),(R Z5701 u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u60 Z2262 60),(R Z6790 u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7375,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z748,(R Z5119 u103 103),Z748,Z748⟩,⟨Z1789,(R (R Z5834 u103 103) u127 127),Z1789,Z1789⟩,⟨(R Z2482 u128 128),(R Z6941 u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3566,(R Z7484 u80 80),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3594,Z7493,(R u1 Z18 1)⟩,⟨(R Z772 u80 80),(R Z5137 u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1815,(R (R Z5852 u126 126) u127 127),Z1815,Z1815⟩,⟨(R (R Z2487 u80 80) u128 128),Z6953,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R u84 Z183 84),Z3832,Z7719,(R u84 Z183 84)⟩,⟨(R Z1116 u24 24),Z5273,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1951,Z6256,Z1951,Z1951⟩,⟨(R u113 Z2720 113),Z7121,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4547 u126 126),Z7819,(R u65 Z447 65)⟩,⟨Z1377,Z5542,Z1377,Z1377⟩,⟨Z2164,Z6636,Z2164,Z2164⟩,⟨(R u60 Z2958 60),Z7251,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z571,Z4986,Z571,Z571⟩,⟨(R u29 Z1509 29),(R Z5716 u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2275,Z6804,Z2275,Z2275⟩,⟨(R u64 (R u60 Z3282 60) 64),Z7383,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,Z7533,(R u1 Z38 1)⟩,⟨(R u8 Z797 8),Z5161,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1832,Z5966,Z1832,Z1832⟩,⟨(R u49 Z2524 49),Z7013,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z272,Z4078,Z7742,Z272⟩,⟨(R u88 Z1181 88),Z5303,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1983,(R Z6334 u80 80),Z1983,Z1983⟩,⟨(R Z2784 u126 126),Z7147,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z497,(R Z4635 u103 103),Z497,Z497⟩,⟨(R u60 Z1417 60),(R Z5582 u126 126),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2189,(R Z6716 u80 80),Z2189,Z2189⟩,⟨(R (R Z3046 u124 124) u127 127),Z7290,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z590,Z5016,Z590,Z590⟩,⟨(R u29 Z1567 29),(R Z5742 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2314 109),Z6843,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3392,(R Z7414 u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,Z7597,(R u65 Z71 65)⟩,⟨(R Z959 u20 20),Z5212,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1851,Z6020,Z1851,Z1851⟩,⟨(R u113 Z2557 113),Z7042,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z310 8),Z4163,Z7770,(R u8 Z310 8)⟩,⟨(R u29 Z1267 29),Z5469,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u8 Z2037 8),Z6430,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7168,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z519,(R Z4720 u127 127),Z519,Z519⟩,⟨(R u84 Z1456 84),(R Z5623 u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2222,Z6754,Z2222,Z2222⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7312,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R Z617 u80 80),(R Z5049 u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5772 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2334 45),Z6863,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3456,(R Z7446 u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,Z7695,(R u65 Z125 65)⟩,⟨(R u84 Z1029 84),(R Z5245 u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1869,Z6140,Z1869,Z1869⟩,⟨(R u113 Z2613 113),(R Z7076 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z364 8),Z4379,Z7792,(R u8 Z364 8)⟩,⟨Z1345,(R Z5502 u127 127),Z1345,Z1345⟩,⟨(R u45 Z2084 45),Z6544,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2872,(R Z7197 u80 80),Z2872,Z2872⟩⟩,⟨⟨Z554,(R Z4929 u103 103),Z554,Z554⟩,⟨(R u93 Z1492 93),(R Z5670 u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2242,Z6776,Z2242,Z2242⟩,⟨Z3183,Z7355,Z3183,Z3183⟩⟩,⟨⟨Z715,Z5093,Z715,Z715⟩,⟨Z1759,(R Z5812 u126 126),Z1759,Z1759⟩,⟨(R u45 Z2396 45),Z6890,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3505,(R Z7466 u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z7513,(R u65 Z22 65)⟩,⟨Z778,Z5143,Z778,Z778⟩,⟨Z1820,(R Z5859 u127 127),Z1820,Z1820⟩,⟨(R u49 Z2505 49),Z6986,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,Z7725,(R u65 Z221 65)⟩,⟨(R u88 Z1134 88),Z5281,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1961,Z6284,Z1961,Z1961⟩,⟨Z2744,Z7125,Z2744,Z2744⟩⟩,⟨⟨Z472,(R Z4552 u127 127),Z7825,Z472⟩,⟨Z1395,(R Z5550 u127 127),Z1395,Z1395⟩,⟨Z2171,Z6660,Z2171,Z2171⟩,⟨Z2982,Z7259,Z2982,Z2982⟩⟩,⟨⟨Z575,Z4998,Z575,Z575⟩,⟨(R u93 Z1529 93),(R Z5725 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2283,Z6830,Z2283,Z2283⟩,⟨Z3320,Z7393,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,Z7541,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5174,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1836,Z5976,Z1836,Z1836⟩,⟨(R u49 Z2529 49),Z7018,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z291,(R Z4091 u103 103),Z7746,Z291⟩,⟨(R u88 (R u84 Z1228 84) 88),(R Z5309 u127 127),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1994,(R Z6343 u80 80),Z1994,Z1994⟩,⟨Z2791,Z7152,Z2791,Z2791⟩⟩,⟨⟨Z502,Z4659,Z502,Z502⟩,⟨(R u60 Z1426 60),(R Z5596 u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2205,Z6727,Z2205,Z2205⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7297 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z595,Z5024,Z595,Z595⟩,⟨(R u93 Z1581 93),(R Z5748 u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2318 109),Z6848,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3399,(R Z7421 u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,Z7612,(R u1 Z91 1)⟩,⟨Z988,Z5218,Z988,Z988⟩,⟨Z1855,(R Z6042 u80 80),Z1855,Z1855⟩,⟨(R u49 Z2578 49),Z7057,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4187 u127 127),Z7774,(R Z347 u72 72)⟩,⟨(R u93 Z1292 93),Z5474,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2046 8),Z6500,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u64 Z2842 64),Z7179,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z536,Z4904,Z536,Z536⟩,⟨(R u29 Z1470 29),(R Z5641 u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2229,Z6759,Z2229,Z2229⟩,⟨(R u60 Z3067 60),Z7323,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5056 u126 126) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5778 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2338 45),Z6867,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3463,(R Z7451 u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3741,Z7703,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R Z5256 u126 126),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u109 Z1905 109),Z6180,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,(R Z7080 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R (R u8 Z374 8) u24 24),Z4471,Z7799,(R (R u8 Z374 8) u24 24)⟩,⟨Z1353,(R Z5519 u126 126),Z1353,Z1353⟩,⟨(R u109 Z2116 109),Z6552,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u88 Z2882 88),Z7207,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z559,(R Z4936 u127 127),Z559,Z559⟩,⟨(R u93 Z1497 93),(R (R Z5685 u103 103) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u60 Z2248 60),(R Z6783 u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 Z3268 64),Z7360,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z719 u80 80),(R Z5101 u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1763,(R (R Z5821 u103 103) u126 126),Z1763,Z1763⟩,⟨(R u109 Z2412 109),Z6921,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3531,(R Z7471 u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,Z7517,(R u65 Z27 65)⟩,⟨(R u8 Z785 8),Z5148,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1824,(R (R Z5868 u126 126) u127 127),Z1824,Z1824⟩,⟨(R u113 Z2511 113),Z6992,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,Z7733,(R u65 Z233 65)⟩,⟨Z1146,(R Z5288 u103 103),Z1146,Z1146⟩,⟨Z1968,(R Z6307 u80 80),Z1968,Z1968⟩,⟨Z2753,Z7131,Z2753,Z2753⟩⟩,⟨⟨Z482,(R Z4583 u126 126),Z7838,Z482⟩,⟨Z1407,(R (R Z5564 u103 103) u126 126),Z1407,Z1407⟩,⟨Z2177,Z6678,Z2177,Z2177⟩,⟨(R Z2996 u124 124),Z7266,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z579,Z5005,Z579,Z579⟩,⟨Z1553,(R (R Z5730 u103 103) u126 126),Z1553,Z1553⟩,⟨(R u45 Z2297 45),Z6834,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3337,(R Z7401 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,Z7546,(R u65 Z63 65)⟩,⟨(R Z906 u20 20),(R Z5182 u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1840,Z5992,Z1840,Z1840⟩,⟨(R u113 Z2549 113),Z7023,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4115 u126 126),Z7751,(R Z295 u72 72)⟩,⟨(R u88 Z1236 88),Z5439,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2000,Z6372,Z2000,Z2000⟩,⟨Z2802,Z7156,Z2802,Z2802⟩⟩,⟨⟨Z507,(R Z4691 u127 127),Z507,Z507⟩,⟨(R u84 Z1441 84),(R Z5606 u126 126),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2212,Z6742,Z2212,Z2212⟩,⟨(R u60 Z3055 60),(R Z7301 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z605,(R Z5032 u103 103),Z605,Z605⟩,⟨(R u93 Z1593 93),Z5757,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2322 109),Z6853,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3427,(R Z7437 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3715,Z7618,(R u1 Z101 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R Z5227 u103 103),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1859,Z6064,Z1859,Z1859⟩,⟨(R u49 Z2589 49),Z7066,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4215,Z7779,(R (R Z351 u72 72) u103 103)⟩,⟨Z1315,(R Z5484 u103 103),Z1315,Z1315⟩,⟨Z2051,Z6514,Z2051,Z2051⟩,⟨(R u64 Z2848 64),Z7186,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z543,Z4917,Z543,Z543⟩,⟨(R u93 Z1484 93),Z5653,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2233,(R Z6764 u80 80),Z2233,Z2233⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7344,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z671,Z5064,Z671,Z671⟩,⟨Z1723,(R Z5784 u126 126),Z1723,Z1723⟩,⟨(R u109 Z2359 109),Z6872,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3488,(R Z7456 u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3767,Z7708,(R u8 Z146 8)⟩,⟨(R u29 Z1044 29),(R Z5260 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,Z6212,Z1936,Z1936⟩,⟨Z2660,Z7086,Z2660,Z2660⟩⟩,⟨⟨(R (R u8 Z378 8) u24 24),Z4519,Z7804,(R (R u8 Z378 8) u24 24)⟩,⟨Z1357,(R Z5530 u126 126),Z1357,Z1357⟩,⟨Z2145,Z6580,Z2145,Z2145⟩,⟨(R u49 Z2895 49),Z7240,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z563,(R Z4971 u103 103),Z563,Z563⟩,⟨(R u29 Z1501 29),(R Z5696 u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2256 60),(R Z6787 u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 Z3272 64),Z7368,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z745,Z5116,Z745,Z745⟩,⟨Z1774,(R (R Z5830 u103 103) u126 126),Z1774,Z1774⟩,⟨(R u64 Z2455 64),(R Z6938 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3542,(R Z7477 u80 80),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3642,Z7523,(R u65 Z34 65)⟩,⟨(R u8 Z791 8),(R Z5156 u127 127),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1828,Z5956,Z1828,Z1828⟩,⟨(R u113 Z2515 113),Z7003,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3885,Z7737,(R u8 Z261 8)⟩,⟨(R Z1169 u24 24),(R Z5297 u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1973,(R Z6320 u80 80),Z1973,Z1973⟩,⟨Z2772,Z7138,Z2772,Z2772⟩⟩,⟨⟨Z489,Z4607,Z7846,Z489⟩,⟨Z1411,(R Z5576 u127 127),Z1411,Z1411⟩,⟨Z2182,Z6684,Z2182,Z2182⟩,⟨(R u60 Z3006 60),Z7273,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z583,(R Z5010 u126 126),Z583,Z583⟩,⟨(R u29 Z1557 29),Z5734,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2306 45),Z6839,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3355,(R Z7405 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3679,Z7555,(R u65 Z67 65)⟩,⟨(R u84 Z924 84),(R Z5188 u126 126),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1847,Z6006,Z1847,Z1847⟩,⟨(R u113 Z2553 113),Z7028,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z4147,Z7757,Z300⟩,⟨(R u88 (R u84 Z1245 84) 88),(R Z5462 u126 126),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2031,Z6412,Z2031,Z2031⟩,⟨(R (R Z2834 u103 103) u127 127),Z7161,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z511,(R Z4715 u126 126),Z511,Z511⟩,⟨(R u84 Z1447 84),(R Z5615 u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2217,Z6746,Z2217,Z2217⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7307,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R Z612 u80 80),Z5042,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1627 u24 24),(R Z5764 u103 103),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u109 Z2326 109),Z6858,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,(R Z7441 u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,Z7689,(R u65 Z115 65)⟩,⟨(R u84 Z1025 84),(R Z5233 u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1863,Z6092,Z1863,Z1863⟩,⟨(R u113 Z2603 113),(R Z7072 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4239,Z7785,(R u8 Z357 8)⟩,⟨Z1323,(R Z5492 u126 126),Z1323,Z1323⟩,⟨Z2073,Z6528,Z2073,Z2073⟩,⟨(R Z2863 u24 24),(R Z7193 u80 80),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z547,Z4923,Z547,Z547⟩,⟨(R u93 Z1488 93),(R Z5661 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2238,Z6772,Z2238,Z2238⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7349,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z694,Z5069,Z694,Z694⟩,⟨Z1749,(R (R Z5794 u103 103) u126 126),Z1749,Z1749⟩,⟨Z2382,Z6879,Z2382,Z2382⟩,⟨Z3495,(R Z7461 u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z176,Z3800,Z7713,Z176⟩,⟨Z1101,(R Z5266 u126 126),Z1101,Z1101⟩,⟨Z1946,(R Z6234 u80 80),Z1946,Z1946⟩,⟨(R u84 Z2673 84),Z7091,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z434 65),Z4534,Z7810,(R u65 Z434 65)⟩,⟨Z1362,Z5537,Z1362,Z1362⟩,⟨Z2156,Z6610,Z2156,Z2156⟩,⟨(R u113 Z2933 113),Z7245,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z567,Z4979,Z567,Z567⟩,⟨(R u29 Z1505 29),(R Z5703 u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2264,(R Z6791 u80 80),Z2264,Z2264⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7377,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z750,Z5120,Z750,Z750⟩,⟨Z1799,(R (R (R Z5837 u103 103) u126 126) u127 127),Z1799,Z1799⟩,⟨(R Z2483 u80 80),(R Z6943 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3572,(R Z7486 u80 80),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28321 ok28321)
