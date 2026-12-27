import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s37426 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 76974940848136) (lf 57349)) (node (lf 303139) (lf 105558217089088) (lf 135253084520516) (lf 303139)) (node (lf 12953559197) (lf 9371729702649489375262) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 963875879145537600) (lf 1990885) (lf 1990885))) (node (node (lf 9740061028098481635332) (lf 3408215) (lf 9445624753240890982408) (lf 9740061028098481635332)) (node (lf 128105521160357) (lf 17046683715) (lf 8560262136579375169606) (lf 128105521160357)) (node (lf 1630279) (lf 105564391079976) (lf 1630279) (lf 1630279)) (node (lf 15638249700) (lf 917582) (lf 15638249700) (lf 15638249700))) (node (node (lf 46731190542357) (lf 878307490654584856) (lf 8781695092272004923406) (lf 46731190542357)) (node (lf 1482805) (lf 864774696573861912) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 1144008871808450604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 698140415546802196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825410071) (lf 819747502097350696) (lf 7969885235038023893014) (lf 3825410071)) (node (lf 35737953558569) (lf 9371729701549977747484) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441764505) (lf 9298122879135705120814) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304358953151) (lf 16375832692) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1597587) (lf 3375413) (lf 8707529810309797806088) (lf 1597587)) (node (lf 125905424130181) (lf 1335368) (lf 130857453863016) (lf 125905424130181)) (node (lf 8523341879) (lf 7896071241543333707806) (lf 8523341879) (lf 8523341879)) (node (lf 7047258181) (lf 1144019866925006912) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3309923) (lf 81373255860236) (lf 11476770955)) (node (lf 11745452171) (lf 9371648634557661675544) (lf 9003056061838852423768) (lf 11745452171)) (node (lf 57730333745223) (lf 9298122875837170237480) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792478797) (lf 138552827412566) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516339626117) (lf 1143997876692082712) (lf 108861583835156) (lf 99516339626117)) (node (lf 134702591025331) (lf 10201186328) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510330671253) (lf 810743595270570030) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041811574325428) (lf 1130537656821645332) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 119307280507029) (lf 94568939372588) (lf 7969741127546529169444) (lf 119307280507029)) (node (lf 101716973658265) (lf 105563585773596) (lf 101716973658265) (lf 101716973658265)) (node (lf 1827027) (lf 12080185396) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 1153059505665212472) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 8560027915313891016712) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 138551552344140) (lf 8707746009480191049784) (lf 88859811120685952352403462)) (node (lf 4362575929) (lf 116558836432926) (lf 4362575929) (lf 4362575929)) (node (lf 15369543845) (lf 14362001480) (lf 15369543845) (lf 15369543845))) (node (node (lf 10537246853) (lf 3252619) (lf 7969885229540465754124) (lf 10537246853)) (node (lf 1062952877763674276) (lf 6715371531134182948888) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249124504285601153092) (lf 9297942734051098345516) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129856929871) (lf 16845438984) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 47832447049751) (lf 89620667285532) (lf 8560172037099036901396) (lf 47832447049751)) (node (lf 31339772796967) (lf 6420178592157042720796) (lf 31339772796967) (lf 31339772796967)) (node (lf 103366625961301253300994070) (lf 864786791201767470) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1112522164304265398) (lf 1153059504323035172) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 253979) (lf 963865983540813870) (lf 8560262117887677497380) (lf 253979)) (node (lf 417835) (lf 1144000075715428380) (lf 417835) (lf 417835)) (node (lf 1810645) (lf 139650057355316) (lf 1810645) (lf 1810645)) (node (lf 3293449) (lf 972886381565771846) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617434119) (lf 3391821) (lf 7231952413996934955016) (lf 2617434119)) (node (lf 57727112241189) (lf 14362001475) (lf 9445624786226239815748) (lf 57727112241189)) (node (lf 1614019) (lf 9371720700947792756776) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 14362001484) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171597) (lf 3441023) (lf 118756785979406) (lf 1171597)) (node (lf 131403384938639) (lf 7895990173451506008088) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 105564659515436) (lf 16309199059) (lf 16309199059)) (node (lf 70926084202605) (lf 10403020812) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 100615985488007) (lf 89620801454110) (lf 7305658333195195957270) (lf 100615985488007)) (node (lf 135802102669463) (lf 756690506821730332) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 963865983540887598) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224719085) (lf 1153059504457252902) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1302559) (lf 13087703092) (lf 9445804913718660546598) (lf 1302559)) (node (lf 2056363) (lf 92369580261406) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 116560447045686) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 1071984265065775208) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 78074452492296) (lf 1106053)) (node (lf 1351843) (lf 12885426211) (lf 129755660517446) (lf 1351843)) (node (lf 16980091061) (lf 98966650126366) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 963875879145553984) (lf 1990887) (lf 1990887))) (node (node (lf 9740205152083657170950) (lf 3178841) (lf 9445705818034183798792) (lf 9740205152083657170950)) (node (lf 1044936279962468516) (lf 5829873772398985314328) (lf 8707908146763358076998) (lf 1044936279962468516)) (node (lf 98531217785703672605851654) (lf 11274879016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638249640) (lf 17046683726) (lf 15638249640) (lf 15638249640))) (node (node (lf 86321931657363) (lf 83567984533528) (lf 9445795893325266255886) (lf 86321931657363)) (node (lf 64324987412517) (lf 105563317338136) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 9298113870836938735660) (lf 119311307530437) (lf 119311307530437)) (node (lf 13724904574675183108148) (lf 16845537300) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 48932092846103) (lf 107213658587176) (lf 8707836062781040951318) (lf 48932092846103)) (node (lf 35737953542169) (lf 98966515908636) (lf 35737953542169) (lf 35737953542169)) (node (lf 761939) (lf 1144009971320356910) (lf 761939) (lf 761939)) (node (lf 9445881521099197104318) (lf 16846340214) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 6789077433839769534472) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 138551552344136) (lf 130857722298476) (lf 6641602578041397330052)) (node (lf 12953575607) (lf 10603790366) (lf 12953575607) (lf 12953575607)) (node (lf 7852564549) (lf 117653516157000) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624500363) (lf 3260777) (lf 107761535320076) (lf 13624500363)) (node (lf 24741897609229) (lf 6641539518842936737816) (lf 9076870059731589120088) (lf 24741897609229)) (node (lf 48933166948361) (lf 1144006672785473576) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722466349) (lf 17046683760) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6641530511650192507012) (lf 756694358065217564) (lf 130851816718356) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 116558433779736) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 9371756733043346669614) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13798732086116386390102) (lf 10067337238) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 101715094446217) (lf 107213927350316) (lf 108862657576996) (lf 101715094446217)) (node (lf 864792845495992472) (lf 10469572636) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728715) (lf 1135006070465986612) (lf 1728715) (lf 1728715)) (node (lf 3260675) (lf 972885282054144068) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 7969741112153366380552) (lf 11074183301)) (node (lf 127005875314855) (lf 10939662414) (lf 8560181064089500958776) (lf 127005875314855)) (node (lf 141300197744825) (lf 10604118046) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986815079) (lf 138546787516488) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171471) (lf 3187075) (lf 8707836057283482812428) (lf 1171471)) (node (lf 1062952877763625100) (lf 7084324427007554584600) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12249124504285601103884) (lf 7822230229749414133804) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 69826438324303) (lf 891797947497889800) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 87421443301523) (lf 10940022812) (lf 8781541973183208931348) (lf 87421443301523)) (node (lf 30239992635415) (lf 711654508266242076) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 105564793733166) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1024123) (lf 1130504672680280102) (lf 1024123) (lf 1024123))) (node (node (lf 1269907) (lf 1135002771931029550) (lf 108862791794726) (lf 1269907)) (node (lf 1548467) (lf 117658213859356) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 7822284278442500816950) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 1071965570347876379) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134560903) (lf 3539277) (lf 8707691939896383438856) (lf 10134560903)) (node (lf 31338833158153) (lf 917539) (lf 9002983993249698086980) (lf 31338833158153)) (node (lf 1613893) (lf 9371729708147047514152) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 139646433361996) (lf 16577781959) (lf 16577781959))) (node (node (lf 1204243) (lf 10939334723) (lf 134149948997646) (lf 1204243)) (node (lf 1071961176664260750) (lf 9371729699350954491928) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309182611) (lf 963864884029227052) (lf 16309182611) (lf 16309182611)) (node (lf 13577380161132323242088) (lf 1130512367516958732) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 6715326495144419672198) (lf 86866653634590) (lf 127553416003606) (lf 6715326495144419672198)) (node (lf 135802505322647) (lf 774704902915325980) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571222) (lf 1144009971320061998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345131196) (lf 13154607172) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 855771350710796430) (lf 100060390514742) (lf 127555697705016) (lf 855771350710796430)) (node (lf 4362575925) (lf 774706002426953758) (lf 4362575925) (lf 4362575925)) (node (lf 2105567) (lf 12214730806) (lf 2105567) (lf 2105567)) (node (lf 3178785) (lf 1130538761970434152) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 9445372551661757775880) (lf 1597573)) (node (lf 1351717) (lf 1135012670153392192) (lf 140750776959046) (lf 1351717)) (node (lf 9298023808193998979228) (lf 7896026205547059920926) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925315) (lf 7896161332227578953792) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325703) (lf 3391835) (lf 8781713103371979554824) (lf 92919001325703)) (node (lf 1400875) (lf 6641530511643681980440) (lf 9445777909713082318918) (lf 1400875)) (node (lf 126458200121538) (lf 1134999473396219944) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906726091) (lf 14227996756) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670547) (lf 954870333587488792) (lf 8559964871516177481748) (lf 117108525670547)) (node (lf 64324987297813) (lf 10201137176) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 9371909854331165917228) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 891797948303196180) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31337759285257) (lf 1144006675268616232) (lf 9076843001849941131286) (lf 31337759285257)) (node (lf 106115288719541) (lf 819740901605031964) (lf 106115288719541) (lf 106115288719541)) (node (lf 680011) (lf 7084369478396991160372) (lf 680011) (lf 680011)) (node (lf 70927023841345) (lf 1130511270958104632) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2483134469) (lf 3277113) (lf 8707538817509052563464) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 116553870311491) (lf 135255903092846) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 10603823134) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 139646433067080) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932939) (lf 3375473) (lf 130851279847436) (lf 42333143932939)) (node (lf 11068532865973856059404) (lf 711652309242986520) (lf 9445795942803289505896) (lf 11068532865973856059404)) (node (lf 1663051) (lf 6641611587432091074604) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 1269883) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957683957892) (lf 810737553593761820) (lf 7231952420594004721684) (lf 7822230220957683957892)) (node (lf 134702322458773) (lf 9298122867041077215256) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 819750794927980590) (lf 1761367) (lf 1761367)) (node (lf 135805995245751) (lf 1130511268676403222) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 828746454143238280) (lf 1135014320024813612) (lf 130852890460196) (lf 828746454143238280)) (node (lf 516157) (lf 954848888547278876) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 1135006070466002996) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3449251) (lf 1062957272454234180) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3342661) (lf 108860778528776) (lf 1105927)) (node (lf 6715398561535624495238) (lf 1597518) (lf 9445777902016500924472) (lf 6715398561535624495238)) (node (lf 1153027620231151800) (lf 139648580960286) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 1144052852273938504) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961593105863866925062) (lf 3416479) (lf 82472901722126) (lf 9961593105863866925062)) (node (lf 11142112669538808283150) (lf 7822194189957278826520) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12322920480632667160590) (lf 9297969755648862617644) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 140203773452463) (lf 1130531058946473992) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985504407) (lf 1144003926019784732) (lf 9003056024455457079316) (lf 100615985504407)) (node (lf 93696104730989123407855638) (lf 86871887822876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881991) (lf 954858784151896110) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056435) (lf 1130512369261789222) (lf 2056435) (lf 2056435))) (node (node (lf 85837127663780156267462668) (lf 98966985883700) (lf 134151559610406) (lf 85837127663780156267462668)) (node (lf 1564851) (lf 1144000075715706908) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 12214403126) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 1153059506604736582) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 8560172030501967134728) (lf 11208351879)) (node (lf 10920724715757726105608) (lf 138546787516483) (lf 9003056050843736145988) (lf 10920724715757726105608)) (node (lf 97926681115941660810297348) (lf 7822230227550390878248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 963886874261880910) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 734173610880778264) (lf 8781532962685419290638) (lf 12013707411)) (node (lf 3691421747) (lf 7822230218754297856024) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 1144008871808401452) (lf 46734814781461) (lf 46734814781461)) (node (lf 1990771) (lf 10403037198) (lf 1990771) (lf 1990771))) (node (node (lf 7896026205551489900678) (lf 10940039198) (lf 135249997512726) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 7084333436405832597532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 11677581358) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 14496784472) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140077751713934) (lf 107214598438966) (lf 135252279214136) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 9297933719155262193694) (lf 4094074925) (lf 4094074925)) (node (lf 2105561) (lf 139650191573046) (lf 2105561) (lf 2105561)) (node (lf 3195173) (lf 1153059509154873452) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3408175) (lf 81372987424776) (lf 1597575)) (node (lf 99517413531813) (lf 13086851144) (lf 134154915053656) (lf 99517413531813)) (node (lf 4362592287) (lf 864777994706092062) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 117660629778496) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11342651529) (lf 3318163) (lf 9445804897225986129928) (lf 11342651529)) (node (lf 90068884478223274941366282) (lf 702645109988229144) (lf 9076870049835984470086) (lf 90068884478223274941366282)) (node (lf 1035945575395639430) (lf 1134999473396236328) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 139652204838996) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108525703317) (lf 10201096216) (lf 8781388850795878055956) (lf 117108525703317)) (node (lf 93091568007182266614972436) (lf 1134990677303197720) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134704738771141) (lf 138550008840236) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513980596) (lf 1130531059751780372) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5973155865) (lf 864785697394393132) (lf 9445804904922567524374) (lf 5973155865)) (node (lf 106115288719513) (lf 864776895597117468) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810643) (lf 105565196386356) (lf 1810643) (lf 1810643)) (node (lf 141304359002305) (lf 1130531062167699512) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 6125057697579801018376) (lf 4630814725)) (node (lf 56628003282983) (lf 13087146060) (lf 140753998184566) (lf 56628003282983)) (node (lf 17114325167) (lf 10603839518) (lf 17114325167) (lf 17114325167)) (node (lf 15906676933) (lf 138546787237960) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797121270128132100) (lf 3178869) (lf 8560117989505461846028) (lf 9887797121270128132100)) (node (lf 130303739125901) (lf 86871619387416) (lf 9445804952201567518828) (lf 130303739125901)) (node (lf 42336231399437) (lf 7822203208151649861676) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554371817644) (lf 698140414741495816) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 17044108140551) (lf 89620667236380) (lf 8707691946493453205524) (lf 17044108140551)) (node (lf 9002839869819446395028) (lf 138548666662936) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254295) (lf 100067235512366) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805189939383) (lf 11007123492) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 972878684850667656) (lf 864786796906020910) (lf 8560118002699601379364) (lf 972878684850667656)) (node (lf 1007677) (lf 1134992876326453276) (lf 1007677) (lf 1007677)) (node (lf 6241820701) (lf 12080513076) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 1107993270875504708) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 130851011411976) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 14227767363) (lf 8560181070686570725444) (lf 8486322024707295297670)) (node (lf 565315) (lf 774711499716657192) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 963886874261880908) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222791) (lf 3539325) (lf 8560036925811680657422) (lf 11745222791)) (node (lf 11142328850567594819598) (lf 9297933715856727310360) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5839167571) (lf 864785691555921964) (lf 5839167571) (lf 5839167571)) (node (lf 139654017663150) (lf 1130538755527983112) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 118209782161559) (lf 810734798842003486) (lf 9003083046053221351444) (lf 118209782161559)) (node (lf 105015777091735) (lf 756690504405811228) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 1135002771931070510) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852675792889672658419772) (lf 1130533259983028262) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990878240020267148) (lf 963869282075697204) (lf 7969885243834116915238) (lf 990878240020267148)) (node (lf 1466539) (lf 7084306415907579953182) (lf 1466539) (lf 1466539)) (node (lf 1827031) (lf 963870381587415094) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 1130534362850115672) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3424597) (lf 7969885227341442498568) (lf 13356032135)) (node (lf 101716168335497) (lf 16912769148) (lf 9445795923012080205892) (lf 101716168335497)) (node (lf 116561454579844) (lf 100066832859176) (lf 116561454579844) (lf 116561454579844)) (node (lf 108807456308923179341512744) (lf 117655261069390) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161436819) (lf 810737553325326360) (lf 8560262105793049591822) (lf 14161436819)) (node (lf 12282388627) (lf 819738702581776408) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610133) (lf 11543347244) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662547) (lf 891797947900542990) (lf 16443662547) (lf 16443662547))) (node (node (lf 13745439023113) (lf 1144003926154002462) (lf 8781478923887937257494) (lf 13745439023113)) (node (lf 1515577) (lf 7895990175650529263644) (lf 1515577) (lf 1515577)) (node (lf 48933972287513) (lf 116559910174766) (lf 48933972287513) (lf 48933972287513)) (node (lf 115457138711704186634616894) (lf 15838961772) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 4362313753) (lf 1135007172595253302) (lf 127556503011396) (lf 4362313753)) (node (lf 8389107757) (lf 7895990176750040891422) (lf 8389107757) (lf 8389107757)) (node (lf 942183) (lf 1135012667535720512) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 1130538762775740532) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 8707493781512778776584) (lf 90119)) (node (lf 319523) (lf 105558351306816) (lf 140750642741316) (lf 319523)) (node (lf 16980123837) (lf 7084360459103108497438) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 12885524544) (lf 1876163) (lf 1876163))) (node (node (lf 9740205143286557491204) (lf 3424599) (lf 8560262102494514708488) (lf 9740205143286557491204)) (node (lf 128104447385737) (lf 17047249022) (lf 8707836089169320017990) (lf 128104447385737)) (node (lf 47834058006599) (lf 92364211814440) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108541542568) (lf 138546787516494) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 46732801155093) (lf 89620398800920) (lf 9003056021156922195982) (lf 46732801155093)) (node (lf 31339638579237) (lf 7822284261949826400280) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974708232082422267924) (lf 7896161321232462676012) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007157) (lf 747682760227078164) (lf 2007157) (lf 2007157))) (node (node (lf 5972893719) (lf 864783498371137576) (lf 8560181045397803286550) (lf 5972893719)) (node (lf 35737953558553) (lf 7084360458003596869660) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564384921) (lf 9371909855430677545006) (lf 14564384921) (lf 14564384921)) (node (lf 140204310388927) (lf 16375570548) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 8781316786604770230280) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 589891) (lf 134155988795496) (lf 99517413499013)) (node (lf 4228243487) (lf 864777997390446622) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 138551351017536) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3342691) (lf 7969669056758351577100) (lf 13624254603)) (node (lf 15772016811) (lf 6198817661073102192664) (lf 9076843038133824847960) (lf 15772016811)) (node (lf 48933166964745) (lf 9371909852132142661672) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129722662989) (lf 139652339056726) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 117108525670533) (lf 734173611149213724) (lf 118757188632596) (lf 117108525670533)) (node (lf 134702322573477) (lf 1134990677303214104) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470204565) (lf 810743595673223214) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 1153059503249293332) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462601) (lf 94563235029036) (lf 8560036937906308562980) (lf 101715094462601)) (node (lf 106115288604825) (lf 85767007830044) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827019) (lf 954862082686812212) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 891820488761327684) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 91268592222216) (lf 10000375941)) (node (lf 100617059377319) (lf 139648916504652) (lf 9002893914660080746552) (lf 100617059377319)) (node (lf 8657575997) (lf 963857189192777758) (lf 8657575997) (lf 8657575997)) (node (lf 9003074085041038983332) (lf 1135024762163740744) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11610988677) (lf 3277175) (lf 8707754992490189996044) (lf 11610988677)) (node (lf 1062944631225090188) (lf 7084306412609045069848) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249052438445024641036) (lf 810742495758942252) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 69826572574799) (lf 1130504670667014152) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 84022336846697872777953286) (lf 85767142006812) (lf 8781532965983954173972) (lf 84022336846697872777953286)) (node (lf 31339772698647) (lf 7084261378811794538524) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 7822284274044454305838) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144050110474928310) (lf 11141341222) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 221195) (lf 95668451278894) (lf 8707836070477622345764) (lf 221195)) (node (lf 1007659) (lf 954848890426392604) (lf 1007659) (lf 1007659)) (node (lf 2072797) (lf 9372080995515052818484) (lf 2072797) (lf 2072797)) (node (lf 3326217) (lf 1130522267014070342) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3440973) (lf 7305739390291907379208) (lf 4764917767)) (node (lf 31338833174537) (lf 14362894422) (lf 8560262135479863541828) (lf 31338833174537)) (node (lf 1630403) (lf 783718699374067752) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 1144031961552699468) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171593) (lf 3473791) (lf 127552879132686) (lf 1171593)) (node (lf 855780147877691534) (lf 783709905562746904) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916691) (lf 9371810775139363586092) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202601) (lf 16845471756) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 118208171532423) (lf 86866250981406) (lf 101165136543766) (lf 118208171532423)) (node (lf 100617327796375) (lf 92369446043676) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 95665028431918) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719037) (lf 12349300792) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2080563215) (lf 1135006073083625524) (lf 107764488110136) (lf 2080563215)) (node (lf 2056347) (lf 9297915704756752678942) (lf 2056347) (lf 2056347)) (node (lf 17114587295) (lf 963870383332311094) (lf 17114587295) (lf 17114587295)) (node (lf 3473695) (lf 1130534363923857512) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 8559928836122088685576) (lf 1138821)) (node (lf 1368227) (lf 12886237248) (lf 130855172161606) (lf 1368227)) (node (lf 12684992669) (lf 9297969747952281223198) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 105560633098304) (lf 1892547) (lf 1892547))) (node (node (lf 9740205152083657170948) (lf 3211609) (lf 8707908112678497615880) (lf 9740205152083657170948)) (node (lf 1044928033423917192) (lf 6198808653873847435288) (lf 8781695123058330501190) (lf 1044928033423917192)) (node (lf 98531217821732469624815622) (lf 1134999473396187176) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638233256) (lf 1144052852273938510) (lf 15638233256) (lf 15638233256))) (node (node (lf 99516071190675) (lf 89620398850072) (lf 9076870019049658892302) (lf 99516071190675)) (node (lf 31339638464533) (lf 9298023787849274884120) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771155) (lf 963864885774172204) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576213) (lf 1130504671472320532) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1677893641) (lf 92369916100648) (lf 8781623039076013375510) (lf 1677893641)) (node (lf 31339638497305) (lf 819740899189112860) (lf 31339638497305) (lf 31339638497305)) (node (lf 761931) (lf 138550143057966) (lf 761931) (lf 761931)) (node (lf 9408965512754617893054) (lf 17181139072) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 7231799291609604079624) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 139646433034307) (lf 134156257230956) (lf 8412526040113757855906)) (node (lf 12953575599) (lf 86866653708318) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 7516815432) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 108861046964236) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 7084261376612771282968) (lf 9445804941206451241048) (lf 59926403915789)) (node (lf 57729259970569) (lf 138549740404776) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792429645) (lf 1144052852273938544) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7822122132367603810436) (lf 774708756574732316) (lf 134150351650836) (lf 7822122132367603810436)) (node (lf 134702591025317) (lf 9298113859841822457880) (lf 134702591025317) (lf 134702591025317)) (node (lf 9002984002601856041108) (lf 7084369475098456277038) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13798700558169410289718) (lf 16845553686) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 119307280490633) (lf 11544059948) (lf 118758262374436) (lf 119307280490633)) (node (lf 833265998702641304) (lf 1134992876326420508) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2056403) (lf 963869282075787316) (lf 2056403) (lf 2056403)) (node (lf 3285391) (lf 1130522266879852612) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 8560036922513145774088) (lf 13221666949)) (node (lf 127004935774343) (lf 7516831811) (lf 9445624779629170049080) (lf 127004935774343)) (node (lf 141300197728441) (lf 1134993975838375966) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274567) (lf 139646433361992) (lf 7047274567) (lf 7047274567))) (node (node (lf 43432789794823) (lf 3219847) (lf 9076770938758344933388) (lf 43432789794823)) (node (lf 1433647) (lf 774702703623634968) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 7896017206044386557996) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438291535) (lf 1130512367248523272) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 100615582834835) (lf 10469531676) (lf 8560262109091584475156) (lf 100615582834835)) (node (lf 65424633258023) (lf 7822131141761518780444) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748167) (lf 9371810776238875213870) (lf 119311441748167) (lf 119311441748167)) (node (lf 1040507) (lf 882796796832153638) (lf 1040507) (lf 1040507))) (node (node (lf 1269899) (lf 1144009973803499566) (lf 118758396592166) (lf 1269899)) (node (lf 1548459) (lf 9298122869240100470812) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 105565330604086) (lf 16980353181) (lf 16980353181)) (node (lf 3260687) (lf 1071965571220619334) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 9445561702846107680776) (lf 11208302727)) (node (lf 57728185999397) (lf 1335408) (lf 9445705851019532632132) (lf 57728185999397)) (node (lf 46734412161093) (lf 6715425583125804515368) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 16912449612) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 734172511369134104) (lf 140747018862606) (lf 1543675923)) (node (lf 1071961176664227982) (lf 6715425574329711493144) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929188018558074372242) (lf 94565516771372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657395039200723052) (lf 1044920335097200652) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 7895918115861830975622) (lf 963857187447791646) (lf 129752439291926) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 7895981168451274506268) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 954858784151945262) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513900345000124) (lf 16845930564) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 999886538786652302) (lf 107214598111286) (lf 129754720993336) (lf 999886538786652302)) (node (lf 4362575917) (lf 7895981169550786134046) (lf 4362575917) (lf 4362575917)) (node (lf 1810649) (lf 1135007169977909302) (lf 1810649) (lf 1810649)) (node (lf 3244321) (lf 1153049058358591592) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1138823) (lf 3506477) (lf 5534689829625983565832) (lf 1138823)) (node (lf 29140078370853) (lf 1135012667535679552) (lf 127557845188696) (lf 29140078370853)) (node (lf 1564735) (lf 819742001116659742) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 954868681635692608) (lf 1925283) (lf 1925283))) (node (node (lf 10268778629) (lf 3440987) (lf 9003074032256896827400) (lf 10268778629)) (node (lf 3154485291) (lf 6715317487938654404632) (lf 8781713137456840015942) (lf 3154485291)) (node (lf 117661100425350) (lf 1144006672785178664) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906726059) (lf 1135023662652325972) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283283) (lf 963853888912908312) (lf 8707538824106122330132) (lf 117110136283283)) (node (lf 93089501971846011145191444) (lf 83568118824984) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470319253) (lf 11543642156) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664330421) (lf 1130512368053829652) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 48929945329673) (lf 783720904101576748) (lf 9445777883324803252246) (lf 48929945329673)) (node (lf 101717107974313) (lf 100066027552796) (lf 101717107974313) (lf 101717107974313)) (node (lf 679963) (lf 100067638165556) (lf 679963) (lf 679963)) (node (lf 70927023743041) (lf 891813891691561016) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 8781325793804024987656) (lf 4630618117)) (node (lf 1368103) (lf 117653516156995) (lf 140753461313646) (lf 1368103)) (node (lf 12819292319) (lf 1134993975838081054) (lf 12819292319) (lf 12819292319)) (node (lf 15638241477) (lf 117653516173384) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143932933) (lf 3408241) (lf 134149814779916) (lf 42333143932933)) (node (lf 90673421238057828838834188) (lf 7822131139562495524888) (lf 9076870068527682142312) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 6715398563727063498796) (lf 5302231115) (lf 5302231115)) (node (lf 138554371817700) (lf 1130481580922486792) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 7822230220957885309060) (lf 864780749122306076) (lf 7305739396888977145876) (lf 7822230220957885309060)) (node (lf 6936804533563976614036) (lf 9371909843336049639448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106587207) (lf 7822239238048180518958) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310323415) (lf 1044920335768289302) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 972861642219094152) (lf 1144008874291871788) (lf 134151425392676) (lf 972861642219094152)) (node (lf 499763) (lf 963856087936237596) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 116560312827956) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 1071964473856475204) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 118756383326216) (lf 1006706695)) (node (lf 8486322024707362447522) (lf 138546787237955) (lf 9003074058645175894072) (lf 8486322024707362447522)) (node (lf 140750441922748) (lf 9372080983420424912926) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927719) (lf 7516831820) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671480971) (lf 3441021) (lf 6125057700878335901710) (lf 10671480971)) (node (lf 11142328850567594852390) (lf 7895981166252251250712) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322920488879339945998) (lf 9371756731943835041836) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139654017663206) (lf 1130533257969762312) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 118208171548823) (lf 1144000075715338268) (lf 9076843000750429503508) (lf 118208171548823)) (node (lf 101717107957927) (lf 9297870667660967264284) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 963865983540854830) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056427) (lf 972868789379727398) (lf 2056427) (lf 2056427))) (node (node (lf 103914386137229) (lf 98961281540148) (lf 135251071254566) (lf 103914386137229)) (node (lf 1564843) (lf 138548935098396) (lf 1564843) (lf 1564843)) (node (lf 8523604047) (lf 963870381587398710) (lf 8523604047) (lf 8523604047)) (node (lf 3162391) (lf 1044953871208480856) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 8707745983091911983112) (lf 13355835527)) (node (lf 101716168335525) (lf 138551552344176) (lf 9445777908613570691140) (lf 101716168335525)) (node (lf 97926681115943859833552900) (lf 98967321215016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129453998121) (lf 116555749425230) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14161191059) (lf 878288798956634136) (lf 9002893891570336563214) (lf 14161191059)) (node (lf 12282405043) (lf 98966247473176) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158293) (lf 94563235102764) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986913395) (lf 16845488142) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551422750854) (lf 10603749406) (lf 140747555733526) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 783712102170083356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603593) (lf 1135002771931119662) (lf 48934106603593) (lf 48934106603593)) (node (lf 70927023792239) (lf 16846094424) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 2080612377) (lf 12215148598) (lf 140749837434936) (lf 2080612377)) (node (lf 4094074909) (lf 6715398556030482104350) (lf 4094074909) (lf 4094074909)) (node (lf 140752388325592) (lf 105558217130048) (lf 140752388325592) (lf 140752388325592)) (node (lf 3227941) (lf 1108016358136594459) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204363) (lf 3457327) (lf 6789068426640514777096) (lf 1204363)) (node (lf 95119098552453) (lf 117653516124227) (lf 135254426697816) (lf 95119098552453)) (node (lf 8523358271) (lf 864777994974527518) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 9371909865326282195008) (lf 1876069) (lf 1876069))) (node (node (lf 756688309476966532) (lf 3514795) (lf 7231763265011608305676) (lf 756688309476966532)) (node (lf 11745468587) (lf 7895909108658213191704) (lf 9445804931310846591046) (lf 11745468587)) (node (lf 48933166964805) (lf 1144006672785195048) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234301610) (lf 14362214486) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190661) (lf 13087473688) (lf 91269397528596) (lf 99516071190661)) (node (lf 93091568025198314593222676) (lf 1143997876692156440) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307415701) (lf 139649520484396) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513849524) (lf 1071938082556829716) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 48932092846089) (lf 94568939323436) (lf 9445840933719586553878) (lf 48932092846089)) (node (lf 101717107875993) (lf 7822284264148849655836) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810635) (lf 98961147363380) (lf 1810635) (lf 1810635)) (node (lf 17249067201) (lf 1071957876786708536) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 90169080578056) (lf 9463472261)) (node (lf 88859811120685952419553314) (lf 622659) (lf 7305793459875714990136) (lf 88859811120685952419553314)) (node (lf 17114325151) (lf 1134993975838097438) (lf 17114325151) (lf 17114325151)) (node (lf 15906676901) (lf 139646433083464) (lf 15906676901) (lf 15906676901))) (node (node (lf 10537246859) (lf 3195253) (lf 9002839847275296391180) (lf 10537246859)) (node (lf 130303739076749) (lf 9297870665461944008728) (lf 9445840982098098176110) (lf 130303739076749)) (node (lf 59928551710733) (lf 7895990184446622285868) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930598572) (lf 1130485978969063432) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 30238650343447) (lf 85766739353628) (lf 9002839851673342902292) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 139648178307096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426781003799) (lf 9371765740242601426990) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144050111280365782) (lf 16845668388) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 972878684850651272) (lf 95668450983982) (lf 8560172045895129923620) (lf 972878684850651272)) (node (lf 516147) (lf 85769423798300) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 1135006070466281524) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 1130538759554515012) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543626759) (lf 3342663) (lf 134149546344456) (lf 1543626759)) (node (lf 1384489) (lf 14228676692) (lf 8707755023276515573828) (lf 1384489)) (node (lf 581699) (lf 774711499985092648) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 116555749425228) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745353871) (lf 3359103) (lf 101164599672846) (lf 11745353871)) (node (lf 131403384971431) (lf 9371720692151699734552) (lf 131403384971431) (lf 131403384971431)) (node (lf 7718215763) (lf 864785691690139692) (lf 7718215763) (lf 7718215763)) (node (lf 139654017630382) (lf 1153059502443986952) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 100615985488019) (lf 819741998096760862) (lf 9445804903823055896596) (lf 100615985488019)) (node (lf 135802505339063) (lf 756690504540028956) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164807) (lf 1144009971320029230) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658288700) (lf 1071947981182058534) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990895282651873428) (lf 98966986162228) (lf 8560262118987189125158) (lf 990895282651873428)) (node (lf 1466523) (lf 756691603917439006) (lf 1466523) (lf 1466523)) (node (lf 2089183) (lf 100063074959414) (lf 2089183) (lf 2089183)) (node (lf 3490077) (lf 1130537661385048152) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7305658333200028598407) (lf 3473749) (lf 8560181037701221892104) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 16912449603) (lf 9003083072441500418116) (lf 128105521160359)) (node (lf 125357547602052) (lf 864783492532666408) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282128667113555558440) (lf 14362001486) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7748434236364146507923) (lf 810731500307120152) (lf 8707836058382994440206) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 100065759117336) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 1144008871808434220) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 1130512367651176462) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301653) (lf 1144001175226966046) (lf 9445561710542689075222) (lf 31337759301653)) (node (lf 35737953558581) (lf 783712104586002460) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549287205854937112) (lf 9371900848231422787630) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 115457138711704186097745982) (lf 16846258284) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 158331687895064) (lf 1144014371850010678) (lf 129755526299716) (lf 158331687895064)) (node (lf 8389107741) (lf 783713204097630238) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 1144019866924679232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 1153055655428358260) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155659) (lf 3326247) (lf 6051171642093026263048) (lf 155659)) (node (lf 352291) (lf 105564055928896) (lf 118760544075846) (lf 352291)) (node (lf 12685058221) (lf 810734799580200990) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 1144019866924712000) (lf 1876131) (lf 1876131))) (node (node (lf 9740205152082650513412) (lf 3473751) (lf 8707836055084459556872) (lf 9740205152082650513412)) (node (lf 128105521160329) (lf 1144052854756982908) (lf 8781623065464292442182) (lf 128105521160329)) (node (lf 56630151028807) (lf 954855485617012776) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108541542568) (lf 139646433361998) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 46732801187861) (lf 83567716098072) (lf 9076842997451894620174) (lf 46732801187861)) (node (lf 64325255864371) (lf 7896071238244798824472) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726246480931749908) (lf 954857686519414828) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329169461) (lf 1130494775867523092) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31337759301641) (lf 92363808899107) (lf 8707754997987748134934) (lf 31337759301641)) (node (lf 31339772715033) (lf 7822230220953321111580) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564368537) (lf 11677859886) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099734106334) (lf 16846323828) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1089541) (lf 3424565) (lf 6124994647185017716744) (lf 1089541)) (node (lf 125906229502117) (lf 1597512) (lf 135255500439656) (lf 125906229502117)) (node (lf 8523341871) (lf 105563719991326) (lf 8523341871) (lf 8523341871)) (node (lf 7315693637) (lf 139650862661696) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3178857) (lf 90169349013516) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 6346391613663047041048) (lf 9445777919608686968920) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 11275206696) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930637) (lf 9372081014206750490710) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136348821) (lf 711654507528044572) (lf 127553281785876) (lf 117110136348821)) (node (lf 103916265447589) (lf 1143997876692172824) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406084) (lf 7896017207143898185774) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826975260759) (lf 1130494776001740822) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 119307280507017) (lf 963864889196724268) (lf 101166076067876) (lf 119307280507017)) (node (lf 7084382990303170461848) (lf 85767142047772) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 2056415) (lf 98963563315252) (lf 2056415) (lf 2056415)) (node (lf 3195139) (lf 891820486613844036) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 6789149491433807593480) (lf 11074117765)) (node (lf 96218610196615) (lf 139646433067075) (lf 9445615772429915291704) (lf 96218610196615)) (node (lf 8657575993) (lf 117658348077086) (lf 8657575993) (lf 8657575993)) (node (lf 1892455) (lf 1144031961552699464) (lf 1892455) (lf 1892455))) (node (node (lf 11611119757) (lf 3342711) (lf 9076689873965052117004) (lf 11611119757)) (node (lf 1062952877763674252) (lf 756688305516773400) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249124496039062568972) (lf 810742496027377708) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 69826572574767) (lf 882790748243132424) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84023517438318590189256710) (lf 963856087936163868) (lf 7969885233938512265236) (lf 84023517438318590189256710)) (node (lf 65424767508519) (lf 711654507863588892) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511405016791359471638) (lf 7896071250339426730030) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9372058511608756486326) (lf 16845684774) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1286299) (lf 11678277678) (lf 101166210285606) (lf 1286299)) (node (lf 94905178124558540946620442) (lf 116558702215196) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810589) (lf 864791188845625398) (lf 1810589) (lf 1810589)) (node (lf 3244301) (lf 1044943975603830854) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3457357) (lf 7969822176946659196936) (lf 4765048839)) (node (lf 57728185999399) (lf 1135024762163740739) (lf 8707836088069808390212) (lf 57728185999399)) (node (lf 1663171) (lf 783718701655769128) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 917580) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155209) (lf 3506559) (lf 129751902421006) (lf 1155209)) (node (lf 1071961176664260774) (lf 95667712540696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309215443) (lf 94563100852268) (lf 16309215443) (lf 16309215443)) (node (lf 70926084186217) (lf 882790748511567884) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 118209782210711) (lf 89620801486878) (lf 107762206408726) (lf 118209782210711)) (node (lf 135801968418967) (lf 9297915703657241051164) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571270) (lf 11677564974) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224653533) (lf 12349038648) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86441664369572064459407374) (lf 1135006070465912884) (lf 108863999754296) (lf 86441664369572064459407374)) (node (lf 9224227824150015983770) (lf 6641602572536254922782) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827033) (lf 117659958689846) (lf 1827033) (lf 1827033)) (node (lf 3490079) (lf 1099005862830047336) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 8707502788712033533960) (lf 1204357)) (node (lf 1400995) (lf 12885450816) (lf 134153707094086) (lf 1400995)) (node (lf 16980091053) (lf 9371756724247253647390) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 12885540928) (lf 1892515) (lf 1892515))) (node (node (lf 10268778631) (lf 3277145) (lf 8781695088973470040072) (lf 10268778631)) (node (lf 1044936279962468488) (lf 6346382606463792283672) (lf 9003056051943247773766) (lf 1044936279962468488)) (node (lf 98531217821735768159698950) (lf 1144006672785145896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 117661971955796) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235091) (lf 83568118751256) (lf 6789077440436839301140) (lf 117108257235091)) (node (lf 64325255864357) (lf 9371810764144247308312) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530389) (lf 117659287601196) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664576181) (lf 882790749048438804) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3825410069) (lf 92369916395560) (lf 8781695096670051434518) (lf 3825410069)) (node (lf 35737953443865) (lf 819740899323330588) (lf 35737953443865) (lf 35737953443865)) (node (lf 761883) (lf 139649654702126) (lf 761883) (lf 761883)) (node (lf 2105473) (lf 17181925504) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 7305586267904576503816) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 139651063988296) (lf 135255768875116) (lf 8412490009117514285188)) (node (lf 12953575583) (lf 963857187447865374) (lf 12953575583) (lf 12953575583)) (node (lf 6778560549) (lf 622664) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3342697) (lf 118756651761676) (lf 1155085)) (node (lf 11068532865973856059428) (lf 711652308840333336) (lf 8781713156148537688168) (lf 11068532865973856059428)) (node (lf 57730333745161) (lf 139649252048936) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792233005) (lf 139654889193596) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7822230220957885309074) (lf 774704902311346204) (lf 135249863294996) (lf 7822230220957885309074)) (node (lf 134702591025301) (lf 963853890657894424) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002017000365523092) (lf 819750794525327406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310421719) (lf 828747553654112278) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 119309428007061) (lf 11543273516) (lf 127554355527716) (lf 119309428007061)) (node (lf 864792845495894168) (lf 1144000075715379228) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1728667) (lf 98963563331636) (lf 1728667) (lf 1728667)) (node (lf 3293443) (lf 1044942876092203076) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 101164197019656) (lf 13221798021)) (node (lf 100617059360903) (lf 1335374) (lf 8560262128882793775160) (lf 100617059360903)) (node (lf 106115624304824) (lf 1144001175227334686) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274535) (lf 16912449608) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863667727) (lf 3375485) (lf 9076842996352382992396) (lf 43433863667727)) (node (lf 61026049810447) (lf 774702703892070424) (lf 61026049810447) (lf 61026049810447)) (node (lf 12322920488879339946054) (lf 810742498443296812) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 69826438094895) (lf 1130522262853320712) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118207768879251) (lf 13087506460) (lf 8781623037976501747732) (lf 118207768879251)) (node (lf 65424633159703) (lf 7895918118056491204636) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 95662612480046) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072827) (lf 1130511269750145062) (lf 2072827) (lf 2072827))) (node (node (lf 1286173) (lf 1144009971319988270) (lf 127554489745446) (lf 1286173)) (node (lf 1548443) (lf 10469900316) (lf 1548443) (lf 1548443)) (node (lf 6376054863) (lf 9371810780636921724982) (lf 6376054863) (lf 6376054863)) (node (lf 3178773) (lf 1130538759688732742) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3408207) (lf 7305793433487435923464) (lf 13355786375)) (node (lf 57727112224777) (lf 917571) (lf 8707908145663846449220) (lf 57727112224777)) (node (lf 46734412128261) (lf 7084360464600666636328) (lf 46734412128261) (lf 46734412128261)) (node (lf 15503777959) (lf 17046683724) (lf 15503777959) (lf 15503777959))) (node (node (lf 5570224147) (lf 702645109250031640) (lf 8560117990604973473806) (lf 5570224147)) (node (lf 8781505959233624260750) (lf 7084360455804573614104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 11543314476) (lf 1744981) (lf 1744981)) (node (lf 1657395039200723048) (lf 1130538755796418572) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7896026205551489900690) (lf 89620801781790) (lf 130851950936086) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 774704905331245084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 963865983540903982) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513899808129212) (lf 13288824902) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 999903581552459926) (lf 100060793167926) (lf 130854232637496) (lf 999903581552459926)) (node (lf 4362575901) (lf 774706004842872862) (lf 4362575901) (lf 4362575901)) (node (lf 17248788697) (lf 1144014369366868022) (lf 17248788697) (lf 17248788697)) (node (lf 3277089) (lf 1153059508886437992) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204359) (lf 3522861) (lf 6051198663690790535176) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1144019869408149568) (lf 129756868477016) (lf 88255274378863047984037892)) (node (lf 4362592311) (lf 100066161770526) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 116561118134336) (lf 1990851) (lf 1990851))) (node (node (lf 11342520453) (lf 3473755) (lf 9445795890026731372552) (lf 11342520453)) (node (lf 3154468875) (lf 7084252369413516525592) (lf 9003074066341757288518) (lf 3154468875)) (node (lf 126457193447558) (lf 92366493564968) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040943819) (lf 1144030862041284692) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321931657349) (lf 89620399128600) (lf 90169885884436) (lf 86321931657349)) (node (lf 93091568025198314593337380) (lf 83570400526360) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007239381) (lf 1135001672419770412) (lf 134705007239381) (lf 134705007239381)) (node (lf 134705544077493) (lf 1130522263658627092) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3825410057) (lf 810742501865848876) (lf 9445795897723312766998) (lf 3825410057)) (node (lf 101717107974297) (lf 864776895194464284) (lf 101717107974297) (lf 101717107974297)) (node (lf 104576584825608356753915930) (lf 864790089602433076) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926889525313) (lf 1130512370469748792) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 9002686722688942260232) (lf 2483200005)) (node (lf 30239724216359) (lf 10939662412) (lf 135256305746036) (lf 30239724216359)) (node (lf 17114325175) (lf 963857187447881758) (lf 17114325175) (lf 17114325175)) (node (lf 15638241445) (lf 7516831816) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217805837) (lf 3457393) (lf 135249326424076) (lf 42334217805837)) (node (lf 11068532865973856010252) (lf 7895918115857467949080) (lf 9445804950002544263272) (lf 11068532865973856010252)) (node (lf 15772246155) (lf 783720898263105580) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930598572) (lf 698139315229851656) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1237015) (lf 864776894858919964) (lf 7969822183543728963604) (lf 1237015)) (node (lf 9002857885867424759972) (lf 10201464856) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254343) (lf 7896026214343152943150) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310323383) (lf 1130531059885998102) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 972878684850667668) (lf 1144008871808360492) (lf 135250937036836) (lf 972878684850667668)) (node (lf 499755) (lf 85769423781916) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 117659824472116) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 1130534361507938372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 127552476479496) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 139648916504654) (lf 9445804923614265196600) (lf 8486285992611741450374)) (node (lf 140750441922744) (lf 6641602578033813061672) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986798663) (lf 639052) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745222795) (lf 3473789) (lf 90169483231246) (lf 11745222795)) (node (lf 11142328842320922066958) (lf 774702706307989528) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12322920488879339913230) (lf 100067101294636) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1144045712696983726) (lf 1130534357481406472) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615582834823) (lf 756694358199435294) (lf 9445777882225291624468) (lf 100615582834823)) (node (lf 135802102669491) (lf 6641584557038233780252) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415303) (lf 95665028399150) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 1130522264866586662) (lf 2072701) (lf 2072701))) (node (node (lf 121506572181645) (lf 954870335466537012) (lf 140748629475366) (lf 121506572181645)) (node (lf 1564827) (lf 139648446742556) (lf 1564827) (lf 1564827)) (node (lf 6375989279) (lf 100063074943030) (lf 6375989279) (lf 6375989279)) (node (lf 3277079) (lf 1130531064315183192) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208417415) (lf 3375445) (lf 8781532959386884407304) (lf 11208417415)) (node (lf 92919941079177) (lf 139648916504688) (lf 8781713136357328388164) (lf 92919941079177)) (node (lf 125908377182341) (lf 7084369471799921393704) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282160193960349040712) (lf 14227767374) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013723795) (lf 756694357796782104) (lf 8560181040999756775438) (lf 12013723795)) (node (lf 12148170899) (lf 7084369463003828371480) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 954857684640301100) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679251) (lf 828747553117241358) (lf 7852679251) (lf 7852679251))) (node (node (lf 1253401) (lf 13087522846) (lf 7305739397988488773654) (lf 1253401)) (node (lf 9076653869361651826838) (lf 783712102304301084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603545) (lf 7896161322331974303790) (lf 48934106603545) (lf 48934106603545)) (node (lf 115457138711704186634747998) (lf 15570526312) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 4362330141) (lf 12214362166) (lf 108864805060676) (lf 4362330141)) (node (lf 8389107765) (lf 7084333437505344225310) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 105558351347776) (lf 843877) (lf 843877)) (node (lf 3260709) (lf 1108016360619688046) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335435) (lf 3506479) (lf 7969660047360073564168) (lf 1335435)) (node (lf 125905692598437) (lf 117660831105096) (lf 140751984918616) (lf 125905692598437)) (node (lf 4228309039) (lf 864777995108745246) (lf 4228309039) (lf 4228309039)) (node (lf 7315726437) (lf 12885819456) (lf 7315726437) (lf 7315726437))) (node (node (lf 1006739467) (lf 3162467) (lf 7969633027961332547596) (lf 1006739467)) (node (lf 11611234443) (lf 702645112269930520) (lf 8707908156658962727000) (lf 11611234443)) (node (lf 57729259987013) (lf 116559507521576) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 1135024762163953750) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235077) (lf 1134990677303123992) (lf 8781397857995132813332) (lf 117108257235077)) (node (lf 101716973740197) (lf 954846689524039704) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 9372080991117006307372) (lf 134704738771093) (lf 134704738771093)) (node (lf 1103514964915290292) (lf 1071938083429924884) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84122774184073) (lf 94568939356204) (lf 91270471270436) (lf 84122774184073)) (node (lf 106115288703145) (lf 7896071240443822080028) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056413) (lf 98961281581108) (lf 2056413) (lf 2056413)) (node (lf 17249050817) (lf 1107986671322202139) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 6789140484234552836104) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 1597516) (lf 7969876246530466807864) (lf 88859811084653856798556166)) (node (lf 9371810785588483047582) (lf 1144001175227056158) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443547845) (lf 14227767368) (lf 16443547845) (lf 16443547845))) (node (node (lf 11610988683) (lf 3277173) (lf 7969876222341210996748) (lf 11610988683)) (node (lf 130304812884109) (lf 9371657641756916432920) (lf 130304812884109) (lf 130304812884109)) (node (lf 59929625468997) (lf 783720900679024684) (lf 59929625468997) (lf 59929625468997)) (node (lf 138554371768492) (lf 1130494775062216712) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 47830836387863) (lf 89620667269148) (lf 7305793440084505690132) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 9372080980121890029592) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 864786790799114286) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050111280365750) (lf 882795697320525860) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1269787) (lf 95668451000366) (lf 8707745998485074772004) (lf 1269787)) (node (lf 516139) (lf 10469621788) (lf 516139) (lf 516139)) (node (lf 6241755165) (lf 1144013269855240244) (lf 6241755165) (lf 6241755165)) (node (lf 3227913) (lf 1153029267149291588) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617368583) (lf 3375433) (lf 135249057988616) (lf 2617368583)) (node (lf 31338833174565) (lf 1135023662652096579) (lf 8781541999571487998020) (lf 31338833174565)) (node (lf 614467) (lf 774711502401011752) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 14227767372) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206178758790) (lf 3383707) (lf 107761669537806) (lf 783713206178758790)) (node (lf 131403384971407) (lf 7084333434206809341976) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704933395) (lf 7896071249239915102252) (lf 5704933395) (lf 5704933395)) (node (lf 1144045712696983726) (lf 1130484879725854732) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118208171532435) (lf 864780749256523806) (lf 90170020102166) (lf 118208171532435)) (node (lf 101717107859607) (lf 7822176177757792567324) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 95662746730542) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672121417788) (lf 1130534359494672422) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990895282651873420) (lf 12080930868) (lf 8707908129171172032550) (lf 990895282651873420)) (node (lf 2056371) (lf 756691604051656734) (lf 2056371) (lf 2056371)) (node (lf 1826975) (lf 12214452278) (lf 1826975) (lf 1826975)) (node (lf 3522845) (lf 1130538760896692312) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3490133) (lf 8707754990291166740488) (lf 1122313)) (node (lf 128104447402121) (lf 16913031292) (lf 9076870048736472842308) (lf 128104447402121)) (node (lf 1026937276495052932) (lf 7822284270745919422504) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282160193960348811304) (lf 1135024762163740750) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1220629) (lf 819738699561877528) (lf 8781623034677966864398) (lf 1220629)) (node (lf 16308920467) (lf 864774696171208728) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 963864884029276204) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 1044920335231418382) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945346069) (lf 774711505823563816) (lf 8560172038198548529174) (lf 48929945346069)) (node (lf 31339772813353) (lf 95667980976156) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691760790363645214744) (lf 963865985285799982) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 115457101795695841518534718) (lf 15973179502) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 158333969612824) (lf 1144014369366499382) (lf 130855037943876) (lf 158333969612824)) (node (lf 12953559221) (lf 95668115193886) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 105558351380544) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 1153059509691744372) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457321) (lf 6124958618387998687240) (lf 77978150488493595035746308)) (node (lf 417827) (lf 105560633008192) (lf 127556637229126) (lf 417827)) (node (lf 12685058205) (lf 7822230222052832739358) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 954868679756595264) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605869319544422404) (lf 3490135) (lf 8781623031379431981064) (lf 79791760605869319544422404)) (node (lf 828755251310133384) (lf 1144052852273938499) (lf 9002983994349209714758) (lf 828755251310133384)) (node (lf 43435608825863) (lf 963862685005971496) (lf 43435608825863) (lf 43435608825863)) (node (lf 128108541542568) (lf 16912449614) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 83418980840614172431630340) (lf 107212584845336) (lf 8781713106670514438158) (lf 83418980840614172431630340)) (node (lf 29140480991253) (lf 864774698855563288) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 116559775957036) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13724936101522781798484) (lf 10403086356) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 48929945346057) (lf 92369916067880) (lf 8560262110191096102934) (lf 48929945346057)) (node (lf 35737953542185) (lf 810733702350274588) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311374647448) (lf 1135002771931398190) (lf 119311374647448) (lf 119311374647448)) (node (lf 9445881521099733975230) (lf 16510050422) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 872488965) (lf 3506485) (lf 82472499068936) (lf 872488965)) (node (lf 125906229436549) (lf 138546787188803) (lf 140753058660456) (lf 125906229436549)) (node (lf 8523341855) (lf 86868935376926) (lf 8523341855) (lf 8523341855)) (node (lf 7315693605) (lf 116553870311496) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3211625) (lf 101164465455116) (lf 13624270987)) (node (lf 1417261) (lf 6420178589958019465240) (lf 9445795934007196483672) (lf 1417261)) (node (lf 57730333745221) (lf 1134999473396514856) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930605) (lf 16912449648) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136283269) (lf 878288799225069596) (lf 129752305074196) (lf 117110136283269)) (node (lf 103916265447573) (lf 7896161310237346398232) (lf 103916265447573) (lf 103916265447573)) (node (lf 8117540287063797563540) (lf 98967723868206) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69826975031351) (lf 10403102742) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 119309428007063) (lf 94568939651116) (lf 107763145932836) (lf 119309428007063)) (node (lf 864792845495992488) (lf 85769423749148) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1826971) (lf 12080218164) (lf 1826971) (lf 1826971)) (node (lf 3219847) (lf 1130512371275055172) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 7305658325498614562824) (lf 13221601413)) (node (lf 127005338443943) (lf 117653516173379) (lf 7969885253729721565240) (lf 127005338443943)) (node (lf 11806492703664705601592) (lf 9371909846634584522782) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449944167) (lf 917576) (lf 7449944167) (lf 7449944167))) (node (node (lf 774704907278172292) (lf 3449251) (lf 8560262104693537964044) (lf 774704907278172292)) (node (lf 8707709974640019669132) (lf 92369177608216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285601153036) (lf 810742496161595436) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129856700463) (lf 1130511267736879112) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 84023517546404981246148614) (lf 89620667564060) (lf 8560181044298291658772) (lf 84023517546404981246148614)) (node (lf 65424767508503) (lf 711654508132024348) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215052822) (lf 864786793483468846) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 828753601303609382) (lf 2056315) (lf 2056315))) (node (node (lf 1302683) (lf 11677491246) (lf 107763280150566) (lf 1302683)) (node (lf 1564861) (lf 963856089681149980) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 864791189114060854) (lf 16980353237) (lf 16980353237)) (node (lf 3162383) (lf 1130531063107223622) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9597689991) (lf 3490125) (lf 8560117987306438590472) (lf 9597689991)) (node (lf 57727112241161) (lf 1144031961552699459) (lf 8781623064364780814404) (lf 57727112241161)) (node (lf 1728707) (lf 95668786282536) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 138546787516492) (lf 16040911015) (lf 16040911015))) (node (node (lf 9530605704) (lf 3539327) (lf 130851414065166) (lf 9530605704)) (node (lf 1071952929991475342) (lf 9297942723055982067736) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 94563235069996) (lf 14430134419) (lf 14430134419)) (node (lf 13577380161132323242088) (lf 891797947766325260) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 118209782145159) (lf 86866519416862) (lf 118757322850326) (lf 118209782145159)) (node (lf 105015642742935) (lf 9371702679952213475356) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 1135002771931103278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513900345131228) (lf 16845832248) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 105014031999119) (lf 1144013272338382900) (lf 118759604551736) (lf 105014031999119)) (node (lf 1548349) (lf 7084324430306089467934) (lf 1548349) (lf 1548349)) (node (lf 17248805081) (lf 9371909859828724056118) (lf 17248805081) (lf 17248805081)) (node (lf 3522847) (lf 1130537662458789992) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3440941) (lf 8781289765007005958152) (lf 1335429)) (node (lf 1466531) (lf 13087801408) (lf 135253218738246) (lf 1466531)) (node (lf 16980091037) (lf 819741998700740638) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 1144019866924728384) (lf 1990891) (lf 1990891))) (node (node (lf 11342520455) (lf 3359067) (lf 9445777875628221857800) (lf 11342520455)) (node (lf 1044936279962452104) (lf 6420169582758764707864) (lf 9076843028238220197958) (lf 1044936279962452104)) (node (lf 127008023044231) (lf 11274911784) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 9371909876321398472788) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626131) (lf 954852741401444376) (lf 7305586274501646270484) (lf 99516339626131)) (node (lf 64325255864341) (lf 83568118792216) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 9298122878036193493036) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 1130511268542185492) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5972893717) (lf 11275624488) (lf 9003056025554968707094) (lf 5972893717)) (node (lf 11511025036863824265240) (lf 7896026204447548293148) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778267) (lf 9372080992216517935150) (lf 778267) (lf 778267)) (node (lf 70927023841393) (lf 882806692436803640) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1409392645) (lf 3506487) (lf 8559964864919107715080) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 5235114051) (lf 140753327095916) (lf 8412526037914533249156)) (node (lf 17114341567) (lf 86868935409694) (lf 17114341567) (lf 17114341567)) (node (lf 15906709733) (lf 138546787221576) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740957888523) (lf 3285391) (lf 127552744914956) (lf 24740957888523)) (node (lf 11068532857727317475340) (lf 711652309108768792) (lf 9003074085033454960744) (lf 11068532857727317475340)) (node (lf 12101460469257547055112) (lf 9372080988917983051816) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 139104127639725) (lf 137998641618964) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230218758660702340) (lf 783715955829489692) (lf 140747421515796) (lf 7822230218758660702340)) (node (lf 134702859460757) (lf 117657945423896) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834291348) (lf 819750794793762862) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204310421687) (lf 1130504671606538262) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 119309428007049) (lf 1135001675037114412) (lf 129753378816036) (lf 119309428007049)) (node (lf 864792845361676440) (lf 85767142080540) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 2056395) (lf 12080234548) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 1130531062973005892) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3260741) (lf 107761266884616) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 639043) (lf 8781623057767711047736) (lf 127005875364007)) (node (lf 1153027620231151800) (lf 138549069316126) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986864231) (lf 17046683720) (lf 7986864231) (lf 7986864231))) (node (node (lf 9961448981879698046982) (lf 3391869) (lf 9445777877827245113356) (lf 9961448981879698046982)) (node (lf 61026049777679) (lf 774702704026288152) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322848423038629232654) (lf 98967589650476) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 140203773485231) (lf 1044920334828765192) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 87421443301511) (lf 1134992876326379548) (lf 8781695095570539806740) (lf 87421443301511)) (node (lf 93694038668630720082395158) (lf 711654510547943452) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 95662746697774) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089211) (lf 891803996086911014) (lf 2089211) (lf 2089211))) (node (node (lf 1946329101) (lf 819754099167117364) (lf 129753513033766) (lf 1946329101)) (node (lf 2056381) (lf 1134992876326748188) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 100063074910262) (lf 8523604055) (lf 8523604055)) (node (lf 3195157) (lf 1153030366660919366) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134610055) (lf 3457359) (lf 7969876220142187741192) (lf 10134610055)) (node (lf 57728185999369) (lf 1597552) (lf 8781695121958818873412) (lf 57728185999369)) (node (lf 97926681079912863791333380) (lf 810740296735686696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 1144052852273938508) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 878287699444989976) (lf 8560172033800502018062) (lf 10134659219)) (node (lf 1466419) (lf 810731501045317656) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 1135001672419442732) (lf 64327135158341) (lf 64327135158341)) (node (lf 1657395039200706664) (lf 1130494775464869902) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 7896026202252887867526) (lf 86868935335966) (lf 134150485868566) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 94568469331996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 95665028448302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9335178535360133824700) (lf 16845946950) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 999903581552459918) (lf 100066497790006) (lf 134152767569976) (lf 999903581552459918)) (node (lf 8389140541) (lf 94568603549726) (lf 8389140541) (lf 8389140541)) (node (lf 2105565) (lf 138550679928886) (lf 2105565) (lf 2105565)) (node (lf 3178789) (lf 1071986461069115419) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 6124985639985762959368) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 5100863555) (lf 130856380121176) (lf 88255274414891845003001860)) (node (lf 4362592303) (lf 9297978755151535980574) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 963875880890449984) (lf 1990819) (lf 1990819))) (node (node (lf 92919001325701) (lf 3490139) (lf 9076870015751124008968) (lf 92919001325701)) (node (lf 7181033515) (lf 702645109585575960) (lf 9445795924111591833670) (lf 7181033515)) (node (lf 1035945575395639430) (lf 11274928168) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 138552693194836) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339658901) (lf 10939990040) (lf 8707601874500905631764) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 10201169944) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510599237781) (lf 1144008871808729132) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135041812513980628) (lf 1044920335634071572) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5972893705) (lf 819749701120606252) (lf 9076870023447705403414) (lf 5972893705)) (node (lf 106115288719529) (lf 864776895462899740) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827037) (lf 7822284277342989189172) (lf 1827037) (lf 1827037)) (node (lf 17249067261) (lf 1044936279022436408) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 9445408580458776805384) (lf 4630683653)) (node (lf 25841275035655) (lf 7516815427) (lf 140753863966836) (lf 25841275035655)) (node (lf 12819226783) (lf 86868935426078) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 639048) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797112474035109892) (lf 3482023) (lf 140746884644876) (lf 9887797112474035109892)) (node (lf 130303739125925) (lf 711652311524687896) (lf 9445831971600308535400) (lf 130303739125925)) (node (lf 128656485138570) (lf 783720898397323308) (lf 128656485138570) (lf 128656485138570)) (node (lf 130307833233580) (lf 1130484879457419272) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 17044108140563) (lf 878307490923020316) (lf 8560117993903508357140) (lf 17044108140563)) (node (lf 9002857885867424759956) (lf 1143997876692451352) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 819750797209681966) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310192311) (lf 1130538756467507222) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7969822186296669536392) (lf 810743601377476654) (lf 140748495257636) (lf 7969822186296669536392)) (node (lf 499739) (lf 10469605404) (lf 499739) (lf 499739)) (node (lf 8389369941) (lf 9371909858729212428340) (lf 8389369941) (lf 8389369941)) (node (lf 3547567) (lf 1130537660042870852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 129751499767816) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 139646433083459) (lf 7969885260326791331908) (lf 8486322021408760414342)) (node (lf 140750441906360) (lf 7084324435803647606824) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986798631) (lf 139646433083468) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671480967) (lf 3506557) (lf 8560027918612425900046) (lf 10671480967)) (node (lf 11142328850567594852366) (lf 94568200896536) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 9297978762848117375020) (lf 1728595) (lf 1728595)) (node (lf 131407344877742) (lf 1130537656016338952) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118207768879239) (lf 810737553727979550) (lf 8781713109969049321492) (lf 118207768879239)) (node (lf 105015777091751) (lf 7084306414808068325404) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 11677532206) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926889558125) (lf 1130531060959739942) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 846763051944411276) (lf 963869287243235380) (lf 8560118003799113007142) (lf 846763051944411276)) (node (lf 2056383) (lf 6346436652957855711262) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 12214435894) (lf 8523603999) (lf 8523603999)) (node (lf 3440925) (lf 1071975465952673819) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355901063) (lf 3391829) (lf 9445615746041636225032) (lf 13355901063)) (node (lf 128104447402149) (lf 139646433361987) (lf 9003074065242245660740) (lf 128104447402149)) (node (lf 125358554259650) (lf 819747495990444072) (lf 125358554259650) (lf 125358554259650)) (node (lf 13282160193960349040680) (lf 1144030862041055310) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 14161207443) (lf 783715955561054232) (lf 9002902898769591320590) (lf 14161207443)) (node (lf 16308936883) (lf 819738700300075032) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 963864884029259820) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 882790748645785614) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677910037) (lf 1134993975838007326) (lf 8560117995003019984918) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 7822203199355556839452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106505241) (lf 954858786031042606) (lf 48934106505241) (lf 48934106505241)) (node (lf 115457138711704186634747966) (lf 16846225512) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 4362330137) (lf 13087719478) (lf 118760409858116) (lf 4362330137)) (node (lf 4094009373) (lf 783713201815928862) (lf 4094009373) (lf 4094009373)) (node (lf 942181) (lf 12885491776) (lf 942181) (lf 942181)) (node (lf 3309861) (lf 1153052355081388059) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335443) (lf 3522863) (lf 8559955857719852957704) (lf 1335443)) (node (lf 99517145063557) (lf 13087146056) (lf 129757942218856) (lf 99517145063557)) (node (lf 4228309023) (lf 7822284265248361283614) (lf 4228309023) (lf 4228309023)) (node (lf 7852597349) (lf 1135012667536048192) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3195235) (lf 8559928838321111941132) (lf 9597722763)) (node (lf 15772000427) (lf 85772107743256) (lf 8781695132953935151192) (lf 15772000427)) (node (lf 40136939708425) (lf 117659019165736) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722712141) (lf 1144031961552912470) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 117110136316053) (lf 1144003925751349272) (lf 107762072190996) (lf 117110136316053)) (node (lf 101716973740181) (lf 83570400542744) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206597) (lf 6715425586424339398702) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298262528114529304756) (lf 1098963531162615828) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 101715094462613) (lf 107213927055404) (lf 6789149506826970382372) (lf 101715094462613)) (node (lf 106115288703129) (lf 864776897878818844) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 98963563282484) (lf 1810587) (lf 1810587)) (node (lf 141304291885248) (lf 1130538758749208632) (lf 141304291885248) (lf 141304291885248)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 7969732104954111623176) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 138546787221571) (lf 8560172056890246201400) (lf 88859811120682653817520134)) (node (lf 1581121) (lf 954849989938020382) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 117655261069384) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049483) (lf 3211639) (lf 9076680866765797359628) (lf 95118293049483)) (node (lf 846771849111306380) (lf 6641584554839210524696) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 95669054717996) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 10402988040) (lf 1957999) (lf 1957999))) (node (node (lf 47832447000599) (lf 85767007789084) (lf 7969876226739257507860) (lf 47832447000599)) (node (lf 1499191) (lf 6198817663272125448220) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 864786791067549742) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144050111280234678) (lf 891802896575283236) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 237595) (lf 95662746656814) (lf 8560181053094384680996) (lf 237595)) (node (lf 516123) (lf 1134992876326469660) (lf 516123) (lf 516123)) (node (lf 8389369885) (lf 138550545711156) (lf 8389369885) (lf 8389369885)) (node (lf 3260681) (lf 1153059506470518852) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764852231) (lf 3375437) (lf 140746616209416) (lf 4764852231)) (node (lf 22542605918217) (lf 14362632278) (lf 9076689904751377694788) (lf 22542605918217)) (node (lf 680003) (lf 9297933724652820332584) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 117655261069388) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722761) (lf 3408255) (lf 108861181181966) (lf 9597722761)) (node (lf 131404458746023) (lf 783709903281045528) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430150867) (lf 864785693971841068) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 1130485979237498892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782145171) (lf 878307491057238046) (lf 91269531746326) (lf 118209782145171)) (node (lf 135802102669479) (lf 7895963154052764991516) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 954858784151928878) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852565098911132447113276) (lf 1130538757541249062) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8117414155484147122316) (lf 12080144436) (lf 9445795906519405789222) (lf 8117414155484147122316)) (node (lf 1400987) (lf 756691606333358110) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 954863184077553718) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 1153059507812696152) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 8781541966586139164680) (lf 40134926082057)) (node (lf 101716168319113) (lf 17046986878) (lf 9445804930211334963268) (lf 101716168319113)) (node (lf 1026937276495052932) (lf 864783494948585512) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282160193960214593576) (lf 1144031961552699470) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 29139004497941) (lf 864780748853870616) (lf 8707908115977032499214) (lf 29139004497941)) (node (lf 8929043885775664726162) (lf 864774696439644184) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 11543363628) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16309182643) (lf 1130531059349127182) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677910025) (lf 783718705078321192) (lf 9002893895968383074326) (lf 1677910025)) (node (lf 31339772813337) (lf 9297942725255005323292) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384981) (lf 117659421818926) (lf 14564384981) (lf 14564384981)) (node (lf 141304358953199) (lf 16846274670) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 158333969596440) (lf 105564055601216) (lf 134153572876356) (lf 158333969596440)) (node (lf 12953559213) (lf 9297942726354516951070) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 954868679756578880) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 1153059509825962102) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p37426 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5a2a07c00902d512462318490a81b051c40088af0fa90cf6039849486730cf41e48338910f01e4443540b82a617842b454098232172429454078aaa1242394c5fb0e52227c46588bea80b18cc340417187de0fa41f58cd082db05c400a816ca8070e1ca004af584120114114437d87160df41c38af4a8032bcc1c68d988e4303bc094471b8e0a2f1235ec7210c021c6a35cc6bd0bfe1ae29ffc3cf078e1e5c3c453fd91aa204645b8810902b211c40a53fb8c9619ea9fcc29305ad4fde3208230919f14442d8481985ae233c4688818a7eb1bdc38c53f38dee18f438c41ef879a0f1c2ee81ee86ab0d6c1aa83e484b310cc21b8258a7e310c41b653ef81de05aa96dc2d70e964b6a10ac20100620aac10a53ed81de04ba9f5d30707ca1bf417f53e9a62a1c723a1c6f70e391cfe39f86090e854be60e392f90b614f6608893d8a7cf082c9f2c66b04b14f8e2159342a7c30f2c1e98452a7bf239c41cc3c5108e20e29eec35111c220b6463882ca7b7198c3bf873c88ff118431e847f0b92148c95f53d98b924afa9ebc73d0e760dac2b353d586c2159a0eec1c503b922ee46588baa7a71dfc36953d1841a0a7401153cfa5920e8c09453cd868a08fa9e5c42b08994f2616586d6a78f1964244c45b09114f1622d8065091522f63fa88af11794f0e17983e4a783082c3338618a77f080c0bf834d010208fc9dec6db0f714eee07b854f09d54ee613c866700d609529dbc0850fe31fc49dac8cb0f754ece36d88a4a76302149d7c85311921ee29d6c29b05c54eae4698879918e21e29d4c461008211f2886c6190ea21bec2d84f338cb61a0a78bc417088d3c061f7875888df11642374b959192214a5a2c20104292a5e5ca8b4503ee2a5a3acc7490eb13b3e0c5817f032a443275ccf17031605dc76780691e653ad67808eb902ee3ad2780c18b02fe3c029d3c65b0d014e8e3a893a28fe71f143f953a585360f929d1c6f90b614e861858623006a085a9cfc621094e19ea9cec7130ed54e6e077812aa733178c21d8788a5bf10cc96f53978e9e177c39b8786a72b1c3c3858618a7270fe4356875c83db071c0f6476d8e9e10bc2ed879b0f0e198c20185c30eda1a3c09944c98bb64e4a262c4c50b161322968c5bb0d4a4b429c9c74f0f3610bc3c441338e9a1dac3b686f70c6e1862096c12d001a04ca22bc209007e18fc195827f045d115622b83c708a94e4602584788f4f139c01080150ad2159c33484948f4b001c3d387a48ac71a5425b449980ee118c2b1866909314e3e3198476a71b18d413b8684a717082c1ae827b04ad4dce23193728a3f143c28f85b0a6f30dac9bc45f78e5617dc33d53898c621a0a17dc2fb07c94e1e179836ea70b012c097488d8ee61b8c75447ab8f5622342be536b838a4daa9c1c0ef02dd1e2e3a7878a906322bc418449388c6124a9c0c46104120134011537f85360afa3e7c8cb0f9d4df6320804d08f54dee46587f0a6f31bdc3a0537786f62afa249c55709254dd632f9366a6e7155c24b537181e20f923fcc049066204ba3d7c7af0ff14dbe01180ab839602aa9b6c8af11194dae2d883cf03bd4da62318492a6cf118c24a53658cca4d8e33682e4a6ab118c9aa536187960ba29afc01b02e54d7626792dd8f661f8a437d2dd10dd4d6e34786d2a6b321ac46653578e9e0964333866b0f154d563368494a6a719ac12b5351841609629a7c0f502d14d360778168a6971b7c90547db8b8a1f6a9a4c1230222008a9a3c10d023a008a9a2c60f0e314d0e14d82e883b717240ed534188c6126299fc3a326194cf6231866d09314cee105866d04b14ce620084528f8b23043e253378806114a99acb3b074632b2994c1c526514cce405886b91ba21aa3e8c8af0fa14cc637b8716a65f170c204932d8e9a1db2995c8cb1095221e336825690ff237443f47b38f6621ba406c8d11019220e44d88868f631ec44415321838a4c82994c40103b94c9e1ff9304a64b15f442588cb11154c862e59320a647212c46588a6a643103c0ee531f91b61baa98ec825118e234a98dc29b05c94c6632e8680a62f18c438c86090d011a2e2fe873c8d131a242fe868aa62b182430786d2a62717f42ff86d2a6231bb446dc8db11ba22c245ac7b311694bc61fb92f0a61f4b2c46647758e96174c3618774a61b0ffc226530b87461132984c39f258d4c1e106820f07c94c1614d82c4a6070f2c17252e38e924b8a980c1b3063e06e297fd2eb088d4bf610c8405057d4bee1f783eb19dd4be607b81ec9047234441152f788ca119c2d852f589b2150a979c7030a514bc62df86a70eb94bbe1f783ed17554bb614d840507c94bae967883ea5d3101c08b92bea5cf07740ec8407025d4b961cd81b8a5c716fc3ad52e1823e06ea96fc1c702a207b244ec6310d011fee31e847c8db723243fd46d98db2181c36d484591ce111c3dbc7b71089207e3db881e8f471e8c44e85faa5b74b6c3bd52dd916e238a96dc8e3103722dc40d52d99ba20dec6d0481791ba205a96bc0ef00454b560e381eea5a7137c29452d18dd61d7445992cf91a2233a3efc8dd0fbd4b3647287e591361f92965c8dd11b54b261ce92c787fa1132962c40505814b0e46d88dd10791f6e20581dc8f6b1ed43ed41db838a04640ed52c18c1e181c0e381ed02a605443a052bf838a076a95ec6c70dd9) (ReplayFast.packedGroup 6 0x4dbaa5cc5e303e152bea1c87ad100552863178684a93f192c2445471a85650f2a17c62f0d01507631c847aa82f02ec0115415a62a1ceaa06d313274d500e46f92cf10f94f962198df58bba4b526cec65b26b52e965878df503f20e245d28d9d27af171420381dc8e8b0cfc3a253bf8b8a07629ced1ad04ca46729c9c66704a9001e3e88006a6af197c9a052f1a5ee527a973c66b27ad4b4602a93be91bb1294a0a48d18e924b42464c1c525cd231e32694a0918719449f248c180ca503245bc20b26ad22be0d6942e91471184a0e48a188b6505a44dc06528e1226621f9402912f1d249c948958e9a4e723b6c76d09911d7e3a4875e842f080410b41d1837e0742239c45908e507960e081e48483080c120448b88b6122a11ec203047908ee101823a8eef1d2c3bb477d8e961df23bcc74b0ef121f63a492f08eb71d243ad448d88b612323aec7490eb91dee3a5877a908f129ca5747e7908e1f9a3eec8470fb920d644d883490e3226c43e4867913621c241dc89b10cd0a6641d82988f8720ec3e147ad91321eb242cc89910b1219645b8864900f22dc4034825918e2092404c8d110111ea646887a890c32344430483791ba20da414c8dd1051224e45788c28fdb22bc3f647eb91821faa3d0c8c90f4117ee45185fa912322842fd459591261652447c8950b2920de4478594906b225c2ca4809912216521e2c83707891ea641a83c48533202414c40078f52001a3d0c7a1000d1eb63d68006a8df0714a3754b78cca1242a1ec0652879232e25188ca867b118c19e4259841609629fbc20927ed08563138214a777119c9dd53c780ca4f1a9ffc5db27fd158e2328562a74309ac9d0539188c24e42a5ac42b2619124e03b8492a71f11849c7537380ee4dca9c6c66127191f6e0e287da81f7072407d47018ea21c02152c20d05491e163a787848f0f1d3c3c347898e9e1e2212ac20b04a9094e1058252896f119425b41d7838a075a0ecc1c503b1077e0e281de84630824118422f841208ba115c209045508b6104822c84a3082c128447988c211e234dc7530d351dae3a6876a8ed31d343b447678e9a1d9a17fc20f05fd13ae23384ea8453082411441eb838e07aa0f8c1c703e107a60e381e88edf1d343b752e387f64b8a23dc46108f511de2308476a6a701d49a9538b80ea4e2a9cbc435272d4e663a79398a67701e499d537d88c24df2a59c3d907a60dbaa58c4df0ac94ece0a480228593034c011423f8c9a080c9d9823e85870b0c1e582c8a837129ca0d54af806e506aa56c06d277319949b3437588c615541ba42df8d1e1aca16dc63928b1095e13c806b04164ee433382db05be095aa55c06b04f2513a402c83b100952a62cc856484af095ca53c35307c952960e780b6a9471a3c30c54a184ca022c9d9d3b30cf54d4e105836b26a5513e105944ea80f19a4a03487791a221daa24c63d28921d8427693f30602041aa0dc4590c42506aa4cc45b2931527e9d185b101ee13aaa4ec0792679233e07985b08a43148446745f78c9217da238c45908e151d630f867aa873080c11f53e5840651d41679438918b01d4105836b27c922b631b94488bef22b446285f6910f082c443549b8052064c04354998a6e122a443c35d110d525e05185b0a92b01cc9a054938c3e4feaa27c66b289d4f4e34793d2a9231a442d8548f8eae3a9aa46c7610d6520ce0d48832a8af1584a2b548b900a17ec41d88a2a8bf01dca2f47078a1a16c2350c6a10e0d522632f849588c601b424a54878c5213ec38447c791921f1aa42c05902f203aca065463834e518aa41c01b01b950361a6853d281a50f2a40c1ab106700f404d41438c6620ca002c005028550fe3ab8e229067146ca1f47d591ba20cc1e247bf8faa22bc3df547f8cbe5012a3ec0eb02fa13dc01b8106a8f71bdc39d54798c5e0222a3bc30f09f6041aa3ac65109961222a39c60f0dad51c61a1943c90a7214c46488890af914be10588868a5714ac2cc852e88fb118423e546f8b920762a36c68328d717fc36b54698cba1a0aa33c3d905c551961e582e28fa723243e9545988c25162a31c55906c205b2a30c32d0a3a1c7218fc327063e0f92045c2030115051e0758146a8bf197c9b9545d89c616c2a2dc60b0c1a008aa15d42b10b15166023847aa8af156c2d8543782b206e2465c059286d227e465889f0bf551563638ea8a8a7082c12b54518cbe18cc34353cd8036031a045c6572799022634786b680030224000808aa89f0d7c12b544d88b200b4238544b8d1e1b5aa1fc461287d5096a1286b2a8931bdc3b08716a76b0a8c1f2484ba76a212aa23c1d302615116016856ca887080c32b834d047d5106318871ca87f012c23e543d8406196411f538b8cc24e2aa1dc2cb01b950e642c942b047950de22d86550a6a122aa1ac43b2867178c0f65431a6562152a17c51d065a04baa16c73f0e82198c264542b9132200aa14c61d0cf5154e2a9854f0b61509e33d8b951149509630787168adb116431484f508e115ae2b585a10ad9508e03c9354a8431604a0fc4df0ad1507637b863d0c31506e27b8470a83318f428c93a88ff711843fd54178caa14f42455415a7f6016445580870f8322643e05413834a125e034809a86eb19a4036849686e70dcc1e88374828b016c0f18144a74308049d047c991821f22a08c00d0012)) (q (ReplayFast.packedGroup 6 0x77405684c710d2219440a88d5112e1e34229842b1b0a573614982b0ab6f1764adb55b98a4a14a423480fd2b721312adac46b2b9256d426255cb8b6a0fc4ae586ad0e0a1d7c46a88d710ca1ed426095c908d62e9aae5c5b51c922f3c23580b52b9256d426155c987e216d405a95c7820a0742ae2c0db1be9570e2c295c18b8217caadfc3a308a956f63cd842f267156ee26395b9ab6a0742adbc57f0be556a606d82e8a5bb4b740f251c3903e21ca801c429200637d48e185f108aa0e64ad455b590ca1f62ad9c03f0135220e44188e4ab6319a424a55af9076235aad6c63f045543e687c81e3230d470e21490031bea4b1cacb8399072e470c6dc8c490e0656a474085d503823994259878d0f361e742f785e91d523a9c3a584270b760fd43ad88cd259620dc3bd84d70d7e1b346c282e907be0f8415082a32b5712dc2d8559788aa11343c6879d07fe10047328e811d4e344c5e684b30b761ab444b80b52b03235443284c6a38710a48018df5258e5604ad4879d2b2e39947238ea71b72329459a8d130d7201fc3568213238653f484255a98852114c20095a7979a569662481f31669565e3c6879d0bde39947238e811d4e2cd468985790aee12cc2dd86ad112e3a4474d88d509be219429284690981560621490031bea0ffc22985ef18925604acac0c503b9400e963842901c2038c73295950be21e742f785e920060ffc2268399072e565c7238ca5166a01fc8298e470af215dc7488e9b09be1494294937d2b360b0aad1c6392b430afcacfc29f0d65567629485252b37012ca0e5569809255a2accc1cf227d565e88382c50586029414f863f07be12dc9d18718a20f18dc38c90c38c1e1aca801d10701c2038c73295950f3a17c4ac286b920060e5c1468249067a430a963c42907224b1a801d5950f3a1ae4ac29003073206e40ac916121855656ac2842908a611541ff840307320e5c35c9003979a2cd4723900300fe3292801cd13016a400cac9c6ad1d4d56460248228a20f10a4ac58455089a17c43cd879d0d120f2c1ff8401220e0384071952b2b223992864c4272191564635c90c2a19307943bc81350e460dc2861ce471a262f3475380b50d5a400c86484a32185441e35c8df51cca563c62486d91b0a344c7408ea71d52033436686ad220d563e12182e2ab1b1ab42dd889711aa219426384c1016a11ac5e1558b872e1a22ac4ce83019a361aac3c635045556162e29328ab0703346325581966a07cc5e6557f8b8a07728b0c07726d1411e214839908a140968b0904700ca018c8125047a2c2411c030902ca2c3015402b805922c14ebe02b84a30cb2021c9d7848aa7df06749f7557d8c6a55ee01f822caaf318c43199276aaef1fc400055758b32144c9785573808604c40e281d50b6155c636b85ff0d0155be31a93a6a5af01bc96b556d8cb208f2ab5c0f105fd4e4e03893928ff314743fc548380de520c0b9556981e604a2ab3c5db0f0d506e03993b8909700a4a4d884b2835533e27d94ceaacb1ecc447470780e21c1aab1c64d273d5586021944702624c1ca0b555f8c1e1c72aaec4010899556e59a8b390f1e2ceaaacc7d510160ac2aabc1ad025955563049472aaa701dc2b4553f8c8254faa98c0492a61554613d8688a88f010ca23400583c60012aa7c07506ba514aaa6c0490c7e0cc4117554b910214faaa4c04708f1551e05185628d2f1a5c1525545805a021aaa1c60f0bfe1c72aa0c0ef065204baa9fc04d08f954f645587c1010915462a8854b0b611f463e88216aa77146c9c855398c825162a9bc63328b11fee02587faaa6b131ca99c865111d54c614086352a5f0ca41175529861a54a2a96c07726e954ae32f833ca77b194c01393bcaa5318ac10b552785e60dc23e8c7d1020d31de1a18c76a77b0b3c04293bd0479549612d8688aa47197c34355218cc21a0aa8fd3af01055476035809aaa3700fc14194128b2b21e42ca55198c7e08baa8bc661271154562cb8568aa2717f49b35511880a4c12a87c11f25a554360a680fa8f8f01a40d1809a80b710ac964400580b61f1c3e98005019d542e142809aaa1313dc23855078c8208baa82c3ff089a540e1e982c4aa03190411654ff82fa214ea4c853710a553f601f82288feb00dc22c80eb000e51f23e8c7d10fe950e6326826704790c1e3dd87b926f61b6c10b8b45047a50e41f88307052610743d494fb90560d429c9c2e10cce4d42383c2e12725145e28b8706a933018ca4c53798cd64de2a7cc39908990ae615c8693014153de1798332a9eb19ac12a54f385461862a78c5390e5530d645386748fdb078c29e8c348f971fb43e554ef8c0e1acaa76c697014302841525323a64619d2a75c42f08a553a62168452a82b198ca0a54e78b42149aa72d3131e65538e32d94a0a9c313dc0be857ca9bf10d41f254dd8b861d9aa6dc3cb03b953661968524a9af19949a054278c9612243109426a9ab10eca69c5e325a9534608980faa99f18a423854cda35614e48da54cb878e0ddaa64c041298f18cc23d54c583d210cc21b8250a987100495f54c185ea03eaa3dcd6d028234c2a18c65d28f54e769ce91a4a6df50c4245467f84fa1a1233ec1eb0b424dba2fac67f0bea19f2a5fc5dd03d51fee29187faa97b01b49b454bb9c8205046e8535780da4d5a9b7c1e903d60f441e985a301f6) (q (ReplayFast.packedGroup 6 0x1a7431d84ef063212c42598e671c561dac2ec832b09e34e8c38e43198e96134c43683191cc913be064958901ce115c3b5431984220de441188611012130423584f109de39243b5832b1b3e0bc418c4299822620541ff8e730b6617bc2e085c329d257742298e931d06399c7248eab18963ee41e985d3096611acac484d310da21842608a690985044e40a83ff1ce6400c08985b30bde17042e295dd08aa114c36c837907a60a643558dbd17a237b474a82f107ea1c140828317104e20943da88d303a21d7c534c0ad0d3a0b12355c7550d7a36e45e68e811c8e39947488d850e0a041423586cd22b24e4493d4299902a044c2f7845507fe53a42e29592822720541ff8e732006044c885878d0be217a475483ff1ce656543558de908420ffcaca9597054e36e45e68e8114d229b47238e6518920bc40df85d3096610b414c8df51d22036cac68d8511be1b2e366877a8d5707840e08ea9084e175c3558de91cca465c3bc88df11c21ec45e68e811c8e3a6c25995d72b1a3a42355cde91cca3a04acb82a7096657a46dc8bcd14d229b47238b3505e20a64748958d09be237c3bd87790d7e1b343918d850aca10aca5a829b05ca0e8c297429987ea12cc3a4870508d64b8c46688d525961f5441b88650ef6136c26084c30d921b3436586ab01620a642fd510b902a0ffcaca8e7320065774a74910b1d514d762ea814109064d740f2510b87fe114c2098e732bd257ac715910b1826309c61b8bfb1886120c25985d30d9a1c9c729ce53099957ae2ec85f30b062cd2885c6d90e7e37a48cb910b02823a6a8cbc7271d35442e7408d850d9a03348cb948322154b7696e84d2abd32f34af3c1f3189156663038680ab2f16ec2df8bb4a9d74c7418b4113902a0ffcaca81132bcd13ceaf48bba8227400c6f49003102a39943c685f10bd2044c1ff95951ce63a042598e911d522f342e9842109e653ac1cf9309296a10b46c28c490d9a03348abc77b10de134a279c3fb037e0ffc7398ea90ba6391c23584b30b761d24af5915710be21a443292cb106e1f7446a877b09e61d7436681d10d3a36140569304a2af0ffc8ab84c3098202b4acc869d05860b1419483d32b2d57ae2dd92e311a6235443c88650a0e455c26180fd2b3127c616280a90d3212da089c1131d010b2619d83d90581044e1ff95951ce612cc0898ea9179a174c210958d11be1de43bd87230e4e1afc3668e9b1b0a137c2b2842b05360b94964852e822712cc2dd83ff2b2a1d247398ded1722174c0df95eb022614a429584d72a66455a089c9f113de049c089811f15f20b240f98c12859310b40f68df500de0b22af5c1bf0b761d241ff870325c6233446a883710ca135c8ab8527023e0cb457c844d03e610b460955d587a60b028abc46922ae1a74260558da59e21842dd8749037e0fec97188090eba1c0c26b869d0a4a455e234937d098602b41614fb3902a0ffc73990032bba53a4adb8e2a9ce710bc3cd8452902b20547d9878d0be21e742f786b91d4e39941fe85bb1ce60494689889711aa219474086ad0b7612ccaea4e73a2ae077495f80ad2722045ca758d130b761ab444b926511aa219426384b31c6a11ac73951579d02455c46a88650b7612cc68986ad2b1a131c05a8ba6a2af16ec44b8d129f6720541fe90032bba3ecc2e095b729d257ac26491571c55397e2698e5390de1df2715ce691baa38ac7298d631cbe30bc20f85d30d9a120c39380cd0efa21bc26a55eb8b8256dc36c842f0bb61e1ca39d42d0cc651ca092c125257d455e2648fb30b8220541fe88950d725774754915724523a043668d84abd31b345bd4fb3902a0ff47d985c52bcf53a422a9593873e569aa75cb351c8e15e4748525f8d5a2f3a7f7c87f10bd3ece801881507fa57747d98fef29d63aa27f7ce651fde455eac98d129fdf391c3b886d90e961ae46898ea71d02361474883f90b76174c25986cd08d613047f7927510be21949c8883711aa455c279875e9f733a0c3668d8691cb20ec4724fb387fa1d343b5932d0e1a1c44381869d0d6e11dc30886130c0e1a44347876d0e7a497c2ec85f30ae2160caf28e471d023a4473284b30b6a11ac260886310f213f426b85b11f723ecc3b98fbcabcb392c7428e691d2a2cdc25985b508d6130443188790a0e03f408092bf17a1497e2488ea91bd2497c72355b5906a239292fce811d361c9c24195e324be358c2358d76902b400c40a8de899d7120c92e4815902a170c3ce84030ed64cb431b86b70c22184c3b68ea9102a1e7420185c30ed64cb431b86b70c1e33ac38e4ff3816a56d2675c8150f3a170cadb881508061e742e1876b265a18dc35b860709223a6c801881508061e742e1876b265a18dc35b86070c1e1844309876d0e7a10843a595dd0d1e173c3938e812bca367c6758d552bbe0fc417882931fe64f7c3be55e59b0a578e36695e189064a62aefce350d9a3552aeec42b08a5576e21582e8abb3142c2d84815902a3992aebc5d309061c9c2b984d90a7d574e2e294c2902b205475355cb8e4e1de240ace811a2636e41fc86ad0b7612cc40a95cb2ba61d7c46a88652bab131c05a8bccaba712cc3818bcd07f21ab42dd80b5098e21a443287dd11aa074444b80ff0f1a3a4459a85c10b0a17cc2d095b8aba306fc0e08b4eab9f0bc43ea481587f21ab42dd85c50802) (ReplayFast.packedGroup 6 0x44921e2c11703ad07fe54b8c290fca07fc3f584030f3a57746ab87eb19da0a4c21185c308061e74996876b0c6e411c0e086b70c22184c3b684551752374471b8e4f073e0e8c1fb86c70e9636841e28c88905b108c36385d50966033496e44d3819a0b5e16b91c309a51fae6768ba91c9a1fac05a8e2c8fd738b435385bf0e920fdc0e087eb1b4211b471e85850b8238dc2ea84b3098e217c432883711aa135cafb87032b711fae35385bf0e920fdc0e083fd073e1ef46ab842305265734aac881310220bbc3da88d503a257dc07e882c8f7b10ac984446d87ee572438287dd11b257da0ffc175087e073420081db0b8a56140ff92bf017603043f58109022e4e443de8e2d2abe33b435486b908d9557e3ce876b265a49de31b955f0d6d11b60ba8a25144238f471686bd1b423934011870500a2023493b909308da020a54bcc290fca391cb06840119da5614ade961b1c5a393c54b8e4d07f216ec3c7875d119a4b2cae88e36952f393c3ce95dd1c6e2a5c36c8d5701c25842b0ec79d2659586e2e284010d4e1aa4b02879d1c5d58662dd875cac2f0a4caac5615848a09341d556138df613aab08c0cd21cd583e1ae8075269958366148b1103e62ea2b05c1410efa582696681e4ac0f1f5440582acac0b1a7435386a9265a38bab01c07504a1580631d822aabff08d416855b78b8256da18ac213055a0f0418a48718456209e31f863b0edd164e18b8821104e1f5443885930a0157de35685bb0ebd225e207932c901f16ec44b43bb87d657dc41f8447077a0eec1588317104a203aafbc80d104657daafec705200557ee25984c6abf31e4caf955f785620f0418b55f58c6e0222af9c41b0d8620562e98814abe3176c3c555ef90f21402af6c24d27e157ae1c38f16abcb1a3c31b86b29bc7174c6f154f9885253e23adc3f50e0a1d6a3f2c7e51851150e44185429bd7170c20685db0f2e10d499687870f121abc6f5558d81865632aefc29b08720ba2ae8c5d5084e378aae2c387088d56ce10c8332ab2f198434055938d8a1deaac6c0bd004520d641a88d6ab131a94a5dc44725d61d7298fd5af09814b8e25984c0817f171405f527b8bb61e5c2f940bf8fb64afc02180bf0212008a885c1ad0be5430e178900387ea53ac3ad4fb98c7a11ea7d9c66704a539262e292be9bbf102c6ef4deb8cc604ca3f2c7e51c9237dc2058dea9d3b37ac6fb4e498fca39246fb4e8589c603ea733c25f2399397e1268e5381b20b8a724cddf1bd707d45d44de38d861dea6efc5c52b291f961ff8e730fc9376e2ea80cd03c9375615f8dcf8c7608ba6dec3ff1ce51f963f28e4e9b5b08646d68761058136b610c833498870ffcaee4c1389be159a556c0c5264120b638183368fcb044c1ff87e51826411c556877108aa0de41cf83a31b422ea46e88c8905e257746ab882d0f1e39342e18e2d0b7a310c2c181a70e7e3904a5d882e9887109c0e085f31c6e176425982991c81309e2ec85830be5304e5568c12983312cc2694c1397521e7472685bf07f6391c3c685d7084e38dc361877b11be4b3c3ae86a51c5920b62eb84270d8a08d43bd88e111c620b440d834f03c60b625c8c07100452bf63628814955b0314ac24a978d8a1b0c6a7482b8c02430a3f2cb1102ea07cc3f2882a94d309fcad9482b905656545d4482f8e4e45c2415c5c51751205698f877a8fcb0ffc2058a970fca07e40fa8aac8fcb2bf40f98c188d57177496f458b8f1e1a9c43e93fd05590f161788235078a14ee40d82d286a3100caee4319886e5712166c66909210a6606685d50e961b34269886d10e61ecc40487e711c6079429d877c8227400c40a83ff1ce6044c14c9595059a373c6ed8dd51bd637b45c884b30f3a4cb43a585d3037e16f4aee94e908a61a7469b8c130826033436684d310da21cc3d9886110121f9c47184c103ca1df4235853b1bbe56dc6f142cd902a0ffc14c959502260b3418c879d1cce16f45e74319902a0ffc14c9595059a0c642c58e732bba53a422984131f6656dc2de8bbb14d22d3a18cc319176a16e472d43198b6a16f45e142cd86323a4440a83ff02260a64aca83190d565774a748453082636f422a83792ba239cc44a8fb32b6e309c7428bbb186e35bc6d68e790e96465c2eb83f305e205041a8882b105e20b43d487e511c20794166877c984f12cc5348c4d184e2fec62191970ba61b342418e529c5721bc2664a6994d217547248e2b1aaa4d746be4e499c964d7474f4e2ba32e1b3472f4dbd9d06399c7248e931b0e312c25995b7019a4d7474e4319902a0ffc089831908a61aae3ce8ea6863313b414c8113102a0ffc7398413085610b418c8e691d56392c7428c4d1b1212cc3ce876b265a0334381869d26ba3a7c2ec85f30ae2160caf24319885a10ac209811306321e343ce8e831cce312c7dc958909e7174c277c4b322ad0c66216842b102a0ffc14c9595022613bc18c8c4889df0ffcaef8fb909e61dac99687030d3a3a043668d63096611ac260885f10c621fc43c95d71afa17642f985710b06141c0808ae286333a042eb881508aa0ffc739842b0db210b41ea83d309da0a64aca811320060c6405680e1018611e427786ab14d303346c246ab896643c4269846b10da3924430932d0d3a131a277cbb51c5617642f9858303e62c5218cc5d72b2a574427682bf058a)))) (q (q (ReplayFast.packedGroup 6 0xf540e581c70c8a196c330865f0cba3df47a182e51eda3e1c02b94851e4e2ec42988c6b034e504419f943d1006216424684cb2c9131ae7c38f431e0e3ce41e683d507b63d8c199828706de0c2c1a28c6a976307241ea83db038e05ac0b981a706dd089e0258f0700823afc0128f7103265014330865f0cba3d0c7b68f870a6a4eba045c25b04be54847a14003ac8a000c7b4804d00823ce475f808b04b609b412f8f751e8618cca90408b879a0f7c16296451ef23b840018f69044e01340258f07008200940458f751e7208543fb87c11d7e2ec45b58f6d00b212940424b6ba6e62daa5d8cf751e7208549bd88a70c4e3afc3228bb1094a3db49dc8f7d0cef1b7c33b4bb19e720aac75f81c9038e2ec462c817502f258c40b48f268117013479c8f791dc208543fb87c10fde1b6c0258f0700823afc01281c71a0650147b686610cba01647a18f87287a5214045833f1e4e3d8c0d394109a07517c5b5d6531e4d089e0208ebf1ee2089c25184ad29492b4e3f88080844f010475f804b1e0e3dc40c9804d1e720aac0e285a70b5a2ec412d826d04d2097c1138f751ec63d0ca27938b0cc23e1c2b48f2728a614e45b58ad31a0604141ca8cca976355dc10a422780823afc0268f390096167c2d6852918b209b412f8f752a2e3d0a001cee11ef259141e683df058a167c2d684690c4a12fcb2c82ab1e7200fc0248ebf1e0e000c7b88527095213dc713400380923c1c01f8ebf08d200940e2859f0b5a089ca91846f1092213442886db0f8a1f0cb2b822b0c7e3e0429684fb1b462ec407f8002acaf0124783803f1d7e07240e3825b000205d40bc81911e4e3d8ca08816b04e60cfc2ab8f43287a3db2a91c4ab093e5296b2b8f74844f00fc75f821f044e5294255849f1eea548c7b654a580923c1c01f8ebf004a11bc42688510f8a1f0cb2d80038106000ca52565b80923c1c01f818b1d7d59667708f79097e0f341ef82c519f1595e9ba8f6cacab071c065565380aa05e404056518cb65012b27c6350d01593603e80e6ac970d74a08414780aa05e40a3564981ba3bc2b22c3cd07be0b147bc8ee12c923ce415581c90396591425f8f6908c2008c302847aac933b847bc83cd07be0b140e481cb04124e04b2380231ed2118c25f8f6d1432127424f8f7505063afab23c1c9039608b41048603004559160e481cb133a267c011564384b61a1244ac5c708122252b20c32b045558fe121839b051958f608f83a1036d58ee31c86370a4958e63a986950b6158de2e480a7013e16c41e781dcac6b4c840218e3eac6705740b18022ac630924145562f85420ba2b16c70d0e221862b14c4330bc205940f656278c1217f438e4151886605440f456238bc2054c0f55609899e58163d98884abe717840a981ecab03109436692daa63b10cc0b081e8856b16a42d18568855f0ad41da82ae83ff1604b1640cb985207fc0fb80cb162112f63a4879509793e0e2db87050ebe4eac7c151c38d2212da874c40f0ed53e0e26c85750a0107fe0ff8df69ecb16ecac095f69d3b109cb0448978b96225a71fc5cb2c09366e1f595cc99d30f2c1e382451ca50c6e98e831a85d7177c3c342e785d60f4c1734cc3823251ba1e2c4070789032e0ff80cb1bed1f9626c883688834e8c27540cb985207fc74e95f31c9e30a471b84191b361f94220879701964bec6768e472c523932065cd9f08821e5c2e285f11c7e04649c88109022a4bec3c681c50e9e176c97b85d5038238b425980cb2afe0f241e392d9088633b47238e3d1c82393435485b509b21d2425ec8350eb9110e39b91c2819738b435c81750176039407081b90886032c0ab9622819745840654443a3f633b43568e4c81971af406590e10a6643a2065c6bd0d7217540e080cb088614cc829802d097914ce27a8e3c897b18a435c80830f764caca228471242a330c3828e4c888738b425992192456416c7c1920d19d2330c25e8625005a132c29983871012237472388b30dd911062ed85d50832367c2e28175038217cc2c2858308863d942208e2d2c4e030407280e108f2417c90190eb005a078c065808322e61eec0d0932b2c0a44bca6786bd246d589e2ed93212afe0f1c3c486bf1c8e23447264f65838210642ea85850b0647cc221c445088633b47238e2d1c7a3904b1384b30d5213642da8e4d264202b42638f652a6558b608c8526ac5710c4a59c24329660b92af9c7e519da38dc7238e2d25d31aa4afc4e3f837603940ec4e298f3e17ca6cdc1ff1852366c74e8d9f8b8a4ba26cdc1ff18521f94af9962a99d333a471f86a91c51330e6618d9f0d52366ab02c40f257d57ce6fb96050f1a1e5c6768e471c5a393c71b86a92be558162e18e9d19da391c20792bf2c0a06b471b95f924f6393ab15c1ff18521f946fb8e4702e210641bc8e4d19da58a63ca86a7088e20fc967875d0b7638b2b13c7950d4e111c41f92cf0eba16dc71e56258f161e7ab06c42f0f365832b0ec5c32c3907fe0ff8e46ac47288401142538cd6094ab10c4e701f54c2e215930aac3f100c3ce9046ac37100c3ce8452ac2317cc2cc8568ac17175c21387272c15442e2e28401257e10bc3cd85db22161142b06c3fd073e1142af7c07104a156e614986a9016a0ac2aacd5ef11a54b763628a96a38705641b84a97884e175c3bd47eb8bb617ca3b6d0af039e) (ReplayFast.packedGroup 6 0x39400153638392072c105807900454d169db8b449fa7097c04249038392072c4814fc180ea0d741284fa98b0612427c3c7ff26cd3e0e0e281c7183a2e645a481f7153130767c18c1d03e62c027c1c1f903ea2ac277ec00901b93bde5d781f518553bae03880dc9dcb16fc1fd875c9d933dd42528f6c9d8b000c77e80e7176201b477b849d1df123fe47f81f312b9041e7a182671ee9001e00381069d633b94775849d1dcd368e06589619b46258424e84a71f81368e7d18fad09423ea24b0c9611f893156301860500452ec631c804108f52dae27a8a5a93373b947c781cf06523c324b0c49b1fa524e601f96469223040c7c1490f8392072c23080410045240e104803f004523a61868c5491730e8414348a3832a0002443d4690ad121461e683d50899212e14086888fe74d1435a47ab9a8e2fec0fa8b7a8f4318bcacc86b68bef1fcc05c456d80b24ec446543078cb61b4a11fcec9093a3b1211dc3df07aa072c0e380dd26c60cf20dec7bb010104e631c808881a3146423b408b80b2122a012c68f2781000e0018ee101163dd406880251ec604e475f802704de12b40cd80010f761f04995937b115606f423084631ed23db4325939e837b06f47b486210ada558c9cf86491f023d0c32286471f0e18dc37b820b29463df20dec1c903964e043d08f390046188c105867b0c9a3d0a09cc08b1eea03440019655094e2ec49b940af84c23ce2012c08b1eea000c068802526e65952012c0af01a215c40458f750b4e16b445c80251e8604e40de85692caa128499e8f6c837b3e1c0ba85710392169c2d681c703460d740b98ebf0aca12b4443825b10a2000209cc1c729563afc25680ca804b22e4012817506f23ac40de864d16d6228c79381a3033e3afc78384ad00ae000442587c11ed222ac0268649060e3ce2057c0d101163dd400181c9038e02bc0b58169067e0d741b08f431f0e08ec6d188a3117208fc3248057114e3afc9958138847716b42b885a70aca118c7c3864d0a6207240e581c726e6008c1048f390c46098411f85f700ba2014778943b047502be06881c903963c9c3d588e908c202bc011820b1e8523a62b881c90b3e16b40e58f69026e3c1c29384f702fa24444878022826f07240e2859f0b5a04aca6c8128815f3c9c0458f750c9a000c06887ab26e63b841ef81c9079a072c230938100460afc79c803104c2018410181c5038e240c4748939133625840578137027652ba9b9c4a726ab50747b447ab9e4e03440458f7500061eac7a18b6b96d6368e25684a71d7e2ec60208f6896d7228c32688b90cf6229c455932b0f8204e475f81870001228e13082671e7200fc75f47ab9e4e3dd44518041007a52ac09c8f691e0e3e1c42784a709ee05f429c87aa91472dac7b6866d1eea22e40128f270ae2169c2d68ebf095a061c4518f69176215a49a04bb1a89e096c13980011e721eec995937b0ada11c410b8f8109da0c0431b87429147061c02a84ad1172009400785a707aa01340258f391e0e09b4075949b0f761f043e7937b1156085c1888f810c923e1c37b835f2892228c39e868f0f112dae0128f271eea192c250949900c6215442d932b0f8604e475f8187010504e6020803d1ed2211c78340d181163dd47b880d102722dac7b68bb11d7e0104635cc6b1ed12ec612d802504da09bc252826700b23ce47b18f430092513c7838f87176205d40d38f272a3e22825d8c059004a071cb258f27114205e4a8f4b6b8272022c7ba8b6b17623afa5b5c13901a2022c7ba803f1e7209845b54bb184ce2dae9aa8f428273022c7ba80d1117204e40128f711dc2000c1ef83cd2caa368c75f84ab094a3da47b6804d00960afc79c8f0708ee2ec410b87f70f822dac713c6070d6d368e020803d1ed23c1c24e8f6d039e038c7788093038a071c5c28f2702ee33260f18a88970b07240e3855702d522e631086231ed2013479c48518f8222ac324c6490cf51f2611182be8f4301340258f3927423c1a09cc0d1004a003c0088f7101163dd4770800307be0f340e581c70c3617f431c863b0c6e3da415f8f391f0204e43d08ebf009e12ac45c84ed268e11c442887c30f5e54a47b1808500ae01543e44af180b2015c02a8f6d1e86221c79348b99eea3afc2558f39038a22e43fb82172a520c04aab8f6291731f04042805900aa3db49b98f268f433e0479c8f69079a167c1ed85ad007a3c1c296833b09f60c4404a8c7082733ce41008f6908b23e0401283cd038a167c1ed85ad038e096c135826d04c23d8c75f8f43035e00f4a55954f1e0e14b419d8f871e4e13ec18886f301d62e146648c0715e2521c05781390f4222e2681c25b04de09b47b1952f1e7103467b8808b1eea000ca0e8f69039607240688d0300450346001941d1ed21ffc0458f751dc208241058f391e860984b2a849d1eda4dcc9dc833d1e4e3df4778806101a1340e2318f6d18d71274b2a4bb18a36146478383111f01089e131819b010d022e04582270fff07240e5945a8117549404547c99e4e583c7a1467f8cc219fa045c08b1ed23b841ef83d5044e196c330865f1efa3d0c1728f6d0f923afc04a86888f9301940e581c7093e4ef4b244227a85e000a045c0030c5e0134020804b1e723afc045822717625012068c653013a0b3c11e87ff0f92034426593671ed92ec67838ebf07be)) (q (ReplayFast.packedGroup 6 0x20443ec484390ce210aa52c07504a9528e2f192dea9371c5c19b5487ac6607b2038c8b700e2534aa35c5fd28d5521611a8381238951ee1ec83cb07be509aa2dc3d907960cd2a27c10b004551260f692f902dd511617b8700a8770cd419b8049045950e617a8022a75f1014976930705ee186239ac735275d5096172942505d1509e98394f307c950960389452a80f18042fe8740858f0b1c19d53f787ca4c1c14f8618a77b10149de53f1803605ba9f7c6fb0c314f4e0358250854b029415253cd9e4e1fd49cc53c984460b0a9dec2c1276f0c741f253b18bc610ec3c553af8e5e186279cc5c91e714e862708524a73f10cc1f24125880e04929c5c6a52c314de61508f2c858f0f641635373880e4afa9aec29b0581107e20f935c95fb109457e53638b5255d22c5c3fb0b15237624e88dc9de312b47785357838a58da113c057044d15b6251856ca6ab1274a13533d8c7a11da991c4252b2549ee30f8648888710d4221491187ea24420ffc4df03fd230e0149652847f230c11f50e9806e54223bcc5d70ef11dde21087769fc30194ab64b8580ee2e127e2c63f2c813eb631795788eb716dc3ad4fa3806e533a7cdc06927dd3e5e1fc95f69f27102caca41258b9204927c7c5c324f53e1e2ac93789f07118ca0348a180c622827b6c42d1be93da620081da9e0718ec7814f6388c64d8a7adc04d2a013d4e201961c9e9f172c8744f4b850655f27a3c04d27ed3d0e21695f29e7f17742c285f29e7b4df416d82be9e734afc0ee809f26911de621387788ef7090c9f847778b9e572a2c7c5db086a1e1a05fc40b017d0d2e965877b0eee163c1a587d4805f0f4c1e382c0800f027401780069e5b10c4ac74f278bc610ec3c34f11a5aa032a786c3d9079208641604b9185ca0ba404f8b909e0f10eca5c4f03808a0aec11848dd805a188446e864b0c424fec01688a7114a4cac5ca84710aea022a1dcc25903d90ede1dc83b7111d3be62e684d92c1215020e9c04303a64f34a234ef580ae50e2778c62126465112773c04101353b8603480ef033a05ba764c13d027e30526d1c1c90396368a758c68f18d719943694b278c6e5092461c4a509563e8a401c06f01b912261d1828681071224041806d164e3e1a244c4891d7d020e2448ebf01063de45d88c6b1ed9020e0418f748fff019446140918cb2019436d93c90479020e7bc862f2b2e3de431793a71ef218bc244808301211f0e01c862d168902461ef83d505ca3afc7b68f431d620244001803b0ffe1a02048cf6d00ca3df40e3806700d23bc43e18f2709960b3c4018bf718c62164048848d027a2b7a758c6510cb23d6a244cf791d6212247b69655093e4d52244c48915e23de2762c0e100053ac67bc84890012000c317942f0c0e030c35b4af18cbe50ba244cf790912595416d8af09b47082402280229a070a9c063448989123b24b2a446f8c4211ba578cf7509563da23e1c653047a0b3c7784489800601ccb2640af8d1e199436b40839ef2096ca9280af020e1224443800300f25494057810704b61224443800300e218ec0048939045e0cac03a8019079a167c1ed85ad1eda3bc404184cb1efa1a3c33393c10e024f4c3b586b289133dd41368f38815f02bc75f4083aa4a24e412d8ec91e4e3db47ba8af104da192c79c84890c76221c42d80031dc21f0c00480270106340c0bc8f0692733dd41378f62910f0114443490f9e863ce412f8ebe92071b8c748417d82b206d2057d373011a4dcc036806b00ce0f540be83cd089a243c7c180af1de23d8c7b684cb1eb609947f040afa6e601b42d38067121e0f541ef806b05c605f41ed80af06da096c2d681c7294219742b789031e5a3bd47a38f9318aa3e6a481c5a7015e4dcc03685ad04b6528432e856f038e032c1ea817d079a11340338f8312063bc2487c3d502fa0f342268f830d1e0f540e3937300ce0f7c03582e300da02bc2d385ad0dae1fd432d856f01964dcc0338ef1176201b40be89031f2e3e4c24e8f8e92074dcc03680af038e3db4793848303c6060455a48878c760aec11640af84b607240e58069000600ec49c8887015e082c487802308c6125c0e381a51b45221e03480030076266c3ff964282fb096c2d385ad038e05f40d781a31d62221c105944f121e15a4481933d1b45240e3179520910f05f40d181af04b6169c2d68ec5120618bc443935692073ac47628463120602ba762ceb102fa096c76280930ffe5282762c17d035e071c0658bb112c13ac6046817c8fdb132c3f64cc99a6a37643668de698ab0b3c265947b17ed05f60be937300d23c9a49cc2bb127105f60be8b27801200ec001499b8392072c62a40af9eea02bc7a147f58cc61b5a0bec25b17620394001806b00da1fd431d822f065205f23fac25b0d12071c0658f751e863cf424e8f3e82fb0394001806d00d6038c5d8837904b6167c2d6863b08ae08bc296817d1e0e04d412d81c50b4e16b40e385870ade51a406581771d623b140e78cc882fb000c02881350b4e16b42b38f0304063dc4180817d1df23e8c7888ee7013a1fd20bec1c702fa3c3424d80ca82fb14dc0e2817d164e266c54d4f3f9f8a098479f4f3d9e7a09847d64f038b5a167c29385a7026a159c7a98f4f1e963c0c593c53709ee05f459347d18c560c443e852d18cae4b429c0c0e50589034631e80d0a6e7) (q (ReplayFast.packedGroup 6 0x4922163c2c708f1420e41f8446a0df498c837972521055cc682a904f093a4142b97c5a90b3614a2b96c4090edd5cae079812aae4f0824b9357298b961dbaa68c4e329a15c8e2718172a73f071c9cf5263ae46498c24f9280ae4f08341605725893a41e2b91c4a50956495ab90c69d01055436273950cae3f4df423b93910c7a0ce2b8ec63308f95c6e3938e18ae330fb41f58b6e858f01341634323880a0c8a17ac2f502e55c5e204962d0edd5c5617a83dd05ee5662b85c5270a521c5423d53b784124edaa68c2f529a1576630286130d75543617a950ca9bf0ca4b8545158a2a5762a27d3b1087612640f653f7880a4fda9dbc20b050d0b2620282c8a3b718e423b51d787a20f1c19d51b9807a513c04d51a385ea0cea8d0c03d0675467e08d804ea093000c2d84325864a4eda820c74f05e6537a81ec1b3065206e281cd041209240f4130826d20714126820826f04ca40e281ed03d04ce467a820d041209209741349038a093475c12f9066a08346e48d18263208140fe8ed903f04c209b4824503fa07e099c8d051dba382420c12f91da858f1014023804b058d5c4e1ec83cb06755c46b8891c5239a09bc8215711ae224154132904cae23099c13191e8ae1f1824275570d85ea042c07d570ba6fa0cac2955709880e0714a1cd30728720f92b83c2cf242d5c1630485fd0e2d22e610c88b8ae0742b415591aaa937599ca4d5701a2ce414c0bc9122a7e3004c9f84f658d5a0fe47b256ff8c2a182c3a056fd802a002409856fb8c2a180c38e50b9a172073c89b55f59e9e57d444b4dcf858a01246e756f9842646da157c6a9016a0abab7bd323261e4e2ab7ad30f0eb95bce17896caade32bd4ac881d6addf0f941a982e2addb076c38e56eb8c7e1c620ffc5c903fd5ba62e481dcadcf0e5c1ce82feadcb0d841d4436586ca5b929f7d2f727de16c2b72c0f50df9087e1d0821f012e0a1a37ec6fd05fd5b8e37287572445571e1f985b92b8d5b8612893d300ea06c2b6fc4d910115a960a596a4adbb21143bb44ef8ba61b0c27756db87de0dec3ad92eb1e2d5b661cc8454adaf0504b4e54878bc2521a3bec26723a91d66210877c85530fc4154830d06061d62b6ac0ad26415b4e16791d4ada30fbc3ae54eba9d61d7ab67d05320aa128482856cd89ce03ec1ee85b0a21b19a488656cb85260fc43d4475f87ea1d7ab64c6d90cdd5b1e71f9635025d0c2640687a906120ab2b62c40d07c95b0e15f868f2d8318ec35956bfab5e57eaae7c41d2b9d5af639b9420ad771bfc27382fe8e03090c218931a89d313a438053dd88421df4393813f27b95ae6af9873ead6f183430986d2a0071c142db810320051df62e7877cad6b0fd49c556b38412082c14456b1827e5a72b57c42d2d5b0ffc22956ab8dee1cf2ab1c4352ac55aa632f861882cb10cc0b256a78dee589c39e56a585f21deab51c4e309c20bfa16ec3e5014b0b7405256a1872e1152b4fd3991e4e4b043fa569d88421c9c9ee87768eb320e446c87588fe718dc3f942d9857e18ec16c569b85f20f92b4cc635045d0b6601f822e85ab0b641de82d4ad2f18d416156958b7e0414afe5693807a04a2b48c5fd0e315a3e2108de2aa0f0134a83568d85221f52b45c2c505825a260229518ad0f106c6f142b187d60ac2b42c009025550ee204943b0edd5a0e20487130b8e1dbab40c361276159ceb39803f066559fe26295af101d59f61fe93caacf73b6c3728ed2acf3183c3038740acef083410582e48dd322d437453fda7fa1d62b3ac5df0f15429e8f591a50556429ab39c3332cce08b2b38c24705cd1df6393877ca76b1d4c9da504ba0960b9a0b0c16102b6008ab37d66b00ea0b8ab36c4df02dd59ae17482e30d2f199ca2940a5814a1a5ab34c4e70b61599e199863f066d4e7e179939eaccb16ec352875ea8770cd431d943aacc7439415590d4acc300f4095434b884a205c1a5565f80de05a20b2c5e102ca07c2825c66b0e79411613591cca073411481c826b20955976b2394f506e1596e2d5859d0a4d582632d9608acb3139c2b35657808604aab26c5cb1c7e0cb43b74e67ac9a46b47339054ac9b5934133826d2339455e2e99156acab019c03582e2abdb0554af6432387b20c8c16056538e9a10149de82c10b3e0cac3b75641a0be475412f91b6863b101418e9640ac9b40ec1309042ac97182c30886d280771014111803aac93004c128493992723afab23c2f306d9591636692baac8744bc0bc9172ac830adc1f25637a0b6417c3ab9056ac6307b403792d4ac3b23349658776ac333b047b3826f1eed583e0348168ac1319743c555f787b20afaae5c65d0e79566627585b0ab2b19743a086010d05564e034816e807700ec15f558f85d20b8c333957d80d6514a246c6c7091955e690b92130dbe4852966d2cd152d4ebe21c93aeaaef173c99152f58aea4bd2abac13503d90d3e004825085a30b441e0834e917b22f438440718bc610ec038556d87b20ceaab1c7370f15555e08f8338aa4b02b410c82c2aa470e540be53af8da21b3c9d755218cb618626d6c4091b59547e97b81328d97174c3655517808e149aa84d4230ad5540625984831df153ce1079438a9b31d4c14f83e4a9a720ec262434b86960b4a9d9c14f2765533e3538293055952e60a48e84a813160426f9408a95f072417a92ec8fb3) (ReplayFast.packedGroup 6 0x3dec28d87530e9e1b7c3698f7e8a3717d445587c1114514063a9875108c65ce20c8c74f0da50006bb880011d8102162278273079e0f74a9f85190a360cdc4f54001889e09dc7bb825b0c9612940c88641000250a43a9874d0d663dea000c44f03225dac335824b0492096c252864b114a2e54045853111561f0402c8085004e00a43a38135000205d4a9c85008e8f54e477688a11dbd140676e93831dbd064622782731ece51d47b581911f0911be2ac949a8323016412d87510e9a18fca498331032255143dd932b0e2e13b450e419191ba00b4252864b00b21d1c0c88eaf2ec24d5445388a526562e5450e846f011616d426c8501096617342ca54938ea21d34b755475894a192c227827304b6524ca3a88ab0f8200040ca8f90a927096c2528059005a54f4a49549b8ea21d3c335873a889f113c7a25471809255022aac7510e9e1552227d771089e3b02a26c49d1f45155633485550e75287631084ab2899113e50e844f095649ee9be8f6a93d73d1c026c04d07c20f3c4f5444f84b6113c50e927b2857193402b8f6b0c423ffc7c2867b0c42229c455932b0f8251347d1954509da3c240ba8049065204bc077817f1e553ffe3a8874d1ffd49ee50e844f04b61d4c2d7875107c616942ce874d04121184320942b293644347c4927b28e1526ea1587510e9a3dbca4994719ffe3e12a15c8ab0f82015c04280272a723b8a96cc06f27053ffe19596ea943b113c1408f768dbb1d4c1f083d70e9e1994a0d82e30db927aea9c941d0589021e0ca808692371d443a7873b0e7a14c419f9470889f113cbb8828c889f5e347b38a1d2ee20f3c2d283d707ba16ac10486352d52246c32e836f13d63ffc2b28f37089e3f3496c8b111ba20e0c6fb52d98ea20f3c3a683dd0b020684a4d4fff9e6e1d343a78dd11c9a393c7238e410f1e1c9c7ff4fcda5b237da4f5c2090c6a5aa44f5953f1ede0f741eb836f079e128c79b844f1f9a3e24bc18f449f9b01341f083cf07ba3f7c0a18519283a54dc19b82c51e8d27ae1ee83d706de0f3cbc097851e6e113cbc197871fa1246e10486352d525e347b38a1d2ee21d4c3a883d707ba5dac30c942b1ea2246cbbc89eb06de5dfc7e649eb8ea21d3cbc5491b8ea21d3c4f5873b0e7a15640ac891b1f853a762eb8e9c93d73d441eb83dd06de3f341a289eaa85750ac7c483dd07ae0dbcbbf874f15061d3453e8a6f0f1e3cdc7b0542ba856127c12d87510e9e1cec39e85310ab2056419f94711eaa246e0cd891aa8e351c49e2542b84b61d443a78f4d0cb25e247dd873b0e7a14c42ac833f2ef250f4a15808aaf135e247a6578daee23b02bc5c5590e755e261eb83dd0e460d141b789f6ad531d4c3a884632d51356e32f828c9aab356c3618d5498d71d4c3a78c6aaa8b12acaa24cc9894a12ac7d346778c3a19da50ec3dd07ae0db4bb885a50b560a34ae58a1d0cb6197c2b78f8907ae0f741b68f671ede0f841eb82e50e9e5e247928f5d068e14f466457899e560d1429e8de4af070d14bc157879f7e127c76d57838e9a1d3c6e58def0f2237c250ec20907ba0f5c1b69771051a18d4ae587530ea25dac30c846307ba0f5c1b68a1d2f025e0cbc2ced91f9a127c7dd578393ee0d141a68f2eaf033af47a8849f1e995dfe1a289f69e6f0f3c1eb874d0e9e11343cf4a1d8b4a16ac231856f07ba0f5c1b6874f13d6287451687271f3e3d7c1a18f36aef35de47668fc3093e3eaabbcd7791d8e128c7d35779893612a476555cb8ea21d3cae557778a3a1c5abb8d7711e225dfc03693b904ea0f741eb827f2eee0db4bb88099079e0f5c226874d0e9e1e7c7b397791efe5df63718f8caef32cd46f483831c395ddebbb84931e225dc4bbc8f73094e3daabbbc03f1e225dc4bbb977caeff5de4bbecf6b2ef712747b75779807e5dde320847aaeeb2ec41625773aee612742508faaaee73f0c2538fa6aee30a0c7bb576f8cd20cf27cacf9500ca3d22788c0e30b4a0f5c788576d8bfa1ceabb5c7530ea2082423086410c315da67e38faf093e3b4230fc6210c3e3edab1dc4032c755d3e2e0974eaecf004c25b57658bd61542bb1c63d25a50ee61ae83b8aec3188424e93faaebf10040eb575d8cb6199c14546558a6a195439553af8e9e4ebab44c1ed01951c262ee842d03d917e619596888afb214c29b85f90afa1c2445d888aa9b3101497694d90dad15862b082cc9fa700ac7e953c58cb24f12badd42305c55d6691e849f20c95d5e18c86d6add3413c24d9050a0c3418424d90629cb71004b744d059a0a1ab472d57558bb2304aba9c06b04a95a1600a9684aea31aa462f574f8a4a16842f95487885a521ab1dc79d0ed54b4e2e0857f25a55246b1d86b30ea65242ba6c2f12d615d2e1ff94f8ae930dec22357478cbe12429efc74b05264f7c99155598eb61c14aac5733884e0792b52d733095612948fa423ba83608eaa5cc39b2d493cfe08694b88d97109436544e98b823cfa17ec2fd09d159de1ef80830d3a0f3416250c98bae4322aafc5c32abd2e46b3b8b90897b0fbc25e4299884e0a6218ac3f1062934ae2108d2aae8b03dc2b257438836105c20a8d3aae0f4384b8391caae83088c8cf573f80260024063550d82165432b9ec43d07c95cee03b9340ae7319b430c5737a6a61592b9ad061093a418ab99d1f9093e481ab92d23f093e))))) (q (q (q (ReplayFast.packedGroup 6 0x18c325805104c63dac27a81a084c700049a98f2a8343060c42940878312214a031cf730be2018c13b86670a36014400083cf0b4a0f5c22880871f3e5a24644846f0e8e5c42043c05100021d343a78c891c9e39346fb826f0f22014400085a507ae228476d40638cce146c7f48fd500a21d442d283d70e9e018c2fe873b0ab25a22031c6670a363fa413b8fd51f5e018c02880010ea61d44104830f010e19ac30c89eb1311021e7cc805100020f5c1ee8f57010e3b443a38f3506da27ac63b408780ca00b4131891b0cc63f8c3ff8eff03421ee404341a18db62e5444d943d278a3cd419f853103424b62187cf991f5e1c0c00087530ea20f3c2ce83dd0b56082419b852d1e3208bc18784fb002200fc63886191da219ac1318f5680c71b74310848b114e22949958bf31f0a199c0288001041218fc03184711f7619d65ca86db0ea61d443a78989191a186433586631e9a3ed49e386cd1fc111c6000954d0c7e01443a8874d0e2e13b42388a1d006e00cc75b80e51db9122e5f9864b00a23e1433d80638002553431f864b04ee199c02887510e9a19d47cf8f911e1600dc38b84ed08e221245ca88051f0e526c797853100c6122a402c64b0902014400083d70e9e0f747ca8f490916099c2988ec30e7e1d1c1b6467580a200042d283d704de099433a88a11d7919d6000954d0c7e01443a987510e9a08244638ed91d6e3e1c335871729363aec30c858102f6241a13bcfff1f0a199c13b8f888c8b1d443a7866b06be1cf213bccc91ffe146c02887530ea216743a785ab0be238d429686450c9619d439d873d0a62156419f835f10aa019440293c50daa216c165827690ab3d347828f251f46018c9b7467580a2146c66485f11c6a16742d58fff0a5a191433586630cea3d347828f611eba13ec48146758cc633247ff80510a3617c471a859d0b5614b4322861f0c961d3c402833f0e7e14c433a93c4900b33247ff85f1100a019430f864b00a2322ca4f867590aa216499588ab0ce9201630f864b00a21ff436d932b114a19d640286750dc63dfa645c0650c9601441208e470d8e3dfa322c74f1f5e3c647d184fb10921b6c5ca8e4b0c8a19ac3318f571fc601949e293c70a62322c39f4e4b8ea21d3c39d873d0a620d7c9e28f569c6b146c02880010fda0ca40d695910c3617f431d83ab06c20d7c2278f770c961d3c3a8873b0a621204812848b10b222ac33a967b1c6a3d643728f609c6b099c48d4cc98cce146c240805100021d442d2859d0e9e16ac7ea8fab1fba192c7ff85251fb6332478a87ed0bfa1cec9ea873c999312043a885ab0e9e16949738f5500ca3e8c27d88490db62e549e393c50a62505439f8fd919170cfc12086cd0d8e3a52637cc8b190a1c146374bf9801a00241ae816e97e73f6c02ec63f00b927aeb0c88c780a200042d283d711431d1cb4446859e9a3e4403288c68ccf146c7bb86851efe1d4c3a786d90da60b2c33388a1114a3d1402883e107ae18849fd82671d82228e07182e28c4318847b548a180a22e5445086db1e8a3bd47608f7300023cac3a3c03f28251a1636e87472efa1a12402cffd1f7e513479147ed809254ba3a3c5f11ee51b7628d8f768d0b014472343498b56167429285a509021c8c2b28f6b1ee60d247c2405d80021d443a6954d00b9190632086c70d9a392a320ce3b0d8a38d2227c3e1079e4e021a4c4f500cf14d4746405dacb61c5a028c51b00ce0174028937d2ed10bb66648ecb093a3b1a033c05d00ce129424e844e80cf014402e8ecb09560bb47d3405d80a200041f083cf01ca3dbc02e849d1ed65dd47ad405d80a20174033806b00d21904000801906921a2479a43499ede0f5c2d281f10ea61d442d5820906923d5c77786350c32197432d856f1ebe1fb47ae43499de61d4c3a8820903c60d241678f771efe18d4a9043499ede0f5c1f082e30b4a07c45538f7703021d3c1eb85a503e230043a9875107ba16ac10486350c3219741bb856f17e62fe462a834927b91906046805c8a370004344405d807e0144000805d08c2180c305822f0a365dcc3428fd51f8e126c7d7451b8136182c1e783dd0a364e247bb977b08c23daa02ec3e10b5e01742aac0e50aa90176000803f013605d402883e1079e0f5c1ee85ab0412008c074864101ca038c3648301237203ec0d1814b2ce659ac16296e117623dcc36e8f511dd23bec7d38f130406017422c84f7000d1b7624d8f6a8d9300041f083cf045208bc31d82c48c83504ca4080fa80a3014493d444f9d8e0bb6000804d809a3d6a028c4630ea60f842d7875107c616941eb859d0e9e0f741048459010a1884255844f0a02443430c86450cca1904028807700e601b42478ebb06ee0bb47598ebd1db23b541a682cf040634d46988d3b04821b24392948a8c830214255844f094e3b04104846300020f842d783dd0b5600fc1168f732826520407d80232b1a155607180aa8a3752040d78336889f021425384ab0c7e18ec2fe862108b20cf4a89805100ee01e40368ebb1d7a3b347698ed71d66193436e8ed50d1a0b3c22785551db1113e10186f3069a17ec13bc805048102167bb82090c6a5aa2000c44f2846146c000844f04ee5dc47658fc7095a12ac7e180851f4d146e000851b1edd17d602a81852a89146e104844f0a0218ec336978d04e609dc12d8f771ece) (ReplayFast.packedGroup 6 0x860108464931325340fa8974930b471413091e884af0ffc12b4927873252d242cc3ff2baa5ab2233c46108ce046442c4907a0ee249c840453381b614ca418c3f90e4b5bd454b4611ac961404418861112be1d3c2ed89070bd61c92483c5c3120e0f34996495f8be2140249bc08325ed184641886110c061ad434e964b0106241a493c49d211d1c9630886030d6a4bdc7bc872514e626c43548a4092373d3c28e8e3e9063592c28086110c16118c00c84610bb61b5c21c829b0be217ac22783cd0006020c07280e10d3a0b8c99682c10fae4e340d04805900a29f2074c83101d2249a483c5c3089d240e00082c084af1b2412b94b485db0bb4bb4490180020f841e782c08f3310bc3cc933691e7036ca6a48ef89061332463c4350bc607b4793836108a9216e556885a915704a4296485390a65c9483342dd85fe0b722c5c2930b1522a6207871891430e7422a485b8d6e225a0efc40f03bd21662e4852c861b0ff41864857887657ca42ad38b0d4a235443284c490a75cd425284ab247521261cf845490670fd497f875a8beb171c29343358e9a07142e592f6861b0bcc1c88336835b0bcc1c8842906d903a6418895f03f223ca010c02125ee11847de84631f9e071c3058603019612743408fea80430f741e780011066008407481ad00023d042308fbf08ce3c8c29685f4835b00047a081ad1f420c344f040e9867606b419a4021909213b4010801108c23efc27d8f2301d204aa424ca5b08c200041e783dd08ce14b44248335109f28942318fd108c23efc00c8011093a5e1ca858fec90930084008812901d328942318fd108c20f3c0749786906711847df84670a4a2dac7ef446588ca119c7fd8ffd0b6120c6418890103e624da418c1f703ea23ba402c795141d1f5e50c8a1f0c22180c232846714521acc3528f79089e16c43eb8a2c8ceb170c3a6846508ce19d2113c22701951ffe0e285c5089d1f5e3c78ff08f8f17642b24675838e19d23d4d75727311d163c78a828e4b1c9451c86ad13511c9635286a7133d1c7e2ec85668a03140451246dda41246a415590aa8d9310ac9d645018a021b7425086c90c16180c230868123f11b76364846308c247d2364c5010936129c305860308c61a04903468d888a478a342c5c50be5195690384a723e9140628086548ceb17742d846558cea118432a467988564c0a33ac4632409199e9028655a42612748fb464ba3ee127c9024647a4c6128c25684a924b118862ef85b08c3f126c25090708c3b40b424d902a8beb13ec18889d48afb129c83d4533886e4b5228dc5e70bda16c2280c60b0c061a02245c405043255b497e420785e61014ad94205840a081c3d444718b7e4c7c772446f8fae21e427f445187fa114a227c74f0bb64bda1abc357294d0e3e347869305d10d262fe8e26861f040c07f8b5c84ef31c45aa8101157d0996035883280b30164015934484c71004aee42278bba17ca0d0d6a52e61064635596b8811707d40fc8aa2810f01745f040858a4e3ee4294405d8ce63122026c5c32c75001e372948e80030004026800680a33dbc7c485351ee5001e0c88085000e3dbc0288c6b1efd014602e861d0ce20144000868d0dbe191c045819103423dac7608f672c32116401682630cf24cac45587c10bea3cac1328f731de2211c11380871f0909963a78557191a261424c8c87113e1c947c440878002082431f954d010d098e32386df0c3a014461a41a18322022c0288ec128463d14133942a8323001c7b7408b80a23c42043c5011e09017602e8f7a80cf1a943538cf880c71d4c32d819080bb1d4c3a696c0800f018c2b8805d010e192c00380630ae2014400087510b3a1d343a785ab0412149430f80671f6e19ec45288a9172a20c4a4c8f3104c613e478781a11d8e31bc465808b06020ca47dd85310aea3e4433a838f0bfa1d12131c5710b56167429280011939021e00380630ae2146c02880010b3a16ac7d780870a4a3f9c27a8c84810f018c2b8805c800f3dac28d80630ae2001c00087510e9a5864033863f2a9a0cacb2d871e80cf018c2b885ab0b3a149402885331f09001e031857100ba00fc03185710a36014400083cf0b3a0f742d58525000e3ebc7f38067010e3cd40d08337045e08a431d844e834300fc1e7859d033a4e6c074c0e503b9021e7cc84f50c5215c424083cf0b4a0f5c2d581350a6e06242b3857d070e113470840678c5201440338f1921d2213c9b680871e6a14dca704087807e00043e34007800e3e12033c0010fda0ca431d844f2b21001e03185710b56167429284810b4a068400381350a6e159c131806300a2192c0748f491e9a13d4043400780ce068403185710b5616742928277000e3d14074c2651ecd001e0318f2b007e16941eb806906c2068ca3880e301ca4b543648169060203a47a2845b040601947798f091dc6063c003427789ea13e47988f4d1e1e09940ce94711f21019e0d0861f00c615c42d5859d0a4a014413b806709ea13e47dd8f311e1e1a140d1947080cf169424080630ae216ac2b2859d0a4a019c7c4427780c615c42d5864b0b3a1494028949910ae224c18784f504ed0c3e7dd8f4d0de60d3432a42778a6e169424085710b561594746426f86ba038cb3593d284c71d347508e8d0e0a13d427c8db506523c3a0d0c0630ae206841a48f888343)) (q (ReplayFast.packedGroup 6 0x8247698917129203fc35d91169da73b4c18895d9224d3b4e30286170e32184c35a922a9d97082c1048ed12d663b2a768c60d0c0a1a02766d1a5209a097c8e24489841608242444ecb84ba263a4c3c20b04120a2c73381a1130d3b1e106820f07fe5c9cb9083e49d8710b420193069d7b06348094ebb9d76063c0cb819920353aee75d9065031a407275dc195031644d275bd701031e065c0c190129d67065c0cc90608563235446c88110f6e0ac41de84469d5f1b2c9618f169bd7184c30687871bd61e1274fc6130c0a102c6f6c6b32e4d276e6f689da9d2b120c73cc5731df1392e3658a489c6b0bc41bd96949c4f02649db4ded93ce5a1c4e849798832106c4bc4deb88721b5a6ddc613003a1794ad54da5838217546d24da9881a1ada6d2c4b32a69368e0e2874d081e4c1a6beca4d0d8629aa399c73318d5025e04b821b050d3556389950e804b0ba401282e29a9f187c8364d37885a586a675c2752af9322e0098009191533461798395066d33363a485b7101133262e6848309a9331620d84171bda23cc69b4c8d886e036c0f44c8b8bba289406b81ea8023034c0084c8788021714abf8c87257d1cb6399872d0c31321e3848b551ed9118614d8460990b0a6c9a1846185c64c1423082be98ef176c3cd842f0f0d31c623584c098d7177c3c24c358bba37d400881ec97e702640dd4b918bb6170c3c38a830f111fae2e287ea96d7176c36c4343868e0d0c8e94b5da2e20d148af4b55813e010c0084abfa5aa2a8e1e381dc9517170c2ee840f257e55fcb1a8df503da027c0084a838cc64cb4347813280a701cc9b4402780a6009c0404a7d884e1e3c6f14a738bb252c2537c63d0edd298e3488a5b814612da008c01125ad29460089486948300449fb4a3d80225c5a51cc01129e528b6008943894530044b84416180220582512c0112765287e00893ae943b0044a134a19802251ea39ac0110e6927de0088f38936300445c849a98022368a012c011004902fe00880be93130044b19497580224d1a4afc0112c592536008934891970044ab048a780225632452c0111bd519f6008867c909f00449e847ff80224f0233dc011272904ce00881328c33004430c40238022008a33bd3670c0e12da33ac3190195193602084788c9353d41b882508c8b4c3c3bc46238d7a4fcc29345558aaa188c66286a51999188e35686a71b4915566d48cd10d5236ea028cf8d00a23cda1eec0011e763b8c1558f7a860f198413e957c80a301441838f7684df015c7e94091896611c2028c3071f1a0f841eb80511e8a0244760827900d609bc2ce85ab0b4a09e407285af04ca4dac78483dd01f60044795806b01ca3b8c10583e10b5e038c2aa8ef3298a008c0f181cf02ee024c54440918c8a19d4311826d0be23e247b984ad0c9222945ca88cb28463dba028c00104660144145867500a23b0413085f11ee612b464440518cea098432686230be219dc33d88a50ffe2e543a98c6b1ede02449e2866300a11ffe33a85f10cee08cc1f083d70e9e3dfc17286408cef09843268f730942129c7b78f6b18d62ec47bf8f7b0cee229c9bd821501ca3b8a33ac0011e75188e00086231e75006600083e1079e0afc16d8018860f55447c685a507ae0c1c32f85f12a56501434492d5050a3dcc7b58ec10952032a183cf8d0be21d4c3a783071f1a19d43a785a507c23dfc1eb82e50b56159402887458e8a1ffc6be86c31b051ffe36686c71d3d1d1673f8d6d0d8a39e2320c6411aaa353a33ac5a50b56572c33a83610be2159a38bc2850d1119d63a8874f0cba1cea30ac0f325f20f1c95f4611802258d4b19460b89be15fc292460387b20f2c199450180220304a0b44679d9e406c0bb9028861f2b1c6398389190109de187827688c72a8c56181f515151186008863b00490bb60088da3000503a6006940e80430fa4ae2401181d2182c30a8011038a119c28085830ffe17146cf96fb0e76008435585dd0cea26a497b82ed1ff1008601080110ffe2a0a010c01108ce296c065850101d2160c308846308c2298c5378a3d14a211ac3618cea802327dc01080110e8a25d44a6402192be213a008c9f71312140407486150b0a004430185dd0cea1c5c3cf802092eb07d433a8974909f140407485830c22213a0a8c0db02a122a643c886288cf049407486030c2a076c4548466909f176c50e4805879a5c84996444f886e56a219ac5db0f0903a62808011089e19d407485e50669113e008844f100a29ba227c60312be140430a844f0b0e1c5c2ec8501004317ac010444f8a0200442e08a19089e1e7c2f28a190b82180c30a802125ee1c644d883dd079e00044278332943b1e243c284352dfd286600881c7038a03a2507c4350f1127de0088a0e93d71b1c60c4937885224da4f0d0eb2da648ca4eac42b2635261606282be926f0e44a9349038856557212ed39d130a097482247d7884a4f7a232c1af034615aa176ca7d13c21c1452d423f84f21132008c5010be2004200cc3e11205004628085eb00223d4c34e874d0a02179449b40118c16184426487450a02179401086030c2a227438c846508c60064008846111421f5c04d82ed25ee08fc7f544658c22132428086030c2a161438b84650e8b29bc3a28a7c9363140430186152eed26a64fb8a830e4e298a4cfc5b709b2040caac44658bca) (q (ReplayFast.packedGroup 6 0x25421ddc01f0c2618144e1897f11ee24bc2e593211c7e2ab405680fd0faa264c35b89bb06f21dbcb2686a90e060eec4db48f78c1a1814105820903f224cc47b48f1ac9a5bb41d4485b81be0afa0f3c1e7078e216c217801f0b864cb434e88f10d762012478ca0b0c26183436b88f1128e24bc4a086c7246523c60fc88f10876242a0f3c8eb131e007c47589710d76184c306843b0daa48cc30b84330e7a48e410591d5041246dc04c905f00564b448b981e7122925c642d842f0c1a181410582091266260c49481f512a925b6306860504160824499c0990d020a2a48ac20b1dc6270c4de86c3139523e610588f923aa098491348eb84b60f1c21786130c0a185c76d88eb0b962ab435b876f2c9a1c740ed83ae91d7096c76d8ed511d610bc10582091cce06a448a8a05126627fc3398923a24a073c07290ae922b068c4f388ff81c652fa475cedb04b610bc1d68433100b20144d7892303ee23aa402c8ff12651f5630686050fa910be3ce842e8fab1a04b5947a99d8e09a2217c40308a61f543d483510c26183421786d50852007c1058805139627ec11a91e10d8e2952402c42f0852184c30686d513e6082c4e286c5046a47823eac98f14f2216cadf87d48f530d44309860d085e1b54214885b14f225b44e1894714ea27bc3d48235131a56fc0f989148f53007c10591e10d9a292200fc7a9003e282c53c8970803f1e343a686130c0a00742e18805130e176c7c78deb1b7612dc2a6801f0ed636a43b34987900a170c3c687a90e9a184c3068605001e005c30b801d149a1764adb85f308fa12dc2c185510d02282c026871d1142026c4c348058b861e344024a4d8f521e343a68a0b14fe293452f840306a235f498389c508520334b0589f28f531ea4535485b8c26181442d47a98f261e343a6860d0c2e170c53f85db1f1e37ac3d489711d860f5421a8dbb0a9a1d02761cda303ea25223d4c6130c1a1ea2485c915123e57e44854e298c0a185c6cf96ec9c4f106c20b89ca96bb176c3c44a8589d656aa00fc01f0c2e17cc28a959894f3071c3a68ec292a324bc4a386c512a1278e0d181af0ad1275eb9394a1134d26964eb89e3134a160c2ec843f0c1a185c4f386ab02a61cf42b485991c51279e4d7894893c725244d28857135d26964a481f512e226944eb860d0c2e1aac3a089d093af275c48b481985261b1c40c887c93af07e44a448f183f207d447849d18c261834bab93b0939f5c84b9349b38bba07b24d2c949134a26cc0fc891693671aac4d7c1f512e126964a481f9134a0de448b89f30702389c4c749a594fe26bc4d28a5f0eee27ca4d2c9a5135f1e4453c49a591ce1edc20d894907da111a4d0c605001e170426f847b0a4d265e17890028687071c1a1496592ca2a5c5214995826a15024c0c2cf23611aee105820d086e1aea410c3e907d62652343c7971e9d122653c879514d50d0e3a7843b260d0c5688a90a10556449a0efc5cb03bd09a6343842909120c54215842d002e007c134839d073e05a4105898f12e2271448b82350276457a134c6170d0e10bc214860d0e7a122418a842b085a0f1c105820f04120ccc134898f276e20844c0834316ba458a1a1c34d068647124c0d1f1068645c2410c017003e06740b44269841608244e28235233a474c8e28347070a09a48af8917033a410a3eac971122e07cc4a444898d0e10a44f943158d0e10a4302861704123b7c18a875509121c643ea8997139e260410991b28fab0c5434384891dbe10ac4e286050c2e1d5438c898f041608d48e844898d0e10a44f983150eaa3b7c3438429085e10b430686050c2e1cf438c92350416474400b801f069a0d148b791ef074605a218bc78f26450c563438315085a25c218ac687085610a4217831513ce2a144d989fb13960c5c3ea848913211f561058209046a084c8ce43178d0e10bc21589cb13660a4c4f383f11dbe10bc21489fb123e0dfc09d801f002e10b40b482f10382104c79487d510420c5c0f980fd1c7e254218ac687062a10ac4e244898132122218ac9a10fc20c524d0c74b03821a1c214841313a226bc30b8605009a1e7438e95b713e61d2c0e082f12d9626844fc89a493a3181430b89e3139e01343ce871d2b6e27444eb89f98d9a2776066960a935f26bcb7989f8862b277434384290c26181418a8ee913f21adc7a94ee98bae245c09d9733019a293218ac68708521d2c0e08edf082627cc17889ab14f20a4c1f8879d1ea61f5422a95bf0d3a202c4108379062a263a771c6bf13c13b7e381804d0d0e26ac2178429085610b45358a7907f225c44f981c113ba29fc4e282f10f1e175c3eb4ed38d962932343c687079e114c343878d00a1269e10582091eee3cec1308f44933b3b4c4d789a70d4a2672343c687041a083c20183e501061a747a94edda166073c89546878d0e26aa76dc20904163b6612e8ed784b63b5630686050d051a1e3438ed394f21a9c5354957a1660aac8d9468781064c1c34383fd12ae2774244898f1356184c302820904261ad48d74957880225241fe801f0802003c09489dd122e184c30286b501fe449a35dc0db05c51a1e30686051d961aec14286868d771aec4c78a210226184c30286730d6a487a47cc209236d1aee041930707fa1004765800f003e02649e786bb126223e40f9895701c63db235dc6050c26) (ReplayFast.packedGroup 6 0x15d4666899c8a93117c22d87270a912676440858893334e2c352931e932707d44a549918e6e15aa4c7d5b51bc526262ea85d714ad25e62df85bb127d25d63528ee492db1a94238495f8f3617ca4aec5d103ee21dc0e0845908be24a43a48a5d142613fc0f980fd2ba6253a4aac4350cf5162622f845b027a1502283c7030099140e28185890a0d2536b21905e92932524939849f2521252625584a524c124ae2e4820b0a59226644c830e9253117422f8808922f245c1bf83831b31245e579837b161124562e1876e92171404a6d80aa91f3042428048eb8bba05840f647438b86476c9968767078e102431e87432acd22f61f58446914f10c41cb94b28c2b071430a85b0914b0a84055482185e257f23eacaad0692225a374c6e911a90c4618887d4900b1bcca7847d5917a085a13ac27513550bee31b8691003d003e00782fa8fa3003c4c94011801e00423d4c00f16a91cd60078c8a8e5b003c39646b5801e2a0a33ec00f186919ee00789148ca7003c6434611801e1842280c00f0a0118660078a508c2f003c51e4613801e4fba0b0c00f02c118360078a248c0b003c39a4489801e25521a1c00f13ed09a60078988841f003c4ba420d801e257a105c00f1299082600788a683cf003c45240bf801e02fa099c00f0cf90186007867a8047003c099401f801e186200ec00f0045005e0309442801f3b44765800f0686096c13483af003a007c10680170412071482081e70f3d08261a189a71d96003c12d8269075e00741068017273e201200bcecb001e0d0c12d8269075e184c3028407080a10244d286b51332281450886a7002d00767658269001e0d0c12d83ac802f0d0c1058209243e46bc13091ce801f082c1a182091db20d0c12d8ed50686082410584891cce068c107839514d60d0c105801f134e1834007820d002e185c00e8653239a3dd48b489f3069a489439e8781145228b420489a48ca70d0c3398a20891309a4505420f841e09a61a1825b0c1a09a41ff89d70911083e1078a0a8913007c22487a8841f0d0c12d820b0412083c76a8e6688fb075c0ec83c70b2e07b2107c20f03522694217c0e5277d083e21f834304b60e9c0d481a3035e0de400f820b041e3b5447583770f2e12241a1890b104238fc21f801f0f1a096c3068605001e005c30b895d0e76111c4d096b726ce20f4072871d08fa4b2c4ed865312520c4476e401f885e007c3e84653841608248ce91ab236244548ae91a72352194c27b849b29fd12261a1820b0412445488d8261224910be244842f0fa30d0c76b88f889f313e401a87d08daf109496d46bb8a2e161a1a1c98f0dae24ac4a48917085e26444b6879f068650d420387d513a20d8435d496d8c0a184c35a899d245d25260f386d692571b5c0f3820d0dae082447886130c1a181400780170d6a11ec4ce936723f64824065849d1da2487a0f3c1e71b45245e4c882688daf1b5c48b890b04d2282a48bc6d71416122613483ff09111b5e4a48917131d1aee2f1843b0d76184c30686170faa1b5c1d4892b0f15245e0fc896d122d25764ae89790d76389a4aeca15084e10944ae86bb137124c6204871c9257215c3a04929925224c4109892a94bf0f542d38788806302740184a55880a4102526c43916b9292626f857f0ad1290e10e935c94733d6c51ac0490a552866297973684a73ecc1298784908b106c4228de286cf088c51c436386ce0d8c1f249ffa8460a324fdc32b1e0527be3b08b2693cf0be4b1047d181d61f424e7c00926d1272e356967e938b38fc343851d1f1d270e2079728937b18c4317876693770e6439f49b783d607a42cb8aa2935f0034004816e935700fca8e49938392229cb3b475d99022d8c0fa8be088c72f7c5f18bdb17b22f742dd87950d4a5afc3ae408b88c6264c59f808b17b1264e0f981f716ad0bee218829b05c609343a6840d05f6229c0e4969a85f710343a68431053659dc17d8c84930f177c4c3499192163a7a4c6c5811aa9187e251861e93170dfcba6498782b25af249ec5a1127926162bf8a729307368c545460b8b82182a4bfc7932d0d099613c826492fb067ca3849718bae5cca497c3d3125d08ee039823a86130fc418442a985560aa24b2d631289125563a6951e92a310c4b77434b8e960d2a4a3c4032abd0a660e08298858f476c16343db87b65c5218ec001063925061fc94ce927b16b49b149338bc6513a192c001064924be1f08a18802350cc00894d4923f138c29349158f2e2e42485c40d139e083410781e711ef1d34b6248f588720f92478c40b130917de178969c8913184c3028dec885f12245054031806217dc5a241e7885e079c50543bb85e25b5a0f3c8eb078e079c1dd86bb0862279c21786130c0a172c55686b70ede23d447887d491eb25540fb8e2911e9079e3cb81e691e3172c3b786050c2e23c21ddc3c711d60eec00f860d0c0a082c10488f703f20fb44c787d506f23c5c41e92cb121624cc48f490b803e3b4a47bc6130c1a1b541e388eb0776181447b898d132224a43628aad12fa1adc4c586a9245123de3ea83790b8623dc556894891ef1f542178613078e23ac1dd801f0c0a1adc3b789ab07d623dc78b893d146a290c41e964d1c521b1496583a90866259247bc01f07d63c5c41e883f2596203447b86a91c9629d247bc6130c1a1b549148d9b2daa)))) (q (q (ReplayFast.packedGroup 6 0x292422c8a7b009a1c0c28180fd2986252a18bc74b149202bc1db8317128a250c1e185b514650f0e1db8a490ca625ac0e09585015a116422f845d111e21942618a32862f1d2c17d8a49015e0edc22d845d037e16e418b892910da291c26784cd01921afc36689c108564d84aee4317876e0f0a17dc3b714c20bec4a585890b9e1d2c524879d0f1a02bc0df85b91372131449489f5119a237c53d8a6d11520c5c43e89c7124e26b22c4c58914910bee524879b039a171432994c301fa2a044bc8a49128602bc47e85b70e92116422f845d144625cc2b981c105f523f6524879d14f523ee52480af08b2117c22d94c3080203f482384ff10ea21fc262853f03821c9c4ad48ed949202bc47688fd020a24dc47d49898e921c8c48c4979876e2982262c45f08ba1d2c2e78836815f02bc50684c514b22a043cd85c10bb617cc2b883b714c225be63b872309921afc527893588be116c22e85cd099a581429f491988be116c4c945898f362a02262c3b714c229244bc896f126a250c52c8f69098a1d2c51189b512e624640e0813d13e616ec51d44c594f63da4ac280ad08b23d4c34e8a2312e6246451d89b50b123fbc2624979926a252a4b7c93513ae29224a1c3b70b9e175c4a2865312d524d64b78a49126a1dc41db845b08ba29844a18973149e29b44d286c30f1e133453d87b32c3e238c3ac89f492df24d452483b70e121aac09a8a5914c227d427485cf0a921e343d888e10eed24d652488a9837e1d2c1db8a2314c224644df85cf03e625cc3848d37026a29ec2df89f28b2b1d2c2e789f2876f0edc2bf8a5914920edc49a87090ab231dc2ca88a90b7a160c2b8845908be246408084ff10ea2a040df845f08ba1d2c4fb8836926b0edc2c1891912e607cc2ca48a98b2a06fc52483b70b0615fc2b8845908be117451889090b72040427f88751152259c3848559145e31dc522874b147922a62ca83b70b0607cc4844595947616544a548558b6a130c45484fe8b2b377c52495bd2b0a02b432983b70afe044c22f8a5912e62a044d68a4f0b6a1d2c3548da4877f476c0688766876f17641df85c50be629244e88a3b2b0a02b43cd86530f1a116422f845d126a1d242dd84c310be0edc4bc859512dd0ede22e84590b76130c432845f10aa0edc4a1c98912e524d63298a7112ee2a1c4d28a52877f02bc50683bf12862a042ec893509921e6435f8a7b1476252c0df845908be116c22e87490d4a130442f8a4f10d620dc26885d5019253544b949438226250a4bcc79b14ed250e0578a06877f02bc50681130bb224d405783bf1286280c3b8874b0bb2116422f845d145e25e4260885f106e175c4d589d18b861e742f949798d3a1a947a98a52928706fc4a143bf926a25e40df83bf0f1a1e3c2f985c3129d24d62d989350be50efe1df89d092f31b0c2e9874b08b611744948a14926b02bc4bc879d126a16f4500497992f2253c2de8a3e949302bc5064a3d8ba620da4f9c45f08b627ca513d6090d0124cea6a941b126528462ec8a4893db14543b340af815e28ea4e6c0510b61272624893690bfa002423d40af815e29b24e2c47b0c1526fe53089b58aee24624d1d76f0acd26662b98a60932724a4aa547a7878e1e222cac1c10bae20da1e1c5d3148d0bee2ca84fe815f0f0c05787930832274452740af933229ec3d38993015e271454040af9502103c3a685c5038a116422d86870f2e2554510933d112e498405783350cd21bdc3a082fb28ad264e54087a70f1a176c44b869d1e9e1c0c4c985c508b2117c22e85b50982218c43c84fd0ae217ca4c9c9c514b1263e26088a909f91e9e4c983c3942225cc1e187a71016254c20d879313a2250a405c79727323c9c33197570d1e29aa3d3ca11264202b44b98983086e10cc21d84131bbe11643d389cd136a1aa41f595cd29a6204a3d3c79313a226fc4f689a305261b1435483eb2b9a0d2c40543c392e6289c0fc85bd037e0c641e187a70f2e4e6479386630fea512c53547a78632116422f845b08ba1b6452584171392263c36389210e6a1e9c53393690b9a3f2c4048a1590da13323d3c7350bba1e9a4e4c3190db2177422c8a57121a1b1496f873513da26e452387a78b06588c0a980d311fe1e9c0d9801d009647f24dcc74b08be117452843c3944e16f40df83c3142a106c4c789b914a50f0e51381f90b7a06fc22f845b08ba53544dc80c91392247452984170d8e215c2688a6510da173440483c305ad289e0fc845b08ba1e343ca8a3d27323c9ca6a94350cc6032409a83192eae512c5358a27123a294c42b84e914ca39e452e4a6ba7321a54307843b286a1d3c79385dd038e170c7c796390ece4be42ac850b09d529462e795b50eed263e3a5845f08ba263a525c45f08ba27344df874b0836263e2e9898e939f273c23c4a3d8f262a02514c3d5079a19ea512c6bf2bbd288621c867a942b27345438a4514ae284e1f787950d8e2342508ca7b13330fbc2dd87951331282e38184fc93a3378c43789d09333116422e899888870bcc1ca8442940b10948ab49f78ba6293a4f9c929110215024edc87709fd275e329894a93a3174c22d845d0d8613324dcc45908ba25b24d5c45908ba294c52b8a2f149625a43c786a50ca611c44a149a7881e19ea4d2c5d708b61174ae886c31c552686a9984c2933b17440e0845f08ba) (ReplayFast.packedGroup 6 0x4dc24efd5a10585276699d93e70ad5275e162863b057d274e2d596bb07c9271e6938d79020a2df24c6c5c71319270e6e48dc708d63712163c4770c7a0b1a4e0c0a70b6126fe26f856500ee507a1b4c369087926e620a84171a6126de32f856a936b105420b8d388adf0cf42b7493b9276313a4d6d53f058513ee89184fb23ed252e206859909ca1dac4a5932c9347054c2f089a3281526ae0e49668934b010402581b2933b0a7c16248f58e9e0a6c47a4999a6fa18cc81c4997858a0b0c024884e9327102c95f49898c7e0a2a4bdd543138525e634a896f814e12da48bc96f122e372a4bbc7f50f1125be48b896e92e7059c0af801c92df2bec1c48d9292d7366471187051c2925a6a2d82be92cf1664a8a49639c1a1b346a4495d88361094695495b909e02aa4a4c55d0cee16c2483c949120d25662cd80aa92a7508ca0d931a929f006c27395aa926b055c49a494b8d621c724a2ce4d08d63a5a4a1c4b70c1e181c39e493f87a658c442742d3876a0b4a49dcc41126f1c146044935829a0072496c2bf058618bcacf47af86fe265a2fdc7af0bf524a610c92fd05861d84a2d492594c616c2490c015001204ba448c891165d247636393f892331ac4357801e92275054172490d85360ffc99382bf0c761fb4a83852a9213441cb454905a61e29f247ec6cb1cf523ee2db85bb1cb1130e23584c2915322a46da48638836218a476c6c50dad22a63828e8c8f5b584c2d8407d8f5a01f244fc6a50d4e33da448c3891b69223e07d801c90bb106442e407d80fa224243dc07d113d17ee03e85fa8f4701f43d147ad80fa1eb23d2c07d0f491ca603e872890f31a94263475f8b6e1c143af4877aa924e449df458d880e20a2184d2cf0e925b44780858d0611218e20b8d8290bb1054608485590fa4bac45e48298b8a55fc95f8043013f10cc475809f1be91cbe89681cf216916ce21483972ab91656206867a8b1308a4ad68a3885a320a440b8415046a0b422a2c6690a89152606496228a8b4d0424c80731e0d0e461c8967c8a7f0c5c96a4507886a1cbc3c54505816a5732281c4e5288912263a7878914be0f1c24485b10d224cb20f8c5e104d207c227fc501264113f6318862f1385004621d801088ff011c23f4459a75614121e2c1db19860f241e380c10176116208bc1172a1a0f142808157011a06ca268c5e109be17240e281eb25aa2afc13483d7292d131614986d688bf178418b81eb08be2afa23ec1532be6588c1e883c7098a11f495f80c10b3203ec18b44c5822a042418b44af87a602aa22fc0bb04d11176273815d021e530222dc14b02aa140222ccf3f062e18340f443c3862e26da1dbc4fd27563e5a18bc0d701a60072186c2fb086617240f492d502b6168c280890b044d0bee06b931c844f082ca3740afa86a4c8471f87a929a901f652480af09da0edc03e822705f6299c4a2831706190bee17d822700fa292405783c312a61714ac294c3015a03f4522845908be117442a43c385f625bc5244317a216161a17dc22700fa0bec0578571061a15cc51587eb12750c36113807d05f60edc53387eb1289089e05783b7044e286c4cc822700fa0edc5338317015e16e422c845f13b60c3218bca49015e0edc0808105122658344ec430d861a089c1db8a4900fa299c26486bf10da291c22d845d09a2175406494d512d50c3611383b7149201f4533879914ca132435f81bf015e117c22d845d199a21b42668a46844f01f411385d1061a0c5c1e184af027a2482257ca4900fa089c18683170ba20f0c0a089fd085204d405785b9037e0bec1cc90472c3e0f24543898906e10f0e05785b9037e292422c845f08b615044f988810e9221dc543850709f90c5e2e880af0b7206fc52484ed08b2117c22d879918ee1c8c29f891911021d2443b895d123a13fcb06810513c90c3605785731445089e51180af00fa29242b9822700fa2924057845b08ba3db438480c9026a3be452b8a491eda0324057845b08ba1c2409a8ef90b72116422f8c770e461514440887709fe0404082890d2c1a274a113c97b099231dc35f8723126a25a203eca49015e116422f874b062e173c11381bf0b72131443a807d078615cc2ca891909fe13f409a872701fa0414381870912b60c344ac43c38b9e1d2c4948881149202bc4b18709026a16542a4857513d21aac482407d83c2032c11383170b9e1d2c05785b9037e07cc262887510ba0734524845908be116c2b984af0b2a246427f807d026a050439180fd020a23b40d8839f13bd089e1e183170b9e0bec52480af044e140c2c48a17127e15cc2e2865311f6259c4ce89088b130f0c18b85cf149202bc22c845f0b1207042d9885f10c621fc43c887b0b8a194ca61896301fa15cc27f487b949202bc22f845b127624942b989950e1116ce17d8a4908b2117426084c30d5a02b4ac2892d2d5e24922c4c3c3062e0bec524845908ba131442f84c109861a7435680ad2b0a24b41ff95032d59140e524845908ba28fc4a795850ca602b44bb84c30382131442f4227862e0bec05785c30a0615c42b982268a07292402687031ea61a742e780af08b2117c22d845d09fa21d443d887f098a21942a081c1098204d438489668787293c05785b5062e173c22d845d078621d443584cd0d8628da1e1c317078602bc2da8573142d0f0e05785b70b66)) (q (ReplayFast.packedGroup 6 0x1afc55880cb15522a242de80b51fe657ec559885f2b6e21ac4778ab4952b2a745578ac9161a2b74354879715562934204840f0d7e2c040658aed152a16f405a8ff32bf62c0c42f95b710d623bc5824a9d966e2a742078aaa955f07d454f840f16762aae5108aa08daf0b2c36b8b1515fe2b3458c8aaf05262a8458d86c50f26175c5894aa19e2a366a36bcaa115561b5c3b88ec316691b5e2128f190dae2b545678f238d8a3c3e2598f0e8daf175c14986a90dad3c662eb8b0705263c6436bcb1f0d9a033436b4f198bae2bf2555cab715562a949748ab0960f2b5456495f9159d2a7658381f515393c4e7858b2495430b2c5508f131672366e2ed874f0b863e3c3cb8a291e46366c3fac7890f0e555433187f51e321d02791c5db0b863e3c3cb8409112a1dac99685870e220d2404483350a9a12226cdc3c70ed64cb493b85150e1e366a78cc54d2c712a8659b8b0d15b62af459e8ec30d520fac0fa8aa1264202b4ae6880d11661bac5924f13886a3c4a78ac4350bb61d3c2e18f8f0cf61e5c51493ff0b1e4e5c33185870fea512c34a89ec9e272c2459c8ab90cf607d42078a9e9e23102433d48ef8b9a12cc4774a598bc22962787c0cd22ad3c2e2ea84d29e13194cade8abc95d71e6459c4ac195820e049bb4ac195820e1c5754f058b8214a2780c20905853bfe1c08afa9df70aec1454edd9dba124277ac40726e6043c779c50103b91816302878a9de311ac8a143518f3a0d42777c5cf165d3bb62b3856b09ca4f6c8254ee9881a1dbcb41968a86470c8cb454ee3881a1ac4318876e9ca71f44004829b07aa1f447b18e529dbf19cc5634d17875e345c1d64edd80a63b4a76dc46b1651353e83786471a9d3b6682a91f90952484a76bca95160604145764ed5895249ba769c66528460b9a768cadd15d257e456f4ecbabf22c8244cc89916113b1e36386c516493b0e584879316753a7e2e689ea94671b145194e9387fe39cc59d4a7f954e3db456f80c90ba629fa502c4b31409095e12b93e29477277c1ec8a3a9cf32414b5a4e2b8b7629aa4b2c96512f238ac25b43118c560c423bbc13f027a303a0ebd43505f653540ad850103ae0c5a2a1c777027e150a72dcd3f0d9637f21a1c13f0e4e4bd2186c2fb061a034c1a1822704160f24060850102c23a1272cc6a90d4a3462725cd051d2538aeb3c93b09c530a8468b45438e4e150a713d2c71a4d387e0f58ee101cd37b6b8d8dca9bd7036cb378c8c9bab352471286cb1c19373e3bb8c149b8b105420c8c0e9b77084c35391ae9b53084c1564da38d52387a666c979199a12da6cdc6910d6d365ea5a83ff05360c944eb932713be0eac35982730d1e27526bec213235d3556ae88b209a5726acb634d1d97da1ab46254d1788624f0a66bc40b018a4c14359840b053603144eb4ccd85460b92091c1230222331606a80d90039322e23592e2871736fc4078cce861f0c3c1c5940091e30a6c4784c8797c2084c5f74c858802396c9ec8500986b03141924c1195ae2c8436384d096271b5c0668b12980310842774bf793560072269c293084612cc36384d297e32c7c5918a9907f629e25ecc6a924bd2e463568eaa96bb025414548f1880203144788dcf2ebd2d56212874b2de524864908500955b086c5154a83950612da551d73f01cd2a3e35286a915b12a2e35286a917e12a1e35286a919ad2a0e34c83e495032eec5bd86cd17a129fe60c86c30d8e2ba253dcbf70d86300253cc78f2ded28560258a149297137c4a54a7783925b32168c38105a121563ca885490f316ec43c48458f26211201bc03728ed29ae3ca8a6a913310fc44c48eb886623aa4cfc575133d29d614d8f2c927b16ac49e4325a96a0a6c215967707fe0c92154c74905510ac61f582b094e724049de427782ea09da538c415198929b6204820d0ed529ae35296d094cf0a7414f84b6946b030c161937d146929965478ae712ea2b8a375c6c70dd5298685d84bf248529760808d968dd71aa43754a5984d207b252bc03d01cd294e1f58f1688bb178426f845d26ae035c070822689a30fe4468445d8b92178426880c1157d0f0e2f0845d0786030405d831704d207aa2c9c7490e0a0dfc17881030b250f0e2f0845d03ae0f0c134831712b1294610482c483af101c09081d692f7298c4bd4a4f9a2e1a9468e4a4b8d8a382a4acd2d507a6256455f41df8462012402281de8443088432180410515118698a89792a8e1182524c65f0ac90596af7816484a7177c9cb825283e309b48db416582ca59240f8499d803e24644ce4a47a6fa3cf41604a4589fa1a0251fce811b0a1b347544a23944615aa51ec84f057d28ee31b833a94730ffc9f082be85d71b643fa82ea8ed34cb43b485c72c4d1d963b286af2b5528de037934e864b0c9415f4a338d862b7a4c8c159132118863a786208beb137c2fa4a318c5e5a5a07dc3d901f6213a517c5df2ac528ae2168f432c521a2e1d5844c869f180434541f182ca0d3c0f84a2389ca1cf250dc2190c064bf250bc29d01552856a0e87fb0edd28363b08996940f010401e8526940701a40368c1293fb508c4fe4a01858a275c35949e7a84656c41b9415f82be279a4fecd5b13ef0a34b27828693a70a34ab782868dfb0f944e986fd0ad113ee27d921893eb0a6c1ff8dd5264d27ce2fe94ee93d316b44e949e58392) (q (ReplayFast.packedGroup 6 0x9216ac3ef06f60c24841414f8536053a14bc0bd041224d404681b8852b1d2c26c95b50eb108e620d96dc846f1b1491940ed8d8e12cc35285bb0e9207042ea842318320b5c4368873076a0a5414b8861259e20243f3881f2bf64b8cb3281e505aa00cc31486f501da08dc11c807c886f27ac9ac96b482a3103414d82c1260a10e43a794af044a26c436886cf143e167c30b414f991a054421b80db0292053c6f58209098d13ce12194b914ea0e6c27947a5870252ea396c44523d5175e046801c8a07178c21d969e89e7036406a80970039134e06689ea898f026407341bd8f4a06f223fc10b02360072230c72d0a050ec662186b8872315cca8043538d861c921a5c72715f5077659a847f072207741a98b1706323db40648d370ca607841a596af0f1a13cc2e98b2086973db40648d372c520c6432981e1152228cc26984f30762174c9c58adf15ee2b3c466829306950d4e58b847f0722077446884c71bbe0ffc2ec8a910bae10ac62194b5053617bc2f88051148e0d4c26f85250a4e0cb44f291070252010c98243538196377c54885d707fe281454880511bbe175c62185ef053610ac1ff87710e96020c59c83e50b760d4c35f8461128216c45448ab109ae06fc4ba84b30ba620d21a9d4b513aa4f8c1a980e11b2d281634e86a5260a2c8c55d8b2b015a574447284c292831c941fd8a9e91a31dc42ec85c306a21e744e88a330db256dc1df80cb165220c623591fc898f281454786b91522032c59c88d1152201445478f790bb21714ac280ad1062137c09285b10962131a418c5bb106211ac4e58ad691a316ec4a0938b119a235496588651aaa2342418cab3163a20c45684a058ee217642e183511ea61e744e88a330db20d24adb83bf128e50bc06588a11dbe3b6c937494187f60fe4546447f8722077423f8113162e3a4c69b83190d722a3c4a08ae90db23b1c91449419a6e250223fce93166a2c5c23f8b3b12831e6cade8e732b6e0ff45358b3888ff0d443cc8abd15b63c4c574439183ba250423f8ddf072207847b683192d5e34dc064878d166a3bbc58b84f39466134c50283b187620fec2798a98940b1dc49c58a79119a21ac53f49dda4fe4aac25392b487232cd44ee8ddf14ca52d41bc8b1715722a446ef839116622a6c1fd8a9487232a446ef8b39152a0ecc1fd8a052dae0e445494a958d4a16ec39286c3164129965488b170baf175c55d8a8915622a9c1fd85d314f1175e51985d7084e2a5c46f92cf14ca3c3c5f849dd86a2586c21489dd165a2adc58f8ae313f22be24eeca33165e2b9457d8b2113ba2ae2548c78f167128161fa83fb152111fe4a081dd08fe0c6469b8b17166a2ce4572878f1821134e5198b23140a2b9a23fc94103ba2c5c23f84d3166a2b5c55c8a9f16422ce454783f90b7a1b0c3c78724948b16ec39248b38b7a22ca269c351166a2cbc56b8ab916422b942e784d288ff11fc59c85bb166a2b5c55c8b21151e1e3c418c6c3106111fe2009585009a1e743ea847f01ca032c5228491034129ae56b8a9f165211b457944c78b762a3c263886511aa5ad41c5494183ba3a4c0ee89411676294618c84c918ee1e6c3319555118e1d024a0c1dd162e250452887550b762cd45978b3b15ae2a7c5908a8f099202d4afd86bf10be21ac4778b1094a32bac59b8abd16662b6c59e8b250ba20d442698ae89283561420095bd1e1202b458d8b3716662b6c2e886a9164a134c57495dd06a21e3459e880f0b765afa43cc2230039205614995808b2b587440741dd962e077458445059bea07bca5f83d302c6057452841dd966a07746ef8505063216542ee81c71d862c8459d8a9f15ca2054259897f0d86174c3a5841b037e16f41f695f91672455c46f88e710121a743a685c3081a03243db84d7265a16c46fa8f1714ce0f442198379122e2bec1c08dad158d16562ca8b348fcb17343f2459583ba141418c88150876165459c46d787de21e4ad7938a8a0b2c246ef85051571077659a8b09162e077436b8319102922ce05a95fa902b2b945098b208daf2cd458b86d716160c6456e8aa1161a1b142128ac90d523b0c40a8b008dd71aa47f946d786321b5c7618aa116711b5e36b86a915ad1b5e18c86d715b22b9c20b8b230d8e1bacafc88b1167a205ca6a80c927f11b5e18c8aa11166250436b8b3b016a57e454c4941a64202b436b48b3960e2b6a36bc3eb1da2573440688b30dd62c820eecb17166a2c2436b8755151e16ec53581dd11aa219428288d1954a2a2405a95fb156114160fa8a9e83bb1b5c2dd8a6b119a4b2c3aa81dd0d7214144bf8ab10b7629ac46692cb12fe1d545478acf0f2a16ec53588cd25961de439183ef0e4a1afc4bf841b0b8a23643db88bd06f22b7c4688af707020d141bd8ac515de3bd412291ce91a3234457780212c562b12468c4311dea09349c345058eaa1ae454781dd0b7629ac46a88b510ca1e541f788d10dde032c35f8b3b15ca2c8452692e30be2129c90a41dd966a2c243aa8a8f0b76105c1f7879514d6235446c8811116a1edc78b8a130a0a1d5454785c503ba2ac2282c50503ea2a62282caa50a0a2a220eec1c1159e57344a086eb015a0aa40ee840715dd1b5e58b86d71669130e2da84b309851b5e5848ad70dae1aa476546d78dae2ce454a8ab7154a2af455386a90f2e2aac5268409081e) (ReplayFast.packedGroup 6 0x37c46c68e4f0f1a0dec3638447108623ba6d6cb1f1d322f5408285b91b5a37260fa8c509b5b3a8c0a78d8d1c9e3a2454a857310da39b258fc40d144210342e18797265a1dac35796270046512c19a4b17962e36b420d8d9b0f26372458f81f5177a2edc27780c9001e0eee5c98ad907752c7e3c98771163d37263c9841b187230c43618de311c61ecc4778c289b5b31140fa8bc8963f07d458f8bb69b472df45de92dd0d8a033447187b31991366e6248d5583ea2f3258bc41b0e6a1aac0a78d551d3639ec6f28793162e378a6aad3690ee21cfc6ac87931aa935663b886d90e7e391c6f48d851d02465caf14d558ee21b6420d8d551ab2365c56d8ddc9b2f1b0c6f1848311c64a643d9872711de375a6accadb1ba135567328e471bd2361441d8e809a5b34b46674d4f83ea2fba696cd2d1a9e346c6a8c3190f2e140a6a7c6ab1a9e343456d8cd485ef34346898cff19da1b0c17b8de29a9f1e4c6894d2d97de07d45b74991945e52b44c84d2b8d52306a45ecde311ce1edc45e4d21a5d230e2567d40919862b3c0ff45c78bbe171a682d18d03c6440246ed22311ba4862410cd511a4234b44108d5891bb47fc82d88dd24191b5e25986d6876f16dc1db4cf599ea1d663ac8e1d0f1e389267acea71d5a1e4c711475f9a0a1a9c3528cf48eb31e543c88ea8897716140dd852b074e4c5c14544b991c61d6222cc5b70e0a12e425d84590ebd336635386a519b1342e36286cd1d0533eeab5973c991b032440a4c71878e07b2626c74d1a5530f63638c9a959325cc2b44879880a0e545648acd05e653dcaf68878986b19841b94a9d953a2f22608c06902d52fee6248bfd18821f646184bf1875611521dbc46b076d2bd657a959103b1276e3a587491d5921b626c88ef08d6276c4364a5d9dae040c52e4af795ee38920f4d36922c201cc0f44bc18c1a07aa237c10508d611bcae4410381fe040c5cd4b3da97a4da4555c07301cd0ede38283b6883f033420f4a9b89661f9442f8c8a94f7388c0fb8c4e94972aac53d8bfa92bb292c54d441d92ba352c20e8dcc966f0bccb334b3382a606ca598c3a703752cbe30688028b8f1dfc2b445298b8e14a450a8524965b039c1618099012608ba595ce5b1c09107e7038dff1b923844259841e964b0fa4af54b23ab1e039a58fcb7d177a268c5ea4b1d87de56220a8c74f08721f24a578151198a1a74358802501064bb258dce2b11b21edc5098aa917192c665c084ef16e92c5e9618aa8959b0e545664b158b6a31c2168c3f305a108de3c9823686470f6419146d78f2a1b5a2a1c5cf0a8520862db882095ef14c46f6474380261d0a554c3e915ed191e06c8646929f107455444618c021182478cc3511e11f2606187c88dff03e437f47658e9a1d922c9c3f50b25242e0e4894e891312243c247438036242a188c7970e8500d601a831096271b1c5e04b0da63215aa585c0e32b1d2c1e3548d7c94f72aac53d4a1dae06485217fc2ff14392c166288dcf18892c0e70a846b1bed2c063568da295ff05649724afb8e0a39aa57cc8f91c7d2bde20a974895df1a9c7374aeb837203bc09842f982960be23ecd5c90fb20fda574c68904b92b9e21a837695c7021c61448cf826207244674adfa7d64ec256ecbb7101e2dba2c0c58109be0b5a56dc3e915ad2b661bd8b9295af0dec11c4a9d953a2f5247ecea10eb6233496588fc85bb555416e4ad595125cfc9af80c695a3342c44f8d0e949f293c67d4acf808e3ee2566c2f32bda11fc564c1cb1c512b168b9921d0a7248e255ed65501352aee35295fa8c8f023c122807a8afb41bc6a786470c3e15f255bd365292907c691381f120bd2ad601f91a08efb417c3be9226925f0b9c171865b125d0d2e1a58b3a95670a8c1744aafa93a2abc1734a239446159a558c10119392abe17193152626199449747c9853610143e4454580ee15122ebc0930bad2aae55586cd0d8e3132555cc3d0d8a30da554c2932bfd03b606680ec954f0e540ac873906e619b42b54aa58c125a421c5c38b1b4d2a863938d928dff1bfc17f45e387f2333a2a2c54529ae4ec2152d4d50bc610ec15280a525824ec254fc5e3087656549d8960928d9292e3668a4a953b1c9c5c94a9b8d8e383a54cd55512f2566254ad4551d112a4e74586c71d5521be437811b10de054c04981b295230e0411c4a578086295a154c3f108460aa2447c2f1083a5b2ca7d431b8846376a182c4012de10c0e04981a9111d0b463ad8705020a0c6a133c26721a50ab6168883c85530a4c3538749055a0c0c1549616855b1d24b03830527fa0ab2547c309107d2a361e494ca95130034004817294ff41a40c5913894d7012c23d488380163bf21a1c34311061d62532c0c3279128ce8118197229927c62d8876513e1287e53385b0940b06e419681b282ab05540a5820893ab17f498994249347109c7914941850e565c14748d180ea06e2439c5c71dd121beb11950d062d0d0e2e7834290771b342cf47ff8d2a1ffa413d73f104d20d67699366904f031c1079516903f0354b1742f985f20434742481395ea53f407347e78d520fdc2de80b5102620ecafd46f581324b921fbc3f72b7118a62e6861787ee1aa405a89eb26665732283d5550a0d172ea33837683bf103c2e5882703bd167e3ac82f790de23ba16bc9a32c4500961e883d905ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45b247ec37f05e21c14a7548d9a24e062c82b48c394fe06540c690208f7f424c0ca925286cf10141f28a2d06ce030c315414791861efc0a348d781865d0245bc40514ca088cad1974090db15f406547b98412007416191db009d18ae1e495f68607068c181456d811a026412a426f892252746ad4059894600ac12f826f0c5615b402c87bb0f724dec36d82171fc2223ca1e4847894e4c944234843896616d4235898e9077044c70e445b9986046417c85850176116c2eb81b28faf4a7c87c8a4a8e030d3c98c44f3884a13ba205c78d149a33d20afccab194a1e5464040db8fae1c0406d865b14621a0206dc7d70e02174420583cf2cee0a6c97e8a7502be036c065415f94ea1c044bc8243283613cc071828b04364df4662857d02be17942f584e30a2a145c2964837973e07dc5a74833906607e43774833974207dc5a8415f825a057c2c3480daba61e7a3ebc0e114e91ed65e9879517991e1e98a87188ea307e40ee46ef83e63092375ce2303ee07e45a945d185365b0c982453b8e6e2b22267c84f25f912f631782de88e30c649e6446f8ea21d4c00f44598872559a1fbc9f70d110fae1e39502877f173426c8573090615021c3d1e923c612748f243418966559460c430b8b8a4dca184c1a101950b7636592c316490b66544847885ab2f1c5c38bcf17762ed45d38bc308d6120c382857324ae4cf494342b19aba0c6461542af88d64972154d16126d252f4b7e81b283a3026407282d8812f3314073402180420b742ed81d10b863e3c3cb85710b0a0efc6a882a9162e025c74d8e611c821bac7464097812e0abc52686bf03ea30c46148c410b7a21b2157c1f517f50aa65e48bcd177a2edc5d48bc516a21aa4785846b090616d40e08b7d153610e47d28f830f0d074616e8021054e104415282a9162e07d46278c490b7e1e54353887d1862235c3da88d510220fac05a82af03a20c2c15842ad989e30c42368c40854b1aac18c9435054a052415642a987d62e245e98bcd0f2a1a9c1548b7d06322d4420c82d515b252ec2dd8bb685ab2e245e98bcd05522df418c8b5108321a9c1f582a70f2a2edc56e85bb11aa52ec45a838716c60264b1f86710ddd0aa63538795082e0a4c16a8309172620fc3558a5316a2070415442dd80420b747518bc91b6a06fc0fa8c450d560c646f28d7f16aa20fc55487931d350b7601083eb05ba1cd4355831908b20d046e08d8d1be23aa41fb8aa90f1a13a474c87d91cd90fde6c682931c9e06fc41e95cf0db23a249b48a9509063f2a1a0c1bf06321aac39a834107ee1e4c9b48d5887ef173c56d83190d5637a469c932311be20341fb8dd68683173c4da83eb1a4e36e46c982930f261b1499187d70472238c1a0853a88b30fac5ea8b8917262f343c98ad685bb008416e81f518a231246908c30812f395473a80971c6d0b765ea8bcd177a4ba45db42ada9aa10ec3a781c70559025e2de84d908dd0086421802117923a840fa8c45063235fc73d88fd14263982010c83707d2008442188fd0ba211643558319012e3ab46f78d8b0a0653541bd8e870f1a032478b86c7107a21ac6648e4c812f0c6435581c7037e16fc238874f087650d4a6a8149012e104415282ad85ba2b7a04bd4350292535418b809301a6032409a83190bba10ec39a86ab116e140c3a489b5041217c41dd80971ae235e46b2883b1aad025e3ca83e9055a025c10d837905861a74a5d43bb8876177435583ba855b0ab4b6d8833070e31e2156cde1193a0ab455444718f2a1aac4da879f1be213a41bd88331d3111664218021106e23f42e88d2d1086008441b88fd0ba237246a785db0f2a16fc3a481bf03ea30e46188c290b9a25d435284b30906116446688d508e2020c25e85850b8221ac432846909ae133cafd94910a4a032405682c30c7e2cb22e8cb6f17aa2f4c3ca85d116362d422e8cbd30ba228945be8bbd176e2ea471584b30906233443584cf11b223ba512cbd3177a284c5db48fd906e00844218bcd15423a9c18c85dd0d561cd4754843b286a535445b814901a60c5c0498d130a0623f42f883bb841e06ec1d3821b077523f62818de91d221e3471a48d98192289241bc843171236fc41b8db890771a9454d43bb851612ec0a7d609280900864218771029e1e4c3cf8dad00422f240fa8c45063213a46bf88fd1d190086421814f1b5a0eec0108d2d0d560c6441d40218042173c1f487930d560c6456d8d3914f2375a010c5cf07d21e4c20d87711b4637340fa8bef1b9e233446c92cb0f6e2c1401084f317c1373eb5a8c309b9b07d45fe4da394f207d461843bb8f262dbc5e983bb16371aac18c8b7d16362eda1ddcdcd16c61e4c5a88da3077613cc5be4dcd87d20e1c4228bbc9b472d443c982cb1b46032a6d6c843029e2e246df883783ea302418c8d271b4e284c6d7414f9086053c68944598b7e06fc6208c31020a13643ad88cd11ae20dc3da84592b8d34b60fa8c4e90db0414436483b9cd637bc6c58e87107639320a7c7710f3e33d45e6814f154307d4624414f8ee21aac0a7873f1bd2361436c8e81232e5912421cd2d10862a846e08f8f0b0a2c7a550c84317122a8458bc1f518112a866dc8db50ee21cd4355814f26d21cfc5508d270db236846d786c52bc1210e58b8dad0b0a3e3c7368ea31d522f546e48e8907d21aac0a784e92e86) (ReplayFast.packedGroup 6 0x37021fbc4251b2e033a1dfce891bba17dc6d743919a6e194c02f80bf052b3a1c7448bbd0b9e0fec53c8e54817f1e3418c86d91eda032402f86c7017e393c21280cf89de38b205fc4830be207742bb928480bf0c6402f807d085a02fc067878d0f36014436c834103d22b946c68d711afe355c2bb8294868317047b680d301ae17740e3962909be16c425b86770c1e181c39e8984852b120c36185f12509033e05f807d1a6e0c64adb96af0d72033c6c58adb0db236346b8878f0d864ae2067c319118e0ac205fc3191af201f405f96af06320a5456d805f03ba194c0678b7d1aca12cc2db810107f632fc05a95ba85631324a398c76817f0a543a4807d1eda032432983190f1a1e6c06782b1068216dc05f8d69170234ec2598975037e58a446687e51b0502fe18c807d1eda03243c6879b00be077406782b1017e35fcb148d3886830c6403e8f6d01921e343cd805f03ba033c1588d7b1a6602fcb148d74856336346008d64852b01f469b83191b15070e2529298817f1d2c03e8f6d0192194c18c85cf1a6e070c26c80bf0f1e35cc5bf8d670d8606fc2dc8340817f070c26c85750a8601f469b83191b1634e44cf8e2681634c843cf407d819e01f405880bf0632363402f81dd063225fc47187b311c21ec42e986c31afe355c2bb8483199213340648591132a52fa058c319052a02c46a4429580be0c6457240b1817e02c418c82951afe355c3cb8d8b063217746b885cd0b8250d409a94d50e9e071c2bb84830562151c2a0872309ae4ec44bc85b085630c6444092cf1c56359214ac5dd0b8250d42a294d508760c640e387891e4e4f342f98d570cc617fcb1c80e30d0214240d040b18162070e18c8d78817f02c418c80bf1af250d4a6a80d304d2071c2ee83192c5210ec05985c12b6e137c2bf845d140e1e343108933096212dc2b285ff2632362c5be8d571aca25b4234857c817f0c646a4805f0162077418c9629017e34cc22e81f9172502fe18c81c31af6117405f41c386320e0cb1497430f2607e40e18d6b16ee22f46ef8cb883870c6422e8b7c8163017c18c8ae5016201f418c8294816301f405881c3056258a4276805f0632377c1e1839119ea0efc1c183891a3d0efeba183bf1a7634c445e8cb2877f0efc3d78d291a4622f465843bf9b1e35cc45e8cc087230f0c2e285dd0e9a5b1c626932112f6242a158c05f0632360c57088630f260ac45bc8ddf19760e4445e8d6c87230e0c1c48d350b1a3492158c31900be07e457041c38162070c02f831915ca01f4276805f063207e4158879516fa071c2ee8319087658a4059807129aa034c52c943502ba24ccb1885c50786140448b83a903b203f4025803d1042214cb0483f685630c64a6a80d3286a362c3088b7c852b07e45be41c3863235fa058c0b1019f0c646b840b189b201f402f83190b9a070c36c80cf0b6a12cc0ee857501621d2c361879312fe237c4048fd70be23fda0e1c1c300f907ee1df96051991070ea1a813529aa032402f831903ba15d40e184b31df2120c6ab41c380be07742ba9435026a5354064874f0a6213b418c85dd038e353415883bf1df2221425887b303f233245b986bf0b8a18543d693b0819f173426c853100fa017c18c85dd03ba35a46a685750d8625fc158834311c234bc3d884332aea150205fc1f9170102ce2e187970fea3e3a03ec3191a91017e05980b1160a0c6402f86ab1a71017e18c8d7108420c6436185d300be12147b68f431a6e03242778c190f1e1ecc25c8d8080bf12cc2e986c308420e442da817503c21e4c4bf92e909de238c06487b32c46133402f807d052a06fc0e181fb0f96033a03ec3910e6a0c6465d80bf16f201f46a944858d86108418c85dd090a35142c19623019213bc3c6878f0be6170c71144858b3e34f21c8c319072235e405987350d560c6427485810f1a1cfc36c93691ae236346bf8d390842365a1c8c3191aad02ce18c80b31aad0ac618c81e10562120c6b040b3960a354418c8d8b016650d40a494d501a6175c18c8b2f1aa2215c2a2843b0e6a1aac2ee86a50a061e6c102814f0722083c2c283c501c206ec1bc8485090635044dc8b750042215445b8cb6890b35145bc8d350042105445b885519750e466ba84831ad5053e2f8814e840b10ec4f9944b27624b04a0386b2829f41f494184ad09524a240a7925a81670c6442b94d5019250d409a8d51016611ac281879b1a921a942da8e2b11aa21949718d70816736041c88d7281630c646c6407d87da10fc18c846b096625b42de81cd037e2c6c06494d5297e04d40fc81dd2c46008443f885f10ea130c97180b301621a7434f86a314161d2c6f186c30ba6237c4718809040a1ecc26d84dd099a1214243807c9417363c6c185c32e5a13642b98a0a90ff4b2c43f897f077e360a58dc75109de0c6423584b312da2c6c6c78857286a360409a8e94963713bc18c8d511b192c5e2c1886e960b0c646b24aef9a262b7e68d878f1a312346abe88d128a52b7656d8cbd0d5a358a56dc6a70d4a32d20bdd155232605ec9284ad9a2b646640bd925495af119c7678ebc9593312462786a51861293e5278ac90d522bba564cb911cd12a2e5b486a7177129fe5458be90d4e30ca516cd1d185d28965b68bd91769041e487810700120bb24dac0d91d89041e4879699020e3afa4c7d0e703c6)) (q (ReplayFast.packedGroup 6 0x58403880b300be105ca6a80d3019250d405f85dd03ba215c0a48b2f0bae00842c2820525c20de41d094df14ca3c5c344883d1cce205c62c891d1905058605986ab03b902ce06794d501a6177421d9631126650d43a78319038e05d4059962902b6141c0b0815d05ee1714186858d0a0221dc2c384eb0d7a07642d8803d12f212dc9d885ff0c0e23141b0931913ee5c4463788dc846b1e54726415da9aa10ec3a783190bba071c2e1867b0f2e3e3c9ff93cd0b0e25e434789ec816737441c180cf08760c642ee81c70166017c20b80cf29aa03247268e370f2a0fbc3638f17107a205c9fc8ced1bbe0bda067c341052a393c3c9815d019e2c446e883831c8208e41d996b0819f0c741a0805f1c9e1e4c067814905a61cd427f8ba907da05747208a9119121b1418c86d9046a38da0aec0cf02a62c4416985c3019e057417d82f706810beeb1a845e85ef07e45d442d38682393c3c982d31c6d0a5602f8341082e033c18c84332c52056c6fa864101920a5471d8e450b9a0bdc67893f9103a219c4f58e3085ef0d04067815b0632190414a8ddf05ee2eb214ac4331bea032417d96290d56017c05f8793052a38cc2e7957711da131447383b519ce1edc78b820917490a563c984331bea0324355805f082e174c277881503ba33940fc8ddf1745033e7278341052a17740f580c903da104c0678e36868302fc6fb42d7ac520c6439a962302a621bc16b80d313b2139c00e85d7166606e402483a716ba54ac380856a863b1aac6e843159c72390c74f8e2e85ef1aac0fc8b1085a7017c05f82d30ba60bdc6fc8df30d4a2bf217bce2d00be284c72642d39bf638c45098e50852b1e4c72741158e6a17742e288f9022a0c5c55f42358ba61d2c04c86ab017e37dc6e8879312fe237c47387b7155236846cf83a1175206fc11a886f25c238b47208e3d096616d4b6f42359ba2160c720873f0e4e17c495d41918e6a1aac18c86d9017e017c0c88e2512ba107470681c30b064da470c8ded0e7e57820e1c6ab017e372c2ee8e030b3e3864b1182d701921664277878d0be506460c88e89046a026439a86ab06321b6402f85dd0f261b1402881c3052a57cc2c0847d10de0b5c59983c707a639d45de8daf0b3216a44678e550fb2010c02482bf19fd0a5636c86c51bba1cfc73d87272461070e2c18ddd0e7e4da473d87270386425a0c8c73506321b6402f86c703220a542c285831d323a8c9b484830be23f2c7e48e6d253616d43728a9a852b064402f86c7046a026439a83190db239b414a858116663a649c88830852b3a8c9b4848320fe12b4942419180be105c11a87350d5619c418c86d9032216142c1873f26d225fc47387b711be2184afc869d0f26365c6f28e611d1a2aa497482f7098654946da419192fe238c3d9805f2bf21a742e987930d8e105c04c87350d560c6436c82950e7e4da46cb857d1cc206449be92e905ee03240178df4852b588c2c08b3301924e4426a861f242d08d635582350ce60a5464b8c79195a1e4c4bf95f911c2239c34e87b10f6e2aa463982d32d063274aeb8b17193d0b4e656879300be323c4bf88e30f661b1c20b88ef142613bc2a48ca0852b02fc6404235817e37dc18c86410d56017c64484171c6e393c6e887930d960e0411a88e3108a206c16942218d4a16ec3d241e9a11a062c8a7416588a22fc206bc55f128616c205fc0bf03d23db406986190e120574b1480d71a6e0c640b296af07fe08243c68051068207ec11089f313de0cf49a88295125a18ac5ae8a2b156a399c2f8857d19110a5621683ff089a071c18e8aac84430ffc5328aad058507ee8ed89ac82cb02fc7a181dd063207a47b680d30c3258a40648d370ca610b402f86b9077e0884964816503f64e44aa4953f271e01041c88e67062a2ac45b141fb84420ff421692c9017e07a47b680d301ae0324329870900be17740e380e329d21e342f785f103f61a2402889490af9088605f81e9077e3d0c0ee8f6d01a61864329812d04424e3c13bc0e101c6013cac3828108aa17c475d4221817e3d0c32981e9077e34dc18c8f6d01a61864b1480d700be0a5423b95492a7e01042fe863d26a204b435c81dd01920e44733822104ee0c521dfcd370d7202fc7b680c900be0d041c880e107b90a5669b86b9017e3d0c0ee81e91eda0324329805f025a07ec18c86d91eda034c05f86191a6e194c384829500bd0e465778d1b19fe13cc67c429581c2038c0278211052a15e4abc855703410a565e28e991d2e162c68341fb9c6e393c5d48e2d19da174c30b41e99a6e194c2168f6d0e120c643cd84c918ee36f49e689332b6e198c2ac85ff08ee1a0407184510afa368471e8e4d175238b42368cec817f294405f41919cf613bc73040bf9eda032469b865300be02fcb5783bf052a17340c88bd51cda185c68d4191884a06447358bb719f21e3c40c4191884a13bc3c78adf0c2e2f4a05fcd370ca6017c1df829500be194c69b8f6d01921e341df8391085a07a438481350d8e02fc355819107ee393c0fd8e9887ef017c3298d371eda03241df842d03d20c6436c83f6872310b40f48d370ca6017c1c883bf9d422f247518e7b07f6174c53c8e6087231e3418c86d91eda034c06b80c90e1204d469b842d00be0e4435581490322175c2c2820f03760de41cf83bf0b9a0fdc7568e6d086e) (q (ReplayFast.packedGroup 6 0x14220dc6c5162501f620b841b00fa36222e9c6c51879173e3c98bd48b7317c47c183348b27319464a86cd195112162428e6489bb137441b858d0d8e2d040fb8b7089bb13740f981f9183a1b1c5fa4591983e07e45a544d189a22d1c0fc8c1a8b1b2d240fb8b988b17377c4194575893641fa21bc43712c638822afc55f09e7292c0fb843709e5157e2af81990302462a2afd24f030645e22abd17702ee44da1c1c3831901152619d82f30759151e00d84b6898b131481f4545875a29541d7454395820df45764541886a1812283c5350a6e464202ec08b00ba032a281cb851d690efe0fb81f916a1017602e81f7077d13ce26e8b9e89df20dc26ec1f903e6308a1c6c38d070a372a268c1f709a1136e3bb813b18590e0e1c6838318f113561d6833289a307cc5cb44cd978e2c745e544c5831e065c80b901f04c24052261c6a52d7e25d2211c4230baa03340f286cd259912e631e8914896b35c43618d8c890b12146b486c71cad121636286c31ab90ece23e8485096a07d470a8e030766383225acbc5177a0ecc5db4485988230c41d98c3888fb2f2470c81f518890d0e2f8834288db31243ca8c4e81db388c6128a09190238746a48e0301da383222fc7b503ea30e46248c4f17fa284c618445d9f0652dc19a443792c625746a542999846382c73284b3173e16f470b8d4705323882216ce0d13463892212c317297d10762df87248827073c5ce440787be287a1fbc02112d50fb660d8e051a7e38046fe89f91b8d0f761b19602877f38741ddc6730eb90ed614e80bd015612d450042fb853603940719305057e174417d4343868607744248343076a07721dbc08d01260394071895b0bad0ed66cf8bcd03ea38721d9c4d910850e46396922e868707dc41d434183ee387218ec4df02d250449a6890b0a4e17fc23d43158bb60f4c14d829f12ee559a17dc2e713e633aa17bcea70e922f3459a85c51bbe075c68982f7023216146618e65015a16ec3568e811b4a12cc26b92f31ec90bde6dc8ddf1a263a4426c8e471cca15cc1db41d79b3e077209fc13f02bb07dc624413f85ee04fc2198983179904fe17b81d71bd22f3409f83830a6205d40ae8319087e377c298873f1b0a3a447548d13024a1d2c3938db907523e7444742f783ae05d4298843f179a3a4418681251bd20bdc6dc8ea919ea262a17bd4d501a610ec3a785dd0b8a25920ebc2f709da071c0ba8531087e0c642ee82fb086626cc6fa815b062a1d3c28384eb02ba2f342e281d70b6236e44bc93990f1a267c753431588662f442c689831b7233d44cf8eaa85f70bdc2ba8de914e2177418c8ea9179a361421d85c51bbe02bcb188d131d4e3bd414985b70b2636e217bc7710b9e2f3418c82f71bd228fc1a142f7863236146ef8d130ee210fc21989831bea3a0467a8c8c85a7176c4af42af89be139c09742a58bb2160c4e84295880e55fc18594d50f5250d20e1c0e329a9064613e892e829323cc28140cf8386160c05980bf019e017c0a4873506321b640c89369043e0a543c982a51cf64c44abb42a58f2625fc46d92bc852b160c2c28ea31d123a64241928b271e0abc73641c3816602fc067805f0292064410f814906321b6490b87350292070c9b483190db2488434480992416128c82c421f8d8a2a52102d25d094641d20b0c1612dd2414a0b0c64b0952128c8fa4149a9aa034ca1a81490bae215c4998735063217742818205047217142f6802108fe06ec1d08160840b535406994350292175c18c8b2f0d5601c442b8933078a1614010821f02c31a240a7d6cf029e48142569206829f128c2529212819f0584a6a80d310ae0c642ee80cf0b0a08e42f68502819f02fc06781611aa2388c66c86b90166535406994350292175c42b893308761aac18c85dd0a06053c10293b1280e4c64abc84a10946422a102c6bf0632058405985030f1a02fca6a80d3286a05242eb8d511c461aac0388933019e0814344857d26fa399c62b84d118f50816a6a80d3286a05242eb8319165e1aac038873513a6087c0cf82a5052a10420b0c0bf03861cd435580bf00be0c64059895d0db206449b481610b0a1cfc11a92b325321a249c7809924fa127c84b40cf819e0814a6a80d30632215c2ee85030bde08e6a1a814929aa10ec3a781c704722a649d84239838e4b04b0995aa840b033c35580bf00be0c64059895d0db20644102878d038633d439f85c3081a4cb43b586b1047208d495942398d121a0433080991172589a102c20511624b2c05f83191ba908160598191017e017c4ae86e70d3a08143528e230b86103499685f102c108d66f68af71c35081605980bf019e1aac18c8dc7165637f47028dff11c21ec4aeb8e010387160c16b40cf817e16140678161863202fc02f895d0d5610740598e2503863832067c5850e6a1aac18c94d5286a354403880d3165e038c07088b7077502ce05f8df7019e02cc0b08d5103b90586059805f082e033ca6a80c90bba10ecb189435017e058411a82050b8a377c77a92fb1f9a3c5c41e88170472052408a82958a024efa11ccb0f123a2b2a102ce37019e02cc0ee8857017e0084a6a80d3286a0c64597811b0292175c10292ef0192017c14a81a72e3e235c11c8bab1c8633bc3148e2e852b08d406481bb06f23c5c41e886b062a08e65098e2c840b08d49778319019e) (ReplayFast.packedGroup 6 0x53e415681e4849f04bc21583cb079a0f3c489824f06be115439d860f0c0217bc2f494150c26207c25b41e585662f3415981e50856586c5e9812f0e460c642d98b5087cf0acc0f2842b2c3604bc391811308060f9c5e985b397aa0fd43bc88df259e4e2c5db43e78806044c215961b025e1c8c1f38ead0ef2237c43085b32e96185a2d9c42b2c36346473586a9016a16f4afd8e8687cf100c089842b2c3604bc39192c70b66237c3bc81f31676249c1cc94f90b0605640dc83c90ef653f41f345b3a59e07cc43e897503ba249c67c440382260acc18c812f0e462d441c5cc51071610acb0d8319189e2b24772438b86322334965838a878304b475d438b8eea30e2159d585015a574c07e842b2aba0de42d988f12c364b1c1c582b31d4d0e2e2d988f10856586c35c8401258e5bc40f28319025e1c8c2f183c107ce191420141e58856586c18c812f0e464b1c0f286191712302420085b311e25bc4ade838b0c8a0f9a30cc1e508564b1c3c693391711079618c92c7181207941cc92c703e62bca0f2c42b2c360c640978723258e52d422a878d0f3636e40f28ccf1b8236e43918779280636fa0f2cc0b17ca303443e88cd25961dd4602412f8856586c09781e51d4d185e0f98b3883cb04bc215961b063207941cc8397258e313c59c85890bc732ac6df840111e25bc473586b9160e34622c4c1f317a5107636482e714fe1afc30b42ad83e60772097d2c703ca0e5c156842b2c3604bc20e85890d72441c4864589825e0ec6215961b0be20ec220ec12f18ee10acb0d80e10d7227cc1c786d327c504be96381e5072e0e6409782ad03ba31dc215961b0632044c2f1841d0c323f149be959129fa1624114860b0be203a44a6461983e60f022f1c901264e0ffc14d82c101c21b9c4d48950883b0bbc3c795e685df07cc62842d18efa561cb2042ad883a0b449638755025e0c6462182ef03e60ab45f7444f993a1c14639441d83ca0e640ee42d183ca04bc63b831908961e341cc92c7072e0de421895a505a231040f98b2885a30c643aa86bd039a04b41688ab916762bcc3ad890516410b4616882ef83e63022168c1010e0a0b44b4a8f211e3e07cc17793a5190d100eb5a8c8f1b7633e21f3c6b91b8232b45278d7d1a350f066048be117de29fc6be42b3855e36e47328ca51a261ab4407841d11a62354412881106260f0415942af87ea178a131c7551b5e15546d386c3148904be131878d18ee0c643aa92c7022604bc5ea8b8916a22ef473c8bb6825f1e3402881e52b1617a42f785f1089631dc18c8399258e0714ac2880d0176030407080e512a20a8c25b85b101e60abc0978edd077b1484436426398ee07941cb8399258e098c6218b6f077a08a4024803f2c02044c35388d903b90ef65b18bcd17aa2e243c796f8848703a404d41e588625574121845527960f241e58371089e576c09a80c903ca1e343cd8bcd17aa2d443928bbc83cb044c374824327960f2caed80c908620f241b88135089e100c1f384550f1a52d445387710f02079439289710fc24b3c43e8cfe83cb11540f2879b1d11079612188a7296a4f2c1f3840308620f241b883cb089e576c3748455026a03243b887810f1a17543cd8d1b0d4e21f430c88cd11aa1f7c40881e5077a36a4649478188aa30e43c0879b18a11e065f784550f1a1a9c43e88cd11aa4b2c4088de3077a36a45f047718f1a3a1c3b88725189d1dc63cd8eac8dd3090c9e583cb2bb6032421883c906e204d4227840308aa1e34963879b1b721ba46058dc31b621c9674e95d08dd34b1c12193cb0796113c60492c708aa36e43cd824327960f2caed80c908620f241b88135296a1ba46638cd31d3a29f2374d2c708aa36e43cd824327960f2caed80c908620f243c6887d119a1f7c96590c91b81090e1218454883b36e41098d1284874b1c21893cb07920dbc17083ff0486204c20183e70f1a1afc35c879b083a1c94a7286e88e4b4f2c20183ff0226019c68c86a91cd51076218836f04861074380c7010e4a5d4464847258d4e1a9462d47019cca31743568ca6883b0c64218836f048610747328ca9194e29145ef441d863210c41b782432aba1c045b78c5f18c210745eb4701863210c41b782432aba1c043928be3167e2f6c3a5c61917b91c9654b88df10c24b3c3928ee527162d62392cc9116ca22cc64c470196ce324c657861919351ba68f591af04d6487a373c4311cbd172e21885ca8bef1d342fb46cb8d962712366ccf52439040e52e810317051b2e305804b25a51a8e35190910dc64252351c6df0dca4262320c641227a451c25391448c8319048a5849b2281190625086408d1f11dc8ed8a6e86670e74199464ba18e42f424e90c08c5318a40c6818f247a493424e92468c5318a48a2914b0c83127489f4629833244cc2509136833717ac2a94189a95217ca0c2c1892302491c0c29078831306248ba818720c506260c4819b205918862bf898506ca304a30fd0af214242b485484f7108d0a4e20b8293151e294a111c40514ca088c51d82be840f0e4c10346198b7e02d426146178dd23b9230ad12503164152308d3530e0e1e2a302cddf17410da63c0836884db181464a42679496099c63186c51935099e06686c318d10986130900b21b2097c86b426184ce401c130900484cf09b41334605ab062f7a2fbc74f19ea)))) (q (q (ReplayFast.packedGroup 6 0x6ca0f2c42b025e0a6c080879b13aa52d46ef80972c360eaca5787c9064a04ac66289b12b1e59bc0ee82df1d6a29ca04bc1010be2025ca5a829b07fe1704080879b0856586c18c812f03ca176426f8a470a4e14941968aa52d56242450889bf07464d320f2c5c102021e3433a8051012e0a6c1ff879b0856586c18c812f03ca0bec0b683bd00b6191c3e883e52d46095c1a58a47262e149212bc7d1296a0a6c1ff825714d2216a1dec2fb02021e3433a8051012e52d414d83ff025e10ac1d58689295e0c94104965506950bee33a809705360ffc215961b025e4cfc34482fb0697291c2be431d8126037c4fa41e5956e2aba0b2cec90695025e0b282a105460f841ef83cb0b82040418c812f0be217a425b85b109c6137c0f281db0bae025c544811d0365025e063809683cb17040b283df020217a41f082a3054212dc2d884df1dba04bc215961b0d7217c408983cb089a1e6c3c6831903ba05b418e868907560494a6f8403077a039407181e52e26143c065864102ee063c0e790a283cb137c13280cb03e60b9c35f8087083a079462243bd87c20f7c1de8eb6863b17040b283df020217a41f082a3054212dc2d884df025e0c640b681dd1dba138c215961b0d7217c4089879b0f1a016c3238c85003a025475b85212ad2010c07380c90bc505962e081010f361e34215961b063204bc0b285f10bd201442cf81dd0c26016c18e8eb72caa038c04a827705c60ba413e8279262611ec31480ca863b17040b692d3063a2a94b5589be8c2707745858eb702da59bc06c831c8b3f04043c680510bd217c418c812f08561ef42cf8b0b036606ecb37844b136a03641f2827701ea18840b9459f87462fca263cde9150e375a228cea9232e37a20b2c42b02ca114406c965501cd114621581010f3604bc22889d5063217c458582770d1229ac43644518b820594215812f08a2131c0648319269a0774b0d81010d721e6c3c6859f012a012c02481130be209dc2f1c5e3143a065c0c1861d0195178e67c8cff19aa300468d459f80b617040b2842b025e114426380d5000604043c6961b198a03cc2f885e900a216c425b860f0bfe1c642cf45b3943a066485344c780065614080879b025e10ac17182e92cd6039c123805b0bd20254369812901e658e2228c10d023a3314263966a82cb04043cd842b2c360c64097804302ca3214063801b01aa58bcb35805b02520e8c2c2809903724c4c98a8ad50e321b2a0b2c42b01b25cfc1718125080255740ed9614820304bc21593391886115422983cb02020e8c0b28451021a0474662966b2e7e2c8a228c42b08aa114c080816507461a2422881a907964ce418c93912dfa09dc184416588aa10ac229810107960e8c0978165034e068cb3780d904ee0c642c4c689029e032a227c44f1955059622a842b08a604041e583a3025e2c2c34481b30b06161476e8675034211dc4ea94072acd0406097842b02ca114c1e58455020209e445141018856114c1e5812f02ca33a413b8c430b120f3c1e6845526720c64080816d282205a400d80c701ce0c2413d8ccd03360ec60b080ca820310ac0ee812f02ca0ec422983cb0792115475b85eb0bca16cc13d810105ca0b8c66289791d0a29dc2c345b38856114c1e5812f02ca33a413b858906320c2213bd36526cd04062c4812f085605941d884530796114422a8c4304f609dc17140ff81fe04040f98c068b131624097842b0762114c1e583c9063211ec23c86010bfa56dc3a0816d18ee3a14662931305d11626097842b02ca0ec422983cf079a1154621961b0632002c04a9411008e039c08981dd0d723adc2f585e50b6656dc2848edd0b6225e4666827b0b1116ce097842b02ca025402383b1063250440ee8c432c361ae408980e708a23d1c9c78b5d2726508c2c4c61501961a8c252817f0316443a291c0411579136e26d87771ba50ec6097842b02ca162429183b08b3f29ac2924523825e10ac0b2858908a633a418c933908a204b4adb83cb1886586c55285232682044c98b87f303ba100c2cf82e926261e1a2cfc0e30b651626215933908a2114c1e783cd0796115452685db049e25e42cf43b1825e10ac0b2933908a204b4adb85c108a60f3c1e683cb08aa310cb0d83190b12093c2f981dd1dba54ec08983b10806167c06a80e3199a09ec2d9c0cb03e60acc483459f85c60ba413c954701cd16262d0812f08564ce4228812d2b6e0c642e08c432c36179408985252b36012c0ee847b262618ccabc8403019607cc2bb8c4488071cfc54e8b6f245a0f9e5ec8a8a856731443c78c4e83cb30cc6298c3b0b3e305a097c42b258e04bc0f2878d2db24ce422a845306be0d841e583cd079e0b9415983e70bb250521f3c2e301c61e3417282e312f2093c0ee8eb705ca0b8c4bc89130a9a17ac2d842b3885607943c68453079604bc22a835f05c60b941e783cd2d42310c99c96d92c364b1c2ed86b903ba25e412781130d12038c159838b8dca1852168d11302fe4082159c0e311b1093e09685172b810796215961b063204bc96381e52b7a1e6c39b8dbd1ce65b64b50845507960d7c1b086b903ba0b8c12782b305a21c040f99195027a2d7a168cbdf17b62f5c3a58b3e856736f43cd80e305a1093e35c8589189629fc91741e5825e079418c87230226093c1c542ad8c025db2127c3e7049e) (ReplayFast.packedGroup 6 0x1c146e0438387060e3477f8b0887070e0c56343c18166241c9be81f080ff01fc05940358de600d21dec57d01650ec623580b285271a9c14943ab8f2e225c3438637134e10d42e185db0d6e0d24afa84890f0a1534b3c4239a9aa034c2ee853310ae17141e28238819710fc2c083c5004102ce06580b31c8d0e3e9b48013002a2a121c2ceb703b90e06233818115ad0d9e09681dd05f652f4314434b870a36421a1c5a30be50c9661081f31739098e13186550ccd0c7625b869515650c0e23d976308f10abe21c95f084c71204333849b094247e2048c31d060624ec6dc8dbf012256f46ef8dc1055e1e3c1314091863a0c0c49d8db91b6636fc5c48daf1b4e36842ea84b30d4a11ac58a809110be1e34435810109a6349a18ecdb91b7e36cc2db896b1b4e1a9471588d510ca36bc6458da0860702fc6dc42339b723a9c3828e90844305d41c0833f04b610fc067868904420e9c180823301960c0c909831d011a024c0d181a922d24494075832523f2126ca3e92070f9a038c3e9936921c614c40a24325880a0b1c52394d1109d0c7612d814f1db214bc9be8e6686070cfc2c281a7035e0b1c8b481a10a5e47341a68f83244908ce067823285fb1c4cb8942338ce6032a110c25b0d12032c33991e882a310143a787c908720a6c0a894af198a4d0c17183b50d9e0a8c66b82452caa08cc1108405076a0a8c03c8bab148e0ba634481a08443054421c87c90e9e52bc66293430d9e335c14d82e3080a0ed415182450dce079411980751e0e1afc1108b4716b22e5c7328b8b08320e041f78795088e210445a86ed0ce62e8a110c15108721f243a794af198a4d0c3678cd705360b8c20283b50546091437381e5046608842e880ad17421b5c5e64221975e2e645ad8bbb177e2e341f78795082a0882119c1e50f921d3c21c94af198a0a6c1718151080a0ed415180751e0e08cc1748c2b03ea37f2174c23303ca1f243a78439295e331414d82e302a210141da82a300ea3c1c1748e2303ea30ea174c2330bb607943e4874f087252bc662829b05c6054420283b5054601d4783965526861744aa38e810d4a020c47a8c1d260216142f5858307b508ce17e82e904661f243a78439295e331414d82e302a210141da82a300ea3c1c03c9655048a4d0c0f981dd0196291c181903d0afa538c160430388721d3c0a884050f9252bc66285db26861744aa385850bd60d0c2c183db0d4a020c47a42fd83ca08cc0fa8e0285d308cc0f2815105ab07d471142718b0606ca119c7c90e9e10e4a578cc505360b8c0a88405076a0a8c03a8f07189e07943e4874f087252bc662829b05c6054420283b5054601d478380790dce09149a185d1015a08cc36885bf07f6118c16a8c0f183630bc6e28795070252ec223869d10820b044038211044a09c434194592d4a032a16ac1e5080a054421c87c90e9e52bc66293430ba202b414d82e3076a0a8c03a8f07189216fc261879518490a8e3e88366854350d403794d484ef09f4173407191e601c211fc0a907c905a61658251290903fe24a846481af05a402d812f0856035c046842b07b20f2c150844d0bae139c18140d781322c2a02dc1010be2561404b805b025a07740f2842b2c3604040b4879b063204bc06b8edd019609dc11f80fe84ef1ae420182d481ff05a402d8277012e04bc18c9585025a035c065842b2c36040435e879b01c603fa13bc12f0856595404783cb0d1503fe215819101fe007211fc09500821a241d5862883230a84b1780ab05c64c4c98a87fe81ff3b7439f81dd0856003417e8479013603fc98982e905ce0f2c11f40ff832203fc32040d782021e3402881690f360c6409785d90bde038c12b8eed2c1e01a400d81c901ad095e769849480b704042f887bd07fa016c215961b020205a404b879b025e1e3418c85ef0bd22c2c071805107b20f7c15182a1096e16c412b801500d201b40358eed05ce4c54275425781360034a088ab52e0a1be49b38a2309d505a6ac281e5012e04043cd878d0856586c18c812f01ce17bc08985f10bd226d406a80d90d72014412b868904ee0c943de81dd02d24da49dc86772af216c42ae80cb032e060c2bc90310ebe3a5a0b4c1dd00a2035c18e8eb681af05b40b480d72e890c9602883ab064a06cc2c4894905510c9635e86890d7256449c880cb0afa4ee429795791cce113c3809093095a4aba13bc42b2cfa113417d83cb037609dc18ed39110d9095e3c6805100b6095c4fe82fb03764e441d842fb8782077212bc05b0856112c1d181dd025a3adc0b68169269e4ed448541e58856586c1ff829b296a079412b82bf04e61744172425782021e34028842b025e586c08083ff03ca016ca5a83a31bbe025c09682fb063a180434e808303ba0a6c1f286ff2dce005407a82570d3a020c0808eb70bce17b449242fba96a07941d181dd0186377c04b805b025a0a6c1ff8101063204bc21582c1120209fc13982e505c625e44da80d9198a0f949a780f905f50c760ee83190d3a1acc0418753071e1a449da8a3701be1bfc17dc51b1d6d079614d81010f1a04bc215805103ca1ef417d831d2b1d0bee080878d00a207943de842b025e0a6c3cd89d5296a0ffc04b831905f626d406c895307ca1bfc2f88325036603d41b287c702e50c964f287ed11960afa17dcddf053659acb3796fd0be2)) (q (ReplayFast.packedGroup 6 0x106c58c405986ae45648a48f1d223a4464811914d1e360162190c5f104e705840594207810e065c2ba8204810f4a14843849f24cd009603080b30b8610343a6802504e60a7c103870b0e260c842ec85dd0bd24cb4043829b05720adc0738b3d089a08840b040878bba17640598a470a4e0e141998086870b01242268a56810f1764523832b0bd217742ed85a71bbe04a4010801d06ee508c2b08b3d2e8e014c76e82bb05320a2c0434377833e02cc2be86890736191c67d432b8166004c05e9369057e54c42be432184e60a7c1038713004a377c2e1840d0e9a101c523852706421a7435787610106570c2d884b70016006c094432184e6170c012829f040e10343a68407148e149c38980610166377c9968873058a0b043cb8281017a030c2be832109224da48b08edd059a52dc3038015096e04a42d886f5004208d421b8ff486430c84303848f12160072190d367002a26fc0948aff2d550a7e2e1840d0e9a1ac431f932d058217a420342078b8610343478025053e17642ee82c72c4e0cb41bb80b30afa1a241d0820709120772163c0b30d0212442be429f8b8609cc012874d080e0a7c2d885f3081a1d8416282c1017a0cacaa184b6853f170c3a68407081a1a3c05983d50fa259dc041869d0582594c2fc82812c4e1c744b084910dee554a139c74d0b4216a42d682730a3e4cf2139c2c7053e170c2068273265a1e5c37c85a1004a01840598ddf0afa1a247719319274e0a049ae871d130a0b0416184e3018624fc190839b004210dc11a80d1212e128c94c432180c21202163c29f0b86103413986f9004a01843a69423070a1c74aa18321058d0e1626f851306ef4584191c1b307090c862e18ee313110b1ea1186f90b5a16841d383af06465a2c1e982c7071e458428981b2858f16b42d494570aba0dda14fc5c3081a09cc99687970df216b42d0802500c202cc6ef874d0e260b1c190832d06561c4416082c307a60a6c14e829f01c229046fa842d0d1215f41c7848f12161ee2216c6d9074207742798a3306af062c0c7908684e7168401285c303431d842f940d18db210dc11a92a8804b1c0c03080b31bbe170c206874d0ae217c42f2932d0d3a1abc3588083049616c428a93a301a21c74a30891906320a6c19582bf01c20684012424b94c6037625b80a701cd03462f880d1062a170c206932d0d5e11c434e80830ae21c0c03080b31bbe142c37c8b1f12320cac06e81a18b060eca06ec5870a8a1534bae8c6a81a3170c20685f1265a1a7404186b10bca15c438180610166377c3a686d901a20f4c5338407057214549d184d72776039ca3081ed01ba13ac2c181dd03421344277824b085a590c84c424b983a07cc4218590834313740ee40d18b8610342f8932d0d3a020c35886af01a21794030874d0342160c48582730186038453182bb041222bc2d893a303365d9403d894b12320d5c125832109a909ce2e1840d0be24cb434e80830d5e17943a682bf01ce0cac4a5896f0b6106860598273057e2cf442581a084e71a7404180e114c609cc0f585b1054714549d193ba84e71a7404180bd14c616c428a93a30b0e13ac38e8015072a10f415140619bbe170c206811303ca36f469b879d1ea60134233961b0d620f4c1ea8a470b12018406180e114c60aec13982a5074626ec1cf80870bca161427840878d1202cc2be9161010e1d1476c86e31589021e34480b30db215bc4c780868adf1b648468ed50fad09ceb0d842907aa0f44026879d1a6e02cc0ee82730be617640b68eb7065a04a4199c01526d20582174c2e9032e060c81942e9a31605fc8434273809a02cc3a685e50b6214549d1972b0b0e1c74bb2833305d10186206804d08ce586c1e9858908523d4c3578dbd03ca1b643ce8d371bbe0afc073832b01ba220ca8c83a3050209cc0ee81292cbe3adc2f280610afe252cb1396a70add018639f8b3d0b0e19bc030458981ca115c15f4581801a005404d4533841228f2297d6770d120fec04a808f057e213c533890b0a2a161a296c76505891496096972b080e4bf228dd6770b8610343a6801b09c627c2269d5e905df10b4377879305dd05760ae8e1c843f28fc10f84b489871c2c9d044b984322502244c16d1d6d0096358840d001e009426a975d2ce1120e525813d0e8912062c581dc88d70e6c34440dd8036005406e44678f3a1152232c6d90abd1136061844c88c7086c226d37f11050bf6133826c824f049c17e4447984a1e4c628442d8b9e1812215cc23027a385a1c4cdb90712387220ed059031644a220cca7502da191a20acbcd03f238721dac4e30a590886a0e84b908f505a62d484e7142e0072000c7db0f1a00fc03695b1297a125412b85d90be2000420282190136588ca868aa7003a0edc1da85a90f2e1e744f1875d02d236146a482211a7105a60b48e1d1c0610b4612416982d230540fa8b92800312542fe803f045e09fc3038609297a01b49dc82572b62508c2f7937d000217649dc89f307d65414b1240018f3a1e5c206803f0fb600043b0871d058a28442fa80ef109d000620685d9007e02cc000876f0c16242c15b81d10256077420184151b0a12d46bc8ef11ac91056b8385791c2a07e45e24403938e063cb8343fda6fa098c0b083fb85061a221f2d16d0dc645a21edc1a101650f1624180b2820705d4081438d9d32) (q (ReplayFast.packedGroup 6 0x13c2ec85f31f1e038c072840d0e9a003c9828eed2c1e1abc48540fb81f2077401285c3009e17642f98f8f01ca59dc07180611bbe1d34232806901f602544948169032215941b2836911ed03ee07c81dd004a103404380b30d1218a207cc025081a021c07ac1850165013e0278025081a021c03080b31bbe170c07c932d0ed617cc2d085a301ea02641db80fb0346052c0d8829b056e180cb7080210d120812103cd43183e107c70342058c82097463e8b57020a31b20d8c025081a021c07280b3057e0fec13140fb811a024c0da80fb0b1103d601285c301f217cc2ee840d265a3e3c07180611bbe077407a81b1040a0c1c38b84651b3a0b9a102c1b101ea077401285c301f217cc2d0840d0ed6021c03080b30c5216241d68095011e03ea0d8c0f503ba00942e180f90be617742068f8f010e038c03080b31bbe003c23281358e2e098a07ac0250b8603e42f985dd081a1dac7c7808701c602cc02c816d040a03d409a83d304c60a1413e943106dd04d6012840d010e039405982bf0506098a07cc0251f1e103404380e52cee038c0598ddf0bd203e40d88df507a60fac21982bf07f6190409a80cf00b24fc407b87648363009403485e901ca59dc07185c3081a1d340d8805901d2006c07b81910a5906c601280690bd203942e1840d0e9a024c0c882c50ec206c2102c069048506c60348093034606440e88cd105ea0cda0c8c40701ee213a07cc025081a021c05980f903ba061604c815d8d12098a09ac73f01662f3422881cf0c9642fc25390cc81f3009407194bf1f1e03940308ddf081a03e448a93050586115c23240f9804a05d409a8581002a006c6ef804f00c2038ca5f8f8f0bd2103404380e52cee02cc3b08765091603e40ae937f0db2119438b8279080619020aec3fb14d2064209acddf004a013c03080e3297e3e3c0ae81750bd2103404380e52cee02cc3a681350ec206141e883d3057e0fec320819104fe345c1dd86d9031e1f5a0c8c0b3066e0d9a0c2c04f0bd204d40ba802501c652fc7c780e52cee01846ef85c3081a1d340c284070eca0afc009819114d211920c2c04f0bd204d43588025081a021c05984eb0c121a041314135804a0394b3b85c3081a1d3448a82c514ce1104203404f804a3e3c206808701c603940308ddf0b86013c2958527123e17d42f487610b520edc98283eb0586077402c86d903da115c2af40878082088202cc0692b264f940b5404fa65a17cc5d894e6804b013c01280611bbe016413794232e8e014c8b09711297e1d7202cc5c3081a009409a819b142a3e3c02c804f00c202cc6ef857d1dc64c64344868109722504330865b0436021c0d881dd0e423acc0c28373122e5d620d8c10d004210dc0d0ccc505cd021e0438205095215d202cc135009e00940598ddf0b86103434780590bba17a4996876b0d62066c1c281a10afa06c457582fa83630cc44a0868883434da48b081b92d0901662e1840d0d1e04d4027874d00b21dbc34e86af0d62020c12585b100fa049a02cc135004a01640cdc1bb1d76077202cc19b0ec2170c206868f026a013c012874d00b206e449e8407053e0b0416383312c4d01660cd8761026a00946ef85c3081a1d3417d8059066203cc20382c08337170c2f98135809e00942e1840d0e9a17c42f2932d0ed61a743578083049616c428a93a3277613ac07981b107020772027c0251bbe170c206874d0bb2013c2f885830afe4cb43b581dd0d3a1abc041890b0496066c1c087f90256030c1c282bf07a626ca027c5d9004a170c206874d009e137c2948407053e1c4c523813513fa0684b4541358166159498c857c809f170c206868f0bb202cc3a6804f0036005448589ab0bfe181c33b86810af9013e2ec85c30be63e3c0128061081a1d3402c82d7037606e4027838502ae24d414b87d11382039a02cc0251bbe10340ee82fb1d7604ac061804914ca1d844b4404f8bb2170c2f98f8f081a1a3c01280610166377c16b81bb03720e142ae8131052e15f44948688804b01840598ddf0b8610343a680250ede1dac34e86af0d621e5c2f485f10106092c2d880590d1e01f409384e51232013c16b8135036615740ab857d04121a24073828108c628f209ac0b3070a04c41d083290d1215f42478532809f17c403e81270bd202cc6ef81dd009e04ac09a80c3070a0afc1e981ed0aba0582027c0b31d6e15742be8689274e198410382810492039c15f804f00de213a124c0bd0186038413482e709e5049eb8782c680fb03cc07b832280b310342e180250ed617a43b7869d01061d34357824b0b6217c43cb86b100c2377c36584e309c2246402c8a470a5601f409a82bf01c2082409383191a2e3b4c20c4135865255a2093c6d903ba291c0598ddf018603841048129063e049c1ac916100ea05b41038745086e15dc0fc970700be2f32093c1dd0166109421e83930d12049c1dd815c824f1b643eb856f0aee1d1203eca4706561a7404180b31bbe047c010811d033e083c212837728462cf4ba380531dba0aec145843705320eec2b740598b861034012876f0ed617a434e80830e9a1abc12585b109c2246435886cb0be21e5c3c680611bbe0f4c14d82b9056e039c59e80c90642507450a8127089a26cc09a805903ba033c0108e1c80b31b641bc8175075e0ea41248059086e121403e81f9179a) (ReplayFast.packedGroup 6 0x5d407280e30e2e03fcad8834f0ace288c2d481690cc60d241b7822c81ff06bc0d180e301ca175c0d48093060614c4046836702ea0ad42b580ff076e0dbc9dc85fd069208b611683370c3e263c21b81f516de598c15581e322d50c3e1ca808d01260d940d181af061e1764a8685d701ca1c5c1bb82b50ad603fc1db836f277217f41a4822d14962fbc8d89229055642c21bbd5b10ace288c2d4866306de0e14525920b05ea4882187c365184a0d941b381af06f20c3c2cc85a1070e17ca187c09306ca0d9c0d181af03525c342eb8377061e0e24072834306de0e121a1c59b06850e261bc83878f3e003c61c8c4918a25c64422438594961b6490b43778b825c2a1b7ccc511490c3e23e830f188105862ec816118250db68fc920705ae484a1b4d1f705ea47d21b3c1a9085d0d960d188fe86c71404a374337a2ba078c07190d4866756c44f140b3895202ca198c67301650cae25580b2863f129c059431b8aee02ca187c57301650c1e25280b285f7128c05942f5894202ca177c49f01650bae24e80b285af126c05942c5890e02ca09ac4ad016503c609a80f085730f8420342b78bbe14ea081c1031dad0a7e6858a92853b170ca1d42978b762aea0fdd54903f5041e12d8106822b05d4187410982120452141c43f004101c6a5180708503183c230427f8b8629b2137c6332751098e2e1972c849b030c14b424988de2902121cac10a862b0a103c5c5277e00f44644205872207dc01d41b1801e1ada0c8c63314d505862e08a1109be4b4c334852726ce00247dc414f816605849c7814e82cf059c06c824d0b95062663f86a518f506162bc80b282bb4cb44988766826b141c8c3853d254503ee0ee8585271d03c68c192810a724a3a066ca830b6101862ec8188809f56f42e28f93009e1e34080833f0e7e194c0ba816d0276018409d917080c307043938d0d1afe39ec18d80cd0fc21f8c5aa881b1b6a253c4508c9e809f56f419f873f0ca605d40b6813b009e04048cd87271afe108c73d404f8b8a3e4c19f865302ea05b409d879d00c21e742e28f932b7a013a030cea71a2639942ca8e9a809f1ae419f873f22e21c9c6868e610d5245aa01dca7f145900969be971f2aae143c38a847b140e4b82007c40d0e9a170c6ef8061004a0394071800f297a01b412b84950bb2181c485803b1f1e17cc00082c30c560afc3b083d3053a101c4278df503a2175c2ae8ab5075e11940ee403b804a003c24a85fd0c1252f403680e52cee170c206874d0be215442c1857f0ed6299c38e803b25fa026a007c04f081a170c2f8876b001e16142c180fb0e064cb434e857100c202cc6ef83b2810f1114913400f881a170c02785f10ed6179401280e51bbe1d34007851d2d0a04d2007c40d0b86013c2f8876b004a17943a6815d0a16101c2c4889501ca4cb4357852f010e038c03080b3030a003c0784185881a170c02785f10ed600942f2874d02ba142c203858901ca4cb4357852f010e02cc1c3802501c6013c0ae857f0b8610342f8932d0d5e1dac07296770bca1d3428a84b7003601642858407057e09d42c4889503ba03ec0308ddf122e0e240f382ef0db2278425a8ad882bb1d3420685c3004a039402785e50be21dac99686af0a5e03ec0308ddf02ba29b43868587030a081c0d881dd03220812103c5c3081a013c2f8932d0d5e17943a6890b004a03943b5852f01f659dc9dd960f0ab2101c0f383632d9108160ee85570b120f4c17584dd244106c62f28587121603940ee8ddf0362162414e805d03a30254047801c8363286c02e41858b86103402785f1265a1abc2f2874d02ba161c485802501ca1dac29781dd01f6038c0308ddf0536003c2c492fd2c1e0e0c02e855682bb1d3420685c3004a039402785e50be21dac99686af0a5e1ac4071815d0536288415f827527d20b9a0aec04f030a077407d840d004a021c0308ddf163e05720c8c18d030244420c2c40d0b8617c43b585e5004a01843a68589075e0a745338587012a023c5fb415d8db2052c26e818d2251052e1c380b281f7170c206804f0be21dac2f28025010e03940718061016637d40f583d30866069415f85892a361d1c97e80f1922e0e1a027c02501c6039402780fb01e217746fa84331c3d03c6012840d010e03c404780f982ba02ca078c40d004a013c07880f901f63e6c01e80e50136052ca6884ce82971034012804f01e203e40ee85c3010e130c07d8f9b1f1e0394b3b80610166377c3a696930036138c294870f133a181c25b85b10bd206c414d8b6b02961c5c26e84d313b903e601e80e5011a047c0868997109e0742078c04f004a03ec7cd8f8f081a021c07180e500c202cc6ef85c301f2168c2f48a17265a061404c808d03520edc23f80f103a200841e9829b086e19245b5836d07da20c41034185881a170c07c85e90ed6013c01280fb1f363e3c07280611bbe0774096832d06624dfc0a5cb6b0abd03e6012804f007a377c2e185f3029603e4095414b804a0394b3b85c3081a1d3400d80f313e104d601e814a81f70094027803d01c603946ef85c30e9a176407d81352d0a052e292809a826b00f4046819d02d2159a07dc0250b8617642f9840d010e0394501860b0a362832027c025081a038c07280b3009e37d41e983fd057d013e012840d010e02cc027813501f5013e07c80250b86))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec8d482f5235a0b5c8d38633263246d433f919d0cb201941a28179287a090412d80e31e66260486a4179800e46ac07d91a905ea46b416b91a70c664c648da853504de13b4400936d033215ea07dc06d26ea46b400391ab063e469c01bc04108f617f424a402d800e0bec8d54007800e00dc07d903b035e00b48d68179234e0bac8d48375234a45748da83470b0a17c42c191b708aa52742228373138505e600380fb2076161432640fb800e00b48d68307065646a48d380fb0b06273a07dc585000d00de003802d235a069481d8307092646a2003c02d235a001c81d8307235200dc01691ad000e40ec19591a703ba54ec0bc4007805a46b407d91a728322ec48d991af0bd6001a07dc02d235a0bac8d48375295a46c48da802d235a17c48db83351119001e2f88767000e46da01bc49322b900b607d903b0be246dc0168717234a11542228b0901f640ec38b91a5005a06040c6915d222a03bc01e80e501c601642bf8207273500b607d903b0b0a09bc8d381ab222a06948ae80eb035e46940ba802d23521a2412d827d233a226c46087fd236a1f3c32e8037113a46ca0a1c0990d1103ee01691a905de469c0a19115031603ea0bcc179222900b60168f83236900b634494892076517c8ae865f04b609fc13d9405233a469c01692d084ff508c1434191826a02cc8d68191234d05960ba817f0e7e425c0b28ea084f340e438042338662319a0f0d15f22da0b3c86841cf937e4d9a0d4c43515ce0dc413c83ae83470ec493941618f3a2282082c1851c2902d62e187970bb617cc3cc8141101602d46128b51034606a421c81f91e2207040ee40b58bb605043cb85c30be61e6405a8e8102c2383205ac5db02821e5c00785c30be61e640e78e1d19c22e8470181050b7a02d435485fd0bfe07ccafd827f03ba21a46cc85850fba572470a41cf828235542ed81410f2e170c0b085f28383160c14141a98f3235245fe81611b09068e405800f0f32068c6128e1d19c2380c7858e0c8347202c55085db10161e5c00785c30be605845f78c310fce30e20b0c00f03ee07d40ee8bbd16de2edc2c182831e1610245108b7c8283003c3cb83ab0fd504163cc800f19c207040f087970bb6170c5d085f31c0638340f985bd09663c2c05a86a90baa07746a485850b06293470a8311160611f404484d91f622682048c0ed0d1205040e7823306620a941cf81a9035e068c19986bd05f2574c048829102c22f541c68e99020a4542048c6bd1b660244950915109ee19349384161835e068c17c82a513b60e7c0d483330d7a574c384839905220fd43c7816116a22f145c9871b0382109c3ad82f1256e0c3c466844908965a344f4429185222f4a199c5c125a6137c3118a1085231af474b81052296454427a9141012611e20b0c2a5073e0e640d181af0352058435e82911bc204143829150852306a40d781a30f1e05841f981bf05f20a944ed839f07320de421082f12d2a0c3c2cc8c270892112c4f482911072239cb478e74861f06bc0d185d90666159a119c1cf035e068c076814105f20a942ec839f0352574c1cc837902ea4cd46398b6318f232ac3c782f104665a54ad8941f19390be626482d3295a166438f42338bb2304c38f82331939073e0768141054a17641cf81a92ba60e640d181af06f236e45e68de91d4e0bc40e795b118261c7c74882338b325a543c68c26839f574c5e6839f1b720a942ec941f0d7a08cc74881052255050607686890352574c0d18709073206bc0ba830f18ee0504a5e80f105f231145e4919122a6078c0e780e501c6427a0a0cc770e122b8c1b2811306624cd463c8141105d0d9674d8331193d0c3e1cc89bb285a13243cd81012aa90be634495d312462a7216ec967184d08b661381698b32259cad8871e81ff010423c80858b820212076c1af03460d9c1b2809302d203fc14180ed045a06a4344837719ea1e7c9529155232652f40729291219e14dc209422d801e1a241bb94fd297a11f407882ad282a11ec11682dd0eba084c6cc42dd99be338c66d86c3078a4a2a116d1c1237e0b5c8dd40ed81ca06bc7c7836702d203fc141809306ca06a41d3822d08f211ec17c863d0bae5cbc076422d86ce0d940d780ff06ee1c5c0b483a7297a03947c78283012606a411685c105f2149c2eb85a901db0dbc076422d87ee1af493892a105ae4a3207fc169035e03fc4c883a681ff08b40d48093060617640468365034606bc0719375277256c441a82b512ce29dc07f8a4b070a47f418f9220845b06a404983030bb205a41b28367034606bc2b385990b52139c61380e50d12175c3c6836f074e26441b6822d066e0e1c6dc8bbb16c22f4416e8b7a82d302341b28367034606bc0b4830f2a1a175c1c8837707110e462ed80e501c64ee4ad882b5095e1e2a1c4c30f0352024c18181af0d120db21bbc337070e2f32187c1af034652f40b48f8f072a024c1b2836703520de4072830f06ee2a8470e4387954208b21bbc689066e1db2187c689179a0c3ca03847b066e0db2187c6890eba0cc40788b9d10ba2ecc5e587b50b7613320b4c39506ca0d9c0d181af061e05a439f94bd01c61c5c1bb81f5153a489490d82f5241d0dde39f8235045a44140f19190866f0cc43ae422d8eba0cc470e4169aa1a175c0d7808d072a068c0d4809306061764298830f06ce) (ReplayFast.packedGroup 6 0x1d14750889f245105c62e28f931d3605c40ec94c301fa02fc04b8903020204bc1bc878d1d420fe46da889f11f622a48618c4504730d4c6ec41718b8a0764a6180fd08023a6c05f80c91f26398c73f8db7188e1aa478583f10472360c651809706a204bc9858e8f1d4a379c0b88b3a8473096c182819683b338647308e9b0b8a3e4c0ec8d0d25d239ea0ecc0c91d4505c62da88fc828355fc1e385c503b2177418b89590cf9032674d81411d4208e4064817107ce07720b8c0c902e217147c9889f02821ae42ed82930b0a330c08c81db018203941e3837d07124c5ca63852a852717147c9889f11521af49154239ab7a3862064c239019105c6ade85c51f264f5c056817119ba33dc36b8cfc82e3075cade81711c0207dc6164171a7ae02ec056812511f617147c9889f0e9256f42ed874f038a03840b88c211c123c2c6d28d4509ae10e418e85b082e31e5436b89cb076239c2064d4d501920a54ade81410b8a3e4c70c889107c2017c20b81711e2e20f440b83ed1a1a105c48e82931cf90fb66d5891d19950f9e0fb8c4487c31e547504325864a07dc0fc8b4c86cf13443548b6f03f207cc1b343bf8a920eba1ddc4df0bb21b2c2fe831100264d9c2b385650e6e4d321d9ca610f7d0eae99086b88723171477a438d87de1e44757426f922e0ea41374389877a50741ba43879c3a33843548e0283fb0e1c877400583c600143f481fc870f402c17790f4870b45f48c182ef205d02ae1ca82f3015622941e983cb2ce60674b2e4369a7220ef43d08368868b07d41a28c310d5231221bfd26724ba0bec83a437da96e0b343c5437ba3b61d84ace437586ea0dec17a830721090dee83e813525050dd6845929d05f64a221b9c4c706f615521b8d095252e0bbc93c436fa3be442495c929718aa4652068c73f086e08d4068909705f64a621b6c36d210a41cc18f908a86db0db4932813524d90db619580b325390da69c8836486cf2f9c6958c22847f08fc2d8436586ca41f484282d720e50d961a6926505f6496a1a6c0b305de4a0a1a5c25f24d9083e326820f01fd0d1e30485fd06920572199c33300750d165f781f519c10cce0fa82d08207040c096896b22750c462ff84b6861f012c008430181de0162168ca2507ce2dba0c5ce2319b20c0466f417785a2062c0bb903086031a9c5808e64852317ac0b44287988207cc0fb8b9a82d34b1c2e181690f1a0a420b4c5c502d2077496396290b820a1c2f7921c85f330742c64291a72e33d2143c3bf020905a62c18159072a05a40dc427f85de41aa13ec0e1146109be0b6917a84bf0c7c16b928884870bac9044241a4064844177905e847b02fc0b64217a422481c3729208842b1534a034213a41a48243ab921084074004155905683ff414c0f3c2ef23ed07561b681bd86d20bac18f9204836f0f1ca3241978426001a0c9c243032631d41bf8c6c83270df41a54191a11e0c7c83b4187a0ea0c7c8464147a136427418f909e828b43dc88182eb21e503ae96997231e0901960f386bd2662101459b4039878a3832016c02d1c0d00d685f90c505ae432a016c3b11bf9009e01697470a6200b4a9580350cbe001c9b3952d00120194b8e8027209e4024813803920323adc27b80eb0af622243e981448073197c34080270cbe4d9c004971d209e18b401c9423208654b481390571d823afc00982010bfe18c482d84f5028e12dc0c3905d02f2515c0ba81d52d09061e27a834d0cae1bcc40288bf265622ec43d86a108e5051e82b8a3120020aac68340278cbe4d9c004971d284654b4298952b016647ec8b28f6b21ba471c0a3818704be4c642ff863123fe13e488f8179215208543f8802682f3156c2b0865f26ce005400984b72ae607741d08688828f00ac8fd9165238e4804313825f069a195c00b87fd10024dec4498217100a1cac18091ff0de25102032c02d006a019432f93670012004ca11952d000e51fc059802b09da14c48fd9165238e189c0c3825f03ba15ec0ff888b26f608545a28d0321510196a968a111d823afc32f9367002601942e0945680cb12dc2ff9318806b2bc4016c02d05f60b5c8278633006a1e843408055801e27ca01ac02d05f60b5c8279537000e415c16182fb05ae413ca9b9001055618ccb2890590ca24c6468986810d124174330825b0a6a410c10a80650fde1b6c5ca848d047900b682880b323ea18cc98c80b323ea18cc003920f005a476ca0e84ed009644840c981dd00aa1a2412d86810c0e523401a920c80ab507402591db241e54dc9088985277e5944344920b066a0e8c1d0877300423892016c007241202cc8fa9537215600ac344825b04f608548e487f700ae1f040cb80808053220c23d400781f640ec00391ab0052064488a402981f600a481d817922ba001c8d5818701fa06dc0ee402981f640ec0bc915d00aa001c8d58187005a46a41209115005203ac09a80b3235a469ca9b952b0c66429486a809d028e51a412d827b037a080c8ce414781f640ec00391ab026a46b4120911502f245748da94cd04de096c13d8147069a4672137c00701f640ec8d58135235a02cc8d3802d28a246a2120c007235603ec0c8903a805b03ec016903a82f305e48d680fb2076001c8d582fb2a5a46a20bcc0fb2076001c09a91aa81f7001c8d580fb23520bd48d681790e2e46920bcc0072356)) (q (ReplayFast.packedGroup 6 0x5cba3952b050a0082031c5ff002e5d1ca9582850be2048c22983cd079e0086bb28a5b01cd005e13d862f002e037403180e10041037600b82850be217ac4de80dd0c6609042f2862f28d607fc1ea83d70b62080c67a8335141e0852101c5e50bd617c40ff83d507ae16c41d1839d0992556c0898203083a1b8446c4203849e145c079892083ff1e2467a83a3073a114caad83cd079e1004127841d11b21b8408940638c660a142f882410bd626f413d8063081619e4aee4063a81a10e42f8845900c6005c142827b0bd626f406e85e50c5e17f430080e106320b8ca3183df00f616c42a687410736161c0ee850d09c60d8c0bb80a585a207cc01d4017850a17c42f589bd01ba18cc12085e50bfa180451880e7002e5034031946b014a04b406c80d50202000c2d8854d0e820e4c1cd83550b0e089c2084017946218d400382850c6618bc3188203002e07fc67c4203a3f647fc85491fd0eae0aac3708d1481bb17fc52d80dc83ff001c36e82ef0405059601381ff240904de0f1803a824718bc31885f129ba17dc2ff85fd2e8e4d9c7c18013025a12dc67a8296818b1e7c3664021836e290a00bc017073a18c431782630042048c0b285ef0bd217c43cf8e59073a17dc1d083930c6a18cc3178631005e28c406180bd05923c3420280c502a204dc066946b2e561e2c305940682cb18bc31a863104c60e7435286a9047209ec0b293131cb200bc5188405018a290c07089e11bea2ffc16a8b7e82cb098c0b28e5884731e3467a8d1902cb0c549624123802e0e840ee839d0bee0e4c318862f04c60ec414286330bfe3de411c816519ea176c238827d024617ac09694070a9a182c2d8828714b64f5a13ec5db0c6a18cc31786310bfe17f4ba3952b26ce182c00984b72eca1a14b4282c923ae0bdcab3423987620a142f8879f02465d1c499952b2a5a182c1a98c4082cb18bc7bc86330bfe17f41b890952e8e4d9c0598013254e12dcbb24017802e0ec414286330c5e18c42ff85fd02ca54ac11c8f7904fa182c9b3952d002600540048425096e310417b834106a717c41a981e3231202cc8184353a01a02cc87d434186820f5c1e7834d88a617da1a0c5d91ef25d94b0842f78bb23e0c2ad82930d0a2a8a149c78d0bde273213ec62f050a240451880c50c5e3de431986310bfe17f430593672a5a296cb7e976502ee06cc0ee4239850a059413e80170472008213ed52b0bfa003c27e8aa326cd059600b82850c6618bc3188165009e182c0a741658042005c0b282398d4a18cc318860b12890596142862f20ae0bbc904404f8be2537200bc02104f60a1431786310bfa096c02794dd002e17c42488122802f17f430086310c5e076c39d86a90d3e005c318862f29ba18d42f880272435005e318862f29ba18d42fe800704021f0c3f78017208617c405982ef0922476200bc6db0bfa186c32b80170f461bcc8b7905b0be25cec05982ef250d013e010827b0c6a18cc31786310bfa180430d825b009e059467a879f0e7608e4354869f000e48dc91c91d504021f0c37986570bf508e6142974706e105960278021050a18cc317827d03ba0ea421a8239052629ec17b974702ca0c9217bc2850c6618bc064974702cb048c09685f106c20dc40b28795027a3092149c021009e09f41d48435047207743528e230526013c13e83a90042077421a8239053f1a9437542939bbe07dc53f427d8042013c1d8827b050a18d4319862f0bfa18041cd97470e8209f435286a91c460a0c6ef8d09023212ea13ec123025b17c41634123869a41f416b9084809f0e8c01080bf072e05b430085fd0e8207741d882850c5e31dcba3812303ca025c62085871d6e0da40968a87009e293a091c5fd0bfe1b54091816502fe120c8484165a0620bbc8c241238d4a048c14f84b4824705948b6402182260ec409180208473176c2ff85fd2eae50d4b72878a82470e6c59a82391c3a07e409f8e9a806b384c0fb8c3e8043048c149827b0c6618bc31885fd0c02008413e874105ee114491684bf26260b9c1a980e10be200d217bc31903b63a6c6248e1d03ea0d0417b430587420a0a13ec3b1047318cc31882388043048c14983b10041076e3cb94dc80430a1413e85e90be20084748946b0c6618c42fe86010c161d043c593b1078e076c1d0812503b1076e1d48e1d03b60a0a010d46b0c6618bc318879f04c613f41d48e910c160084068427da8d609ec14286330c5e18c4a6e8371060a0d3c1a9860b1aee392c13e89e086a7114491c43058c5e18c4a6e86350c66176c3c48785005e501c3058e4a82470ec4319862f0c6217f4300878d29ba3a44305811319ea048c3a082c7866a1164a3541238f1a18c4319828507620a4c31794dd1d22044c67a85db2b8617fc2388393141e163ca3596e502464834177905a82470ec4748878d29ba036c67a85db2b862cd4ba781230eae00ec0fb8e228247191c0bb84ef0a1a24ac0919378852f3e2cbb24295a1c2078c8b34293876218cc31885fd092208e63058e9083b313bc59a41718b8a3e4c0648e9b03b24ca405f80ad05260a540b881d7024a4b1c7518ea107f2227c3c788fb188a013c11c42959a2233f467b8beb1a1e0a5c4728a7c8527171499494c31f261e747a9804d08ce1f5431b87fb0d6e183ca3080e5058d05c674d80c90b8a3e4c35c81710db2) (q (ReplayFast.packedGroup 6 0x39a00bc689002e565a0b4c5e101a60c5c134965882cf04d4903415985663122076c361130903161cc879e815f33d406281fb244e0c7c90140ab82d2160c05781590156261ca048a1101da5d52055c58302b202ac0d9939102cd02ae0b485ef0b0617643c68051015e056411f80ab01c6024c4f3817d0e3e16a427388cf0e86175a0b3c15904c2160c0b486f50bde1aac3c68051015e06e40d983bd072a0e6412d81ad00260024b7e8073038a377c57a80e703a609ec218831d02cd09ee06e89550d7209e61b682719cce1c0206ec6d9045a2b8c10f80dd03c6462c09a9032845b1b641168a4b244108b636c821f1a0906b69dc9367145e1ce43cf8a8d122a003c1a4416982b209842ec85832b6e1a1461382dd045a09c49c881690e725bf40d642618d120e6c00b824284bf49a494382eb2541096e1af9508849f04d40599272832306448444243841a30d4340423f87360242119d39108f60c44290420d8d12005c98c41ada6ce0ef2057c5830bb206b40ac80af1422261c609845b01db08fc39c976f2b624d9c073879f001e5cfa057c1ad041a1af43ce85830bb24cf410686bd0b8606b43b181590dea003c4389627113a550c3c6805112161e5c36987610d5603b41de9423067a0b9c05782331cce09b2119c3bd284609842c980dc815f0ef4a119579015e399c2e98187026a02cc8fc40af846635240578e6718c502be0578e6718d103b60ac86f5011a024c07684ff026205f2106c583035a1e340288159140a0834a9141adab6e06b41ca82430d7906b60d68583286d06b62c18159045902ae1488c2702b254342c185d9072a279c2b385a90b5605f408d80ab0ad61cc4553844301320bccba981ad0f3e098c48c829c81570e5417995ed0ef621e400e80e501c602aa106c1590b0617641ca89e70ace16a42b5822d154e110c19788ad159a0e5436c856d2c8e06b41e9879f0d36083206fc2390d12005c21c931901be1e12121c5c3184d08fe2bf85d902b20e64baa941f2b6206e211cca270427005c34442058c7e4fd20f3c5c9038a079c07383cf14b65174280416782ce25cca2b807a8407494492282eb249507fe90882eb2405064e14d895305c504961e094230ef90486925827f2489043e8f28445242104268fb89c92409037e32d9570819b17c401840c1847e0332057c97f0d864c42008c0110bba171408493bf257e030405d860d18e1027e18c805f18c90046008830b0242043c18b83c3084a01641c88077024a161c0a7407f871e1824248401180fe0c646ef85c515ea17740ee8653286a02bca6a843b0d720ebc06986110022030406f87a9013e09a44618a9f04f1004621d85dd286a535430880d30ca6045405785c50d720a8457a93bf214e089c187801119f21af401e83b315d2113a0afd04f20a20bac82a407f80fe55fc07285c500fe4afcabf80bb018219f41eb83d30ca620a41d283191bbe2bd40e380e1297e0f741c183190db2471486d91ed1d9a0b3c02f859280ff0c642e28ddf15ea194c0f7840f00fe0e94af781ff0326038c0708ecd0d72429c62b407f83de034c1e389b3081e0c643299629061a23ac0ad80c1040e4efc9c2805303ba1ae436c814f0be209040af807f2002413c82b9059097e12120ffc40f0b8a2bd41d295ef03ba038c35c81ff1d9a1c048f541ff8d7206541b9905683cf17249ec8ef281f7196c040c0fb0d11018e03180810cb603ee00b868081031a24031d4ad23f600fe121921e800312542fe94bd01ca01b401f957b045e026c000950d0b060d0c1db40318062097c1a582f524b500c6932929d05d64a0a015d27f25360bbc84c4021a406484416b921c802f018c2fe802b092a005c31a86330c5e186c12d80e301ca026404080fb0be207742d980270042066485691f7097e00c2040c02b002e11540728a310132038c03186350c6618bc31885ff0c36096ca6e81dd0102079c07d81ff19ea1d5c23882051c4507fe85b90eb097e0aac01841e7a9ba11540ff92028103255c67c91ff097e42ca031c02b00c6005c317809908aa47ac04081dc80c718c43178633005617f424a806329ba17c40bcd1fb24120b5c90a40638c5e18d400b802b01ca026451881dd23d6018c040c5f103324852031c5ff245e06340c0819919ea018c893916b143a0b1c23885591f35018e3968ce080570204a1180170c6618bc318825b02f217c402784550056080c11c806305de079c826406388aa479410980628473508c120420388aa09040ffc68d287e47fa015c5f108aa18c4317804f284618d431985ff06e21cb467a82c71c1a11c47018c2503fe080c581925b20e649048de82c5032a00aa101c5850afe077470c9407027a0f141b5918483ff18bc31892951f5a0bbc84941798c660204a11817903fe0bec05991f483ff18cc82782d720a105e6829942302f1020600b8080820b04140fb8185188100ae0158ad32a51079eb1b806282f3079c9024165a012437417790de8247482c8fe82d7242d037680790fd016643c2040c5fd13ed018e2228e2280af385474b87951d21009e8f191e505ae479a010d0e121ba0b5c86f4017802e18d431985ff0c6218bc142802702ca54b48b3800720a600acba3952b04f6472c02b8f7323ee096c3058295297e31040bf92d109f6020490d87bb02f24dec50e87c2802f018c1eb83d50bfe) (ReplayFast.packedGroup 6 0x1c2029c0250032012c0d981b90122046408f810d023a109406593691dba52dc0298b3d2e7e003c1b683a7022636f40c3821f1a0a2b22065ca110c1656dc1d386690f365aaa048d39114d6272408f95b714220e9c3cd834e8097024402581b28123009400c89ff033e126403b83a307424ee42fb942326ce458414585fd0bb205340a9855d26fa0bb41b680910462002c0228677277e16c42e180fe81230bb40078ddf0436082400e80e707d6029c3c5829319ea0644134824f2af1012e00c802503720e841d1804b0c1217f4334866d14d60a2c1b680490462003c6ef871900f2182c1418e2301e2387203cc2a90262176403e8568809700649b3802503720e8c1d0837901fa00640098015001201b403c828b04224df41b684910bb2012c0988ddf0d0a077c2aa818b0f1a131c1f482f10626208c41f8aa8809717642e0811909be209c3059421001e081200cc025077a4df400c828f05160e841cd83a30bee012c1ba8091272229ac0cf80670232043430085fd2eaa0a0c3a0818b058600bc104864728d657c40684091804a0ef49be801905160a3c1cd83a3074206cc03a80910632033c9a88e1d0bfa032c23b4091877a4df4145807501d60c0c005804701ce3bac123809081d72a240b9847900fa0212048c075029e1704075898509be188c7c796aa8097009434e941d00aa476cacd824b0106003400489a526a20c6407581730bb2147a00cc025077a024400c800f009634dc1a8961f1ea60a9407a959b0365012e00c8f8f004a0ef4007809101de0e241ba800b134a011c025805523b618e409c80e70376553c35b860f0d2604bc1d386ab06b20b94401412f872a2634544873d019e2f34228872e81df00941de8019001e024434e8067037603bcb41933d04c503be1d380ab05060e1a033c5c30e9a4e443fd8a1500961444a6e83cd0bd208cc2d880a70146039a00cc091004a0ef49be8019033606e49c88a6b2b364b842fe837500ce1c04168899911a25294355812f068a062a033c0250372066c07782c3005e09340aa930d050623447119711031100660488025077a4df403381fb0b82050c2f481470032020c1c48375134a047423a804729220b7c4f9954f0d66039c4ef822309be1a4c1e3828305ca220c0678e1c803307ec2e0801926fa1a741619459017a18f418881490366144429082b9079a291a0a4c69d0586067c0aa82c9074d051e01281430bd20ef403381fb0b8200649be83990226079422580cf148e0f7c53382b90a42137c0d98a891f820e240a386a51cce32aa0a3ce67191d050e0338025077a4df40a3869d10b2050a0a3c025077a07ecae185a10b820e241ba811d008e56741119106828700941de806703f6570c2ed85a109d256dc048937d0d3a0b0c01780e128b2011c98980852686047c1418e23053203c63528e0280cf024401283bd26fa1ae41ba870100ce07c4038818b19ea052419940718e0207c41cc839f020215540cb8aef1cce094c15840678122009435c83750e020ef49be807101e20e7c0898555032e019c68c40f1804a1ae41ba83bd01e2024407fc333031503c6b11816902a62692038c0250bde1ae41ba83bd26fa03c41cf879f03160ccc0388e6681e3009435c8375077a4df4141855503160e6408980cf0662065c56880ff05a61cfc04b82d901e103fe158873f01e203d6a418ad501cd024601283bd1b3e21dc08c8f6908b62cc201ccaf92641009604c86890049008609181790dc20082012c099012200042f4845501ca024c071808d0bb24da42ee85db0b46165c2d081d50c9a11ec01280ff041e330c9898283033a229421b898f1849000604c80910126023401c80e301ca4dd49b49423092a20d400096230bfa015412e847b01ea52b424a80552af2039400082c301f200dc90f92210e023e3c1334037863e00da07cd0e3063e437207ac2c304da3174b31814680730264046803901ca000c07a85c12b8603e4089879b0f3a1a240a195790d7252442d4829481f3024c07a81b501ca330c04c8039012203e48f382830d1207549098bb126fa0b0c0038a1d04d6315a01cc03901eb193407a41438132038c048808d0db24f2c0978697036d00e6072809302860bd466195c3036a0a6c07c82830072386207cc5c10132024401280f88537026404b879b0d121b6413ec21f244106d6baa84df033a02120a1c1b5028609f214bc3b124b90a5627183b684fb039404c809101260754903864d17624df423d827d0b820b0c003863d004a09ac474920c836b026404891e50132024417a82d701c603940da8689247d06d617a864d176253249be8cc3214e43b41618b6f21720674a5f975522ee078c29b8bea836706d40d98099012103b61de838923b6566c16d800d1d6e066c07380e901da597a087c1ff021e0bac34642918ce2057c183832b23e90a1602a8491092a4d9c004941d04fe17dc142427f84fe47dc1959052850b1a74041824b2ec909fe09a831f209d015602a834884fb06f4902937d026a1b74072905084971a441254037a95a00dc8fd86df23f9061e338957906da04d436f8186832b17c40ca8181031a417c8b9912f01c60c0213dc439047109a66cd8e1c84b716ac2ce85a507c616bc11f82930be508fe1eb85f10699045608a88988407245c67a820283a719940d6d36700db01b4555417d80d2)))) (q (q (ReplayFast.packedGroup 6 0x761ef81c9079a07141ea81cb038e011c072803b003a031c16081070f3e08e41de80771ca60df42e382b701ea40f403f4107879a0f7c160804701ca214442580b28077020c0e281c701ca030c0218323033600ec05281dd020e0e641d18a1915a900ee04181c70076071409082d08117042404183cd038a0f540e385f108a64cb404580c301fd04860fa818a811704241e685f107aa114c1ef81c9038a072c0e380e5003a031c16081790242570c09282190d1205cc3f68939011504962f881212b8604240e581c9003a0f3499681c5008e04d4094931702e5048608483cd07be072c0e280c70582072400e85f1265a0f54229804701ca061c0ee812b024a3ad40b9884b0312161c11c897319ea245c090418984321a220c3c3cd07aa17c42298c27030e08643448f75079a0f5422981c5038e0dda0c3c1c507ee1af47c0417982120f341ef81cb038a031c16081c9003a17c499683d508a60f8c0e380470c6a0874112863f026a55cc0b98c2707ee0ddc7f2417382120f341ea85f108a607140e380e503ba049475c817309dd04d6ae188aa82130a4c2d881790be5011ea2c954926fa011c16d85ff0b82296c08485e50a1204d42d88179879e08fa09ac1c5079a0f7c09a899a82e7085c46c83070dca417a0b4c1130bee16c40b1c1c7038a13ba084d5372a9251642ff8a5b0bfa0394084415b822617742f484ef0ece377c06e413585825cfa084c5c102123ddc7ba905524260bec09a92068213170423481091d82414c75f82f520a204d69b389c900ee1764a2b941e8213170409a83071ee23dcc08492050bb2515c0e741578d7e55e436f920705f641520aac585003105360a685f100920d920a6c37100aa4844a178149a11e0bbc93940bf86322df45e68237017e2e820a3d3bf1c9203840f7414396a22e4c5db8b7d177a2f3409d882c82630c941e282f8825f562c22a410781060f5442893090746041c38041258a060772086c1a50b62154c07b810c823338fc4c986b8822f07e45e6410d80b20c5c608410b9f363b8401e80f18866056c29f40498be2012205dc01b0176081a076c1ab0d75012608580f10f3a27cc04086b9092a03b4024410b81e21e744f9808102160752078c10b00aa03bc08680ef00aa042c1de833d009203c407389ff26ce508c35c973f051638fc1948f0282171a749be91db2b3650745d8811706460034004804901de01545ae808326ce0d7408580192cd9045eacd8bb10335042e2f785f10bd2476c1bd949081e303bc0788bb10be2045a078c69d0106015407780490be217a4125829301da00641de937d23b6566c31c82db0a1e2504145832306ba03c2076c33d28463bec07340498be217a434e8689023203b40ba80550032020c125942326ce1244149807700da137c02281b9110e075c1cf8e672e7e003c024879e816709fc8fc921301664152076c1190be203b409280ed038e077408c86890be217a49be91db2b3650740cd8323001a002402a83190496553c262944b0526027c07e84df02165a040b741258d120ef408fc055067a12449b38163297d0476074832281db077408c86890be21a7408e80ed00ba377c35c879d050904760ee81190d1217c42f4869d00aa092c0768083067a0a4c248855b28464d9c03e855d137e002419196851bbe1ae47c78eb1034208b208dcddf075504662f886891762045e02a810d892a075202ec05d15c6044c0f9833116c5042e2e9859281fb0d5c8a7914d026a408a07ac1dd09ba0ba2078c3ad09160ea2077c0550101037601d81f70315035e177908681974a141bf80b320fd02be2ed827a814f477487f82cf255902862c18b0c800317642c18000812344c416b913280f31764040820d149101ce040820d136d012642b875c808b00242c185d90002055c0dc81b3003201b42478015284602acb7e9447038a377c342825b00e601140d0954705261394145807900920bfa03cd3130f360e9a039c583003201b400480ab04523c0c02540458b061764000801502ae06cc00c806d288e5bf43428ddf0b8a07140048479037201cc39a942301560a2c022804988920e9a022d4230516096c2ec86fd29da028434c94572cea037201cc583003217640009423008a01249b38ddf00722b3c145805510ee09e2029cadd1b0d012602285830032176400080ab26ce181c02a8053029a054c2ae80791e021704adb80490122039c4138a5b03960a4a048c23b1006029c1494049906a035411d8677052501162c180190bb20004055942326ce17f402a804b045e08ac022804901ce0fac599809080f3054c0a6801900ee009403c942326ce17f402a804b045e08ac02280e707d602460c9888280f31764a119367051617f402a84771e0201e41d397110eb901e61b6828b13a209c2029c07f0032012c01281b30372014c9b3866900f2010c52b83a70e12035c441407f82ae06cc02996fc805f00941b6819f0032045c81e839f26020c9c08d810b065a21bc131864301fe4b1429983df005e0a043cf80ae805f123c036973f005e0922038c053004a006402581b3037202441b6817526d2124459e87350bfa1fb403881d7073e0cb4b9f8263005e01fc2ed837c80ff33d43cf81250eb901c624885fd0fda181c30493690e6a002400a8b3d1dba04c4a2381c50b8a377c12d807f0142176c2f48cfb265a) (q (ReplayFast.packedGroup 6 0x11dc23d8509001600242fb84b720910186040865d0cbe17f403a806104e611dc535847b0b820c8c0cd80090be61774075846b01d101d60898081008e007405885ef0bd2044c040801d01ce197432f86070bfa01d40e38e1d01a612dc084807708ee29ac4c2819b0d122f34182875080ef0074073807d062e044c70e83190102011c32f85fd0c1201ec54081f903ba01dc0a980a080ef01f400e84eb05064b84a6f919e80eb044c1344047803a039c02a865d0cbe176cb0493b1066a02bc1e383eb110617c43cb957f298e03fc1b240459502048a015c0e304ed007600e85e5008e03942ec802b2e8e09ca015c01d0bca011200ec01d005617ac06340738cbe0202017c191049e4a94195926a8057011c2f5802e803b0394070801d14b6028c12595470c1e17fc303802b0be201cc2498f830cee508c24885b91f5252fc00a800905ce28440ee815d010201d467a815902260f940bf81e30d46402a03ac1dd01c252fc072894d0256377c03a817f043e466203ad095202204dc81b4073803a296c30380e5008e02041ed4043a55a4a4c17592748057296c30380e5008e00ac04083bc8057296c30385ff01ca028c0238677092201dc15a9319016500760158043003a16b42d5804701ca020432f807301ee01d406385f10aa601fc06187670155031e040865f008e03941394075803a01cc01580810cbe182402380e5064201d2056c4cb1add01ee065837f05ae035a03ac5f32b864eea039c0e100560204330865b05ce197c2fe86090d1219c4021801d008e039403d80730142098403a95c32b7e0574055c04b048101d602380e50f1a17c40a6807d024e58f40dc850104120a0c1d180d10f2e062a039c02b01021984070865f01ca01eca5f865b05ce010c00e804703ba01cc2f8807d06ca0ba42808209014a3d4c26e407380e6077401580810cc2038432f80e500f652fc3038043003a16b42d585f30b0e145428b84e303ce1d9c0bb8209014901ce0ee802b01021984070865f01ca01eca5f8043003a16ac26f89ab00e6140410485f1068e0294b2b817680e309646fa404b81be33d2015c0450056077400e85ad0b56011c072804b2eca154c038404b808a17c401581dd0086007402380e501c2012c05580f700fe1d9c06180ad018a0c64a6a8df50db210cc0b78075018e10540088147051a0a2c286897c818f017c4f082910dc24882062c0dd1bbe134414f84ee8187038422a81131eda08f41ac816b2672114c1ff973e80ff16b42d5807e815b039402285f10086011c025837101c202b4a6a8cf4815b039402285f10086011c0258371003a02ac01581dd0b5a16ac0b68cf50b1e161c1b08517118502ae025802b03ba0394023807182be0a440bf9168809701142f8802b03ba010c00e85ad0b560394249845d09224da4304801509d6145428b876702ee253467a838b02250116023802f81ca02ca015c043003a011c072802b0be601f41de9423015a011401784eb09224584a5b82cd0bfa181c19180710372144c2a08a8d122a0312017c04701ca0ef426f855d01560c8c0dc804b005e0e9a022c04701ca0ef403e85ad0b56030c26f855d064606e40178449008a232a061c04701ca0ef403e84eb26d245847b480712e965cfa056c60109c21394093402b808e039407085f10056182437c86fb1f521d9c05e80ad19ea4c5422a81011eda069c10f80c2815b0cd422c95548057160c2c285f1008e039407093bb09d652fc00a9369005602b405e80c702ca078c1488384818f11b461240bda4220524175830720ed02b6006801b001e225c063402b81ca011c07094bf0b0617c40808f532db20ac410f86d90055010e00e804701ca038402480550be603bc021845502023db4a2584c9015a02f47d481a7043e00ae01580c3931e056205ec0490d72030c6ef8055020203847b6811301de03940ee80490d720ffc2298429289613242d685ab017a56dc28b823d129a05641f281f3027a04ec5c740bd905601249dd972b129a05640f98142815b007402485f301de010c02a8101289613240708f6d08aa16b402380e5001e586c02684290a164e8c31b946113f6251c08c839f02c25cfc0ee825126ce01740fe81e91cce0bf2045c60f036220aa021c0490be600742d685ab008e0384021800f057a0aec06180bd1056022ca6a81eb1bea047c0788bc127760f4428a851706760ea4101408b8086377c00780490be61a7400e84d7015a022c07995c303ba0be437584d109de0c9436b84b30e9216ec2e68da52a6a06fc5a140f380aa1244007882b05760af434e84d7277613ac0798b2701ca011c6ef800f01c202b48d180f505060fdc0a28c2503c60e148bf832b206903d66ef800f03ba0be4375828709a213bc19286d70e9216dc4888da51805022e02180bd01860aec15e8ddf001e01242f98055003a16b42d580e501c2160cadb97650aa626ac2a681dd2e562c9c3dc807b07021bac4a683bf048a1d64a258c6a808701242f9801d0b5a16ac02380e501c21ae404580431c7e246c7a780f3274613acbb28308811717cc2d685ab03de07ac151876a80ff142c978404380aa5cfc9b380e5008e0c2201dc1dd050e04c426884dd052d007608480830d3a042404585f3079a07140e581c7008e039400e800f122a031c02183230a4e066c05980810d1201e4b1383931511) (ReplayFast.packedGroup 6 0x29ac1914035807e0044014803506ea0074073803900ea07749be82c30e0e019c23b933d27224c4c0ed8093898a1c02033c01d01ce0044383803f005200d41ba803900ea07749be82c30226019c0cd84c5075e5a0c3804067803a039c0088707022617dc01f8029006a0dd44bc803926fa0b0c535806726261c042ed890f0a4100e600880fb002220ec01c85f10052024c087808723d1024e00880390052018405081af01260772050c31903861b62049c011006a00e42f8802900c2018c08980c509de003cafa406181f60f6a01fc0fb002100e60088061007e0c6401c403f80c2004436c803f038603ec1de403f807e0042030c029002100d6008804900aa512c9ad83190872116403094790d7204e42e186b50796024c01a941b2eb5024e008805526b6512c21c80610d723c4402495f5063220ec089809280c3004402a944b26b610e418c883b0226003c6ef8151097a0b7c31c8061006a024e0e081d880c3508c0c9403f805200e607d8034805300740e940118226387401f8061005200bc01c807503ba00443c68113003a01c42e085f30bb6177467a932109dd01c6326814e807f007401c953b277e0184014802f00ea045c0ee4039805200bc00880611cca00e441d83db007e07740aa81af1d220ec4346403f80c20044014802f10760f6c07180390bca17ac3c6801d007e4e6455f81f9017e2f4201fc061005200bc41d83db01c6044c00e81f709de30dc08d932100e2031401f4071a1ba47d426591fc80a3014417d816680a3414417a9054802301449be802900c2044c017807503ba024c05383191c3a07e403880ab002209547338b6080e3044c70e831900c200a4017807526fa007407180410c9a070c77381ef00e20284110828917762dec5e88bcf06f20e32053c061005200bc03a81dd26fa044c00e84ef1bbe4efc08d93212afe21dca9d820b018a0f1c40f837501c6029c66f81f717d9029e1ba86dd143a16cc17a8265014e4ab405690fe81571774145828f07724d42051c4e3021102869df81110281024e03a81dd022600740048479012614449df84ef013f002400a8425062e05f2049c093001211e42e0801308f60c4431e941d00ea07740898163021217a40ad92b1252e0bd49534093801211e4009847b0622011203ac01d003205542c1847708f218042ff800d09d601da028c02900c2044c732801d005e00e42f880bd01c601440ee81550356024c0d2808d01323a449df8133014101460308029005e00e42f88113003a01442778ddf02364c8406e92b1252e0bac93c405180c200a401780390be202f407185e50bd6044c00e83191c3a52fc55f81f900d22dec03889e0807301840ea403580320774089801d0072046c277402f803a06b2014c113003a181c01485eb0bca00bc04f8051006a124c59e85830a96242c0ee8077119210942774035805217ac2fe8055005e17c4304815d013e007408985e500ea018473280bd01c600d40ee81ab034a026474893bf03d602861bb81a2806b17c42f285eb0226399400e8175006a161c70e8505157e07e45b78bd9245d00d60898e65006a03141d89278813f044c02a80290bd617c4017801d0bca18242fe860702ba028467a840b08e2117c70e407b8bfa1824399815d19e900be00e8113005217ac2f280750be2015430380610b0a15fc0ee802f01c601ec25b801b00b252fc04f84ef01434c84abf87a719e9027e00e811309de07346ef932102e2037409f842b232901ee01480458b0a07742f285eb022600740b4850d277e1052017c01d0afe2cf41ed4029805219aca1180550bfa018400c802f007211dc535847b130a010408e403980320774089801d013e00c2017c0292846018400c81dd0cd617f4089801d06324ec470e802f08ee0ef407181f903de55fc022402fa84600644c2802f077a29ac23d832317f2066a017c5c10bba038c0f5810b00b2003423d891e80530184089801d005e0b2c01c81dd0052038cb8381850636060c0f0807b03de3874abf811680f701a40ee8113003a13bc01a93bf264205c49a695b7145e1e7a014c061005e0b2c01c81dd00aa17f400e80e700f6071c01480a080f7181c00e80e712de018401782cb007217f403d866f077a11dc535847b00a60c8c0cd8361135d01ee303801d01ce25bc03085fd167a014c23b80b280a717642e084df021100e62fe801d0032009459e848f01ce00e458b888308f602ca017c06102260074029817500322cf42478039162e075c3d58607003a0094073896f00322cf424780030072176433480550bfa0354157847f0646157414995b7265e11dc67a802e80a701542fe8061022600740ee807b01c6014c18c80d901aa028423b822709dd0286089801d06da027e27793210189014e07180550bfa044c00e8d47013e0db40fc8b7b1bbe4c84029409f81c629ac23d937d11060a2c262809e80ff181c2fe93b10a824d3203dc2e71b0901860408055003a018403d802503ba0fec38b82c30b66344a03dc0810cc2018407182e700aa044c2f285f10d1202640ee8d8513c2012c44b932f0ed207bc27740618102181c00e80e712de044c03085eb0bca01d42f880550cbe01ec08480ab00fb17c42f580550bfa18240ae850b009d01ee00e81c7038a0f340419677265a03fa03bc5e50bd6002c00484b70006042203ac6070bfa))) (q (ReplayFast.packedGroup 6 0x7740cc8025030206348b3912300d200f49f68391273500b6011800508ee00d4016922f245247ec90482ef20ae038c38b90e508aa1cb401c402d802200d40028477004217ac011801d00861b848fe90b1241612fc17790590e2e11548f68445005a0f14700807b0101010e0088035000a11dc0108023003a09049199203216e48440718717097e43ac22a84cb1bfa010c7a58cf30556001a021c5e5003a377c1f592d51ded00e6265802c806b01cc011c011006a00e401180430be200a4022c031243d010e0119423007200d40028477003a487c85791f9005e02cc8e69213097e199407194bd000203e4910825703ba0b3c0c28d5e8047001423b802303a900fe00e879b00b61b62011c5f1000a11dc01c803500220074913921f215e47e41ed9207004612fc07180a121c600fc01d916903c630c201fc03501c6438c00885f1244e00e490f802301420074857800508ee47e425f8f750bca17ac08496390ac601dc00d803f22d2078c61583c5185a160c05d812b0eda2d1a01fc01b0be2069424b960f03ba02ecb5084d0807300d4002847700221a740248055001e020c913922123f200bc1ed920703aa038c2f585e521c6132c01c803b02121a440d886b2807706942a780f700b100e61f294bf03c631041d88c2a806b001423b8011006e1a740248055001e00ec01a400f85be003c0444037806e00e40318029052100e600886e5007200a40ff40398be200a40de4037802200dc01886df0be247f418f9578806f004400c85f1019a0db401b9578803348bc3719228802b18ec31b804d14721ae2002c011000a4c4c00c8213006217f401c801500771b8c91491db23fa0cac1759059092a482a00ac039002200149898019042600c400a92210bfa186c912921f0c9e1dcc8ed863b0c6e47e4003922304021bcc01d86c10e5214c41e28491240d00ee72b83b11ced00e600c8213244e004400293130032084c01885fd245e476c01ac02f03fd00c601180310dbe48ca018d22700471b843729220803317f42f8802f00e202040ea40158bfe17f4300801d042600542f8802f0072075200ac035000a17fc2fe8601003a00e402180050bfa180439d86010bfa00141098015003217cc02283cf079a0f1c2ff801d0a9a1564485834f021201dc0f6896f096e2324073801301365a840ee8005002200ec22381f703e62e8200cc5eb03a9005610980052626004400e801500ae00d401185c50bd6006401881dd23b618ec35c83bd057e038c1e992d508a600fa02bc0050bfa1804021c5d90e75008e2ff8601003a00d4011803988f201c4006805700ed008e00e80390006008c00a85ff0c0217ccabf8453008637d40f6896f27760422021c6010bfa00142f98043008b160c39d4043800a077401fccf50077134414383b1240500e601a8023002a084c00293130bfe00740098009096e11e42f9957f08a6027c01c80e3011a01ac173803b0a9a33d47c581088073002423c800519ea02f201ac5fd005d008e2ff85fd07aa0f5c01182cd26ce5d9ca2b4023802a00741e989d70d720f5c1098005262617fc00880312afe0ab41a7854d0b061564485842906b601dc0ee812b19ea11e40ff817a802b17fc2fe8022800b17fc2fe85db000a00541638789078e00d4011c5c3004500d600e85db000a17f400a8789078e0044163821307a6275c35c8a5f006a00c4abf8a0f149a4e6426485ff280e08542c1807703ba11e426e80c5008500d62ff85fd067a125416693672ece0bda018c0710041005600885f100921e5c01780812af200640ee81851cba3a5c35280710061001600285f10f2e00e2002c0050026158ca3580d9006a0b1c01f80150bd600e60148038802b51ac01a800501b2004c2b182c7007e005421c85db0e9e180400e80450072039cb2a83d907960f7c06080578a9a13aa022d423296e0b8c1ef9456807f005421c85db0e9e18042e189bd145219ec2d883cb036e13acb2a94230a9a0ef2002c0b5277200d407d83db01f651ac9dc80390be2040418c8011003a00fc04c81ab277e0cdc0028057244d001601c812d0bfa18042c18741067e00740d593bf034a06bc04c80e301f651ac2f88101006a0c641658011066e0114002863b06320264008801d03564efc2f88101066e03ec03180650382054419940658202004400e8e2303165b8c3529511256e2bec6ca404581f65794032814b00c6021c0c5400582ea0ce414183f7028a00148c7403f81c651ac9dc80390be2040409685eb003a000c01a84390632176c3a785ff03ba161c48593970a9a081c2d89661096212dc05482e304ea52ac14381dd28d60c6400880c50dd6134403185bb076218dc260833910ca245c46a8e2b020500e601a946b0632007407d83bd004a077402d8105018a00c431b86b90236097c0a886eb050e25ac0fb8936806b176c3a7801d08f2002c004856300064ee401a85b10bd601c201ac479001a180427580710a9a04b2008c0391076004400e8029007e01d40ee803500821934050847b262618f43a785db008a07340e293bf027e54ec29083bb0191011601c803500220284014803f00ea569a01ac039002200740738979006a019ca35804508ed019e00e8011007200fc01a953b277e00a403a81dd02260c642774035803a039c01f803926fa004401a828b051e4e4c170835d28d6) (q (ReplayFast.packedGroup 5 0x20433085fd04860dbc3968234801b0154040800301060014adb800901c617040aa800d0bba07bc6fa843303d617cc12d89af27e2470c086400d8022002c006800502aa077400e811b00aa000c04195b70012038c09884c902020054045801f0d22003c0ff9226801f170400781d524421794241810900760f92007c2eb0dc647f2006d20724221b8c905400b8006020c00295b70012007403180a100aa003c9ad811b28961804317863b002a1d3c163843902aa1d040ee80b50d7218aca6c80db075e0454098805d2491000e00480e3000a13b4008801d0d3a000c050800b02aa00dc0ee91f9215e438c312809d097e00cc239884d0f8a02e405b82a7039a0d9c7a980a4801703ec001c69d000a56dc00480e3002200c4010858501021a243038095000612dc00d8059084a004401880090e2e11542f2800501be56dc071800b0dc2263c223400b800a16140ee819523e5000e00e8009002200c40028689011e000c38b84550bee1a741fd82c3012a02042fe85e50b0a0774adb85c101da145408683b529ba0ce42128243009609bc72c84da80130014008801d01ce008c004800b001a09cc2f285f10b0a0774040860712de00a412086e1083a3df47bf851680530074073800d000a002400582730102181c4b785e50b82020c084800500120074073800b04e60034040807d09c6143402a858503ba15fc2f885e506e205dc025806f025e05ba006c01d01ce002c00483da8017001400e802f167a08ec303896f00a500260118011001217f43198639005e00d42f880188013008c00e80e7000a17040088a6b08f6002c0068009000600e40298027005a272401482d3008e020201cc96f0cee470c30380390be2020400cc0450062006201cd72f113a00d60289578805b007423d80090006003453580050022014c4e4802703360c8c014802d019e11ac075402d94d6001400e847b0012000c013800d00a60c8c9be80230b8200440ee816b0bba0c6402f81090be6143c0248a35083a1d1436386c50636287468040298646008c00285c1002205540ee816b0bba17cc02480fd02ae0dd2013c5c10bca14240844023803a039c002802912f2008c344870702aa0774013937d005a29ac007847b277e0b0c004800300a600d436c8319012e03a475b81770a32013c07f4035a6fa17043a785db0a3e04240ed850901260dd2016c979000a170423a931328d633142ed81c90145009e0148060804703ec014801d01ce008c170828b26fa0f6a011c029003a039ca3583db26fa11ecbae80090156220a002c02301f6001402a8081004500160118073005a17c4011800508ee09cc38b8025004e) (ReplayFast.packedGroup 4 0x50b82007400480e300065224017806d167a095ca5695b1000217f402a85d90afe137ca0f8a07010a01fc23d803704f9000e00480e3000a1704008801d000653240208bb102aa11ec30085fd000e56dc00c931328d6176c16387830be61d040058027114a07241ef81d10a45002e020847b01c60c4400980a91e5a026a003c009000653245d880110be2002cabc800724120bd490f40078016002400194c90022001c9a59206800f002400194c900222ec42f8800b2af20bd491080110012000c5d894c90be2002cabc82f5003a4df416180e3215e438c00384cb055633fa005c00500060024020847b26261dfc4c28bb10c7a076ca648155007e02842f485f103ba0074062800b277e55fc9eb80c902160f2418d81a91d924622005c32502620c6c9414003800617c40ea801701f6002400187170be200940ee804901c60074173800b07f60b0c2d98cbe8017000c00487170be200940ee85e901c60014b838199031e060c04881e10216137c03c40038012038c00285c10022000c005800d003200842f2871701021154330800f03de017c996804b13c1003e00280110032002438b84550bee1a24015808f012a020430385e501be161404195b701c61704007816b0a8e0432007c20d245a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37426 : (runProg 6 (evenMask 217) (s37426,get4 s37426 0) p37426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 57] [60] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 53] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [12] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h72 h80 h88 h100 h102 h103 h104 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u112 := (R (R u104 (R (R (R Z2077 u100 100) u102 102) u103 103) 104) u120 120)
  have u45 := Z2295
  have u109 := Z2296
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37426 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R (R Z6719 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4519 u102 102),(R (R Z7650 u24 24) u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),Z5234,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),(R Z5719 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z162 u8 8),Z3718,Z6855,(R Z162 u8 8)⟩,⟨Z1030,(R (R Z4727 u60 60) u124 124),Z7776,Z1030⟩,⟨Z1765,(R (R Z5370 u60 60) u124 124),Z1765,Z1765⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z472,Z4080,Z7159,Z472⟩,⟨Z1307,(R Z5004 u103 103),Z1307,Z1307⟩,⟨Z2159,(R Z5487 u103 103),Z2159,Z2159⟩,⟨Z2942,Z6170,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z571 16),Z4266,Z7363,(R u16 Z571 16)⟩,⟨Z1418,Z5114,Z1418,Z1418⟩,⟨Z2272,Z5575,Z2272,Z2272⟩,⟨Z3244,(R (R Z6482 u24 24) u88 88),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,Z6759,(R u65 Z32 65)⟩,⟨Z925,(R (R (R Z4578 u60 60) u100 100) u124 124),(R (R Z7674 u24 24) u88 88),Z925⟩,⟨(R u29 Z1566 29),Z5262,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2525 49),(R Z5749 u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R (R Z6905 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),Z4920,Z7820,(R u93 Z1082 93)⟩,⟨Z1826,Z5406,Z1826,Z1826⟩,⟨Z2742,(R (R Z5860 u60 60) u124 124),Z2742,Z2742⟩⟩,⟨⟨Z502,Z4119,(R (R Z7229 u24 24) u88 88),Z502⟩,⟨Z1337,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1337,Z1337⟩,⟨Z2180,(R Z5511 u100 100),Z2180,Z2180⟩,⟨(R Z2998 u124 124),Z6224,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z595,(R Z4338 u103 103),Z7494,Z595⟩,⟨Z1453,(R (R Z5145 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u109 Z2318 109),(R (R (R Z5614 u60 60) u100 100) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,Z6532,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,Z6800,(R u65 Z65 65)⟩,⟨Z962,(R Z4616 u102 102),Z7692,Z962⟩,⟨(R u16 Z1618 16),(R (R Z5295 u60 60) u124 124),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2558 113),(R (R (R Z5776 u60 60) u100 100) u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3854,Z7002,(R u72 Z284 72)⟩,⟨(R Z1143 u88 88),Z4940,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1945 u40 40),Z5429,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2790,(R (R Z5984 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨Z531,(R Z4158 u103 103),Z7251,Z531⟩,⟨Z1362,Z5059,Z1362,Z1362⟩,⟨Z2211,(R Z5534 u103 103),Z2211,Z2211⟩,⟨(R Z3049 u124 124),Z6400,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4399,Z7546,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),(R Z5171 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u112 (R u109 Z2356 109) 112),(R (R Z5651 u60 60) u124 124),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,⟨Z3357,Z6574,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3672,Z6829,(R u1 Z102 1)⟩,⟨Z993,(R (R Z4683 u60 60) u124 124),Z7740,Z993⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5326,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3883,(R (R Z7111 u24 24) u88 88),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1193,Z4973,Z1193,Z1193⟩,⟨(R u109 Z2115 109),(R (R Z5461 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2842,(R (R Z6054 u24 24) u88 88),Z2842,Z2842⟩⟩,⟨⟨Z555,(R Z4214 u100 100),Z7323,Z555⟩,⟨Z1396,(R Z5084 u120 120),Z1396,Z1396⟩,⟨Z2232,(R Z5553 u102 102),Z2232,Z2232⟩,⟨Z3195,Z6448,Z3195,Z3195⟩⟩,⟨⟨Z724,(R (R Z4460 u60 60) u124 124),Z7629,Z724⟩,⟨(R u93 Z1497 93),(R (R Z5205 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),(R (R Z5690 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3462,Z6658,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R (R Z6736 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4541 u60 60) u124 124),(R (R Z7655 u24 24) u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1533 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),(R Z5726 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z166 u8 8),Z3725,Z6868,(R Z166 u8 8)⟩,⟨(R Z1037 u88 88),Z4904,Z7782,(R Z1037 u88 88)⟩,⟨Z1788,(R (R (R Z5379 u60 60) u100 100) u124 124),Z1788,Z1788⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z5836 u60 60) u103 103) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z486,(R Z4087 u102 102),Z7166,Z486⟩,⟨Z1316,(R (R Z5009 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2164,Z5492,Z2164,Z2164⟩,⟨(R Z2970 u60 60),(R (R Z6188 u24 24) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z575,(R Z4276 u100 100),Z7378,Z575⟩,⟨Z1425,(R (R Z5124 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u45 Z2298 45),(R Z5583 u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3261,(R (R Z6488 u24 24) u88 88),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,Z6768,(R u1 Z37 1)⟩,⟨Z930,(R Z4584 u100 100),(R (R Z7678 u24 24) u88 88),Z930⟩,⟨(R u93 Z1580 93),(R (R (R Z5274 u60 60) u100 100) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2530 49),(R (R Z5755 u100 100) u102 102),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3797,(R (R Z6972 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1101,Z4924,Z7828,Z1101⟩,⟨Z1833,(R Z5414 u120 120),Z1833,Z1833⟩,⟨Z2750,(R (R (R Z5870 u60 60) u120 120) u124 124),Z2750,Z2750⟩⟩,⟨⟨Z506,Z4126,(R (R Z7234 u24 24) u88 88),Z506⟩,⟨Z1347,(R (R Z5039 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2185,Z5520,Z2185,Z2185⟩,⟨(R Z3020 u60 60),(R (R Z6247 u24 24) u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z605,(R Z4356 u120 120),(R (R Z7503 u24 24) u88 88),Z605⟩,⟨(R Z1462 u124 124),(R (R (R Z5154 u60 60) u100 100) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2322 109),(R Z5623 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3323,Z6542,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,Z6811,(R u65 Z69 65)⟩,⟨Z971,(R (R Z4634 u103 103) u120 120),Z7699,Z971⟩,⟨Z1639,(R (R (R Z5307 u60 60) u120 120) u124 124),Z1639,Z1639⟩,⟨(R u49 Z2577 49),(R (R Z5784 u100 100) u120 120),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z300,Z3866,Z7017,Z300⟩,⟨(R Z1147 u88 88),Z4955,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1950 u40 40),Z5436,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2801,Z5994,Z2801,Z2801⟩⟩,⟨⟨Z539,(R (R Z4178 u60 60) u124 124),Z7261,Z539⟩,⟨Z1374,(R Z5065 u103 103),Z1374,Z1374⟩,⟨Z2215,(R (R Z5539 u60 60) u124 124),Z2215,Z2215⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6408,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4415,(R (R Z7569 u24 24) u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),Z5656,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3385,Z6585,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3679,Z6834,(R u65 Z116 65)⟩,⟨Z1003,(R (R (R Z4709 u60 60) u120 120) u124 124),Z7751,Z1003⟩,⟨Z1712,Z5339,Z1712,Z1712⟩,⟨(R u113 Z2615 113),(R (R Z5813 u102 102) u120 120),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z406,(R Z3935 u100 100),(R (R Z7115 u24 24) u88 88),Z406⟩,⟨(R Z1198 u88 88),Z4978,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2128 109),(R Z5467 u100 100),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2862 u24 24),Z6068,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨Z559,(R Z4223 u103 103),(R (R Z7337 u24 24) u88 88),Z559⟩,⟨Z1405,(R Z5093 u102 102),Z1405,Z1405⟩,⟨Z2238,(R Z5558 u102 102),Z2238,Z2238⟩,⟨Z3206,(R (R Z6454 u24 24) u88 88),Z3206,Z3206⟩⟩,⟨⟨(R Z771 u80 80),(R Z4475 u100 100),(R (R Z7637 u24 24) u88 88),(R Z771 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5213 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u112 (R u104 Z2469 104) 112),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,⟨Z3469,Z6668,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,Z6747,(R u65 Z23 65)⟩,⟨Z883,Z4546,(R (R Z7659 u24 24) u88 88),Z883⟩,⟨Z1552,Z5252,Z1552,Z1552⟩,⟨(R u113 Z2516 113),Z5732,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z175,Z3735,Z6874,Z175⟩,⟨Z1042,Z4908,Z7786,Z1042⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5388 u102 102),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2713 113),(R (R (R Z5847 u60 60) u120 120) u124 124),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z492,Z4096,Z7182,Z492⟩,⟨Z1327,(R (R (R Z5018 u60 60) u100 100) u124 124),Z1327,Z1327⟩,⟨Z2171,Z5498,Z2171,Z2171⟩,⟨Z2990,Z6198,Z2990,Z2990⟩⟩,⟨⟨Z579,Z4310,Z7386,Z579⟩,⟨Z1440,(R Z5134 u120 120),Z1440,Z1440⟩,⟨(R u45 Z2306 45),Z5587,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3268,Z6496,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3585,Z6774,(R u1 Z41 1)⟩,⟨Z934,(R Z4595 u102 102),(R (R Z7683 u24 24) u88 88),Z934⟩,⟨(R u93 Z1590 93),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),(R (R Z5760 u100 100) u102 102),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z256,Z3826,(R (R Z6978 u24 24) u88 88),Z256⟩,⟨(R Z1119 u24 24),(R Z4929 u103 103),Z7836,(R Z1119 u24 24)⟩,⟨Z1871,Z5418,Z1871,Z1871⟩,⟨Z2778,(R (R Z5907 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨Z510,Z4138,Z7238,Z510⟩,⟨Z1353,Z5045,Z1353,Z1353⟩,⟨Z2189,(R Z5524 u103 103),Z2189,Z2189⟩,⟨Z3041,Z6256,Z3041,Z3041⟩⟩,⟨⟨(R Z612 u80 80),Z4364,(R (R Z7508 u24 24) u88 88),(R Z612 u80 80)⟩,⟨(R u29 Z1468 29),(R Z5158 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),(R Z5630 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3333,Z6551,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3641,(R (R Z6820 u24 24) u88 88),Z88⟩,⟨Z983,(R (R (R Z4640 u60 60) u103 103) u124 124),Z7722,Z983⟩,⟨(R Z1655 u80 80),(R (R Z5311 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2587 49),(R Z5788 u100 100),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3875,(R (R Z7056 u24 24) u88 88),(R Z323 u8 8)⟩,⟨(R Z1169 u24 24),Z4959,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2000 u40 40),Z5441,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2831,Z6008,Z2831,Z2831⟩⟩,⟨⟨Z544,Z4186,Z7280,Z544⟩,⟨Z1383,(R (R Z5070 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2220,(R Z5544 u100 100),Z2220,Z2220⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6416,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z696,(R Z4438 u103 103),(R (R Z7575 u24 24) u88 88),Z696⟩,⟨(R u93 Z1489 93),(R Z5189 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z5669 u60 60) u100 100) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3417,Z6600,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,Z6842,(R u65 Z126 65)⟩,⟨(R Z1010 u24 24),(R Z4715 u120 120),Z7756,(R Z1010 u24 24)⟩,⟨Z1736,Z5345,Z1736,Z1736⟩,⟨Z2628,(R Z5817 u103 103),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),Z4054,Z7133,(R u65 Z440 65)⟩,⟨(R u29 Z1255 29),Z4984,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2145,(R Z5472 u100 100),Z2145,Z2145⟩,⟨Z2893,(R (R Z6122 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z563,(R (R Z4242 u60 60) u124 124),(R (R Z7341 u24 24) u88 88),Z563⟩,⟨Z1409,Z5104,Z1409,Z1409⟩,⟨Z2242,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2242,Z2242⟩,⟨Z3211,(R (R Z6466 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z776,(R Z4500 u120 120),(R (R Z7641 u24 24) u88 88),Z776⟩,⟨(R u29 Z1505 29),Z5220,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u112 (R u104 Z2478 104) 112),(R (R Z5706 u60 60) u124 124),(R u112 (R u104 Z2478 104) 112),(R u112 (R u104 Z2478 104) 112)⟩,⟨Z3489,Z6688,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3538,(R (R Z6752 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z920,(R (R Z4556 u100 100) u102 102),(R (R Z7670 u24 24) u88 88),Z920⟩,⟨(R u29 Z1556 29),(R Z5258 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2521 113),(R (R Z5740 u60 60) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z184 72),Z3756,Z6880,(R u72 Z184 72)⟩,⟨Z1065,(R Z4913 u103 103),Z7792,Z1065⟩,⟨(R Z1817 u103 103),(R Z5395 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2726 113),(R (R Z5851 u60 60) u124 124),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z498,(R (R Z4111 u60 60) u124 124),Z7211,Z498⟩,⟨Z1331,(R Z5027 u102 102),Z1331,Z1331⟩,⟨Z2176,(R (R Z5506 u60 60) u124 124),Z2176,Z2176⟩,⟨(R Z2994 u124 124),Z6212,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z584 16),Z4326,Z7394,(R u16 Z584 16)⟩,⟨Z1445,(R Z5140 u103 103),Z1445,Z1445⟩,⟨(R u109 Z2314 109),(R (R Z5605 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3294,Z6512,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,Z6793,(R u1 Z45 1)⟩,⟨Z943,(R (R Z4608 u102 102) u120 120),(R (R Z7687 u24 24) u88 88),Z943⟩,⟨(R u93 Z1594 93),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2554 113),(R (R Z5766 u100 100) u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3842,Z6986,(R Z270 u8 8)⟩,⟨Z1131,(R (R Z4934 u60 60) u124 124),Z7845,Z1131⟩,⟨Z1931,Z5424,Z1931,Z1931⟩,⟨(R (R Z2784 u102 102) u120 120),Z5966,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z517,(R Z4150 u100 100),Z7243,Z517⟩,⟨Z1357,(R (R Z5054 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2199,(R (R Z5529 u60 60) u124 124),Z2199,Z2199⟩,⟨Z3045,(R (R Z6354 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R Z616 u80 80),Z4378,Z7516,(R Z616 u80 80)⟩,⟨(R u29 Z1472 29),(R Z5163 u102 102),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2336 45),(R (R (R Z5647 u60 60) u120 120) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3351,Z6562,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R (R Z6825 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z988,(R (R Z4663 u60 60) u124 124),Z7735,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5317 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),(R Z5796 u102 102),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3879,Z7101,(R u72 Z332 72)⟩,⟨(R Z1173 u24 24),Z4964,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z2084 45),(R Z5455 u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6024,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z548,Z4203,Z7287,Z548⟩,⟨Z1392,(R Z5079 u102 102),Z1392,Z1392⟩,⟨Z2225,(R Z5549 u100 100),Z2225,Z2225⟩,⟨Z3180,Z6432,Z3180,Z3180⟩⟩,⟨⟨(R Z719 u80 80),Z4447,Z7598,(R Z719 u80 80)⟩,⟨(R u93 Z1493 93),Z5197,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u112 (R u109 Z2409 109) 112),(R Z5681 u103 103),(R u112 (R u109 Z2409 109) 112),(R u112 (R u109 Z2409 109) 112)⟩,⟨Z3455,Z6640,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,Z6849,(R u65 Z130 65)⟩,⟨Z1023,(R (R Z4722 u60 60) u124 124),Z7762,Z1023⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5360 u60 60) u124 124),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2651,(R (R Z5824 u103 103) u120 120),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z452 65),Z4070,Z7152,(R u65 Z452 65)⟩,⟨(R u93 Z1292 93),(R Z4998 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2152,(R (R (R Z5478 u60 60) u102 102) u124 124),Z2152,Z2152⟩,⟨(R u113 Z2927 113),Z6134,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z567,Z4250,Z7349,Z567⟩,⟨Z1413,Z5109,Z1413,Z1413⟩,⟨Z2257,(R (R Z5569 u60 60) u124 124),Z2257,Z2257⟩,⟨Z3234,(R (R Z6474 u24 24) u88 88),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z789 16),Z4506,(R (R Z7646 u24 24) u88 88),(R u16 Z789 16)⟩,⟨(R u29 Z1509 29),Z5229,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2496 49),(R Z5715 u100 100),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3496,Z6704,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,Z6726,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4523 u103 103),(R (R Z7651 u24 24) u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),Z5236,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3719,Z6863,(R Z163 u8 8)⟩,⟨Z1031,(R (R Z4728 u60 60) u124 124),Z7777,Z1031⟩,⟨Z1770,(R (R Z5374 u100 100) u103 103),Z1770,Z1770⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z5833 u103 103) u120 120),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z475,(R Z4082 u100 100),Z7160,Z475⟩,⟨Z1309,Z5005,Z1309,Z1309⟩,⟨Z2160,Z5488,Z2160,Z2160⟩,⟨Z2946,Z6182,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z572 16),Z4270,Z7364,(R u16 Z572 16)⟩,⟨Z1419,Z5116,Z1419,Z1419⟩,⟨(R u112 Z2275 112),Z5576,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3255,(R (R Z6483 u24 24) u88 88),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,Z6760,(R u65 Z34 65)⟩,⟨Z926,(R (R (R Z4579 u60 60) u100 100) u124 124),(R (R Z7675 u24 24) u88 88),Z926⟩,⟨(R u29 Z1567 29),(R Z5264 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2526 49),(R (R Z5750 u60 60) u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,Z6925,(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),Z4921,Z7821,(R u93 Z1083 93)⟩,⟨Z1827,Z5407,Z1827,Z1827⟩,⟨Z2746,(R (R Z5861 u60 60) u124 124),Z2746,Z2746⟩⟩,⟨⟨Z503,Z4122,(R (R Z7231 u24 24) u88 88),Z503⟩,⟨Z1342,(R Z5034 u103 103),Z1342,Z1342⟩,⟨Z2182,(R Z5513 u103 103),Z2182,Z2182⟩,⟨Z2999,Z6232,Z2999,Z2999⟩⟩,⟨⟨Z599,(R Z4339 u103 103),Z7495,Z599⟩,⟨Z1456,(R (R Z5148 u100 100) u102 102),Z1456,Z1456⟩,⟨(R u109 Z2319 109),(R Z5618 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,Z6534,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R (R Z6806 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z967,(R Z4618 u102 102),Z7694,Z967⟩,⟨(R u16 Z1622 16),(R Z5299 u120 120),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2574,(R Z5777 u100 100),Z2574,Z2574⟩⟩,⟨⟨(R u72 Z285 72),Z3855,Z7004,(R u72 Z285 72)⟩,⟨(R Z1144 u88 88),Z4941,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1946 u40 40),(R Z5433 u100 100),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2795,Z5988,Z2795,Z2795⟩⟩,⟨⟨Z533,(R Z4159 u103 103),Z7253,Z533⟩,⟨Z1368,Z5062,Z1368,Z1368⟩,⟨Z2212,Z5535,Z2212,Z2212⟩,⟨(R Z3050 u124 124),(R (R Z6402 u24 24) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4406 u120 120),Z7547,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1481 29),(R Z5174 u120 120),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u112 (R u109 Z2358 109) 112),Z5652,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,⟨Z3359,Z6576,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3674,Z6830,(R u1 Z103 1)⟩,⟨Z997,(R (R Z4684 u60 60) u124 124),Z7748,Z997⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5332 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),(R Z5806 u102 102),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3884,(R (R Z7112 u24 24) u88 88),(R u104 (R u72 Z386 72) 104)⟩,⟨(R Z1195 u88 88),(R Z4975 u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2116 109),Z5463,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2845,(R (R Z6056 u24 24) u88 88),Z2845,Z2845⟩⟩,⟨⟨Z556,(R Z4215 u100 100),(R (R Z7332 u24 24) u88 88),Z556⟩,⟨Z1400,(R (R Z5085 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2235,(R (R Z5555 u102 102) u120 120),Z2235,Z2235⟩,⟨Z3197,(R (R Z6450 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u16 Z729 16),Z4462,(R (R Z7633 u24 24) u88 88),(R u16 Z729 16)⟩,⟨(R u93 Z1498 93),Z5206,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2424 109),(R Z5694 u120 120),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3464,Z6660,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,Z6742,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4542 u60 60) u124 124),(R (R Z7656 u24 24) u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),Z5245,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),(R (R Z5728 u103 103) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3726,Z6869,(R Z167 u8 8)⟩,⟨(R Z1038 u88 88),Z4905,Z7783,(R Z1038 u88 88)⟩,⟨Z1789,(R Z5380 u100 100),Z1789,Z1789⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z5837 u103 103),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z488,(R Z4090 u103 103),Z7168,Z488⟩,⟨Z1321,Z5010,Z1321,Z1321⟩,⟨Z2165,(R Z5495 u120 120),Z2165,Z2165⟩,⟨Z2978,Z6192,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z576 16),(R Z4278 u102 102),Z7379,(R u16 Z576 16)⟩,⟨Z1427,(R Z5129 u102 102),Z1427,Z1427⟩,⟨(R u45 Z2299 45),(R (R Z5584 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3263,(R (R Z6490 u24 24) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,Z6769,(R u1 Z38 1)⟩,⟨Z931,(R Z4587 u100 100),(R (R Z7679 u24 24) u88 88),Z931⟩,⟨(R u93 Z1581 93),(R (R Z5277 u102 102) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z5757 u100 100) u102 102) u120 120),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,Z3799,(R (R Z6973 u24 24) u88 88),Z244⟩,⟨Z1114,Z4926,Z7829,Z1114⟩,⟨Z1834,(R (R Z5415 u60 60) u124 124),Z1834,Z1834⟩,⟨Z2751,(R Z5871 u120 120),Z2751,Z2751⟩⟩,⟨⟨Z507,Z4130,(R (R Z7235 u24 24) u88 88),Z507⟩,⟨Z1348,Z5040,Z1348,Z1348⟩,⟨Z2186,Z5521,Z2186,Z2186⟩,⟨(R Z3023 u60 60),(R (R Z6248 u24 24) u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z606,(R (R Z4358 u60 60) u124 124),(R (R Z7505 u24 24) u88 88),Z606⟩,⟨(R Z1463 u124 124),(R Z5155 u100 100),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2323 109),(R Z5626 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3324,Z6544,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,Z6812,(R u65 Z70 65)⟩,⟨Z972,(R (R Z4635 u103 103) u120 120),Z7704,Z972⟩,⟨Z1645,(R Z5308 u120 120),Z1645,Z1645⟩,⟨(R u49 Z2578 49),(R (R Z5785 u100 100) u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z318,Z3868,Z7020,Z318⟩,⟨Z1148,(R Z4956 u100 100),Z1148,Z1148⟩,⟨Z1996,Z5437,Z1996,Z1996⟩,⟨Z2804,Z5996,Z2804,Z2804⟩⟩,⟨⟨Z541,(R (R Z4179 u60 60) u124 124),Z7272,Z541⟩,⟨Z1375,Z5066,Z1375,Z1375⟩,⟨Z2217,Z5541,Z2217,Z2217⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6410,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4418,(R (R Z7571 u24 24) u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),Z5181,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3386,Z6587,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,Z6838,(R u65 Z117 65)⟩,⟨Z1004,(R (R (R Z4710 u60 60) u120 120) u124 124),Z7753,Z1004⟩,⟨Z1723,Z5340,Z1723,Z1723⟩,⟨(R u113 Z2616 113),(R (R (R Z5814 u60 60) u102 102) u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4050,(R (R Z7117 u24 24) u88 88),(R u1 Z408 1)⟩,⟨(R Z1199 u88 88),Z4979,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2133,(R (R Z5469 u100 100) u120 120),Z2133,Z2133⟩,⟨(R (R Z2864 u24 24) u40 40),Z6078,(R (R Z2864 u24 24) u40 40),(R (R Z2864 u24 24) u40 40)⟩⟩,⟨⟨Z560,Z4231,(R (R Z7338 u24 24) u88 88),Z560⟩,⟨Z1406,Z5096,Z1406,Z1406⟩,⟨Z2239,(R Z5559 u103 103),Z2239,Z2239⟩,⟨Z3207,(R (R Z6456 u24 24) u88 88),Z3207,Z3207⟩⟩,⟨⟨(R Z772 u80 80),(R Z4476 u100 100),(R (R Z7638 u24 24) u88 88),(R Z772 u80 80)⟩,⟨(R u29 Z1502 29),Z5216,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u112 (R u104 Z2472 104) 112),(R Z5703 u120 120),(R u112 (R u104 Z2472 104) 112),(R u112 (R u104 Z2472 104) 112)⟩,⟨Z3471,Z6670,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3533,Z6748,(R u65 Z24 65)⟩,⟨Z894,Z4547,(R (R Z7667 u24 24) u88 88),Z894⟩,⟨Z1553,(R Z5254 u120 120),Z1553,Z1553⟩,⟨(R u113 Z2517 113),(R Z5734 u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3737,Z6875,(R u72 Z178 72)⟩,⟨(R u29 Z1044 29),Z4909,Z7787,(R u29 Z1044 29)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5389 u102 102),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2714 113),(R Z5848 u120 120),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z495,Z4099,Z7183,Z495⟩,⟨Z1328,(R (R Z5021 u102 102) u103 103),Z1328,Z1328⟩,⟨Z2172,(R (R (R Z5503 u60 60) u120 120) u124 124),Z2172,Z2172⟩,⟨Z2991,Z6200,Z2991,Z2991⟩⟩,⟨⟨Z580,Z4314,Z7387,Z580⟩,⟨Z1441,(R (R Z5135 u60 60) u124 124),Z1441,Z1441⟩,⟨(R u45 Z2308 45),(R (R Z5595 u60 60) u124 124),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3273,Z6498,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,Z6775,(R u1 Z42 1)⟩,⟨Z936,(R Z4599 u102 102),(R (R Z7684 u24 24) u88 88),Z936⟩,⟨(R u93 Z1591 93),(R Z5283 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2551 113),(R (R Z5762 u100 100) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z265,Z3827,(R (R Z6979 u24 24) u88 88),Z265⟩,⟨Z1120,Z4930,Z7838,Z1120⟩,⟨(R u45 Z1873 45),Z5419,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2781 u102 102) u120 120),Z5960,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z511,Z4146,Z7239,Z511⟩,⟨Z1354,Z5046,Z1354,Z1354⟩,⟨Z2191,Z5525,Z2191,Z2191⟩,⟨Z3042,Z6270,Z3042,Z3042⟩⟩,⟨⟨(R Z613 u80 80),Z4366,(R (R Z7509 u24 24) u88 88),(R Z613 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5159 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,(R (R Z5635 u60 60) u124 124),Z2329,Z2329⟩,⟨Z3335,Z6554,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R (R Z6822 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z984,(R Z4643 u103 103),Z7724,Z984⟩,⟨(R (R Z1656 u80 80) u88 88),Z5312,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),(R (R (R Z5792 u102 102) u103 103) u120 120),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3876,Z7082,(R u72 Z328 72)⟩,⟨(R Z1170 u24 24),Z4960,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2001 u40 40),Z5442,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6012,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z545,Z4187,Z7281,Z545⟩,⟨Z1388,Z5071,Z1388,Z1388⟩,⟨Z2222,(R Z5545 u100 100),Z2222,Z2222⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6422,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z714,(R Z4439 u103 103),(R (R Z7576 u24 24) u88 88),Z714⟩,⟨(R u93 Z1490 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2396 45),(R Z5674 u102 102),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3422,Z6630,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,Z6843,(R u65 Z127 65)⟩,⟨Z1017,(R Z4716 u120 120),Z7758,Z1017⟩,⟨Z1737,(R (R Z5349 u60 60) u124 124),Z1737,Z1737⟩,⟨Z2647,(R (R Z5819 u103 103) u120 120),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z441 65),Z4056,Z7134,(R u65 Z441 65)⟩,⟨(R u93 Z1281 93),(R (R Z4988 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2146,(R (R Z5473 u102 102) u103 103),Z2146,Z2146⟩,⟨(R u49 Z2895 49),(R (R Z6124 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z564,(R (R Z4243 u60 60) u124 124),(R (R Z7342 u24 24) u88 88),Z564⟩,⟨Z1410,(R Z5106 u102 102),Z1410,Z1410⟩,⟨Z2244,(R Z5564 u103 103),Z2244,Z2244⟩,⟨Z3216,(R (R Z6468 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4502 u60 60) u124 124),(R (R Z7642 u24 24) u88 88),(R u16 Z778 16)⟩,⟨(R u29 Z1506 29),Z5223,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u112 (R Z2484 u80 80) 112),(R (R Z5708 u100 100) u102 102),(R u112 (R Z2484 u80 80) 112),(R u112 (R Z2484 u80 80) 112)⟩,⟨Z3491,Z6693,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3540,Z6753,(R u65 Z28 65)⟩,⟨Z921,(R Z4567 u100 100),(R (R Z7671 u24 24) u88 88),Z921⟩,⟨(R u29 Z1557 29),(R Z5259 u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2522,Z5742,Z2522,Z2522⟩⟩,⟨⟨(R Z191 u100 100),Z3763,Z6891,(R Z191 u100 100)⟩,⟨(R u93 Z1070 93),Z4915,Z7793,(R u93 Z1070 93)⟩,⟨Z1820,(R Z5396 u103 103),Z1820,Z1820⟩,⟨Z2731,(R (R (R Z5857 u60 60) u120 120) u124 124),Z2731,Z2731⟩⟩,⟨⟨Z499,(R (R Z4112 u60 60) u124 124),(R (R Z7215 u24 24) u88 88),Z499⟩,⟨Z1333,(R Z5028 u102 102),Z1333,Z1333⟩,⟨Z2177,(R (R Z5507 u60 60) u124 124),Z2177,Z2177⟩,⟨(R Z2995 u124 124),Z6217,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z585,(R Z4330 u100 100),Z7397,Z585⟩,⟨Z1447,Z5141,Z1447,Z1447⟩,⟨(R u109 Z2315 109),(R (R Z5608 u100 100) u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u112 Z3300 112),Z6518,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R (R Z6794 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z958,(R (R (R Z4611 u60 60) u102 102) u124 124),Z7688,Z958⟩,⟨(R u93 Z1595 93),(R Z5290 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2555 113),(R (R Z5767 u100 100) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3843,Z6989,(R u72 Z275 72)⟩,⟨Z1140,Z4935,Z7851,Z1140⟩,⟨Z1934,Z5425,Z1934,Z1934⟩,⟨(R Z2785 u102 102),Z5968,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z518,(R Z4151 u100 100),Z7245,Z518⟩,⟨Z1358,(R (R Z5055 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2205,Z5531,Z2205,Z2205⟩,⟨(R Z3046 u124 124),(R (R Z6356 u24 24) u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4386 u102 102),Z7525,(R Z617 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5168 u103 103) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),(R Z5648 u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3352,Z6564,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3651,(R (R Z6826 u24 24) u88 88),(R u1 Z99 1)⟩,⟨Z989,(R (R Z4664 u60 60) u124 124),Z7736,Z989⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5318 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z5798 u102 102) u120 120),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3880,(R (R Z7107 u24 24) u88 88),(R u72 Z334 72)⟩,⟨Z1187,Z4965,Z1187,Z1187⟩,⟨(R u45 Z2089 45),(R Z5456 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6028,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z550,Z4207,Z7289,Z550⟩,⟨Z1393,(R Z5080 u103 103),Z1393,Z1393⟩,⟨Z2229,(R Z5550 u100 100),Z2229,Z2229⟩,⟨Z3181,Z6434,Z3181,Z3181⟩⟩,⟨⟨(R Z720 u80 80),(R Z4454 u120 120),Z7612,(R Z720 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5199 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u112 (R u109 Z2411 109) 112),(R (R Z5683 u103 103) u120 120),(R u112 (R u109 Z2411 109) 112),(R u112 (R u109 Z2411 109) 112)⟩,⟨Z3456,Z6644,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z139,Z3712,Z6850,Z139⟩,⟨Z1024,(R (R Z4723 u60 60) u124 124),Z7763,Z1024⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5364 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2652 u60 60),(R (R (R Z5825 u60 60) u103 103) u124 124),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z455,Z4071,Z7153,Z455⟩,⟨(R u93 Z1293 93),(R (R Z4999 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,(R Z5480 u102 102),Z2156,Z2156⟩,⟨(R u113 Z2933 113),Z6136,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z568,Z4251,Z7352,Z568⟩,⟨Z1414,(R Z5111 u120 120),Z1414,Z1414⟩,⟨(R (R Z2265 u48 48) u60 60),Z5571,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨Z3235,(R (R Z6476 u24 24) u88 88),Z3235,Z3235⟩⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),Z4510,(R (R Z7647 u24 24) u88 88),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨(R u29 Z1510 29),(R Z5231 u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),(R Z5716 u100 100),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,Z6706,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3506,Z6734,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4538 u120 120),(R (R Z7653 u24 24) u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1531 93),(R Z5239 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),(R Z5724 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3721,Z6864,(R Z164 u8 8)⟩,⟨Z1035,Z4730,Z7778,Z1035⟩,⟨Z1771,(R Z5375 u100 100),Z1771,Z1771⟩,⟨(R (R Z2677 u100 100) u120 120),(R (R Z5834 u103 103) u120 120),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z478,(R Z4083 u100 100),Z7161,Z478⟩,⟨Z1311,Z5006,Z1311,Z1311⟩,⟨Z2161,(R Z5490 u120 120),Z2161,Z2161⟩,⟨Z2965,Z6184,Z2965,Z2965⟩⟩,⟨⟨Z573,(R Z4273 u100 100),Z7365,Z573⟩,⟨Z1421,Z5120,Z1421,Z1421⟩,⟨(R u112 Z2281 112),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3258,(R (R Z6484 u24 24) u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,Z3566,Z6766,Z35⟩,⟨Z927,(R (R (R Z4580 u60 60) u100 100) u124 124),(R (R Z7676 u24 24) u88 88),Z927⟩,⟨(R u29 Z1568 29),(R (R Z5265 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2528 49),(R (R Z5751 u60 60) u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3793,(R (R Z6947 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1091,Z4922,Z7822,Z1091⟩,⟨Z1828,(R (R (R Z5412 u60 60) u120 120) u124 124),Z1828,Z1828⟩,⟨Z2748,Z5862,Z2748,Z2748⟩⟩,⟨⟨Z504,Z4123,(R (R Z7232 u24 24) u88 88),Z504⟩,⟨Z1344,(R Z5035 u103 103),Z1344,Z1344⟩,⟨Z2183,Z5515,Z2183,Z2183⟩,⟨Z3011,Z6244,Z3011,Z3011⟩⟩,⟨⟨Z600,Z4346,(R (R Z7501 u24 24) u88 88),Z600⟩,⟨Z1460,(R (R Z5149 u100 100) u103 103),Z1460,Z1460⟩,⟨(R u109 Z2320 109),(R (R Z5621 u102 102) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3319,Z6535,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,Z6807,(R u65 Z67 65)⟩,⟨Z968,(R Z4619 u102 102),Z7696,Z968⟩,⟨(R u16 Z1625 16),(R (R Z5300 u60 60) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2575,(R Z5778 u100 100),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z287 72),Z3857,Z7007,(R u72 Z287 72)⟩,⟨(R Z1145 u88 88),(R Z4944 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1947 u40 40),(R Z5434 u102 102),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2796,Z5990,Z2796,Z2796⟩⟩,⟨⟨Z534,Z4167,Z7258,Z534⟩,⟨Z1369,(R Z5063 u100 100),Z1369,Z1369⟩,⟨Z2213,Z5536,Z2213,Z2213⟩,⟨Z3051,(R (R Z6404 u24 24) u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4410 u60 60) u124 124),(R (R Z7567 u24 24) u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1483 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u112 (R u109 Z2359 109) 112),(R Z5653 u100 100),(R u112 (R u109 Z2359 109) 112),(R u112 (R u109 Z2359 109) 112)⟩,⟨Z3375,Z6578,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3675,Z6832,(R u1 Z104 1)⟩,⟨Z998,Z4687,Z7749,Z998⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5336 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),(R (R (R (R Z5811 u60 60) u102 102) u120 120) u124 124),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3885,(R (R Z7113 u24 24) u88 88),(R u104 (R u72 Z392 72) 104)⟩,⟨(R Z1196 u88 88),(R (R Z4976 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z5464 u100 100) u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2851,Z6062,Z2851,Z2851⟩⟩,⟨⟨Z557,(R Z4218 u102 102),(R (R Z7333 u24 24) u88 88),Z557⟩,⟨Z1402,Z5086,Z1402,Z1402⟩,⟨Z2236,(R (R (R Z5556 u60 60) u102 102) u124 124),Z2236,Z2236⟩,⟨Z3198,(R (R Z6451 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z750,Z4463,(R (R Z7634 u24 24) u88 88),Z750⟩,⟨(R u93 Z1499 93),Z5209,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u112 (R u104 Z2466 104) 112),(R (R Z5695 u60 60) u124 124),(R u112 (R u104 Z2466 104) 112),(R u112 (R u104 Z2466 104) 112)⟩,⟨Z3465,Z6662,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,Z6743,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4543 u60 60) u124 124),(R (R Z7657 u24 24) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),Z5246,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3729,Z6870,(R u72 Z172 72)⟩,⟨(R Z1040 u88 88),Z4906,Z7784,(R Z1040 u88 88)⟩,⟨Z1791,(R Z5381 u100 100),Z1791,Z1791⟩,⟨(R u49 Z2682 49),(R (R Z5840 u60 60) u124 124),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z489,(R Z4091 u103 103),Z7177,Z489⟩,⟨Z1322,Z5011,Z1322,Z1322⟩,⟨Z2166,(R (R Z5496 u60 60) u124 124),Z2166,Z2166⟩,⟨Z2979,Z6194,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z577 16),(R Z4298 u120 120),Z7384,(R u16 Z577 16)⟩,⟨Z1430,(R Z5130 u103 103),Z1430,Z1430⟩,⟨(R u45 Z2301 45),(R (R Z5585 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3264,(R (R Z6492 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z6770,(R u1 Z39 1)⟩,⟨Z932,(R Z4588 u100 100),(R (R Z7680 u24 24) u88 88),Z932⟩,⟨(R u93 Z1582 93),(R Z5279 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2532 49),(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,Z3800,(R (R Z6975 u24 24) u88 88),Z247⟩,⟨(R Z1117 u24 24),(R Z4927 u100 100),Z7833,(R Z1117 u24 24)⟩,⟨Z1838,(R (R Z5416 u60 60) u124 124),Z1838,Z1838⟩,⟨Z2754,(R (R Z5872 u60 60) u124 124),Z2754,Z2754⟩⟩,⟨⟨Z508,Z4131,(R (R Z7236 u24 24) u88 88),Z508⟩,⟨Z1349,(R Z5043 u120 120),Z1349,Z1349⟩,⟨Z2187,(R Z5522 u100 100),Z2187,Z2187⟩,⟨Z3037,Z6250,Z3037,Z3037⟩⟩,⟨⟨Z607,(R (R Z4359 u60 60) u124 124),(R (R Z7506 u24 24) u88 88),Z607⟩,⟨(R Z1464 u124 124),(R Z5156 u100 100),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2324 109),(R (R Z5628 u103 103) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3325,Z6546,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R (R Z6818 u24 24) u88 88),(R u65 Z71 65)⟩,⟨Z979,(R (R (R Z4638 u60 60) u103 103) u124 124),Z7712,Z979⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5309 u120 120),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),(R (R (R Z5786 u60 60) u100 100) u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z320,Z3873,Z7025,Z320⟩,⟨Z1164,(R Z4957 u102 102),Z1164,Z1164⟩,⟨(R Z1998 u40 40),(R Z5439 u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2807,Z6004,Z2807,Z2807⟩⟩,⟨⟨Z542,(R (R Z4180 u60 60) u124 124),Z7274,Z542⟩,⟨Z1380,Z5067,Z1380,Z1380⟩,⟨Z2218,(R (R Z5542 u100 100) u102 102),Z2218,Z2218⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6412,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z671,Z4419,(R (R Z7572 u24 24) u88 88),Z671⟩,⟨(R u93 Z1487 93),(R (R (R Z5187 u60 60) u120 120) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2393 45),Z5662,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3412,Z6596,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3682,Z6839,(R u65 Z118 65)⟩,⟨Z1005,(R (R (R Z4711 u60 60) u120 120) u124 124),Z7754,Z1005⟩,⟨Z1730,Z5341,Z1730,Z1730⟩,⟨(R u113 Z2617 113),(R (R (R Z5815 u60 60) u102 102) u124 124),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4051,Z7122,(R u1 Z421 1)⟩,⟨Z1200,Z4980,Z1200,Z1200⟩,⟨Z2136,(R (R (R Z5470 u60 60) u100 100) u124 124),Z2136,Z2136⟩,⟨(R (R Z2865 u24 24) u40 40),Z6096,(R (R Z2865 u24 24) u40 40),(R (R Z2865 u24 24) u40 40)⟩⟩,⟨⟨Z561,(R Z4238 u120 120),(R (R Z7339 u24 24) u88 88),Z561⟩,⟨Z1407,(R Z5098 u120 120),Z1407,Z1407⟩,⟨Z2240,(R Z5560 u103 103),Z2240,Z2240⟩,⟨Z3208,(R (R Z6458 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z773 u80 80),(R Z4483 u103 103),(R (R Z7639 u24 24) u88 88),(R Z773 u80 80)⟩,⟨(R u29 Z1503 29),(R Z5218 u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u112 Z2473 112),(R Z5704 u120 120),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3472,Z6672,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3534,Z6750,(R u65 Z25 65)⟩,⟨Z906,Z4550,(R (R Z7668 u24 24) u88 88),Z906⟩,⟨(R u29 Z1554 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2518 113),(R (R Z5735 u60 60) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3738,Z6877,(R u72 Z179 72)⟩,⟨(R u29 Z1056 29),Z4910,Z7788,(R u29 Z1056 29)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5393 u103 103) u120 120),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2719 113),(R Z5849 u120 120),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z496,(R Z4106 u120 120),(R (R Z7203 u24 24) u88 88),Z496⟩,⟨Z1329,(R (R Z5025 u102 102) u120 120),Z1329,Z1329⟩,⟨Z2174,(R Z5504 u120 120),Z2174,Z2174⟩,⟨Z2992,Z6208,Z2992,Z2992⟩⟩,⟨⟨(R u16 Z582 16),Z4318,Z7391,(R u16 Z582 16)⟩,⟨Z1442,(R Z5138 u100 100),Z1442,Z1442⟩,⟨(R u45 Z2312 45),(R Z5599 u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3279,Z6500,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,Z6776,(R u1 Z43 1)⟩,⟨Z941,(R (R Z4606 u102 102) u120 120),(R (R Z7685 u24 24) u88 88),Z941⟩,⟨(R u93 Z1592 93),(R Z5286 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2552 113),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z267,Z3829,(R (R Z6980 u24 24) u88 88),Z267⟩,⟨(R Z1121 u24 24),Z4931,Z7839,(R Z1121 u24 24)⟩,⟨(R u109 Z1917 109),(R Z5422 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2782 u120 120),Z5962,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z512,Z4147,Z7241,Z512⟩,⟨Z1355,(R (R (R Z5051 u60 60) u120 120) u124 124),Z1355,Z1355⟩,⟨Z2197,Z5526,Z2197,Z2197⟩,⟨Z3043,Z6272,Z3043,Z3043⟩⟩,⟨⟨(R Z614 u80 80),Z4367,(R (R Z7510 u24 24) u88 88),(R Z614 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5161 u102 102) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),(R (R Z5640 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3337,Z6556,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R (R Z6823 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z985,(R Z4646 u103 103),Z7729,Z985⟩,⟨(R (R Z1657 u80 80) u88 88),Z5314,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3877,(R (R Z7083 u24 24) u88 88),(R u72 Z329 72)⟩,⟨(R Z1171 u24 24),(R Z4962 u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z2002 u40 40),(R (R Z5451 u60 60) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2835 u120 120),Z6016,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z546,Z4190,Z7282,Z546⟩,⟨Z1390,Z5075,Z1390,Z1390⟩,⟨Z2223,(R (R Z5547 u100 100) u120 120),Z2223,Z2223⟩,⟨Z3158,Z6424,Z3158,Z3158⟩⟩,⟨⟨Z715,Z4444,(R (R Z7577 u24 24) u88 88),Z715⟩,⟨(R u93 Z1491 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2397 45),(R (R Z5676 u102 102) u120 120),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3427,Z6632,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3707,Z6844,(R u65 Z128 65)⟩,⟨Z1018,(R Z4718 u120 120),Z7759,Z1018⟩,⟨Z1758,Z5352,Z1758,Z1758⟩,⟨(R Z2649 u60 60),(R (R (R Z5820 u60 60) u103 103) u124 124),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4058,Z7139,(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),Z4991,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,(R Z5474 u102 102),Z2150,Z2150⟩,⟨(R u49 Z2901 49),Z6126,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z565,(R (R Z4244 u60 60) u124 124),Z7344,Z565⟩,⟨Z1411,(R Z5107 u103 103),Z1411,Z1411⟩,⟨Z2246,Z5566,Z2246,Z2246⟩,⟨Z3232,(R (R Z6470 u24 24) u88 88),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4503 u60 60) u124 124),(R (R Z7643 u24 24) u88 88),(R u16 Z780 16)⟩,⟨(R u29 Z1507 29),Z5224,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),(R (R Z5709 u100 100) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3493,Z6694,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3542,Z6757,(R u65 Z29 65)⟩,⟨Z922,(R Z4568 u100 100),(R (R Z7672 u24 24) u88 88),Z922⟩,⟨(R u29 Z1564 29),(R Z5260 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2523 49),(R (R (R Z5747 u60 60) u120 120) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3765,Z6894,(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),(R Z4917 u120 120),Z7818,(R u93 Z1076 93)⟩,⟨Z1821,(R (R Z5400 u60 60) u124 124),Z1821,Z1821⟩,⟨Z2734,(R Z5858 u120 120),Z2734,Z2734⟩⟩,⟨⟨Z500,Z4115,Z7223,Z500⟩,⟨Z1335,(R Z5029 u103 103),Z1335,Z1335⟩,⟨Z2178,Z5508,Z2178,Z2178⟩,⟨(R Z2996 u124 124),Z6219,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z593,(R Z4334 u102 102),(R (R Z7489 u24 24) u88 88),Z593⟩,⟨Z1450,Z5142,Z1450,Z1450⟩,⟨(R u109 Z2316 109),(R (R Z5609 u100 100) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u112 Z3306 112),Z6525,(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,Z6795,(R u65 Z63 65)⟩,⟨Z959,(R (R (R Z4612 u60 60) u102 102) u124 124),Z7690,Z959⟩,⟨Z1604,(R Z5291 u103 103),Z1604,Z1604⟩,⟨(R u113 Z2556 113),(R (R (R Z5771 u60 60) u100 100) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3847,Z6994,(R u72 Z276 72)⟩,⟨Z1141,Z4936,Z1141,Z1141⟩,⟨Z1941,(R Z5427 u120 120),Z1941,Z1941⟩,⟨(R (R Z2786 u102 102) u120 120),Z5980,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z519,(R Z4154 u102 102),Z7248,Z519⟩,⟨Z1359,Z5056,Z1359,Z1359⟩,⟨Z2209,(R Z5532 u100 100),Z2209,Z2209⟩,⟨(R Z3047 u124 124),Z6362,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z618,(R Z4390 u103 103),Z7526,Z618⟩,⟨(R u29 Z1474 29),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2338 45),(R Z5649 u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3353,Z6566,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3652,(R (R Z6827 u24 24) u88 88),(R u1 Z100 1)⟩,⟨Z991,Z4667,Z7737,Z991⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5323 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3881,(R (R Z7108 u24 24) u88 88),(R Z352 u103 103)⟩,⟨Z1190,Z4968,Z1190,Z1190⟩,⟨(R u45 Z2090 45),Z5458,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2839 u103 103),Z6036,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z551,Z4210,(R (R Z7308 u24 24) u88 88),Z551⟩,⟨Z1394,Z5081,Z1394,Z1394⟩,⟨Z2230,(R (R Z5551 u102 102) u103 103),Z2230,Z2230⟩,⟨Z3182,Z6436,Z3182,Z3182⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4458 u60 60) u124 124),Z7618,(R Z721 u80 80)⟩,⟨(R u93 Z1495 93),(R Z5200 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u112 (R u109 Z2412 109) 112),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u112 (R u109 Z2412 109) 112),(R u112 (R u109 Z2412 109) 112)⟩,⟨Z3458,Z6648,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3713,Z6851,Z141⟩,⟨Z1025,(R (R Z4724 u60 60) u124 124),Z7764,Z1025⟩,⟨(R Z1762 u100 100),Z5366,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2653 u60 60),(R Z5826 u103 103),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z459,Z4075,Z7154,Z459⟩,⟨(R u93 Z1299 93),(R Z5002 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2157,(R Z5482 u103 103),Z2157,Z2157⟩,⟨(R u113 Z2934 113),Z6146,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z569,Z4254,Z7356,Z569⟩,⟨Z1415,(R (R Z5112 u60 60) u124 124),Z1415,Z1415⟩,⟨(R Z2266 u60 60),(R Z5573 u120 120),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3237,(R (R Z6478 u24 24) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),Z4511,(R (R Z7648 u24 24) u88 88),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨(R u93 Z1527 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),(R (R Z5717 u102 102) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3500,Z6708,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3512,Z6735,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4539 u120 120),(R (R Z7654 u24 24) u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1532 93),Z5240,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),(R Z5725 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z165,Z3722,Z6865,Z165⟩,⟨(R Z1036 u88 88),Z4731,Z7779,(R Z1036 u88 88)⟩,⟨Z1772,(R Z5376 u100 100),Z1772,Z1772⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R (R Z5835 u60 60) u103 103) u124 124),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z483,(R Z4084 u100 100),Z7163,Z483⟩,⟨Z1315,(R Z5008 u120 120),Z1315,Z1315⟩,⟨Z2162,(R (R Z5491 u60 60) u124 124),Z2162,Z2162⟩,⟨(R Z2967 u60 60),(R (R Z6186 u24 24) u88 88),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z574,(R Z4274 u100 100),Z7377,Z574⟩,⟨Z1424,(R Z5123 u120 120),Z1424,Z1424⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5582 u120 120),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3260,(R (R Z6486 u24 24) u88 88),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3569,(R (R Z6767 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z929,(R Z4583 u100 100),(R (R Z7677 u24 24) u88 88),Z929⟩,⟨(R u29 Z1569 29),(R (R Z5273 u100 100) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2529 49),(R (R Z5754 u100 100) u102 102),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3794,(R (R Z6971 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1095,Z4923,Z7826,Z1095⟩,⟨Z1832,(R Z5413 u120 120),Z1832,Z1832⟩,⟨Z2749,(R (R (R Z5869 u60 60) u120 120) u124 124),Z2749,Z2749⟩⟩,⟨⟨Z505,Z4124,(R (R Z7233 u24 24) u88 88),Z505⟩,⟨Z1345,Z5036,Z1345,Z1345⟩,⟨Z2184,(R (R Z5518 u60 60) u124 124),Z2184,Z2184⟩,⟨Z3018,(R (R Z6246 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z601,(R Z4354 u120 120),(R (R Z7502 u24 24) u88 88),Z601⟩,⟨(R Z1461 u124 124),(R (R Z5153 u100 100) u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2321 109),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3320,Z6536,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z6809,(R u65 Z68 65)⟩,⟨Z969,(R Z4627 u103 103),Z7698,Z969⟩,⟨(R Z1628 u24 24),Z5302,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2576 49),(R (R (R (R Z5783 u60 60) u100 100) u120 120) u124 124),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3861,Z7016,(R Z298 u102 102)⟩,⟨Z1146,(R (R Z4949 u60 60) u124 124),Z1146,Z1146⟩,⟨(R Z1948 u40 40),(R Z5435 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2797,Z5992,Z2797,Z2797⟩⟩,⟨⟨Z536,(R Z4174 u120 120),Z7259,Z536⟩,⟨Z1370,(R Z5064 u102 102),Z1370,Z1370⟩,⟨Z2214,(R Z5538 u120 120),Z2214,Z2214⟩,⟨Z3105,Z6406,Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4411 u60 60) u124 124),(R (R Z7568 u24 24) u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5179 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2361 109),(R Z5654 u102 102),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3382,Z6580,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,Z6833,(R u65 Z115 65)⟩,⟨Z999,Z4691,Z7750,Z999⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5337 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z5812 u102 102) u120 120),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3886,(R (R Z7114 u24 24) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R Z1197 u88 88),Z4977,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z5465 u100 100) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2861 u40 40),Z6066,(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨Z558,(R Z4219 u102 102),(R (R Z7336 u24 24) u88 88),Z558⟩,⟨Z1403,Z5087,Z1403,Z1403⟩,⟨Z2237,(R Z5557 u102 102),Z2237,Z2237⟩,⟨Z3205,(R (R Z6452 u24 24) u88 88),Z3205,Z3205⟩⟩,⟨⟨Z767,Z4466,(R (R Z7636 u24 24) u88 88),Z767⟩,⟨Z1500,Z5211,Z1500,Z1500⟩,⟨(R u112 Z2467 112),Z5697,(R u112 Z2467 112),(R u112 Z2467 112)⟩,⟨Z3467,Z6664,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3530,Z6744,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4544 u60 60) u124 124),(R (R Z7658 u24 24) u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1536 93),(R Z5249 u102 102),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2515 113),(R Z5731 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3733,Z6873,(R u72 Z173 72)⟩,⟨(R Z1041 u88 88),Z4907,Z7785,(R Z1041 u88 88)⟩,⟨Z1811,(R (R (R Z5387 u60 60) u102 102) u124 124),Z1811,Z1811⟩,⟨(R u113 Z2708 113),Z5842,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z491,Z4094,Z7179,Z491⟩,⟨Z1323,(R (R Z5013 u100 100) u103 103),Z1323,Z1323⟩,⟨Z2170,Z5497,Z2170,Z2170⟩,⟨Z2989,Z6196,Z2989,Z2989⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4302 u60 60) u124 124),Z7385,(R u16 Z578 16)⟩,⟨(R Z1437 u60 60),Z5132,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2305 45),Z5586,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3266,Z6494,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,Z6773,(R u1 Z40 1)⟩,⟨Z933,(R (R Z4591 u102 102) u103 103),(R (R Z7681 u24 24) u88 88),Z933⟩,⟨(R u93 Z1583 93),(R (R Z5281 u102 102) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2549 113),(R (R Z5759 u100 100) u102 102),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z255,Z3823,(R (R Z6976 u24 24) u88 88),Z255⟩,⟨(R Z1118 u24 24),(R Z4928 u102 102),Z7834,(R Z1118 u24 24)⟩,⟨(R Z1840 u40 40),Z5417,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2769,Z5886,Z2769,Z2769⟩⟩,⟨⟨Z509,Z4134,(R (R Z7237 u24 24) u88 88),Z509⟩,⟨Z1352,(R (R Z5044 u60 60) u124 124),Z1352,Z1352⟩,⟨Z2188,(R Z5523 u102 102),Z2188,Z2188⟩,⟨Z3038,Z6252,Z3038,Z3038⟩⟩,⟨⟨Z611,Z4362,(R (R Z7507 u24 24) u88 88),Z611⟩,⟨(R Z1465 u124 124),(R (R Z5157 u102 102) u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2325 109),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,Z6548,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z87,Z3637,(R (R Z6819 u24 24) u88 88),Z87⟩,⟨Z980,(R (R (R Z4639 u60 60) u103 103) u124 124),Z7714,Z980⟩,⟨(R Z1654 u88 88),(R (R Z5310 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2586 49),(R (R (R Z5787 u60 60) u100 100) u124 124),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3874,Z7026,(R Z321 u8 8)⟩,⟨Z1167,(R Z4958 u103 103),Z1167,Z1167⟩,⟨(R Z1999 u40 40),(R (R Z5440 u60 60) u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2828,Z6006,Z2828,Z2828⟩⟩,⟨⟨Z543,Z4183,Z7279,Z543⟩,⟨Z1381,(R Z5069 u120 120),Z1381,Z1381⟩,⟨Z2219,(R (R Z5543 u100 100) u103 103),Z2219,Z2219⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6414,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z682 16),Z4422,(R (R Z7573 u24 24) u88 88),(R u16 Z682 16)⟩,⟨(R u93 Z1488 93),(R Z5188 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),(R (R Z5668 u100 100) u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3413,Z6598,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3684,Z6841,(R u65 Z125 65)⟩,⟨Z1009,(R (R (R Z4712 u60 60) u120 120) u124 124),Z7755,Z1009⟩,⟨Z1735,(R Z5342 u100 100),Z1735,Z1735⟩,⟨Z2626,(R Z5816 u102 102),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z4052,Z7131,(R u65 Z434 65)⟩,⟨Z1254,(R Z4983 u103 103),Z1254,Z1254⟩,⟨Z2144,(R Z5471 u100 100),Z2144,Z2144⟩,⟨(R (R Z2866 u24 24) u40 40),Z6120,(R (R Z2866 u24 24) u40 40),(R (R Z2866 u24 24) u40 40)⟩⟩,⟨⟨Z562,(R Z4239 u120 120),(R (R Z7340 u24 24) u88 88),Z562⟩,⟨Z1408,(R (R Z5099 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2241,(R (R Z5562 u103 103) u120 120),Z2241,Z2241⟩,⟨Z3209,(R (R Z6460 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z774 u80 80),(R Z4498 u120 120),(R (R Z7640 u24 24) u88 88),(R Z774 u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u112 (R u104 Z2475 104) 112),(R (R Z5705 u60 60) u124 124),(R u112 (R u104 Z2475 104) 112),(R u112 (R u104 Z2475 104) 112)⟩,⟨Z3488,Z6673,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,Z6751,(R u65 Z26 65)⟩,⟨Z907,(R (R Z4555 u100 100) u102 102),(R (R Z7669 u24 24) u88 88),Z907⟩,⟨(R u29 Z1555 29),Z5256,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),(R Z5739 u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z181,Z3739,Z6879,Z181⟩,⟨(R u29 Z1057 29),(R Z4911 u100 100),Z7790,(R u29 Z1057 29)⟩,⟨(R Z1815 u100 100),(R (R (R Z5394 u60 60) u103 103) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2720 113),(R (R Z5850 u60 60) u124 124),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z497,(R (R Z4110 u60 60) u124 124),Z7210,Z497⟩,⟨Z1330,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1330,Z1330⟩,⟨Z2175,(R Z5505 u120 120),Z2175,Z2175⟩,⟨(R Z2993 u124 124),Z6210,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z583 16),Z4322,Z7393,(R u16 Z583 16)⟩,⟨Z1444,(R Z5139 u102 102),Z1444,Z1444⟩,⟨(R u109 Z2313 109),Z5601,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u112 Z3293 112),Z6510,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,Z6778,(R u1 Z44 1)⟩,⟨Z942,(R (R Z4607 u102 102) u120 120),(R (R Z7686 u24 24) u88 88),Z942⟩,⟨(R u93 Z1593 93),(R (R Z5288 u103 103) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),(R (R (R (R Z5765 u60 60) u100 100) u103 103) u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3830,(R (R Z6981 u24 24) u88 88),(R Z269 u8 8)⟩,⟨Z1128,(R Z4933 u120 120),Z7841,Z1128⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5423 u103 103),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R Z2783 u102 102) u120 120),Z5964,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z513,Z4148,Z7242,Z513⟩,⟨Z1356,(R Z5053 u120 120),Z1356,Z1356⟩,⟨Z2198,(R Z5528 u120 120),Z2198,Z2198⟩,⟨Z3044,Z6288,Z3044,Z3044⟩⟩,⟨⟨Z615,Z4370,(R (R Z7511 u24 24) u88 88),Z615⟩,⟨(R u29 Z1471 29),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2335 45),Z5642,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3339,Z6560,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,(R (R Z6824 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z986,(R Z4647 u103 103),Z7734,Z986⟩,⟨(R (R Z1658 u80 80) u88 88),Z5316,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),(R (R Z5795 u102 102) u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3878,Z7089,(R u72 Z331 72)⟩,⟨(R Z1172 u24 24),(R (R Z4963 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2083,Z5452,Z2083,Z2083⟩,⟨(R (R Z2836 u103 103) u120 120),Z6020,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z547,Z4202,Z7283,Z547⟩,⟨Z1391,Z5077,Z1391,Z1391⟩,⟨Z2224,(R (R (R Z5548 u60 60) u100 100) u124 124),Z2224,Z2224⟩,⟨Z3169,Z6428,Z3169,Z3169⟩⟩,⟨⟨(R Z718 u80 80),Z4446,Z7582,(R Z718 u80 80)⟩,⟨(R u93 Z1492 93),Z5193,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3454,Z6637,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3708,Z6847,(R u65 Z129 65)⟩,⟨Z1019,(R Z4719 u120 120),Z7760,Z1019⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5353 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2650 u60 60),(R Z5822 u103 103),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4066,Z7142,(R u65 Z447 65)⟩,⟨(R u93 Z1287 93),(R Z4994 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,(R Z5475 u102 102),Z2151,Z2151⟩,⟨(R u113 Z2921 113),Z6130,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z566 16),Z4247,Z7347,(R u16 Z566 16)⟩,⟨Z1412,Z5108,Z1412,Z1412⟩,⟨Z2251,(R Z5568 u120 120),Z2251,Z2251⟩,⟨Z3233,(R (R Z6472 u24 24) u88 88),Z3233,Z3233⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4504 u60 60) u124 124),(R (R Z7645 u24 24) u88 88),(R u16 Z783 16)⟩,⟨(R u29 Z1508 29),(R Z5227 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2492 49),(R (R (R Z5714 u60 60) u100 100) u124 124),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3495,Z6697,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3543,Z6758,(R u65 Z31 65)⟩,⟨Z923,(R (R Z4576 u100 100) u120 120),(R (R Z7673 u24 24) u88 88),Z923⟩,⟨(R u29 Z1565 29),Z5261,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2524 49),(R Z5748 u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3767,Z6895,(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),(R (R Z4918 u60 60) u124 124),Z7819,(R u93 Z1077 93)⟩,⟨Z1822,(R (R Z5405 u60 60) u124 124),Z1822,Z1822⟩,⟨Z2737,(R Z5859 u120 120),Z2737,Z2737⟩⟩,⟨⟨Z501,Z4118,(R (R Z7228 u24 24) u88 88),Z501⟩,⟨Z1336,(R (R Z5032 u103 103) u120 120),Z1336,Z1336⟩,⟨Z2179,Z5509,Z2179,Z2179⟩,⟨Z2997,Z6222,Z2997,Z2997⟩⟩,⟨⟨Z594,(R Z4336 u102 102),Z7490,Z594⟩,⟨Z1451,(R Z5144 u120 120),Z1451,Z1451⟩,⟨(R u109 Z2317 109),(R (R Z5613 u100 100) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3312 u120 120) u124 124),Z6528,(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,Z6799,(R u65 Z64 65)⟩,⟨Z960,(R Z4615 u102 102),Z7691,Z960⟩,⟨Z1606,(R Z5294 u120 120),Z1606,Z1606⟩,⟨(R u113 Z2557 113),(R (R Z5775 u100 100) u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z281,Z3852,Z6999,Z281⟩,⟨(R Z1142 u88 88),Z4939,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,(R (R Z5428 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2787,(R (R Z5982 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z522,(R Z4155 u102 102),Z7250,Z522⟩,⟨Z1360,Z5057,Z1360,Z1360⟩,⟨Z2210,(R Z5533 u102 102),Z2210,Z2210⟩,⟨(R Z3048 u124 124),Z6366,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4391 u103 103),Z7533,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1475 29),(R Z5170 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2339 45),(R (R Z5650 u60 60) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3355,Z6568,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3671,(R (R Z6828 u24 24) u88 88),(R u1 Z101 1)⟩,⟨Z992,(R (R Z4682 u60 60) u124 124),Z7739,Z992⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5325,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z5803 u102 102) u120 120),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3882,(R (R Z7109 u24 24) u88 88),(R u72 Z380 72)⟩,⟨Z1192,(R Z4971 u103 103),Z1192,Z1192⟩,⟨(R u109 Z2110 109),(R Z5460 u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,Z6040,Z2841,Z2841⟩⟩,⟨⟨Z554,Z4212,(R (R Z7320 u24 24) u88 88),Z554⟩,⟨Z1395,Z5082,Z1395,Z1395⟩,⟨Z2231,(R Z5552 u102 102),Z2231,Z2231⟩,⟨Z3183,Z6444,Z3183,Z3183⟩⟩,⟨⟨Z722,(R (R Z4459 u60 60) u124 124),Z7626,Z722⟩,⟨(R u93 Z1496 93),(R Z5204 u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),(R Z5689 u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3460,Z6652,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z161,Z3716,Z6852,Z161⟩,⟨Z1029,(R (R Z4726 u60 60) u124 124),Z7765,Z1029⟩,⟨(R Z1763 u102 102),(R Z5369 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2654 u60 60),(R Z5827 u103 103),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z471,Z4078,Z7158,Z471⟩,⟨Z1304,(R Z5003 u102 102),Z1304,Z1304⟩,⟨Z2158,(R (R (R Z5485 u60 60) u103 103) u124 124),Z2158,Z2158⟩,⟨(R u113 Z2939 113),Z6148,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z570 16),Z4258,Z7359,(R u16 Z570 16)⟩,⟨Z1416,Z5113,Z1416,Z1416⟩,⟨(R u112 Z2269 112),(R (R Z5574 u60 60) u124 124),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3242,(R (R Z6480 u24 24) u88 88),Z3242,Z3242⟩⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),(R Z4514 u100 100),(R (R Z7649 u24 24) u88 88),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨(R u93 Z1528 93),Z5233,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),(R Z5718 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3501,Z6712,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37426 ok37426)
