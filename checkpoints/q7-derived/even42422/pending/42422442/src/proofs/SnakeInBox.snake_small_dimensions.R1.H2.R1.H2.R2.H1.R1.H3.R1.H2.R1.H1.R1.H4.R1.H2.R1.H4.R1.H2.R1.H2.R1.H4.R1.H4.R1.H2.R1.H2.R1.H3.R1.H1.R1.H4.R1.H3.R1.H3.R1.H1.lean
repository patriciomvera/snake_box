import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s38285 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 140754334023716) (lf 57349)) (node (lf 8929043885775664726162) (lf 1144030862041055299) (lf 17180524558) (lf 8929043885775664726162)) (node (lf 135804250415255) (lf 7379508369780556333096) (lf 135804250415255) (lf 135804250415255)) (node (lf 1990771) (lf 9150593965840568942644) (lf 1990771) (lf 1990771))) (node (node (lf 25840603750411) (lf 1134992876326379548) (lf 138005085618292) (lf 25840603750411)) (node (lf 1548467) (lf 9371720694350722990108) (lf 9076861016248450646038) (lf 1548467)) (node (lf 17114587351) (lf 9371954888128416448552) (lf 17114587351) (lf 17114587351)) (node (lf 140204310323383) (lf 15033172032) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1279055281468424212) (lf 1008913530458210348) (lf 118758261948424) (lf 1279055281468424212)) (node (lf 97926090784102505085681668) (lf 9372062967922403770396) (lf 8560181070686570725444) (lf 97926090784102505085681668)) (node (lf 7047274567) (lf 7896161321232462676012) (lf 7047274567) (lf 7047274567)) (node (lf 141304359002353) (lf 138552693194836) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 7046766631) (lf 138546787147840) (lf 1071946878649925644) (lf 7046766631)) (node (lf 59928820162629) (lf 954849988058808350) (lf 9076897092324469669996) (lf 59928820162629)) (node (lf 68727060930605) (lf 136351119769646) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359023) (lf 137998641561612) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597575) (lf 3252619) (lf 107762542051396) (lf 1597575)) (node (lf 1098977826827436180) (lf 1144037459110920259) (lf 1153003977911222292) (lf 1098977826827436180)) (node (lf 136903762026697) (lf 8855256902879259574312) (lf 136903762026697) (lf 136903762026697)) (node (lf 139104933028083) (lf 1135007169977516086) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5704491029) (lf 918821190502998046) (lf 1130537662727225452) (lf 5704491029)) (node (lf 4362575925) (lf 98966515908636) (lf 8560181053094384680996) (lf 4362575925)) (node (lf 1153045214564942040) (lf 9297942734051098345516) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 136905775554777) (lf 1080987063388209216) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 319523) (lf 918833285130903604) (lf 1044942872669356040) (lf 319523)) (node (lf 1630279) (lf 6420241643651337650206) (lf 9003074065242245660740) (lf 1630279)) (node (lf 16577781927) (lf 9298276000423524368428) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 9298122900026426048596) (lf 3187075) (lf 3187075))) (node (node (lf 11745452171) (lf 13690830883) (lf 140750776483852) (lf 11745452171)) (node (lf 62127843418185) (lf 9298077834343338311710) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127590605) (lf 9298276001523035996206) (lf 139104127590605) (lf 139104127590605)) (node (lf 3227973) (lf 16844980238) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 3473791) (lf 140754334285892) (lf 4630814725)) (node (lf 1107989974220161174) (lf 6715326497336932417564) (lf 891794095449096212) (lf 1107989974220161174)) (node (lf 1810587) (lf 7896107275837910876200) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513076) (lf 123157516910646) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1237015) (lf 1135014319085289502) (lf 14495612936) (lf 1237015)) (node (lf 1135011022027194524) (lf 10469507100) (lf 8781695104366632828964) (lf 1135011022027194524)) (node (lf 1990891) (lf 7822239236948668891180) (lf 1990891) (lf 1990891)) (node (lf 2072827) (lf 136352864600136) (lf 2072827) (lf 2072827))) (node (node (lf 125905692598437) (lf 12215148598) (lf 127557845188616) (lf 125905692598437)) (node (lf 44535120453701) (lf 7527055295275178770462) (lf 1153052359779008582) (lf 44535120453701)) (node (lf 108807751456828358694338600) (lf 100067235512366) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326217) (lf 9372026976508780085344) (lf 3326217) (lf 3326217))) (node (node (lf 15906218149) (lf 14227767363) (lf 118757322309646) (lf 15906218149)) (node (lf 16309182611) (lf 9371954882630858309662) (lf 16309182611) (lf 16309182611)) (node (lf 132507192090799) (lf 1080962874132135988) (lf 132507192090799) (lf 132507192090799)) (node (lf 3244369) (lf 1044920335634071572) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208417415) (lf 900827138327379996) (lf 16846094416) (lf 11208417415)) (node (lf 991285) (lf 7895963154052764991516) (lf 7305658333195195957270) (lf 991285)) (node (lf 16980353237) (lf 131952670539816) (lf 16980353237) (lf 16980353237)) (node (lf 69826975031351) (lf 13422362688) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386419851410) (lf 1116999921246863400) (lf 891794094777597960) (lf 963870386419851410)) (node (lf 17114325167) (lf 9371864809538799108124) (lf 1098969576328790054) (lf 17114325167)) (node (lf 7852564517) (lf 109962706092076) (lf 7852564517) (lf 7852564517)) (node (lf 2089087) (lf 9371900864724097204300) (lf 2089087) (lf 2089087))) (node (node (lf 100616656707719) (lf 112163272884288) (lf 108856348885004) (lf 100616656707719)) (node (lf 128107668906181) (lf 9150395795362336374814) (lf 1108013066178445416) (lf 128107668906181)) (node (lf 9150634525732254580904) (lf 1135002771931004974) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408159) (lf 10402529288) (lf 3408159) (lf 3408159))) (node (node (lf 1433769) (lf 16913031292) (lf 118758396182542) (lf 1433769)) (node (lf 134704470204565) (lf 9150359772062875484200) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695761) (lf 9150503893848021368884) (lf 62129722695761) (lf 62129722695761)) (node (lf 3539291) (lf 1130533258909286422) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548871) (lf 3162479) (lf 138003206160422) (lf 548871)) (node (lf 7852171285) (lf 1080981569252753494) (lf 17181638670) (lf 7852171285)) (node (lf 9076798002144061571222) (lf 8264952085320225423400) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880275) (lf 9372026952319524274228) (lf 16577880275) (lf 16577880275))) (node (node (lf 1215997189164187654) (lf 1144021518205829148) (lf 17181925592) (lf 1215997189164187654)) (node (lf 1564851) (lf 7527055294175667142684) (lf 747687703466000420) (lf 1564851)) (node (lf 1843297) (lf 9298275998224501112872) (lf 1843297) (lf 1843297)) (node (lf 9372063017957968363702) (lf 17046683712) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1302559) (lf 1144008874291871788) (lf 140748494503944) (lf 1302559)) (node (lf 117111747322053) (lf 6641584558137745408030) (lf 118760409792580) (lf 117111747322053)) (node (lf 7449927719) (lf 9371900847131911159852) (lf 7449927719) (lf 7449927719)) (node (lf 141304358904033) (lf 138552827412566) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 57727112224777) (lf 139651063988288) (lf 91264834125836) (lf 57727112224777)) (node (lf 12249124497688531386436) (lf 1116979577060065310) (lf 1153056760509939822) (lf 12249124497688531386436)) (node (lf 68726792233005) (lf 8855392014166615818286) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359035) (lf 138001997414412) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3187075) (lf 118760410144836) (lf 1597587)) (node (lf 3691307031) (lf 1144046257687216240) (lf 972867689397911572) (lf 3691307031)) (node (lf 1117012018962530504) (lf 918826688061112360) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 139104664576181) (lf 9150485880549023481910) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108525670547) (lf 13087522846) (lf 1130537662861443182) (lf 117108525670547)) (node (lf 4094074925) (lf 9371756723147742019612) (lf 118758262308900) (lf 4094074925)) (node (lf 876611) (lf 7379508371979579588652) (lf 876611) (lf 876611)) (node (lf 141303956283625) (lf 1117024657037197376) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1368227) (lf 13087703092) (lf 108857020432392) (lf 1368227)) (node (lf 12027736542807803314182) (lf 7527046288075924013086) (lf 1044943972181082182) (lf 12027736542807803314182)) (node (lf 62129454243881) (lf 810743594733699118) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293443) (lf 9298239993616737894484) (lf 3293443) (lf 3293443))) (node (node (lf 1417261) (lf 954875276826345539) (lf 130856380121100) (lf 1417261)) (node (lf 1513262256791060552) (lf 123155906297886) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9298240007368016167116) (lf 7379517383576880857140) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3211591) (lf 138004682096654) (lf 3211591) (lf 3211591)))) (node (node (node (lf 107763146588293) (lf 878288799225069596) (lf 118760544624710) (lf 107763146588293)) (node (lf 4362526773) (lf 7822131141761518780444) (lf 1062930883168305172) (lf 4362526773)) (node (lf 1826971) (lf 9298059825442386935848) (lf 1826971) (lf 1826971)) (node (lf 9298276040562678857908) (lf 139650191573046) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 5838921751) (lf 878296496611885096) (lf 90162369511432) (lf 5838921751)) (node (lf 4362592287) (lf 1080949679992602652) (lf 1153052357497307172) (lf 4362592287)) (node (lf 1990819) (lf 9297978762848117375020) (lf 1990819) (lf 1990819)) (node (lf 2072701) (lf 9298239987019668127816) (lf 2072701) (lf 2072701))) (node (node (lf 125906229502117) (lf 963870386754863158) (lf 135254426697736) (lf 125906229502117)) (node (lf 44535120453641) (lf 8264925058224903012382) (lf 17181638736) (lf 44535120453641)) (node (lf 132506789404873) (lf 8855256906177794457646) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162383) (lf 10401972232) (lf 3162383) (lf 3162383))) (node (node (lf 1433647) (lf 14362894422) (lf 882795691481792526) (lf 1433647)) (node (lf 64327135043605) (lf 9298275992726942973982) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773485231) (lf 7527172400960118521908) (lf 140203773485231) (lf 140203773485231)) (node (lf 3424597) (lf 1130534358286712852) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2751537157) (lf 10469531676) (lf 129752774836304) (lf 2751537157)) (node (lf 991273) (lf 9371702679952213475356) (lf 972886381230080022) (lf 991273)) (node (lf 16980353181) (lf 7896161319033439420456) (lf 16980353181) (lf 16980353181)) (node (lf 136905775538391) (lf 1117002666804314176) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 188437) (lf 94568939257900) (lf 1062930883167813640) (lf 188437)) (node (lf 565315) (lf 136349911810076) (lf 1108004266729979942) (lf 565315)) (node (lf 15638241477) (lf 7896125292435443646508) (lf 15638241477) (lf 15638241477)) (node (lf 14093884496544365527102) (lf 9371909871923351961676) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005338427527) (lf 1597504) (lf 675621309442588684) (lf 127005338427527)) (node (lf 127557845983430) (lf 7379517371482252951582) (lf 140753327816812) (lf 127557845983430)) (node (lf 7449976939) (lf 9298059828740921819182) (lf 7449976939) (lf 7449976939)) (node (lf 3178789) (lf 127553751547912) (lf 3178789) (lf 3178789))) (node (node (lf 16174653609) (lf 963886874261880899) (lf 1107976775717404686) (lf 16174653609)) (node (lf 9002984002601856041108) (lf 6715398561528040243240) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657386792527921232) (lf 117659824472116) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3440993) (lf 140754333909014) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1130533259983028262) (lf 1106053)) (node (lf 134702322573461) (lf 1117010368419266646) (lf 1108016358136594446) (lf 134702322573461)) (node (lf 123709622509781) (lf 9371756729744811786280) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007157) (lf 900819985864589366) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 810734798842003486) (lf 1130534363923857512) (lf 14161191059)) (node (lf 1466539) (lf 8855220867485170778140) (lf 8781397866791225835556) (lf 1466539)) (node (lf 193520556818512) (lf 6715398563727063498796) (lf 193520556818512) (lf 193520556818512)) (node (lf 9372058511608756486326) (lf 1117009263874179136) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14966579351) (lf 11678277678) (lf 1044926379994693640) (lf 14966579351)) (node (lf 125908377247941) (lf 7527028273677414498334) (lf 1098986069003206724) (lf 125908377247941)) (node (lf 16040927463) (lf 9298122878036193493036) (lf 16040927463) (lf 16040927463)) (node (lf 141303956250849) (lf 138553498501216) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 15637749927) (lf 963880284506996808) (lf 118760409694220) (lf 15637749927)) (node (lf 130306960629957) (lf 7896107270340352737310) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 8265105211006091182126) (lf 139104127639757) (lf 139104127639757)) (node (lf 3375425) (lf 138004279394316) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1062957274601717828) (lf 1409359877)) (node (lf 65424633159703) (lf 1144050655733727352) (lf 7231871355800711905300) (lf 65424633159703)) (node (lf 778315) (lf 1008898681950699560) (lf 778315) (lf 778315)) (node (lf 139104933028021) (lf 7896125297933001785398) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117110136348821) (lf 963877533244899358) (lf 140754334679156) (lf 117110136348821)) (node (lf 8389107757) (lf 100066027552796) (lf 1098968476817162276) (lf 8389107757)) (node (lf 1925349) (lf 7896017206044386557996) (lf 1925349) (lf 1925349)) (node (lf 9445854497302812360920) (lf 1144050653250650176) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 29140078370853) (lf 1080962874132037667) (lf 1098987168514752520) (lf 29140078370853)) (node (lf 127007083520135) (lf 8264916051025648255006) (lf 1062968272603676742) (lf 127007083520135)) (node (lf 57731139051561) (lf 7896017207143898185774) (lf 57731139051561) (lf 57731139051561)) (node (lf 3449251) (lf 9371954913417183887446) (lf 3449251) (lf 3449251))) (node (node (lf 11068532865973856059428) (lf 1008918479804039244) (lf 1071986461069115404) (lf 11068532865973856059428)) (node (lf 1728595) (lf 139648580960286) (lf 1728595) (lf 1728595)) (node (lf 9298226494919463764140) (lf 8855256909476329340980) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3375433) (lf 1130493676355878932) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2617319431) (lf 783712101566103580) (lf 1062958374113345606) (lf 2617319431)) (node (lf 8120705079) (lf 9371657643955939688476) (lf 140751985082388) (lf 8120705079)) (node (lf 2056395) (lf 7896125290236420390952) (lf 2056395) (lf 2056395)) (node (lf 69827109511255) (lf 8855401025763917086774) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118208171532435) (lf 918841537642201128) (lf 5368823816) (lf 118208171532435)) (node (lf 8523341879) (lf 109961632350236) (lf 9002893904764476096550) (lf 8523341879)) (node (lf 7315726437) (lf 11543248940) (lf 7315726437) (lf 7315726437)) (node (lf 1711436586065690684) (lf 131955086458956) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 8412526037914533249156) (lf 1116999922186387510) (lf 1099005860212703240) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 9371729702649489375262) (lf 140753058463824) (lf 57729259970569)) (node (lf 136904835899593) (lf 900815587818078254) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424537) (lf 137998775795720) (lf 3424537) (lf 3424537))) (node (node (lf 11745452199) (lf 16107462768) (lf 1044925280483049486) (lf 11745452199)) (node (lf 1531287650685190164) (lf 6641602578033813061672) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1080995317913796782) (lf 8265042163909842763828) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3408215) (lf 140754333892628) (lf 3408215) (lf 3408215)))) (node (node (node (lf 111062084173963) (lf 963856087936163868) (lf 138005219033168) (lf 111062084173963)) (node (lf 1007677) (lf 774704902110019612) (lf 1071939182068891670) (lf 1007677)) (node (lf 8523620447) (lf 9371900844932887904296) (lf 8523620447) (lf 8523620447)) (node (lf 140204444672183) (lf 963882476215304256) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 237595) (lf 918841537910636588) (lf 82468740972552) (lf 237595)) (node (lf 1614019) (lf 8855401011470265925660) (lf 1153049059096592422) (lf 1614019)) (node (lf 15906676901) (lf 9371864818334892130348) (lf 15906676901) (lf 15906676901)) (node (lf 141304358887647) (lf 9372026965513663807564) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8486285992611741450374) (lf 117653516058659) (lf 81369229328396) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 7896026205547059920926) (lf 140753998905462) (lf 13758980235)) (node (lf 16040943819) (lf 8855355985369596788782) (lf 16040943819) (lf 16040943819)) (node (lf 3326245) (lf 130852286480392) (lf 3326245) (lf 3326245))) (node (node (lf 1466419) (lf 1080980466318344259) (lf 1071964470836232206) (lf 1466419)) (node (lf 65426780905495) (lf 95668786282536) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419363561) (lf 138550545711156) (lf 141303419363561) (lf 141303419363561)) (node (lf 3539297) (lf 137999715794980) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597573) (lf 3309941) (lf 140754334040102) (lf 1597573)) (node (lf 134702322458773) (lf 1144031961552699459) (lf 675621313334919188) (lf 134702322458773)) (node (lf 136904298930391) (lf 100066832859176) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528305913909) (lf 963870381587300406) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1220629) (lf 86865915412510) (lf 140754334580840) (lf 1220629)) (node (lf 2056363) (lf 6715425576528734748700) (lf 8560172045895129923620) (lf 2056363)) (node (lf 141302345474265) (lf 7822203208151649861676) (lf 141302345474265) (lf 141302345474265)) (node (lf 8121147497) (lf 1080981565829988416) (lf 8121147497) (lf 8121147497))) (node (node (lf 1843359) (lf 1144021519413788718) (lf 140748628738056) (lf 1843359)) (node (lf 7822338331541218279556) (lf 8855193846986918133790) (lf 1071975471724216388) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 9298167914032467279916) (lf 16577847527) (lf 16577847527)) (node (lf 1157564759124345056) (lf 138555109113976) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 3154485291) (lf 1135017065582231619) (lf 118760543928332) (lf 3154485291)) (node (lf 129757137707210) (lf 7896125284738862252062) (lf 129757137707210) (lf 129757137707210)) (node (lf 132507057823949) (lf 9371909855430677545006) (lf 132507057823949) (lf 132507057823949)) (node (lf 3522881) (lf 138005084798988) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 1130538759554515012) (lf 2483134469)) (node (lf 135802505322647) (lf 6198817663272125448220) (lf 7305793440084505690132) (lf 135802505322647)) (node (lf 1827037) (lf 1144006672785080360) (lf 1827037) (lf 1827037)) (node (lf 139104664461525) (lf 9298077847537477845046) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954862087519248530) (lf 1080971123556745246) (lf 90162369495048) (lf 954862087519248530)) (node (lf 16980091061) (lf 9297978754052024352796) (lf 1071975469576732708) (lf 16980091061)) (node (lf 1925351) (lf 9371756731943835041836) (lf 1925351) (lf 1925351)) (node (lf 1153058410315186392) (lf 116561655005256) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 88255274378863047984037892) (lf 1144013272338382900) (lf 129749620490248) (lf 88255274378863047984037892)) (node (lf 1035937878814244998) (lf 9371720695450234617886) (lf 9003056051943247773766) (lf 1035937878814244998)) (node (lf 66527500509225) (lf 9371756733043346669614) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178761) (lf 9298276023513268551766) (lf 3178761) (lf 3178761))) (node (node (lf 11611234469) (lf 1135019269370642508) (lf 738671705165299726) (lf 11611234469)) (node (lf 16309199059) (lf 9298122870339612098590) (lf 16309199059) (lf 16309199059)) (node (lf 69826438324271) (lf 918833285130879028) (lf 69826438324271) (lf 69826438324271)) (node (lf 3457357) (lf 1130512368053829652) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764852231) (lf 89620667170844) (lf 1130538759688732742) (lf 4764852231)) (node (lf 4362510377) (lf 756690503600504860) (lf 1153055654958497812) (lf 4362510377)) (node (lf 15101305037) (lf 9371864816135868874792) (lf 15101305037) (lf 15101305037)) (node (lf 69826975260759) (lf 9371954895824997842998) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118209782210711) (lf 954870334661230632) (lf 130849265795080) (lf 118209782210711)) (node (lf 12819292335) (lf 8265060165114212745244) (lf 9002902911963730853926) (lf 12819292335)) (node (lf 7852630117) (lf 1080958476085624876) (lf 7852630117) (lf 7852630117)) (node (lf 9445872513900345131196) (lf 8265096220299510841420) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88859811084653856798556166) (lf 109962102112320) (lf 140753461166088) (lf 88859811084653856798556166)) (node (lf 12101532530700077006856) (lf 7527082316872943042590) (lf 140753461166160) (lf 12101532530700077006856)) (node (lf 136904835670185) (lf 963865983540789294) (lf 136904835670185) (lf 136904835670185)) (node (lf 3473693) (lf 137999849668616) (lf 3473693) (lf 3473693))) (node (node (lf 131403384971431) (lf 16643981379) (lf 140748494503950) (lf 131403384971431)) (node (lf 134704738771141) (lf 94569274638376) (lf 134704738771141) (lf 134704738771141)) (node (lf 1974385) (lf 112162266251316) (lf 1974385) (lf 1974385)) (node (lf 3359067) (lf 137998776270870) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9887797112474035109892) (lf 1080971123422527516) (lf 138004280311912) (lf 9887797112474035109892)) (node (lf 1007679) (lf 8264916049926136627228) (lf 1062968269382451222) (lf 1007679)) (node (lf 8523603999) (lf 9298122875837170237480) (lf 8523603999) (lf 8523603999)) (node (lf 140204310421719) (lf 1135019264605519936) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1269907) (lf 954870334929666092) (lf 140747554865160) (lf 1269907)) (node (lf 1613893) (lf 9371954881531346681884) (lf 1153052357631524902) (lf 1613893)) (node (lf 9003074085041038983332) (lf 131952938975276) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9445881521099733975230) (lf 117661971955796) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2751782949) (lf 131948912074816) (lf 891802890870751244) (lf 2751782949)) (node (lf 44535388921869) (lf 9371765731446508404766) (lf 1153055660595642472) (lf 44535388921869)) (node (lf 68727060930667) (lf 116559910174766) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309863) (lf 17181138952) (lf 3309863) (lf 3309863))) (node (node (lf 16308936883) (lf 1117009268907638868) (lf 140750776483854) (lf 16308936883)) (node (lf 119311441748119) (lf 9150368779262130241576) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175177961) (lf 8855401024664405458996) (lf 16175177961) (lf 16175177961)) (node (lf 3309923) (lf 1130531060825522212) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 90117) (lf 3342697) (lf 1130511269750145062) (lf 90117)) (node (lf 1482805) (lf 1144030866671910996) (lf 127557845188622) (lf 1482805)) (node (lf 135804116066455) (lf 7527082322370501181480) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913395) (lf 9371954894725486215220) (lf 7986913395) (lf 7986913395))) (node (node (lf 25840603750407) (lf 1135014318951071772) (lf 138005219836022) (lf 25840603750407)) (node (lf 1548459) (lf 6641611578635998052380) (lf 1153051257046138902) (lf 1548459)) (node (lf 14967038111) (lf 9150666016837537234984) (lf 14967038111) (lf 14967038111)) (node (lf 140204310192311) (lf 16107044928) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1279055281468424204) (lf 1080971124496269356) (lf 1044925280483049480) (lf 1279055281468424204)) (node (lf 97926681079912863791333380) (lf 9372080982320913285148) (lf 8781541999571487998020) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 8855392013067104190508) (lf 7047274535) (lf 7047274535)) (node (lf 141304359002337) (lf 139652204838996) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 57727112241161) (lf 138551552344128) (lf 140748494503948) (lf 57727112241161)) (node (lf 44535388872717) (lf 963857187447767070) (lf 1153055660864077932) (lf 44535388872717)) (node (lf 62129722466349) (lf 138550143057966) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457327) (lf 90170355646476) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3309943) (lf 107760394567748) (lf 1204363)) (node (lf 9002857884217955877012) (lf 1117024657037197379) (lf 7231862348601457147924) (lf 9002857884217955877012)) (node (lf 136904298930377) (lf 9150404808059149271080) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641320661) (lf 1144014369366474806) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5704687637) (lf 918841536971112478) (lf 1108015261108060268) (lf 5704687637)) (node (lf 4362575917) (lf 8855247889082935050268) (lf 8781541981979301953572) (lf 4362575917)) (node (lf 843877) (lf 9371729710346070769708) (lf 843877) (lf 843877)) (node (lf 141303956300009) (lf 1117015860944044096) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 352291) (lf 918841538447507508) (lf 1062957271447273480) (lf 352291)) (node (lf 56630687899719) (lf 6641602572536254922782) (lf 9076861041537218084932) (lf 56630687899719)) (node (lf 15503777959) (lf 9372062976718496792620) (lf 15503777959) (lf 15503777959)) (node (lf 3195139) (lf 8855446078252865290324) (lf 3195139) (lf 3195139))) (node (node (lf 15772016811) (lf 13691543628) (lf 14496169996) (lf 15772016811)) (node (lf 62128917192781) (lf 9371864810638310735902) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590573) (lf 9372062977818008420398) (lf 139104127590573) (lf 139104127590573)) (node (lf 3293509) (lf 16846094350) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 108862053679174) (lf 11074183301)) (node (lf 1107986125593821334) (lf 711654507326717980) (lf 8707754996888236507156) (lf 1107986125593821334)) (node (lf 1827027) (lf 8265042157312772997160) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618382004) (lf 131953610063926) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 2080563219) (lf 1144003926154002462) (lf 127550328242184) (lf 2080563219)) (node (lf 1564735) (lf 954848888547180572) (lf 1153049058962374692) (lf 1564735)) (node (lf 1925315) (lf 7896026213243641315372) (lf 1925315) (lf 1925315)) (node (lf 2089211) (lf 138551887888456) (lf 2089211) (lf 2089211))) (node (node (lf 99517145063557) (lf 12214362166) (lf 129756868476936) (lf 99517145063557)) (node (lf 57729259987013) (lf 95668115193886) (lf 127557845188688) (lf 57729259987013)) (node (lf 108807751488355205487591464) (lf 7822239238048180518958) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3178765) (lf 9298276029010826690656) (lf 3178765) (lf 3178765))) (node (node (lf 15906349229) (lf 14228676692) (lf 1071939182068416526) (lf 15906349229)) (node (lf 8929188018558074372242) (lf 9150666011339979096094) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140203907735783) (lf 1116991671687970868) (lf 140203907735783) (lf 140203907735783)) (node (lf 3293521) (lf 1130531059751780372) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13355901063) (lf 918820090991370268) (lf 127553751547984) (lf 13355901063)) (node (lf 532521) (lf 8855193845887406506012) (lf 972885281718435862) (lf 532521)) (node (lf 14832803997) (lf 136350717116456) (lf 14832803997) (lf 14832803997)) (node (lf 113039213253971786519593046) (lf 954873077803057216) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 963870385950048390) (lf 1135014319756378152) (lf 81369229328392) (lf 963870385950048390)) (node (lf 17114325151) (lf 117658213859356) (lf 1044953871946678310) (lf 17114325151)) (node (lf 6778560549) (lf 9298059827641410191404) (lf 6778560549) (lf 6778560549)) (node (lf 14093884496544902529118) (lf 8855401037858544992332) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127005875314855) (lf 524323) (lf 5368823820) (lf 127005875314855)) (node (lf 1044953874296258756) (lf 9297969747952281223198) (lf 140753059381352) (lf 1044953874296258756)) (node (lf 9150666052579047833768) (lf 1144009971319963694) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3440927) (lf 16844980232) (lf 3440927) (lf 3440927))) (node (node (lf 16174669993) (lf 17046986878) (lf 1044926379994693646) (lf 16174669993)) (node (lf 9003002018649834406084) (lf 9297933724652820332584) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1657386792662171752) (lf 9298077846437966217268) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3318163) (lf 1130534358420930582) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 1044926383417786406) (lf 548875)) (node (lf 64324987297813) (lf 1080981565829988419) (lf 1071984262045827086) (lf 64324987297813)) (node (lf 9076770979996205891734) (lf 8855247895680004816936) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880243) (lf 9298276004821570879540) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 878296495940796446) (lf 1062977065811017832) (lf 1543675923)) (node (lf 1564843) (lf 95667980976156) (lf 972868789983297572) (lf 1564843)) (node (lf 193520556818512) (lf 9372062974519473537064) (lf 193520556818512) (lf 193520556818512)) (node (lf 9372063017957968232630) (lf 963886874261880896) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10551960965571011592206) (lf 1144008871808360492) (lf 891803990382395400) (lf 10551960965571011592206)) (node (lf 125907840344261) (lf 6715371534432717832222) (lf 1044942872669454404) (lf 125907840344261)) (node (lf 7986798663) (lf 8265105209906579554348) (lf 7986798663) (lf 7986798663)) (node (lf 141304224751857) (lf 139652339056726) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 7046766601) (lf 918844288233209928) (lf 118758396182540) (lf 7046766601)) (node (lf 12249124497688531386380) (lf 1134993975837982750) (lf 1153056760912593012) (lf 12249124497688531386380)) (node (lf 110016382146554406048989228) (lf 9150539919346505515054) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3391803) (lf 16844980236) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 138003206406212) (lf 7158066364012550996100)) (node (lf 7986405415) (lf 1144046255204073539) (lf 8707601874500905631764) (lf 7986405415)) (node (lf 1117015867454570696) (lf 11274813480) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 134706483601589) (lf 9371846809433940754486) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283283) (lf 954849988058832926) (lf 1130538762373087342) (lf 117110136283283)) (node (lf 4094074909) (lf 819740898383806492) (lf 1044925280483409956) (lf 4094074909)) (node (lf 942147) (lf 7527082324569524437036) (lf 942147) (lf 942147)) (node (lf 141303956283609) (lf 1135039055815114816) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1400995) (lf 954862087988478004) (lf 118760543928328) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 94568603549726) (lf 1071965570347958342) (lf 98531217821732469624815622)) (node (lf 62129454227529) (lf 7527082325669036064814) (lf 62129454227529) (lf 62129454227529)) (node (lf 3318163) (lf 9372026969911710318676) (lf 3318163) (lf 3318163))) (node (node (lf 24741897609229) (lf 954875284275494988) (lf 17181638668) (lf 24741897609229)) (node (lf 1513271052884082760) (lf 131951999451166) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9298240007368016167084) (lf 7527091336166825705524) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3227975) (lf 17181925390) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 756690503801831452) (lf 138003206422598) (lf 1105927)) (node (lf 450613) (lf 8264852999531353325596) (lf 140747421122580) (lf 450613)) (node (lf 1728715) (lf 9371846801737359360040) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 8855392018564662329398) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 900812295390167080) (lf 91262015356936) (lf 47832447049751)) (node (lf 8523358271) (lf 1116978477548437532) (lf 7305793449980110340134) (lf 8523358271)) (node (lf 1597603) (lf 9371765739143089799212) (lf 1597603) (lf 1597603)) (node (lf 1711436586065756268) (lf 116561923440716) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 125906229436549) (lf 963870381587324982) (lf 17181638664) (lf 125906229436549)) (node (lf 57729259986953) (lf 8855220868584682405918) (lf 1062977062656868432) (lf 57729259986953)) (node (lf 136904835915977) (lf 9150404811357684154414) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211535) (lf 16844423176) (lf 3211535) (lf 3211535))) (node (node (lf 61026049810447) (lf 15033720928) (lf 891802890870751246) (lf 61026049810447)) (node (lf 1531287650685304900) (lf 9372062969021915398174) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 140203773452463) (lf 109963242962996) (lf 140203773452463) (lf 140203773452463)) (node (lf 3473749) (lf 1130537656821645332) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4899282953) (lf 13087506460) (lf 138004547862608) (lf 4899282953)) (node (lf 516157) (lf 6420241642551826022428) (lf 8560181045397803286550) (lf 516157)) (node (lf 9298167940976408625308) (lf 8855392010868080934952) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 136905775538359) (lf 1135017065582231616) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 188425) (lf 107213926957100) (lf 140747420631048) (lf 188425)) (node (lf 581699) (lf 138548935098396) (lf 140751985229862) (lf 581699)) (node (lf 15638241445) (lf 8265060173910305767468) (lf 15638241445) (lf 15638241445)) (node (lf 115457101795695841518534718) (lf 8855446073854818779212) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127005875298439) (lf 116559171977280) (lf 738671705165299724) (lf 127005875298439)) (node (lf 127557845983428) (lf 7527091324072197799966) (lf 1108016364713328750) (lf 127557845983428)) (node (lf 16040960235) (lf 112161863598126) (lf 16040960235) (lf 16040960235)) (node (lf 3195173) (lf 138004279394312) (lf 3195173) (lf 3195173))) (node (node (lf 1974445) (lf 963886881576763476) (lf 891820483057057806) (lf 1974445)) (node (lf 9003002017000365523092) (lf 783718698434543656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107241) (lf 123157382692916) (lf 132507192107241) (lf 132507192107241)) (node (lf 3473761) (lf 747687708499165220) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3178869) (lf 1130534359494672422) (lf 1138821)) (node (lf 103915996881045) (lf 1135024764781297750) (lf 6051207677487115059220) (lf 103915996881045)) (node (lf 119311441764553) (lf 819747495453573160) (lf 119311441764553) (lf 119311441764553)) (node (lf 68727329415253) (lf 918834384642506806) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013723795) (lf 819744752982736926) (lf 1130537662458789992) (lf 12013723795)) (node (lf 1466523) (lf 9150368772665060474908) (lf 1153012775078117412) (lf 1466523)) (node (lf 23623114832) (lf 783720897457799212) (lf 23623114832) (lf 23623114832)) (node (lf 2039929) (lf 1135023662652096576) (lf 2039929) (lf 2039929))) (node (node (lf 999903581552459926) (lf 13087653934) (lf 1062940778772611080) (lf 999903581552459926)) (node (lf 117111747289221) (lf 92369580261406) (lf 140750642348100) (lf 117111747289221)) (node (lf 16577798375) (lf 9371909854331165917228) (lf 16577798375) (lf 16577798375)) (node (lf 9482770506747171700960) (lf 139653010145376) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 15637749925) (lf 1080973869248479299) (lf 1044942872669356044) (lf 15637749925)) (node (lf 1062970472097464516) (lf 8855337962174994251806) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127639725) (lf 8855401021365870575662) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408193) (lf 129752774836236) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 1130533261996294212) (lf 2483101701)) (node (lf 100617327796375) (lf 1144050653250650179) (lf 972868788909555732) (lf 100617327796375)) (node (lf 778267) (lf 1080956277062369320) (lf 778267) (lf 778267)) (node (lf 136905641205973) (lf 8265060179407863906358) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117110136283269) (lf 1008893184392585246) (lf 140754334695542) (lf 117110136283269)) (node (lf 8389107741) (lf 7896026204447548293148) (lf 1107975676206120996) (lf 8389107741)) (node (lf 1990885) (lf 8855247897879028072492) (lf 1990885) (lf 1990885)) (node (lf 1153058410315284712) (lf 1144052852273938496) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 24741763391493) (lf 1080962874132160564) (lf 140750776483848) (lf 24741763391493)) (node (lf 127008023044231) (lf 8855211861385427648542) (lf 1071975471858434118) (lf 127008023044231)) (node (lf 66528037642313) (lf 8855247898978539700270) (lf 66528037642313) (lf 66528037642313)) (node (lf 3482023) (lf 9150666042126304673878) (lf 3482023) (lf 3482023))) (node (node (lf 11068532857727317475340) (lf 1080976073842098252) (lf 1108015258624950284) (lf 11068532857727317475340)) (node (lf 5839167571) (lf 8855392005370522796062) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007367613317292) (lf 9150404814656219037748) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3457353) (lf 1130494775867523092) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4764803079) (lf 810737553593761820) (lf 1130533262130511942) (lf 4764803079)) (node (lf 450601) (lf 6420223628153316507676) (lf 8707908119275567382548) (lf 450601)) (node (lf 1663131) (lf 8855355982071061905448) (lf 1663131) (lf 1663131)) (node (lf 69827109511223) (lf 9298122883533751631926) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118209782145171) (lf 11274616867) (lf 14495629320) (lf 118209782145171)) (node (lf 4228243487) (lf 112160655638556) (lf 891803991053746214) (lf 4228243487)) (node (lf 7852597349) (lf 954857684640202796) (lf 7852597349) (lf 7852597349)) (node (lf 141304224719085) (lf 136353133035596) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412526040113556504708) (lf 1135007172595253302) (lf 140753058463752) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 6715425577628246376478) (lf 1071986461069115472) (lf 57729796874249)) (node (lf 136904835899561) (lf 918829986595995694) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375389) (lf 90170355646472) (lf 3375389) (lf 3375389))) (node (node (lf 16040452267) (lf 16107044931) (lf 1062939679260966926) (lf 16040452267)) (node (lf 119311307530437) (lf 774711499179786280) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144046262788374702) (lf 9150485879449511854132) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3424599) (lf 1130494776001740822) (lf 3424599) (lf 3424599)))) (node (node (node (lf 42333143932933) (lf 963877533110681628) (lf 17181139024) (lf 42333143932933)) (node (lf 516147) (lf 7527046286976412385308) (lf 1098960780235767830) (lf 516147)) (node (lf 6510338079) (lf 8265105207707556298792) (lf 6510338079) (lf 6510338079)) (node (lf 136905775440087) (lf 1008918473160097856) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 253979) (lf 11544059948) (lf 118757322309640) (lf 253979)) (node (lf 1630403) (lf 9298122869240100470812) (lf 9076861025044543668262) (lf 1630403)) (node (lf 16443547845) (lf 116559775957036) (lf 16443547845) (lf 16443547845)) (node (lf 141304358887615) (lf 9298276018015710412876) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8486322021408760414342) (lf 117658683621440) (lf 118757322309644) (lf 8486322021408760414342)) (node (lf 1053954476615417994) (lf 8855256897381701435422) (lf 9076861061328427384936) (lf 1053954476615417994)) (node (lf 16040943787) (lf 9150503890549486485550) (lf 16040943787) (lf 16040943787)) (node (lf 3162407) (lf 138004682096648) (lf 3162407) (lf 3162407))) (node (node (lf 92487031301390908245950482) (lf 1080980471888609364) (lf 108857020432398) (lf 92487031301390908245950482)) (node (lf 12618104422856248672326) (lf 7822203205952626606120) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16175194345) (lf 139650057355316) (lf 16175194345) (lf 16175194345)) (node (lf 3162467) (lf 118758262923300) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3342709) (lf 891820488761327684) (lf 1138823)) (node (lf 846776247694688404) (lf 1080987066810892384) (lf 972859992816402452) (lf 846776247694688404)) (node (lf 136903762043081) (lf 7822239234749645635624) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727329300565) (lf 1008906378532094006) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1946329107) (lf 107212987432990) (lf 1071986464089030764) (lf 1946329107)) (node (lf 2056347) (lf 810733699129049116) (lf 9002893903664964468772) (lf 2056347)) (node (lf 15101305049) (lf 7895990184446622285868) (lf 15101305049) (lf 15101305049)) (node (lf 8121131113) (lf 1117010363385823296) (lf 8121131113) (lf 8121131113))) (node (node (lf 1843357) (lf 819754099167117364) (lf 891820483057057800) (lf 1843357)) (node (lf 8412634141899923931268) (lf 9150341752166807830558) (lf 140751985475652) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 9150666019036560490540) (lf 16040911047) (lf 16040911047)) (node (lf 1157564758855909600) (lf 139654620758136) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 11745468587) (lf 1135017070347386952) (lf 1044943972181000204) (lf 11745468587)) (node (lf 1062970472097464516) (lf 8265060166213724373022) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091597) (lf 8855446057362144362542) (lf 139104396091597) (lf 139104396091597)) (node (lf 3547567) (lf 17181925388) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 140750642249755) (lf 4630618117)) (node (lf 135801968320663) (lf 6346391615862070296604) (lf 882786896194338836) (lf 135801968320663)) (node (lf 1810643) (lf 7527172394363048755240) (lf 1810643) (lf 1810643)) (node (lf 139104664461493) (lf 9371864823832450269238) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954862087049461892) (lf 1116979577060089886) (lf 107756703023112) (lf 954862087049461892)) (node (lf 12684992669) (lf 9371765730346996776988) (lf 1098997067341004836) (lf 12684992669)) (node (lf 1990887) (lf 819749694476828716) (lf 1990887) (lf 1990887)) (node (lf 1153058410180968664) (lf 117661166649416) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 88255274414891845003001860) (lf 1144013269854871604) (lf 130849266335752) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 6641611579735509680158) (lf 1153049061244076102) (lf 8486466154191170060422)) (node (lf 108807751488355205487820872) (lf 819750793988456494) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3211529) (lf 9372081014206750490710) (lf 3211529) (lf 3211529))) (node (node (lf 15906218155) (lf 1144026466477916236) (lf 747678904554258446) (lf 15906218155)) (node (lf 14295916691) (lf 9371909846634584522782) (lf 14295916691) (lf 14295916691)) (node (lf 69826438291503) (lf 12080119860) (lf 69826438291503) (lf 69826438291503)) (node (lf 3490125) (lf 85222083919892) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617434119) (lf 85766403784732) (lf 140750777180230) (lf 2617434119)) (node (lf 532533) (lf 7527028272577902870556) (lf 738672807629848598) (lf 532533)) (node (lf 16980386013) (lf 116559507521576) (lf 16980386013) (lf 16980386013)) (node (lf 69826975260727) (lf 9298276005921082507318) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782145159) (lf 1008913530189774888) (lf 134148203331592) (lf 118209782145159)) (node (lf 12819292319) (lf 8855355975473992138780) (lf 118758396526630) (lf 12819292319)) (node (lf 7315693637) (lf 1116987273641459756) (lf 7315693637) (lf 7315693637)) (node (lf 9445872513900345000124) (lf 8855392030659290234956) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88859811120682653817520134) (lf 109964249595968) (lf 1108019656671526920) (lf 88859811120682653817520134)) (node (lf 119310502125765) (lf 98966650126366) (lf 1108019656671526992) (lf 119310502125765)) (node (lf 9150666052579048063176) (lf 1008901980485582894) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490077) (lf 107762541953032) (lf 3490077) (lf 3490077))) (node (node (lf 1071961176664260774) (lf 16644595832) (lf 882796790993436686) (lf 1071961176664260774)) (node (lf 119311307415701) (lf 7895981175048344272936) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946281) (lf 7822338320538517733428) (lf 62129856946281) (lf 62129856946281)) (node (lf 3391835) (lf 138003206029334) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9887797121270128132100) (lf 1116978477548462108) (lf 129756868862060) (lf 9887797121270128132100)) (node (lf 417835) (lf 8855211860285916020764) (lf 1071975468637208598) (lf 417835)) (node (lf 15101321431) (lf 9371909852132142661672) (lf 15101321431) (lf 15101321431)) (node (lf 140204310421687) (lf 1144026463994478656) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269899) (lf 963864884029186092) (lf 747687700647411720) (lf 1269899)) (node (lf 46734412161093) (lf 9150666010240467468316) (lf 9076897053841562697766) (lf 46734412161093)) (node (lf 1892455) (lf 136350985551916) (lf 1892455) (lf 1892455)) (node (lf 9445881521099197104318) (lf 123159530176596) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 22542605918217) (lf 131954482479168) (lf 90165322481676) (lf 22542605918217)) (node (lf 59928551710789) (lf 900806791725056030) (lf 1153056760107286632) (lf 59928551710789)) (node (lf 68726792478797) (lf 117659421818926) (lf 68726792478797) (lf 68726792478797)) (node (lf 3326247) (lf 17181925384) (lf 3326247) (lf 3326247))) (node (node (lf 12282388627) (lf 1135023665269669972) (lf 14496169998) (lf 12282388627)) (node (lf 135804653084887) (lf 9297942731852075089960) (lf 135804653084887) (lf 135804653084887)) (node (lf 17248952557) (lf 9150548929844295155764) (lf 17248952557) (lf 17248952557)) (node (lf 3342691) (lf 1062939682415673380) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 548869) (lf 3195245) (lf 1130512369261789222) (lf 548869)) (node (lf 3557072917) (lf 1008923970718318659) (lf 130856380121102) (lf 3557072917)) (node (lf 9076798002144061571270) (lf 7822230227550390878248) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7718199347) (lf 9150666023434607001652) (lf 7718199347) (lf 7718199347))) (node (node (lf 9961448981879698046982) (lf 1144003926019784732) (lf 17181638683) (lf 9961448981879698046982)) (node (lf 1548443) (lf 6715398554930970476572) (lf 1153052356557783062) (lf 1548443)) (node (lf 17114587295) (lf 9298239969427482083368) (lf 17114587295) (lf 17114587295)) (node (lf 135805189939383) (lf 16643981376) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10478020865789331144716) (lf 1135001675037114412) (lf 1062939679260966920) (lf 10478020865789331144716)) (node (lf 97926681115941660810297348) (lf 6346436652957855711262) (lf 9076689904751377694788) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 9150539918246993887276) (lf 7986864231) (lf 7986864231)) (node (lf 141304358969585) (lf 131955757547606) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 2751766537) (lf 139648916504640) (lf 882796790993436684) (lf 2751766537)) (node (lf 59928820162573) (lf 1008893184392560670) (lf 1153056760375722092) (lf 59928820162573)) (node (lf 68726792429645) (lf 139649654702126) (lf 68726792429645) (lf 68726792429645)) (node (lf 3195187) (lf 137999715434508) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597579) (lf 3342711) (lf 138001863278660) (lf 1597579)) (node (lf 1098981675319459988) (lf 1117024662070427760) (lf 7305649324896429572116) (lf 1098981675319459988)) (node (lf 1008925627905638600) (lf 9297978760649094119464) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 136905641320629) (lf 109963377180726) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 46732801187861) (lf 10940039198) (lf 1130538762238869612) (lf 46732801187861)) (node (lf 4362575901) (lf 9150395794262824747036) (lf 9002902910864219226148) (lf 4362575901)) (node (lf 827459) (lf 6715425585324827770924) (lf 827459) (lf 827459)) (node (lf 141303956299993) (lf 1135030259721961536) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 417827) (lf 12080930868) (lf 1098986069003108360) (lf 417827)) (node (lf 12027736550504451858498) (lf 6715389548831227346974) (lf 1153051260133146692) (lf 12027736550504451858498)) (node (lf 9076870068535266164902) (lf 9372080991117006307372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3219847) (lf 9371954912317672259668) (lf 3219847) (lf 3219847))) (node (node (lf 15771984011) (lf 13690830915) (lf 127550328799244) (lf 15771984011)) (node (lf 62128917192777) (lf 116558836432926) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307497500845) (lf 9372080992216517935150) (lf 130307497500845) (lf 130307497500845)) (node (lf 3342661) (lf 138004279394318) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 108859906195526) (lf 13221666949)) (node (lf 1107989974220062870) (lf 7526983236581629083676) (lf 118757188567060) (lf 1107989974220062870)) (node (lf 1827019) (lf 8855337967672552390696) (lf 1827019) (lf 1827019)) (node (lf 9150688575524852891828) (lf 136351656640566) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3691241495) (lf 1144001175226966046) (lf 17179967496) (lf 3691241495)) (node (lf 4362592311) (lf 963856087936139292) (lf 8781713118765142343716) (lf 4362592311)) (node (lf 1925283) (lf 8264961094718503436332) (lf 1925283) (lf 1925283)) (node (lf 2056435) (lf 139651399532616) (lf 2056435) (lf 2056435))) (node (node (lf 125906229469349) (lf 13087719478) (lf 130856380121096) (lf 125906229469349)) (node (lf 40136939708425) (lf 7822203200455068467230) (lf 129756868477008) (lf 40136939708425)) (node (lf 108807751488355205353373736) (lf 7896026214343152943150) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3195149) (lf 9372063014101892137072) (lf 3195149) (lf 3195149))) (node (node (lf 130304812884133) (lf 14362632278) (lf 140747554865166) (lf 130304812884133)) (node (lf 1744981) (lf 9298239963929923944478) (lf 1744981) (lf 1744981)) (node (lf 132507192058031) (lf 1135006070465888308) (lf 132507192058031) (lf 132507192058031)) (node (lf 3375445) (lf 1062934734143586324) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13356032135) (lf 918841536836894748) (lf 127551604064336) (lf 13356032135)) (node (lf 8120705065) (lf 9150341751067296202780) (lf 8707745990788493377558) (lf 8120705065)) (node (lf 16980353229) (lf 138549740404776) (lf 16980353229) (lf 16980353229)) (node (lf 113038991888536552793096246) (lf 963880277192015936) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 963870386419851398) (lf 819749701120606252) (lf 118757188075528) (lf 963870386419851398)) (node (lf 1144019320927797406) (lf 123155772080156) (lf 1071975469710950438) (lf 1144019320927797406)) (node (lf 15906709733) (lf 112161729380396) (lf 15906709733) (lf 15906709733)) (node (lf 14093884496544902529086) (lf 9150548943038434689100) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 100617059360903) (lf 1335360) (lf 14495629324) (lf 100617059360903)) (node (lf 118760746303684) (lf 9371756724247253647390) (lf 1071986468182671468) (lf 118760746303684)) (node (lf 9150666052578913616040) (lf 109962840309806) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3490079) (lf 14496784392) (lf 3490079) (lf 3490079))) (node (node (lf 1974447) (lf 17046683715) (lf 1071947978161569806) (lf 1974447)) (node (lf 8117540287063797563540) (lf 9371720700947792756776) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1657386792662171728) (lf 9371864822732938641460) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3375457) (lf 1130537656955863062) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548883) (lf 3408241) (lf 1130531060959739942) (lf 548883)) (node (lf 99517816152213) (lf 1080981571400237142) (lf 140753058463758) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 9150395800859894513704) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16309182643) (lf 9372062981116543303732) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 878297595452440606) (lf 1130533264412213352) (lf 3422724115)) (node (lf 1564827) (lf 7895990175650529263644) (lf 8560036937906308562980) (lf 1564827)) (node (lf 193520556818512) (lf 9372080988917983051816) (lf 193520556818512) (lf 193520556818512)) (node (lf 9150697582724241866934) (lf 1008922871206674496) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10551960982613777399830) (lf 1144021519279570988) (lf 91264834125832) (lf 10551960982613777399830)) (node (lf 112713432342661) (lf 756691603112132638) (lf 1062957271447371844) (lf 112713432342661)) (node (lf 7986798631) (lf 8855401020266358947884) (lf 7986798631) (lf 7986798631)) (node (lf 141304224751841) (lf 131956428636256) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 11342766245) (lf 13422362691) (lf 1044926379994693644) (lf 11342766245)) (node (lf 12249124497688531337228) (lf 1144001175226941470) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 139104396091627) (lf 9298113871936450363438) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522875) (lf 14496784396) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3375485) (lf 1044942876092203076) (lf 1089541)) (node (lf 7986405399) (lf 1135043456478969976) (lf 8781388850795878055956) (lf 7986405399)) (node (lf 1117015867454554312) (lf 954855485616947240) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 139104933028069) (lf 112162400469046) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 99516339626117) (lf 954870333990141982) (lf 140754334629998) (lf 99516339626117)) (node (lf 8389107765) (lf 7379517370382741323804) (lf 1062939679261327396) (lf 8389107765)) (node (lf 106994141370981130044981282) (lf 98967589650476) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905641238745) (lf 1144046255204073536) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1466531) (lf 963869287243235380) (lf 1044943972181000200) (lf 1466531)) (node (lf 127008023060679) (lf 7822194193255813709854) (lf 140750776565830) (lf 127008023060679)) (node (lf 62129454227497) (lf 98967723868206) (lf 62129454227497) (lf 62129454227497)) (node (lf 3350935) (lf 9372062998708729348180) (lf 3350935) (lf 3350935))) (node (node (lf 59926403964941) (lf 963882476215304259) (lf 1071984262045827084) (lf 59926403964941)) (node (lf 1513271053890756680) (lf 136350046027806) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 8855504637150434525356) (lf 100067638165556) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3293511) (lf 698140415546802196) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1006706695) (lf 774704902311346204) (lf 1044943975603830854) (lf 1006706695)) (node (lf 4362526761) (lf 8855148809891132719132) (lf 1062968269248233492) (lf 4362526761)) (node (lf 2056403) (lf 112161460944936) (lf 2056403) (lf 2056403)) (node (lf 69827109511283) (lf 9150539923744552026166) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 84023517546408279781031942) (lf 900827139132686376) (lf 107756703039496) (lf 84023517546408279781031942)) (node (lf 4228309039) (lf 1134992876326354972) (lf 882796791798988838) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 900814488306450476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050675347516) (lf 117661435084876) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8412526040113757855906) (lf 963877534855512118) (lf 1062977062656868360) (lf 8412526040113757855906)) (node (lf 57729796874309) (lf 9150368773764572102686) (lf 1071984262045827152) (lf 57729796874309)) (node (lf 136904835915945) (lf 9297978763947629002798) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244303) (lf 16844439560) (lf 3244303) (lf 3244303))) (node (node (lf 61026049777679) (lf 15033172035) (lf 90165322481678) (lf 61026049777679)) (node (lf 1531270608053633044) (lf 9372080983420424912926) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1144046262788374758) (lf 7822320306140008218676) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3539285) (lf 1130538756333289492) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9740205152082650513412) (lf 954852741669879836) (lf 138004682096720) (lf 9740205152082650513412)) (node (lf 499755) (lf 6641602571436743295004) (lf 118757322784790) (lf 499755)) (node (lf 1826911) (lf 9150539916047970631720) (lf 1826911) (lf 1826911)) (node (lf 140204444672231) (lf 13690830912) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 172041) (lf 900814488306475052) (lf 747680004065902600) (lf 172041)) (node (lf 614467) (lf 139648446742556) (lf 8707908129171172032550) (lf 614467)) (node (lf 16443613413) (lf 9150503889449974857772) (lf 16443613413) (lf 16443613413)) (node (lf 141304358953199) (lf 9298167931624653324364) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 6715398561535624495238) (lf 116553870237760) (lf 882786895388639244) (lf 6715398561535624495238)) (node (lf 5167996939) (lf 100066161770526) (lf 140753462034542) (lf 5167996939)) (node (lf 15906726091) (lf 7896125293534955274286) (lf 15906726091) (lf 15906726091)) (node (lf 3227941) (lf 129752774836232) (lf 3227941) (lf 3227941))) (node (node (lf 1974441) (lf 1008922877850550356) (lf 107757508788238) (lf 1974441)) (node (lf 9003002018649834291348) (lf 7379481348182792060968) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303419363565) (lf 131953475846196) (lf 141303419363565) (lf 141303419363565)) (node (lf 3490145) (lf 1130494776941264932) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3228021) (lf 1130537658029604902) (lf 1204357)) (node (lf 134702859460773) (lf 1135024762163740739) (lf 7231799298206673846292) (lf 134702859460773)) (node (lf 136903762043093) (lf 7379517376979811090472) (lf 136903762043093) (lf 136903762043093)) (node (lf 68727597867093) (lf 12214337590) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161207443) (lf 819741998096760862) (lf 1130538761970434152) (lf 14161207443)) (node (lf 2056371) (lf 9297942725255005323292) (lf 7305793448880598712356) (lf 2056371)) (node (lf 15101321433) (lf 7527055302971760164908) (lf 15101321433) (lf 15101321433)) (node (lf 66528440393833) (lf 1144030862041055296) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302685) (lf 963865983540813870) (lf 1071947978161569800) (lf 1302685)) (node (lf 125907840311429) (lf 7895963155152276619294) (lf 1044953873959944260) (lf 125907840311429)) (node (lf 15638257863) (lf 8855446056262632734764) (lf 15638257863) (lf 15638257863)) (node (lf 1157564759124410608) (lf 136355548954736) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 127554691580068) (lf 1080973874818842696) (lf 140750642249740) (lf 127554691580068)) (node (lf 120960038027460) (lf 112160789856286) (lf 120960038027460) (lf 120960038027460)) (node (lf 130307900154029) (lf 9150548926545760272430) (lf 130307900154029) (lf 130307900154029)) (node (lf 3473729) (lf 138004547862540) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 1130534361507938372) (lf 4630585349)) (node (lf 135801968418967) (lf 1144052852273938499) (lf 8707610881700160389140) (lf 135801968418967)) (node (lf 680011) (lf 1116985074618204200) (lf 680011) (lf 680011)) (node (lf 136905641205941) (lf 8855355989767643299894) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 810733704834072708) (lf 1080953531370700830) (lf 939622408) (lf 810733704834072708)) (node (lf 12685058221) (lf 8264961085922410414108) (lf 140748494864420) (lf 12685058221)) (node (lf 1876163) (lf 9150395803058917769260) (lf 1876163) (lf 1876163)) (node (lf 1153058410315284696) (lf 112163608428616) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 88253503491431971867082756) (lf 1116991674574110772) (lf 14496169992) (lf 88253503491431971867082756)) (node (lf 1035945575462789314) (lf 9150359766565317345310) (lf 140751985492038) (lf 1035945575462789314)) (node (lf 66528037642281) (lf 9150395804158429397038) (lf 66528037642281) (lf 66528037642281)) (node (lf 3514795) (lf 9298239994716249522262) (lf 3514795) (lf 3514795))) (node (node (lf 11068532865973856059404) (lf 1117004870861127756) (lf 140753326931980) (lf 11068532865973856059404)) (node (lf 7718232147) (lf 9298113863140357341214) (lf 7718232147) (lf 7718232147)) (node (lf 1957999) (lf 9297978767246163886132) (lf 1957999) (lf 1957999)) (node (lf 3375437) (lf 882790749048438804) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1543626759) (lf 810733699330375708) (lf 1130534361642156102) (lf 1543626759)) (node (lf 8120623145) (lf 6641584557038233780252) (lf 1153049057888632852) (lf 8120623145)) (node (lf 9224371956932425629850) (lf 9150503887250951602216) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440279127) (lf 9371909859828724056118) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 100615985488007) (lf 11275624488) (lf 127550328258568) (lf 100615985488007)) (node (lf 8523341871) (lf 7822338307344378200092) (lf 972886382303821862) (lf 8523341871)) (node (lf 7047258181) (lf 963864884029161516) (lf 7047258181) (lf 7047258181)) (node (lf 139104664527037) (lf 138552156323916) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1368103) (lf 1135014320695902262) (lf 1071986461069115400) (lf 1368103)) (node (lf 12101532530700077023300) (lf 810734798640676894) (lf 1108015258624950352) (lf 12101532530700077023300)) (node (lf 136905372803273) (lf 11677466670) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391773) (lf 137999715434504) (lf 3391773) (lf 3391773))) (node (node (lf 12819226791) (lf 16107724912) (lf 1071946878649925646) (lf 12819226791)) (node (lf 134704738771155) (lf 7379472340983537303592) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144046262788341934) (lf 9298059832039456702516) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3490135) (lf 1130511268676403222) (lf 3490135) (lf 3490135)))) (node (node (node (lf 42334217674757) (lf 1008892084880957468) (lf 17181925456) (lf 42334217674757)) (node (lf 516139) (lf 94568469331996) (lf 140747555340310) (lf 516139)) (node (lf 8523604055) (lf 8855401018067335692328) (lf 8523604055) (lf 8523604055)) (node (lf 136905775440055) (lf 1080976068271767616) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1286299) (lf 13087637548) (lf 1062931982679457800) (lf 1286299)) (node (lf 1663171) (lf 8855446047466539712540) (lf 1153051258119880742) (lf 1663171)) (node (lf 16443547813) (lf 117659287601196) (lf 16443547813) (lf 16443547813)) (node (lf 9445881521099734106334) (lf 9372062994310682837068) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8486322024707295297670) (lf 117653516083264) (lf 747687700647411724) (lf 8486322024707295297670)) (node (lf 1679437) (lf 9150404802561591132190) (lf 1153051262549065832) (lf 1679437)) (node (lf 9224444023324234301610) (lf 9298077843139431333934) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211559) (lf 138005084798984) (lf 3211559) (lf 3211559))) (node (node (lf 12282405043) (lf 1117009266760155220) (lf 118760543928334) (lf 12282405043)) (node (lf 12617996332616565440534) (lf 7895990182247599030312) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17248952559) (lf 8855392017465150701620) (lf 17248952559) (lf 17248952559)) (node (lf 3195235) (lf 138003206144036) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204359) (lf 3162487) (lf 1130512371275055172) (lf 1204359)) (node (lf 1098981675319574692) (lf 1080987068958376032) (lf 8559964871516177481748) (lf 1098981675319574692)) (node (lf 123709622493385) (lf 7896026211044618059816) (lf 123709622493385) (lf 123709622493385)) (node (lf 68727329169461) (lf 1080963973643763766) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46731190509587) (lf 900806791725080606) (lf 1130534364192292972) (lf 46731190509587)) (node (lf 9224227824150015983770) (lf 7379508363183486566428) (lf 891802891542118436) (lf 9224227824150015983770)) (node (lf 17248821469) (lf 8264925065921484406828) (lf 17248821469) (lf 17248821469)) (node (lf 141303956300021) (lf 1135024762163740736) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 15033680028) (lf 98966985769012) (lf 107757508788232) (lf 15033680028)) (node (lf 8412670170696942895236) (lf 9297915704756752678942) (lf 1153049061109858372) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 9298239971626505338924) (lf 16040911015) (lf 16040911015)) (node (lf 1157563659344281824) (lf 139654889193596) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 11611234443) (lf 1144024264971190339) (lf 1071965570347876364) (lf 11611234443)) (node (lf 129757137707204) (lf 8855355976573503766558) (lf 129757137707204) (lf 129757137707204)) (node (lf 139104396091565) (lf 9150593962542034059310) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178821) (lf 85222083428366) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 140750642962500) (lf 2483200005)) (node (lf 855784546461073558) (lf 6420178592157042720796) (lf 8560172037099036901396) (lf 855784546461073558)) (node (lf 1810635) (lf 109962437656616) (lf 1810635) (lf 1810635)) (node (lf 139104664330421) (lf 116560447045686) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7822230220957683957892) (lf 1116999920575774750) (lf 108856348868616) (lf 7822230220957683957892)) (node (lf 16980091053) (lf 900805692213428252) (lf 140751985213476) (lf 16980091053)) (node (lf 1892547) (lf 7527091331768779194412) (lf 1892547) (lf 1892547)) (node (lf 1024123) (lf 123158724870216) (lf 1024123) (lf 1024123))) (node (node (lf 88255274414894044026257412) (lf 100066497396790) (lf 134148203872264) (lf 88255274414894044026257412)) (node (lf 1035945575395639430) (lf 6715398556030482104350) (lf 9076861042636729712710) (lf 1035945575395639430)) (node (lf 108807751488355205487820840) (lf 7379517380278345973806) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227913) (lf 9150666047623862812768) (lf 3227913) (lf 3227913))) (node (node (lf 130303739125925) (lf 1144026463994478659) (lf 1044916484389896206) (lf 130303739125925)) (node (lf 16309215443) (lf 8855446048566051340318) (lf 16309215443) (lf 16309215443)) (node (lf 13503521126143666995246) (lf 954862082686713908) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3178833) (lf 137998642053140) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4764917767) (lf 107212853215260) (lf 140754334302278) (lf 4764917767)) (node (lf 8120705077) (lf 92369446043676) (lf 972867689532129302) (lf 8120705077)) (node (lf 15101304989) (lf 117659019165736) (lf 15101304989) (lf 15101304989)) (node (lf 65428660084791) (lf 9372062982216054931510) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 819742003734659206) (lf 1080971124227833896) (lf 17179983880) (lf 819742003734659206)) (node (lf 17114325175) (lf 9150503880653881835548) (lf 1044926379995037734) (lf 17114325175)) (node (lf 7315693605) (lf 1135001672419377196) (lf 7315693605) (lf 7315693605)) (node (lf 9445872513899808129212) (lf 9150539935839179931724) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88859811120685952352403462) (lf 112155286831139) (lf 90162369511436) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 7822230222052832739358) (lf 1071984269159415912) (lf 128106595147973)) (node (lf 9150666052579048063144) (lf 1080959575597252654) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522845) (lf 138001863180296) (lf 3522845) (lf 3522845))) (node (node (lf 11745468585) (lf 16912769148) (lf 891803990382395406) (lf 11745468585)) (node (lf 134704738771093) (lf 8264916056523206393896) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946257) (lf 7896125296833490157620) (lf 62129856946257) (lf 62129856946257)) (node (lf 3440987) (lf 1130531059885998102) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9887797121271134789642) (lf 1116999920441557020) (lf 138004548747372) (lf 9887797121271134789642)) (node (lf 94905178124558540946620442) (lf 9150359765465805717532) (lf 140751985098774) (lf 94905178124558540946620442)) (node (lf 17114603743) (lf 8855446054063609479208) (lf 17114603743) (lf 17114603743)) (node (lf 135805995245751) (lf 14227767360) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1286173) (lf 963877534184423468) (lf 891802890870751240) (lf 1286173)) (node (lf 55531042086981) (lf 9298239962830412316700) (lf 891820483728162884) (lf 55531042086981)) (node (lf 7449944167) (lf 138550008840236) (lf 7449944167) (lf 7449944167)) (node (lf 9408965512754617893054) (lf 131955623329876) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727112241189) (lf 136352529055808) (lf 1044925280483049484) (lf 57727112241189)) (node (lf 42336231399437) (lf 918821190502973470) (lf 9076870070726705397868) (lf 42336231399437)) (node (lf 68726792478765) (lf 123156980039726) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391789) (lf 16844439564) (lf 3391789) (lf 3391789))) (node (node (lf 16308953267) (lf 1135023662652096579) (lf 127550328799246) (lf 16308953267)) (node (lf 135804250415303) (lf 9371729708147047514152) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248952553) (lf 9371909858729212428340) (lf 17248952553) (lf 17248952553)) (node (lf 3178857) (lf 1130537657895387172) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 137999850012710) (lf 90119)) (node (lf 7852171301) (lf 1008923977362178134) (lf 135254426697742) (lf 7852171301)) (node (lf 8191327264458147414166) (lf 7896017203845363302440) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577896691) (lf 9298239976024551850036) (lf 16577896691) (lf 16577896691))) (node (node (lf 1215988393071165446) (lf 1144000075715338268) (lf 17181638811) (lf 1215988393071165446)) (node (lf 2056381) (lf 783712101364776988) (lf 7305658340891777351716) (lf 2056381)) (node (lf 1144037465621446814) (lf 9372026945722454507560) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9372063017957968363734) (lf 16912449600) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 990895282651873428) (lf 1135014320024813612) (lf 1071946878649925640) (lf 990895282651873428)) (node (lf 97926681115943859833552900) (lf 6420223629252828135454) (lf 1153030369411907652) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 9298113870836938735660) (lf 7449927751) (lf 7449927751)) (node (lf 141304358969569) (lf 136353804124246) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 7046766629) (lf 139646432993344) (lf 891803990382395404) (lf 7046766629)) (node (lf 59928551661581) (lf 1080950779504230430) (lf 9076897093423981297774) (lf 59928551661581)) (node (lf 68726792429613) (lf 8265096203806836424750) (lf 68726792429613) (lf 68726792429613)) (node (lf 3277107) (lf 138001863180300) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1335443) (lf 3449251) (lf 118760410406980) (lf 1335443)) (node (lf 1499191) (lf 1135039060579942512) (lf 738671708118220820) (lf 1499191)) (node (lf 1117015867454570708) (lf 900812289283194920) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 139104664576213) (lf 7896107283534492270646) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99516339626131) (lf 10603749406) (lf 140754334613612) (lf 99516339626131)) (node (lf 8389140541) (lf 9297969746852769595420) (lf 1153030367264423972) (lf 8389140541)) (node (lf 843843) (lf 810742495222071340) (lf 843843) (lf 843843)) (node (lf 136905775456473) (lf 1144037459110920256) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1351843) (lf 12080144436) (lf 140750642249736) (lf 1351843)) (node (lf 12027664485213765386246) (lf 774706001621647390) (lf 118760544010310) (lf 12027664485213765386246)) (node (lf 1908841) (lf 6715425586424339398702) (lf 1908841) (lf 1908841)) (node (lf 3227907) (lf 9150666041026793046100) (lf 3227907) (lf 3227907))) (node (node (lf 8633859947400709554314) (lf 13691805772) (lf 129756868476940) (lf 8633859947400709554314)) (node (lf 12396716473473078755400) (lf 117658348077086) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104127393965) (lf 819754092523339828) (lf 139104127393965) (lf 139104127393965)) (node (lf 3162439) (lf 129752774836238) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 711654507528044572) (lf 138001997496390) (lf 13221798021)) (node (lf 9076653868811560468630) (lf 86871887822876) (lf 1044916484390387732) (lf 9076653868811560468630)) (node (lf 2056415) (lf 9150485872852442087464) (lf 2056415) (lf 2056415)) (node (lf 9298262528114529304756) (lf 138550679928886) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5838725143) (lf 1144021518340046878) (lf 81365202747400) (lf 5838725143)) (node (lf 4362592303) (lf 1008892084880932892) (lf 9076861023945032040484) (lf 4362592303)) (node (lf 1990851) (lf 9150404810258172526636) (lf 1990851) (lf 1990851)) (node (lf 2056427) (lf 9298167929425630068808) (lf 2056427) (lf 2056427))) (node (node (lf 99517413499013) (lf 954863182198366262) (lf 134154915053576) (lf 99517413499013)) (node (lf 57729796874311) (lf 7895990176750040891422) (lf 130856380121168) (lf 57729796874311)) (node (lf 136905372803303) (lf 8264961095818015064110) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244301) (lf 9372081028500401651824) (lf 3244301) (lf 3244301))) (node (node (lf 1062952877763674276) (lf 14362001475) (lf 747687700647411726) (lf 1062952877763674276)) (node (lf 64327135158293) (lf 9372026940224896368670) (lf 64327135158293) (lf 64327135158293)) (node (lf 140203907735727) (lf 1144013269854847028) (lf 140203907735727) (lf 140203907735727)) (node (lf 3391829) (lf 1130533258775068692) (lf 3391829) (lf 3391829)))) (node (node (node (lf 108862792450183) (lf 10940022812) (lf 138004279394384) (lf 108862792450183)) (node (lf 991297) (lf 9297915703657241051164) (lf 8781532967083465801750) (lf 991297)) (node (lf 14832738461) (lf 139649252048936) (lf 14832738461) (lf 14832738461)) (node (lf 140204444672243) (lf 1080973869248479296) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1543675913) (lf 94562295316515) (lf 1044916484389896200) (lf 1543675913)) (node (lf 175926223028284) (lf 131951865233436) (lf 1098997067475222566) (lf 175926223028284)) (node (lf 16443580645) (lf 7822338316140471222316) (lf 16443580645) (lf 16443580645)) (node (lf 14093884496544902398014) (lf 9298122895628379537484) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 127005875364007) (lf 548928) (lf 127550328258572) (lf 127005875364007)) (node (lf 127556839325892) (lf 819741997895434270) (lf 1108015265201700972) (lf 127556839325892)) (node (lf 1925227) (lf 8855337970971087274030) (lf 1925227) (lf 1925227)) (node (lf 3522847) (lf 16846094344) (lf 3522847) (lf 3522847))) (node (node (lf 1417385) (lf 17047249022) (lf 1098969576328445966) (lf 1417385)) (node (lf 9003002018649834406036) (lf 6641611585233067819048) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1657386792662138960) (lf 116560312827956) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3408225) (lf 1130538756467507222) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 1062940781927301158) (lf 77978150488493595035746308)) (node (lf 134702322573477) (lf 1117010363385823299) (lf 1108015258624950286) (lf 134702322573477)) (node (lf 9076798001593970114710) (lf 9297969753449839362088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 9372080995515052818484) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 810737553727979550) (lf 1071984265065775208) (lf 10134659219)) (node (lf 2056383) (lf 8264925057125391384604) (lf 8707610890496253411364) (lf 2056383)) (node (lf 23623114846) (lf 6641611587432091074604) (lf 23623114846) (lf 23623114846)) (node (lf 9372063017957162926262) (lf 1080980466318344256) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10551960982613777399822) (lf 107214061174830) (lf 118758396182536) (lf 10551960982613777399822)) (node (lf 117111478853765) (lf 7379454321087469649950) (lf 1071964470836330564) (lf 117111478853765)) (node (lf 6912794663) (lf 9150548925446248644652) (lf 6912794663) (lf 6912794663)) (node (lf 141304224686305) (lf 136354475212896) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 128104447402149) (lf 13423370312) (lf 140748628738060) (lf 128104447402149)) (node (lf 130305886871749) (lf 109961766567966) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 9371900848231422787630) (lf 132507057873101) (lf 132507057873101)) (node (lf 3350935) (lf 16846094348) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3391869) (lf 1130531062973005892) (lf 872488965)) (node (lf 65424633258023) (lf 1135043453861691459) (lf 1153011674492731412) (lf 65424633258023)) (node (lf 778323) (lf 963862685005905960) (lf 778323) (lf 778323)) (node (lf 139104933028053) (lf 7822338321638029361206) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525670533) (lf 963857187447791646) (lf 1130538762775740532) (lf 117108525670533)) (node (lf 4094009373) (lf 7527091322972686172188) (lf 1071946878650286116) (lf 4094009373)) (node (lf 1892581) (lf 7822230229749414133804) (lf 1892581) (lf 1892581)) (node (lf 141303956185305) (lf 1135043453861691456) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1351717) (lf 963869282075697204) (lf 1071965570347876360) (lf 1351717)) (node (lf 118210990497927) (lf 7895981169550786134046) (lf 1044953874094161990) (lf 118210990497927)) (node (lf 66527500738633) (lf 7822230230848925761582) (lf 66527500738633) (lf 66527500738633)) (node (lf 3416479) (lf 8855446079352376918102) (lf 3416479) (lf 3416479))) (node (node (lf 59926403915789) (lf 1008918477656555596) (lf 140753058463756) (lf 59926403915789)) (node (lf 12396716473473078755400) (lf 138549069316126) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298240007368015970476) (lf 7896026217641687826484) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3342663) (lf 1130485979774369812) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543577607) (lf 878296495806578716) (lf 1130531063107223622) (lf 1543577607)) (node (lf 532535) (lf 9297870667660967264284) (lf 1071975468502990868) (lf 532535)) (node (lf 1728667) (lf 7822338313941447966760) (lf 1728667) (lf 1728667)) (node (lf 66528440377431) (lf 9298113876334496874550) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 100615985488019) (lf 918826688060915747) (lf 108856348885000) (lf 100615985488019)) (node (lf 4228309023) (lf 1144000075715313692) (lf 972885282792177702) (lf 4228309023)) (node (lf 1876069) (lf 918828887084367916) (lf 1876069) (lf 1876069)) (node (lf 1711436586065756220) (lf 123158993305676) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 8412490009117514285188) (lf 1116992774085738550) (lf 1071984262045827080) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 9297942726354516951070) (lf 1099005860212703312) (lf 44535120437257)) (node (lf 136905372803301) (lf 9371765740242601426990) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326231) (lf 137998641561608) (lf 3326231) (lf 3326231))) (node (node (lf 11142328850567594852390) (lf 15033983072) (lf 118758261948430) (lf 11142328850567594852390)) (node (lf 1531287650685304852) (lf 6420241649148895789096) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 9372026984762366017710) (lf 7896107282434980642868) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3359063) (lf 140747891441684) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1006739467) (lf 954848888547205148) (lf 138005084799056) (lf 1006739467)) (node (lf 499739) (lf 6715389547731715719196) (lf 1062931982679932950) (lf 499739)) (node (lf 6510338135) (lf 9298113868637915480104) (lf 6510338135) (lf 6510338135)) (node (lf 140204444672215) (lf 954875276826345536) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 153933104447496) (lf 900827139401121836) (lf 891795194289242120) (lf 153933104447496)) (node (lf 680003) (lf 8265105201110486532124) (lf 8781695105466144456742) (lf 680003)) (node (lf 15906676933) (lf 9298077842039919706156) (lf 15906676933) (lf 15906676933)) (node (lf 141304358953151) (lf 9150666036628746534988) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8486322024707362447522) (lf 116561319460928) (lf 891794094777597964) (lf 8486322024707362447522)) (node (lf 15772262603) (lf 7822239229252087496734) (lf 1108019663248212084) (lf 15772262603)) (node (lf 15906726059) (lf 8265060175009817395246) (lf 15906726059) (lf 15906726059)) (node (lf 3309861) (lf 138004547862536) (lf 3309861) (lf 3309861))) (node (node (lf 131953073684648) (lf 1080980469741125716) (lf 1044942872669356046) (lf 131953073684648)) (node (lf 1761367) (lf 7527055300772736909352) (lf 1761367) (lf 1761367)) (node (lf 16175194349) (lf 136351522422836) (lf 16175194349) (lf 16175194349)) (node (lf 3514795) (lf 1130511269615927332) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3277173) (lf 1130538757541249062) (lf 1335429)) (node (lf 134702859460757) (lf 1135024766928781398) (lf 7305586274501646270484) (lf 134702859460757)) (node (lf 123709622509769) (lf 7527091329569755938856) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727597867061) (lf 954863182198341686) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7748434236364146507923) (lf 89620801388574) (lf 140753058881640) (lf 7748434236364146507923)) (node (lf 1400987) (lf 9371729701549977747484) (lf 882795692287361060) (lf 1400987)) (node (lf 17248821471) (lf 95669054717996) (lf 17248821471) (lf 17248821471)) (node (lf 8121147509) (lf 1008923970718318656) (lf 8121147509) (lf 8121147509))) (node (node (lf 15100797085) (lf 1080971124630487086) (lf 1098969576328445960) (lf 15100797085)) (node (lf 8412670172896167502018) (lf 8264898036627138740254) (lf 1062968272469459012) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 9150593961442522431532) (lf 15638257831) (lf 15638257831)) (node (lf 1157564759124410592) (lf 138554572243056) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1400875) (lf 1117002671837872200) (lf 108857020432396) (lf 1400875)) (node (lf 129756131049668) (lf 7822338308443889827870) (lf 129756131049668) (lf 129756131049668)) (node (lf 139104396091621) (lf 9298122879135705120814) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506497) (lf 138004682096652) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1130537660042870852) (lf 1409392645)) (node (lf 105015642742935) (lf 1144052856904466556) (lf 1153012774004375572) (lf 105015642742935)) (node (lf 12765696389844098957338) (lf 1134999473396121640) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 136905641074869) (lf 9150503894947532996662) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 954848892909928580) (lf 1080950779504255006) (lf 81365202731016) (lf 954848892909928580)) (node (lf 12685058205) (lf 9150404801462079504412) (lf 1044953871812460580) (lf 12685058205)) (node (lf 1876131) (lf 9297969755648862617644) (lf 1876131) (lf 1876131)) (node (lf 1121531563521933528) (lf 8855355999663247949896) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88255274414894044227608610) (lf 1135006073083625524) (lf 127550328799240) (lf 88255274414894044227608610)) (node (lf 963880284776317062) (lf 9297933719155262193694) (lf 8781695123058330501190) (lf 963880284776317062)) (node (lf 62129453998121) (lf 9297969756748374245422) (lf 62129453998121) (lf 62129453998121)) (node (lf 3547567) (lf 9372026971011221946454) (lf 3547567) (lf 3547567))) (node (node (lf 11068532865973856010252) (lf 1135019264605519939) (lf 140753461166092) (lf 11068532865973856010252)) (node (lf 14430150867) (lf 8855401012569777553438) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574767) (lf 900818886352961588) (lf 69826572574767) (lf 69826572574767)) (node (lf 3391821) (lf 891797948303196180) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617368583) (lf 819740898585133084) (lf 1130537660177088582) (lf 2617368583)) (node (lf 991287) (lf 6715371533333206204444) (lf 9076861015148939018260) (lf 991287)) (node (lf 15101305045) (lf 9298077839840896450600) (lf 15101305045) (lf 15101305045)) (node (lf 66528440148023) (lf 8855446061760190873654) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118208171532423) (lf 13087604776) (lf 129749619949576) (lf 118208171532423)) (node (lf 8523341855) (lf 7896125283639350624284) (lf 8781541983078813581350) (lf 8523341855)) (node (lf 7047258149) (lf 1008900880973955116) (lf 7047258149) (lf 7047258149)) (node (lf 9445872513900345131228) (lf 139651667968076) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 30239724216359) (lf 1144014371850010678) (lf 1108015258624950280) (lf 30239724216359)) (node (lf 12101532526851584983048) (lf 7379508364282998194206) (lf 140753326932048) (lf 12101532526851584983048)) (node (lf 136905372803241) (lf 954858784151830574) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440925) (lf 91269867290632) (lf 3440925) (lf 3440925))) (node (node (lf 16040452263) (lf 16644333688) (lf 1098968476816801806) (lf 16040452263)) (node (lf 117112149942421) (lf 7527046293573482151976) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144045712696983726) (lf 9371846808334429126708) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3539287) (lf 1130512368188047382) (lf 3539287) (lf 3539287)))) (node (node (node (lf 42334217805837) (lf 1080949679992627228) (lf 127557845606504) (lf 42334217805837)) (node (lf 516123) (lf 7895981168451274506268) (lf 1044953870872936470) (lf 516123)) (node (lf 6376054815) (lf 9150548923247225389096) (lf 6376054815) (lf 6376054815)) (node (lf 136905775308983) (lf 1117004865827602496) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1302683) (lf 954857684640227372) (lf 1098960780235292680) (lf 1302683)) (node (lf 1728707) (lf 9298167905236374257692) (lf 9076870032243798425638) (lf 1728707)) (node (lf 15369543845) (lf 123156845821996) (lf 15369543845) (lf 15369543845)) (node (lf 9445881521099734106302) (lf 9372081008709192351820) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1384489) (lf 117660831105088) (lf 882795691481792524) (lf 1384489)) (node (lf 44535388921925) (lf 9297978755151535980574) (lf 1153052362060709992) (lf 44535388921925)) (node (lf 1941613) (lf 9371864819434403758126) (lf 1941613) (lf 1941613)) (node (lf 3227943) (lf 138005219033096) (lf 3227943) (lf 3227943))) (node (node (lf 12148170899) (lf 1117009263874179139) (lf 1044943972181000206) (lf 12148170899)) (node (lf 12618104422856248672278) (lf 8855220874082240544808) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419347177) (lf 8265105214304626065460) (lf 141303419347177) (lf 141303419347177)) (node (lf 3260771) (lf 1044925283906158628) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1335431) (lf 3211639) (lf 107757508788251) (lf 1335431)) (node (lf 1098981675319574676) (lf 1117015865977405536) (lf 8707538824106122330132) (lf 1098981675319574676)) (node (lf 136904298930389) (lf 8264961092519480180776) (lf 136904298930389) (lf 136904298930389)) (node (lf 112434528969722038816768052) (lf 1116992771199598646) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3557007381) (lf 900827138461597726) (lf 1099008061853302892) (lf 3557007381)) (node (lf 1548349) (lf 7527082315773431414812) (lf 972886382169604132) (lf 1548349)) (node (lf 17248821465) (lf 8855220876281263800364) (lf 17248821465) (lf 17248821465)) (node (lf 136905775554793) (lf 1144031961552699456) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 303139) (lf 900818892459933748) (lf 118760409694216) (lf 303139)) (node (lf 8412670172895966150788) (lf 9371702681051725103134) (lf 8781713136357328388164) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 9372026947921477763116) (lf 16577781959) (lf 16577781959)) (node (lf 3162371) (lf 8855401042256591503444) (lf 3162371) (lf 3162371))) (node (node (lf 15772000427) (lf 1144024269602144328) (lf 1098987168514752524) (lf 15772000427)) (node (lf 53331750395977) (lf 9150503881753393463326) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057627309) (lf 9371954891426951331886) (lf 132507057627309) (lf 132507057627309)) (node (lf 3195205) (lf 138001863180302) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 140750642700356) (lf 4630683653)) (node (lf 1107989974220161190) (lf 6641539521041959993372) (lf 8707745989688981749780) (lf 1107989974220161190)) (node (lf 2056413) (lf 7822320299542938452008) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513108) (lf 117659958689846) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 954862087519248516) (lf 1134993975838007326) (lf 5368807432) (lf 954862087519248516)) (node (lf 16980091037) (lf 918820090991345692) (lf 8707908128071660404772) (lf 16980091037)) (node (lf 1892515) (lf 100067101294636) (lf 1892515) (lf 1892515)) (node (lf 1040507) (lf 131954818023496) (lf 1040507) (lf 1040507))) (node (node (lf 99517413531813) (lf 107214598045750) (lf 17180524552) (lf 99517413531813)) (node (lf 1646665) (lf 783713200876404766) (lf 1153051260267364422) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 7527091332868290822190) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293449) (lf 9298240000213807661152) (lf 3293449) (lf 3293449))) (node (node (lf 12684992677) (lf 1144026468625399884) (lf 82468740972558) (lf 12684992677)) (node (lf 14430134419) (lf 9298167906335885885470) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735787) (lf 963869282075672628) (lf 140203907735787) (lf 140203907735787)) (node (lf 3211601) (lf 138003206012948) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4765048839) (lf 900805692213452828) (lf 14496784464) (lf 4765048839)) (node (lf 434217) (lf 7822176177757792567324) (lf 1153011674626949142) (lf 434217)) (node (lf 14832804045) (lf 123156577386536) (lf 14832804045) (lf 14832804045)) (node (lf 69826975162455) (lf 918844280247222336) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 963857191810515078) (lf 1116985077504344104) (lf 882786895388639240) (lf 963857191810515078)) (node (lf 12819226783) (lf 9298077833243826683932) (lf 1071947978161913894) (lf 12819226783)) (node (lf 7852564549) (lf 1144008871808335916) (lf 7852564549) (lf 7852564549)) (node (lf 9335178535360133824700) (lf 9298113888429124780108) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100617059377319) (lf 112155286855744) (lf 91262015356940) (lf 100617059377319)) (node (lf 128107668906183) (lf 8855247890182446678046) (lf 1099005866923688040) (lf 128107668906183)) (node (lf 8855486620552901755048) (lf 1116988373153087534) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359007) (lf 138001997414408) (lf 3359007) (lf 3359007))) (node (node (lf 1433773) (lf 16912449603) (lf 91264834125838) (lf 1433773)) (node (lf 121510330671253) (lf 8855211866882985787432) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856913489) (lf 8855355988668131672116) (lf 62129856913489) (lf 62129856913489)) (node (lf 3490139) (lf 1062934734277804054) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9887797121271134789636) (lf 1134996726765027356) (lf 138004682965102) (lf 9887797121271134789636)) (node (lf 1564861) (lf 9297933718055750565916) (lf 1153049058022850582) (lf 1564861)) (node (lf 15101321375) (lf 9150593959243499175976) (lf 15101321375) (lf 15101321375)) (node (lf 140204310323415) (lf 14362001472) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1279038238836817932) (lf 1008900885470511148) (lf 90165322481672) (lf 1279038238836817932)) (node (lf 46734412128261) (lf 9372026939125384740892) (lf 972886384317087812) (lf 46734412128261)) (node (lf 7986815079) (lf 139649520484396) (lf 7986815079) (lf 7986815079)) (node (lf 141304359002361) (lf 136353669906516) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 2751782921) (lf 138549404860480) (lf 1062939679260966924) (lf 2751782921)) (node (lf 59928551710733) (lf 10603724830) (lf 1153052362329145452) (lf 59928551710733)) (node (lf 68727060930637) (lf 131953073193006) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457325) (lf 85222083428364) (lf 3457325) (lf 3457325))) (node (node (lf 16308920467) (lf 1135023667417153620) (lf 135247849717774) (lf 16308920467)) (node (lf 119311441649815) (lf 810740296198815784) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153054011731837160) (lf 8855446060660679245876) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3211625) (lf 140748495478820) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p38285 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x175c2f882e3090a1be2a6fc50f0242014c35394e324b653a439f94df0fc6089c3bc815aa9d301b4073802d006a539e913929707b60bc427494e586c20c72a71c50f0242014ca72822702b6538c3b954e5880203b4071808f244d537e289850f02420bac39d87410e7e537c415878f0fc617cc3fa87af0ef24abca7285690c0212b2a72c2eb0242143c0ad832b044e0fbc34654df8a1e0484175873b0e821cfc415878f0fc61fd43d78779065605641f781c929be1a32a71c8290e725342a70c7ad29aa0562a6fc4c10c0217442568569255d53760eb941ca98353043bd54db8022008427983d90639534ea698426a9b3018ca6bc0eb24b553563f18778a9a7127c95a54d1a97a01b2a67c4d10a81533628c86910982175aa65d4590ff95326260863e881b1a242e484cc8817102c221840c8ebf01943af54c7876e1022a62c60709e613323f9c2f10fe5530e1188334a9831e3c401853ca97f0cfc1ad854109aa4a5aa5ec033005e45eaa5dc50b07e20caaa5cc111292909163f1873e8487090c1448244a89b047ca26433582420cd2a5bc121045606040ad946f0a8552d62e885d70e0a1be2a59c0850eef1ddca58c8210e9952be1ff833aa95b004406f43358a06016c0ad422585e60cd20a1c143016608861128281044152ae07986bf08e20b5c373939902194f5e03293d6a9530ff419a40e5887e10e416e86f881c3039400e80e0a94f19c4a1154a5859211cca22464984d2098c6e14643811e02d22d9c6490966190a2d7c5b3096216baa51c28704fe1c0c37d54a188b20e723bfc8110efd527e2808540a93b13dc0a943d787ae1152a4dc6070c81526630384f30c81525e16c823ca92b023c06f54938f1e200aa48c4ef27991e9e41487a728fd04e608f8039035e04e2a47c0b1043d1a3e36186c10e2d1a2e34584bb0d1d52362908174a9170bc422b8459063d1e3613e879b0f19522634486870476101a1dcc3b90c1d521e095819d005551ae029946aa90b08ac0ad5483803e1332a40c50f28ff0bac194536f8d364dbaa3ec2eb00be0caa40bc80b102d51ee0fa829ca8f3011405b54778252147426654758baa1ce21fcc09507f20f0aa39c06d0ed71daca38c82b0e7551be2ea87fc8f871f8c3e1546da8b21ef2a35c2eb065201b43d388290e7151a61a983471ebd519e1028fcaa8cb0f2c413c8330f93209c3e453a38d7a4e8a304c4cd0d8a182422a546386c2156aa30c5110ab920be12b82671c211cbe417872f28bf1f9c247545d8a7230caa2dc2e906050c961758324a8b320a43d354578882114c1ca545584563052a29c11f02711b3635e86cca8a30ba426a834d0605513e3a3876ca89b081426b803d0275512e31e86daa893023c05b5447890a0b8c37d5445a872123aa21c45f06120e52a20c6c309021a0c37c543f81e60b3c062810ca8230b1ca0846278c72189c266543d85621624368543b892250e617394378fda1fbc3cb54358d82118431786dea86715fc9d1543187ee1cc43b146dd88ca1b7205fc6c10db61b7430384ed099902e605c8015017d1c9602283188e47003c3928722867b018c19e542f8d86199c37c84430c1d50b624886e9285720ec3f24751904e1d4219ec2f30806147c19e542985c21bf2a13c4e9062d509626b8138a8470b7437b542187ba109aa0fc51702e550760948517032205c2a0dc4e70ab9506622f8398a82f18dc35b541583ea08faa09c0450175504615382e6a7fb03d49fe540f811e038a37ec6c30df950361788127008e00aaa05c3b708a920662778391063d202641488088e571cac40c5409a8061ffaa03c4f7008e0c6aa02c7e30f45500e415876aa80314549fb47718086086405d472d8e5a1dc2038c0fb00e14ffe0ea81d105394ff622a8287020d0cde1798336a7ef0bcc19c475f85e64fda057c0af0ebd4fee27885ac8d971af436553f98d8605d428e85210df94fde2918338a7eb14840b953f3825205d29f8c09301b94fbe04780dc815f20f43f240a9815e02a401553ed88be0f929f5c2f306794fa63ea8490a7cf0bcc291833ca7cb04a42918174a7c716d42f253e1876e0faa3a3c8210e8d201e4108806a7bf11641ca53dd88b60ae49edc6c10db94f66415879ea7af148c0b947cf907a1f3a9eac7550fcd1df6418877c8fab4e7c3f347d38fde1f52398c7310fa54f4e3d187e30edd4f46232839a8def1b0c37b53cf8f3e20ac3ff46cf8c2e0ab436753cd8ad616aa9e5c5130ab5159625786888ac7158c2578564a79312ec26085cca78f12bc25885cca78b1cd441b480f81660c4c1f647338e66203a9d7c2af275d4f0e41d882ca783091c14881daa77f04ac096829ca77b1b0415e85a70dbd4eee35e86cea7731e4c3aac8310ea9338e15382a319c54ede17a82f708a94ed61d983f6a767051c0e353a1a74217a29d8c0990c220f9a9d7c5810da14eb60fa93ab83360ad414e410181e204029d4d39f0f251fce279831c8f331da42eac8290ee5174e2e984b90ba91cde39b87988e431c843f984ac8f0720443c14781907a1e029d3c3b707cd4e960c585e8a747179436893a1901a4e7e418882ea73b1e449cdc83d0ebd4e6642187658fde1d9241dc83d10754e5e1739395907620f43c8475b88e62eb239ac7350eb54e4e07882a502014e460798473059204329c7c36f07254e3678a83a31da5) (ReplayFast.packedGroup 6 0x4e626e813887f30bdc1fc548180be5202a51c47d29451b7636086dca89b061ca26472585e21c9240cc2f11031509e1789426812f03e404b460f8d8a183a0d3c12b034d1bd636186f48df31b0c37c46fb8d861bea0b8c12902e105be094816e86e70bd41b9410781ea041a0a9c12702a505460938150829b049c0a6414f824e053a0b6c12902d90c661788318863f0bc418f45758d8e15d236dc6c10db51b6636086d88daf1b0436b433b85e60cea100c12d04010f0e17b83c2822703dc08946df8d821b7aa54c2b327750c6e178831a862f0bc418b43fb80c20feaa46c51f29b1510616e9440a88f1b0ca2353e580ca4f92a03c2f1280d4ef623293bca1ff0a44145823e82b7140c09090ff02b54fd6108829ca75b176c29d52b58a364fda959c56b0b514ac616c93aca55f046c05c477b8f1e1dea954c3ef01c54a7604794490056119c1b88398a52f1464a88525b890250a2194c2eb06521dea913c1810d32521487fd46f0a810fee094823b27e90c76a65853e82eb05d487f818b06390f7e28f94a8863b43fc0ba83df06a24a5c17892a906964a7419f922707b6011418e84af07f6496c1ff950aa51301949fb5227a44e43fa8e6c3cb0f8f1f9c39fc8310f8d0f7e39f92a887af0f7c1eb473fa1fe4ad439f83ff29ad200e09081cd02b10c1617483048e7f43fc401873f29a243fa39fd0ff0e7e200e02691cc8e7f4ad417981750e821cfc3c787e310061de4a848063255e4acc27f8699290a52fc944852306754abe0ba851f29b24ac4a5f84fd0a064abca469288a56305d4a8692b1044e08ec957928909fa543e090815aa91b075ca4654e1824254040e694e0a56b543c94e43298f1e0ca2958c1750d261a6c95892b50c0e54463768686aa1f43fc029950f0f1e1d04a68550f82ea140417583298f5e0ca2a46c061025208eca46550d82ea1a4c34d868d0c0e4ac2a85c06306755426a6b90feaa0f15ac37685ccaa0b15b422a550390021f8c39f806ca7cf01949f354efa79e527aa49c741292614fa1afc06306bd5366179806308060ceaa64c45f07cd05d687f94c929b205d2955c17f00a2143434b94ee82eb53240ba833f28024aaaa16c471285953d62f9855e900b20ac40254e389be0f2430f474990521d22a64d2a921fe4a740ba92ab068a4a5c91394af89d252ba40dc77b0c3e1e3c40d522781da489aa57c3db29911e2641e878904f90fee07590fe82eb05d41fd94d921fd0c0e28a830287f74aac1fd81749fe312e42ae479f8c0e1a1a3a7d4f52a010fee87f929d07f64aa232ec78f0e9d0fee025801129ae0184944817f1fe203b4913850f02fe048432e82eb00da0fec39d873f256620ac3f184010f3e1de4a5794e92892109c113811701c152bea5794e2aa03141ca3f54ff898217420bac17521fd4f5e09493d6a9fb1ddc04454efa90a180c33294ef0ef5507e33b824287db04a4a0f43e987d210ec1f654fb8cee102aa7cc2f1063953dea3f94f5811252c43d554f389621742a6ac44b088a1012a69c22d0cc9208e3d688230cc952be1ed83dd29e64a5aa42c121290945ee2b4858a86bf1454179835f295d1dce25e84bf00551d361758231297653a419cd4d50f590c0e27494d282eb4aac0ba8303067245ec19c8177099e145c2b092a906be1d321fdc0510456056c3b988290e720fec03654f389be4ac2a72c66709991e8e0c887a286730ce4251929d25521974a354175a55653940ba54f186ba157aa77c78f10491fd641587f50959208e3f188228f4717e42ae4173825205ca395c72b0f4553b633294e790262076414881ca9cb0ce43a6517b82fe4a223a6d29d00a60bac0bb817f251204a428b817129ba072495791cd0a0e0ca43d588210e9a0224037917a82eb4aac19c8174a9bf048402894858a1a5212a69c35d0ab5159e1748035060905d60ba85672511518e2b585d09fe3014c32e86a700da4acc39f822b0fc61de4a744567a53a52f4a31440d8bd614442e843fb8cba4aa20bad2ab02ea0c0ea7392a882eb4aa495585170252159c0ba822729bd05d694e80530cba01b43a0878f0f5e1cec415879f06060bac0ba92b30a160cac1f794d282eb197428b812909ca3fc4a78817512a238a41b09297060a0f141fd92b10792489c07594f324b50fee30394ef0d1a1a2420683fb05c21beaa64c2f129c90c0e181929ca8c7143ca35430380a64aa432e806d0e821e3c3d7830329024a22181c05325521974036873b10561e7c28b865d0d260bac27294ed28c64a5c1828303078a0dd4a7a92b30d2e4ac495a86d3299216a2a7ad4f101d603b492d922729e71004a0754f18476535aa77c6070da618faa76c5f72569159e95583390acd53ae3aa8760a8e3068c14e52ada8e21e7a19cd2a90a2a0bcc1af83388acf4ab4955929d0ace4aa2a72c04529c953a6090850f02b5159e029865d00da1d043c787af05d6159c959850b06560fbca6994e78d5e4ad2a69c0530cba01b439d882b0f3e0bac076922729a6538e1e283db060a4a5a2b3c5672512535c28b81290476537e0c881728acf014c32e806d0e7e1f8c3bc87410f1e1ebc17581210a1e537c95994bb02b6496c11385668cbb00b401a803129cd159e959850f02420bac7f8873b0e821cfc415878f0fc61fd43d787790656056c0ac83ef0cba072407084ad0ace15a495785110ba2)) (q (ReplayFast.packedGroup 6 0x455c92b90a50be655c2852c39d03ae1474a79839d03ae14740bb8171002205bc0bb9157073a42948518185258e053c0a881bf037207d414e82dd0ba5495e1ce925726e653740309281aaca4a0292bc39d0a3a483c8ab925726fa0cfc1a5928926794df68ab95852365495e1ce81d70a3a455c907804d0e72516492b92c7031a05c4032933d0696531292bc39d2a960e740eb91570a3a135c019873b280604ec10195672702513492b937d267a01941ce93eb27ee174426084b126ce0f7420d8644a6fb0914400839d22ae0d2c280949f0a7e1a4c2ec93670ba20f749aac4c1096219121ced37d2ac64e149b9958b073a4b1cacb84d709fa4d5429f5597ab1646ccab1915710020914ac2920eab2b0914ac85585805e55be026806c873b4df49c29373073a4d562ef9354873b4d9cab782451002562c8d9937d270a4dcc27e956322ae52ec29f9323099e134c02393812b0a0f6499e839d29f155be8ab956f2b16455c8d9802f2ac601b2ac9c04729f15646017806cab1f00bc27e85df2927524c036558ba70a4dcc8ab958986a64d5218ec4fd0bbe0c72ac3c0452a1955560c79554aacf081cab3557589ce1aa42ad5385aac64df4aba91b3270a06449798509241e01bc0e693f8ab07018ca005385a70a4d9aab3c4e102754e16ab39385258e4d5419f9157236600bcaba956326fa01b439d93d92af6563c991557b89c653f29c2d5752ac64df4ac1958726aa562499195832af613ac8ab91b3005e55d4ab1838300da1cec0f593d90aba516c26f93850d524e02ac4d5832af613ac8d9956326fa455cac4958b2b1f0d7499e958d8a0e5612ac5c1eb0abd5626ac195752ac64df4ac3c5150a2e4cf4979880b241d5616017946aab070cfcab39366ab030dbc2ba557f8a2a157aabec1f5048155ee275814f008655daabcc7a50e8201b2abbd25701da455aabad1572adf0134907556b8a1201440e6806d28ea0562ab4c50728d5559ea859384aac74df4ab395692ac646caab4c011002a004c8ab956f22ae5034ab55563aac64dcc00891572ad2455ca0e920f03920134037874f267a455cab980eb250155ce1af9366aae3062c9b9556fa64655b61a79354aacf455cab193732ace55ae0c292c6aacf05dc8ab90a52146559494095672ad305fc979556780c25552ab2c0eb22ad558e0c59156aac30d7418d47438a4605c238fc71f0e8601ea18ec31d28fd557e02d82292a1d5576020834302765024a4f554daa9a1ffaaadc1f505b20902aacc4390811555e275814eaaab145c275955382e605c40a892b1029d554627b8150aa9f13dc0a7554da80604eaaa5c5f527090e7619f835b26464d542ef94ba872f0e5c21e839ca9df1354a778e26a5334a64713554985b60902aa3c2030171551631084ccaa871f9424754e980760e0ca745541891e1e143f354e987561efc3de93d928b253a2a9fc1f5043554f62908170aa7707f41dc553983461332a9bd46d28fd54d61f0831eaa674f3c29d553189120472a97c38128a154b6a28952b8a8a0eaaa94d48128da0ea2a93c5f328c1549616e829ca7934f24348552388b61b5aa90c7552725547e28d93eaaa3b181c34e92968f871f0c2a1551ba8da0eaaa8cc0ab012d512e269869b0a81389e01d944a9723137c1824b6996d22e440628e2696d303240638b68aa2f0f6ca7c400f801e0222a8ac4e90635542e357950aa91308a4a44479f8a261a7c3cf400fa962003aa89c45f07ca544622583948a8b1f043d045438a8a128c2a1550d87c21fca410c6991041542e2fe8562aa131214089550186e201c29e0c2d9278153f61c1945aa9d3516c251947ea9c31ab41f55299a79e52ea94ad29925420d3494a54d9a976135401f87ff27b20c12a62c50128fd1f0e3e18800a977135429f54b78a360cea1d6d46d07595226a40833986725272a25c38328a150f635d86070d714a661a3834125311ebe3d79480a86713bc18d54258aa61a9c356860f09994fe6044877702b14ebe94f8347256d1ebe3d7877b02b14aae0eb851d02e1489e03781cd29fa057241ec6a30c1d20c6291833a9057145419d48298a425222410c503296d204635e9432901f140c913480b8a0e53823fdc12927f11fe611592aa8f4713943d147f785e253123a6c05f0e991fbe17594ba8fdb047ca1247e38d7a50f23f0c6c128951f7e22f880e821f03cc0874137823e04da09ec11f027904d608f81348277047c09d410381e2040a082c0f1020903fe07880fe86030ba4180430785d20c1a086c0f30219042e079810a82bb04840ae432b85d60caa0acc12102b11b9635f86e48dd71afc37546e78d7e1b9a371c6bf0dc51e6e35e93ae8d9f1af4367432785d60c9a368c6bd0da11ba635f86e88ecf1e6c3b3475d8f361d723c3c7ef0f0d1eee3f787ec8f1f1fbc3dd47418f1e1d02394c7e30e511eb63f187ac8f7320443dc47b390221eca3c2c8310f0909f6418827c8f6f20c43db478b907a1e2a393c80b0e4d1f0641087c083e720ac0f9474590561d1238fc8290e3d12b63fd84ac8fbb1fe425647db8fee12b221bc7e1086d1f663ee84368f171f6421b47878fbe10da3c2c7db086d09f63c5827c83e71e140f947278f0e07ca007c727001d1c7e38f800e8e531ca400754d7898216aaa68c51b044952fe02c9500a93b017ca7444dd824e52721dcc6c50771) (q (ReplayFast.packedGroup 6 0xe0c1a789a128b601e403d84df013a06a484f81531f893feea03836120f53f7e2298441073203e407d8c4d070640c4a03940d067e0194ac6905097b30a5c14280f5038e3fec0c28c4d14ba01dc5ec435f831a06447fd958f211502f619a802f01f203d41af8fdf02ee06340c895851ff6422c39d84d727b2500c09d957b2ace51341019031213e3f1402283e101793f7eb2b92aa89471ea43a5804d011207243a19051069252fa19ad00f02fe403c026806f27f2426c1af958528ea0cd21afc45308820e6419f834906a60d3c828908b206241ec2749561284e0044a5b85f3082a0c0a19ac06f009a403c9fc909b06be3f7c090802f08a611041cc828d0526561439d873927b2500ca2c948120a2146c114950f066a129c84587230be6022c7e2823d09463fec0c99281182e0e0c81844a388a611041cc957b2ace40c490780452ac10d7e807802f009a59941af95850e761ce49ec94592902414425185d52a1e089cb3344a38946140c286908b214652341ae94fd20610d7e1a4835320a2422c1af907aaccf1ce4a2c80f901ee5204828806301b94fe60e6850927f159960bf900eacc711e408745458a8a516ab30c4d1030614fab2fc53b279e389ab2ec2b30da11d0e0328742ab1f0d4c26b81892b1d596e3bf8794acb302846bc565780c203ac7ef565586925632b29c51b28c559461be878aac9f13942af564d8cde101280dc347069a406a413c0a3104d10362b5840cac971bfc36d502d868240b2b24c74500f502769ec8723013a0c02b23c6210c1d513ea27807aac670a141498517031e157493096330c62010c10f41538086054ab22c5110b99590e3578f789eb73d6c1a8835320413d6e7b0834d1eb5429602990a4aa0f17b428c9506a9ef0164a7b5641808a190ab1fc053065558f607c80f5008602dab1dc56b28ed58e6b1c963a8ee703e407d8772ac771abc36d563989ce1ab42ad5637870e0d44a2d5579aaf2516ab1acf5b008e3d4ab03c4732c0d58ce07c80fb029e049c25a802a8217031c08547e188c20ae43f0563180ee040a2c7c58f0b321332b17c4ef09da0f8aae9c70b2ba558b6241867701b21022b15c70b057e11a4afe93db0c42587ab14c6c70ae21152b13c0d101ae00aab12c4710d7e03c43c256238816103c1db842c82a708640a9562185e20bd41c9561f8b2e1634266561d8c5218ec266561b88e25434b0cd42b091d585e23784711d3d585625d84af0c89584e1b583650a2a4faaa86c2d12a1958460839587072d583e2a4960d865a0d8ab05d587020d582622584450811581e08781b7815e123a0d9c1b704da06cab02c47108e62e32b01d30b226e0d149945601869e0d348a9531da626449c1a9931cabff118c386862f2bf956c635e95b0904f187436688272bf557f615f86daabf70ecc1e752bf88d2574a882c2a32ba910d688292bf03064a3a0a9c4f502a50dde21a8377079957e617095f78cde57d624086f8abe7166c1c955f182be090aaf6c5c72bd956c6ad886d0abdf11f438395ed85c21beaaf5d3950dcd57a609781b0abcf14840b755e5877e025aaf1c19902ae073aae4d5c9106557862db95df85ae11e437455dd89e2053aacbc0992b2d130627684c10b59576e030816cabb313c40a655d78ce21be2a86c4712a1957560cc81b4aba70afc9ed55d181320f32ae7c70d2b9b18c436d55cb885e0f3aae4c7c9079d571e3258242ab8b0594a4b55c38e521f72acdc4752b35570616586e6ab7f20e4ab255bd855a18749dd43f78fa60fdaacec2bd2b3956ee2db86e8ab7307d410f55b78c5e569aadac445073156ce27794f8ab631e1c41b55af8c96030412155ad82c208f2ad5d3a90da156a62258398ab4f0af438695a588b61b6a3c7c78f0711567622d959cab4714740b755a190761ba2acfc75d0f9956763879592ab3719443735599827e0872acbc611043d564e2ce93daab171eec245558980c64fba9e4c51927911e0e3c181ceaaef4e6408755738a3e0892ab8c09f020155b69cf86ce886318549dd438b88620e2aab2c6152951558e2c48afcaa971f241e555478cc21b9aa86c6530dcd53c69e393818a22157a9b9c51702dd1f4e3e98842a6cf192c373478f8f1e20da99ec37308a94c8e1f19321808a50ca979c3dd0b654b1e060864b04814986275814ca1df14e478a50ed80c60cda027c04f21de017c02e90eca1df013c885805b21dd013e027805100a64982940c4e929e1483e27384e9264146ce2878158a2af11f437c4b9187922e42194c2270652543a1ced381258e455c907804d23664c8c01a806d0e7217541ce92f32502089c121950f293a140c99e957326e54a069409577011e543499e806301c60ffc9b3550da58e455c907804d23664c8c01a806d0e720e749799385a8b25202260c4c10c894b1e8d993232ada455a8d9d2c723654e061ce92f302fe455a963d3672a964dccabb8045270a54349c084d3073a4bcc8ab8183241e01bc017804d07b653e418c84f706ea4b1caa3873b2b1201b2aa3d157005e1d14a018079027603f4aa35385873a4bcc8ab954b26e6060c907833f2b0a1ce4a2c936706b64e12a7fc4bb29fd552eabb94af26cd545e3c882e6a9bb081409a549389ee564a9c2d48126794df602184f504320542944c35b2a2d495e27b8047063d4296280834b0066135ca49439d873a) (ReplayFast.packedGroup 6 0x452ab7cc1f52def19c411f55ad81aa56b2b7ac67120ed5bce17c83ccade311d4acc56ef85be4eaab76c67701b20902b75c479287d5ba61c286d0adcf44240be9152adb307d4b5e92b10d8a5b62b41c10129520264b414c1f84c6093c60f56e583ae08fa3fdc48505c61feab71c2a727755b8634186fc98ff099c1318c7eadbf18c4b6ec70b2a8d29e615282a314f15b6e2ce870b20d15b660fa92b105b21b1cb0856d7aa9e0882b6ac2b52bfa086ab69c6ff0ce2039436d56d18c6a05141105049a88e16fc82456cf89e2088ab66d3b7017d5b2e2bb86d3036204bc10e56c98b361b72b63d4fd27334e6408652c7a9fa4b1c0865689825a5a22b62c5c7288d5b0e36893c52afd5b0621c95b4ad7f1b1c0cf829cad7b0ad40a4863504395aeeb4f8100ad731e4c17356b78e0a529ab5ad39d02195ab615996ad02015ace2a886350d6d5ac62008426ad5f02b408356ada78a52a2882d1052d571dfc3ac56a980c205c2b53c0a7015a00aab52c2dd03ea1554382968b294e19c4b4394410b7e170c83b823f04823dc4a3b802901bd5a8e31f8220ad4310e4083569fa7720b9ab4ed39d05cd5a6e1848396ad330884aa783e8a91f0adca475697858e0b245a456958ab2555aa79c4af29e51fee3fd806102255a4e148828304395a460fc860e8e571cac5c8568f843a087cb46c043029d2876399879492030b1417348ff91fe24042664a1b943628742664ceb8b0233aab45c1f90c4a50bab3bc0b12ced496e337925aad1307dc01556878c6a1acab42c467020d5a0e3088222acdb1a04b36568180224fac1b4567f86de0dc40d35539a77e54e414e567d858e0b146a3567b83f20a72b3cd5fd044559de2318106aceb0a749df819f099959ce01180e2ace3121417186fcacdf172c266566d8cf61332b35c19f2b0159a6a5480990c220fa2b33c5c92b01599616d829cacc30b7c0ed56578196594e23b810cac8715fc36856358b6a073ab19c30b09f15846266867502ce08fab05c1f52b2d57f614881c6aa9308340e346758cd619d426645c583ea55222e0c5c10b8a1332ae9c4672c2153a61a094e8a85b1afca164ffb868e3fea9fcc05727f156ee28196608e9f01643a7431d868e0c72aaec4e32ab953be1a394eea5330d3494c540989e65022accc2d52b7540b623793b4a01713f48164fc589a6402a7d3cfa71f89209e1568826821711dc0855571855655c2acbc2b52b31537601e94dca14b0624852557b807255ea393c1250e4d07ce09281f2ab1b0abcb1854fd88f253f2a3ac2d128e941a615c9068aaff0acc0814fdf83223f7a8d9c05f2365558623495d2a50314549404b91807e2e42944c04525110f7e17983de8f47145c3d147ef80ba1fba9b7c69926dd40c62799030aa9f011caa7554788d257f2418c0651061137602384dcaa6b0b5c9cd883b08f253f4086864b01821022a96c3a309215426155848f27aa55c2a7ec2d70dcd53961598755273e0404acb94a8a9c70284a4bc2b30201520e0af9496a8eb11d4aa3545788fa0b7437c543188b21282a04c31708ce582a9e9c471091d4eb631b83e6a41f03149c850a388de123a84fc5c71f1f1c14a234f8d9f1e3e3422a4433a8620432117c83b0dd21b94219822f0f11426e23b80c70219422e247907ba8561b9a83bc48505c61be21fbc3f70dcd41a631886d8a0c70a9c21843d7808a0f5cad9505f8b4e1b72828c2e10b8e1bda826c66d29c941261718485288e1be42e194e487230b8ca84438f871e0e4422a504389da58ea818c0452a6940b626893ac96eb031c0648b74a04f17bcb29501b8ad6403e28d85cca01713fc34a85409fff106c35c4ffb80be0c723d3c7a70ff93fde56880a51d713fce0e682311a813fc6114815a9fd718bc36d4fc1a092409c1a0905e9ecb138c7b24fa7a036410c1a190208f5f017c3d74f6580823d92405c05f10153dc601094829ecb516c9e994529ec3112414687030df51ebe28787ae8ed71dac3f64f57a8121fb27a9d3e90da13d2604e8f571e923d4c7a4817717b2010c7b084e503823da42fc8f650972515c2d64f6589ca07040a68f690bf2157431894570b5d3d260bb8f4917b23da400894571fed3d267b28f49030a3fca7b4c04717b13d967a48f649ec305dc14282931ea6087c0e092609eaf3d5c04e4f5b8bde403a7abcf491eca062c83b4f4982ee114c142844105263fac2788bd90382010c023814d072a087c7ad8f491ead3d6e2fc8fa70d5a3fc27abd00b1ed206047ab4f4988a611047f5817717b2011c1ca8011008604bc9558ff71e92062c0768fc09e9300b47b096351e923dc41c18f690bbe3d6ca964ff7838213c42fc96330b5d3fae0bb8f531fd63fec7b484e50bf2145cb21855c9fd705dc7a981851fee13942fc85170aba1abc7ff4f539fd63d4c0bc8f568e571caca71500f8a3a075ca314feb830a05fc7f54ff783163fda805c18b02fe402a7fdc18703163d4a7fbcf69030a3fda7e2cfc520c53f7e2fc85172c9d3f16816904c9f4f17e427285ac9f2717e4272957e81f703e407d84c3098a00aa7b6c5190ba12f660e095dc813b0274834479980f2128e3a3873c86bf1e64a29409d813a3e4a19ad47328a5027604e8fa6817b05ec036409d9eda0cd4017804d00de114c2208399017a426c1af84a327b21d145ec8fdf0316422c7fd903105d2)))) (q (q (ReplayFast.packedGroup 6 0x1b7ac29c42106d161461b382f106161332c27c2cb285961361598cdcb09700540fb80ab2ef954661dd9518b04307e4c10584986a24c22b32c0f72cc9611e2ce9790b08b0a940815841b0824c541a2932eb0870d0c895584186960d4497f583f8fc62d3aba6c2a72e9960f6a498396b077501c18b872509e60882c1cc4e709d60872c1bc4e929f160d615282a314f960ce1659444b0630b2c9d4582f8572587436f508b88e2422ac16c22b0d32308ac15c1f7052a07e4b845829818206dac13d65712e554660fb9518b04b0b4c5f5582385920b9ac10c62b0771607e028958eb03b0ad410f5675856a59d2c0dc27f0df9606673b8cdb2b1a2b2ac0bc7552b1960569939343069644d2c09c4ef062d604615282a3054e29fac07c0af021960361528a66836f11cc0db810caa4b59b437e528d8d8607d4a925111a51a062c0c09110a51b4a340bc818522214a36946817f22054ade95b980d02fa0624887580da202060c94552b7a56e45040bd92e2b0170b149dc5809897612bc31f53a9854e4ea4b715807892202bc0875805858e5044bb48b36b0071eec249567399260ac46b04633803659ca311c6230c654ee6ac693b92ed1600626384b50c895abe17196aeae7f1184b9f4bc185960b245e057ff84fe1be2aeac0770b065752bfec2d321355dfebbf8840aff713b42d657f9aa9e57641cb57f788c2189c36d53c3ab324f0cb2157f5a972090a413c581104d5b3607a84692d995fce27293ccafe313d432057ef85c603d436182bf277e5db211ac2e32dea57dc0714201846a0802bf6c4810df55fae2d1862d0db15abe07b86c3277e5aba100c0930c160802bf4c46107c55f9e15d9684a7e301849f857e582fa44dabe2c483298d3806be282671c015f8e15386d0afc319a41de84048c13147c3045753814657ea375c6eb0c96073ab81c199055209f2b63c2d72ea6566a79fd09b01465c0c3b04eeda73e590a775c2d902be0b5c23c94832d8e08fa675cceb1dda34642c18f3e99d73bac2bf8cea9dd73bac68a505f857a417abefc2bd0c421b6abeec2bd05395f6e27885a8afb3164c2d1966cae530b8c36180f7277e5ca49ed57cd8cde5f32bebc6710df95ca62c9972887830f0430757d58d8a07fc14e57d3897e13142e657d1854a0b9abdcc10129520264bdc57af8c965ebabe7c2ad2c853fae15593c52b7909ee2308fea839f09ec0f881ceaf9b1054a6357cb858a0b2c72c57c990765f04aef57c7a09a5efe23297beaf8b096c1308ea2af87030432585b527815f062da81daaf7f1684b70c62d0dad551616e96e08dbb119436e86db0b221684aa257bd8a2a1332b9fc62f0dad5aae37f96f4ac630b6cb9f55d5abaa5aacb1857bb82be4f02bdcc6112e955ede38296f4839f08fc0aac155039d5ed60fe862307715ece0e890feaf6315dc1cb57af8c221ad2155c2ab014a0402b2bc2cf2cad5eb6af395a30df95eae336855eaaa31d540804047808e5542bd4c4e70c8118ce31984ccaf4f11e408657a5888a0e52bd1c7012d895e8615181b0acdf1724b37579f81aa0e42bcec4d702755e6e00880b6af330ae4bad86deaf2f087c021821caf2b08740a285acaf2711e416b810caf230ae431e84610dbd598e16b9662a7db0c4c05993ecaf1f117c1cd844b07d5307e60f8e1b04a630c2bc6c443022544660c091189dd71624775578b865a0da2bc4c1a12a015e1e04c8106af0b104c1db830927d95e0e06a95c4af0313b42d5414b815a052c110577f8e66178ab3bc2b72ced55deaef82d708f255dabbec21b2eca053abbdc4f10b555de60fa86350c4a5842a38c6c728e15dde1db841308be0c241f1577589ca1574bb9c4b90b555dc606a80cf00555dbe22f974aacf71b14b3d564b857218c4b25540b88be502abb6c46901ea4afcb94856b288d5dae31886ff2a8d5abe23286dd0b225ca23e9c467056e5aba2b2c6070aca18fa1f9c7d307e54e569ca976985460b9ab1ac1552c695d9e30880992bf55bb616d96ec935f26bc4d8802aaebb18dc231975ca58f11e416b939b10764b1aaebc2dd2bad5d9610d84f5043d5d8e16d823eaec3018c07155ad85b656b2a47c1f5291d59960fa9664aebf087414e8197825e065c0d8575d81625d2abadc21d09e25a3abacd67f05395d5e233839aaeab11942cd86deaea7210c3b2909aaea35aac0da574f89e24f32ba6c2cb05cd5d2e20a93a6ae93120c08957478ce20902ba2c5550d755d0e17393b92e554ea69d482e6ae830284adf573f89060364089573d8d0655f2b9dc7351085444687d818722215ce62e186f6ae6f113421f83e4ae6b0cb42055733890a4edab87c5112e1d5cc61d9843388ee10cab97c0512a1d5cb6152972b81420402b94c6c120ee511c24285192d9931fe63f8c3104d23a8ab93c0a12bf55c9625e84c30b995c8e00c8029016d5c8628e85ceae3f145c2ae56c78c960304b63571d8c220872b8dc3bd0cd21894b48571987f659c29ccc2d708f24e64aef5717868644a2b8ac1f504795a0e1599682ad870accb615713907651d2b88d4610aba5c3e28986fcadcf5b9c88c570da132062c7bd570b8a261a22adfc2b302021d74adf570987861152b83c47705ae51d40659398ae0b0b54acd420d841a0a72b81c73f2bf55c0641b873529c55bfe88c818525255bf615a8147015a086ab7dd27d01d6) (q (ReplayFast.packedGroup 6 0x34f67f28d3d0a3e38aa69ec05105e61b1c36286c3024e639c26684cf09ea34f47ee8fe70d220ff47ed4fe79fce42bc34d8ff09fb7014436284470d86113420486890d263fc47ed4fdd81d63f7269ec6c50d8634f484a869107fa41e269ec6c50d860d4481c902b04530ff4348404f83260a54147823d02ee34f4c73804f31c663f41148fd586960d4480e4229a9123d7a027c04f0d8a1b0c7ea94cb1ed63d647bb8f5d04521a2426a869302b5532e0758fd58d8a1b0c7ee8fe71fae3f54c7286910d120fbc349832b2996638269ecd3d1eb23f960758fd29a7b34f428c8f771c5703ac7f34d3d89f6013c0c98295051e08f40bb86c30a4a34f41148f511fba3f5c1a58fe50d1638ac3fe945929893ebe0768fdb07b63eba7f2cfd7069612bc27d86c5088e1b0422683ef0ce6101c19587a90f5a4f64400944b1fca18fc1ec83c51faa13542b34d3d89f6064c0bb8447089a543c3bc87ad1a7a0fbc20399091fae03ac7af590986560cfca44834b1fba638c0749493320f0f6c7e15489867e3dac7a8834301d23d747a783db292534f60bb84fb2a1e17543fe84af03261b1c36086c30d161a4ca448e2b1a7a07740f185ab01d63dac7b98f6f320713442ed853ca91363bc8254d3d8d861a2c349817709f6543c2ea87fd032638ac69e85d9291203ac7b583471ec552260bb854301d63daa715cf511fba0d2ca258fe90d3a3f9269ecd3d067e522269ecd3d1c5603ac7b94e2b8d861a2cc8399031c55641e2db8e429a7b1b0c3458d3d3207640c3529905a0f20d2c7b35903a1320d2c7bd5901a0ba63fe82083451ef563f67b3904b068a40aac7dc3dd0c7d63e61e28424b1ef01bc9fc58f589ee4a22c79c699216563c61ff90ecb1df1a9482e58ed8a3e100c34858eb8d4a4262c74c5190bad639e36386c5024e0bc427b84ccb1cb14042819004b1c7413c81783451ed540de26a84d3206d15161c084db0a8a0eba7a9c3a30afe3d4ac70c4d50686527ac6fc5030a8100061a0838109b651fc000945a8e570824395551188be54441f558a585966292c6ec5b72859636e16484732875549616c95249953158c65485130abd573e15c845b2b9d63663cb98d78f76123ac6ac0a1292e63469ea90a2b18700d426d8304827b00f4270813ca7570ad49d596bf0ba151f68a5947d266962d68a580ed24a15bfeb7f817f318539ae7359334b1671a8c35398b5067e62cc8a558b5a29651f61a493489cd74c6c1a09348811301bc0e68088817b00cc05e4e678a1e51f2708c4e90d4e1a8c98d86a30d4e452c35186a70aa262d4654ce670aa6139427585510d4638446548e6b184e4afc83496672f7e2af46db8ccd1cbe04c403b858322fd32a67088e670aa613942a886a70d4632a462496672f7e2f54c688c3a99531a8c353855109ca154c7338e1104b232a48348263189132a66ea96672f7e32a46e498d18b064da2c67d551107d3846733855309ca154435386a31c223984c6798d1180209346d458d1b19e15442a98e6131a2092460a58d18aa2096473058cf9cce1a8c353855109ca154c7088e610c9619dc33898cf31a2096462558d18c961a8c2a884e50aa6399c3538e111cc219dc33898cf31a2634e12c8c40b1a31544730864b2bd5633e6eb95eb1b9d3846c6798d11c22094c61358d183ea5af4666858126d1633e12782630c96305433b8671188257ac62558b7854e5aeaaf5c2cb08ea57acba64e678aa6153c2a898b7188a098c73358b78d461a9c274931b0d461a9c2a898b6b19b1d54a4b58cb88e2562cae058c984c63212c63c45707c550ae2398491285653f2c62c175030a44d2c61c17922116306225843d07c53b6e68185891db562fe22b83e3317b110c250507b88e241eac5dc45f07c562e695e818522955e6e00e979ab16f452cc5ac345316703ac99a948d24f962c62bf9368a70715fc9c158af81fe4f5424658ad818a0b3c0db58ab88ba041a9d3c45708224e9ab3cc2b5027e59e2bd8c7e7273e58bebd8965caa0b58bc2d486c72a0962a6a4b94eb0219629eab894eb213562969e9908b0fce4e7cc51c6972dc50dee30a86bd076611bc24587e50fce1cfc9cf83cb27761b2c137837b0f15628615385812b565da2c4fc63130bd62762f287330fd5626e2cd9890af8f1bfcb9f90770b225f1ac4cc59b0e021b5ac4bc2e10ded625628a8224b12750ac24958918e165cfac26c5912b0118e62d086390dbd5726ade861d2b915fae16a908aaedb0afcbb657d5854a6132b33c2bd2fd50f060d1966683ff07fc1e0422f85a208baad8c2a72b6150962a6942481f303e4bea488d85aa2232ad0c4712b42123ac47c3ff30d9623661c8c132e0e2c32c45c2cb058e0b146a75889a23e0d348a05887843a561c10d588585624eeac41c47108e62c7ac26c2af30996206a088b50b0ff147c348587dab1a32eac3dc47108e611bc5dd58798eaa538ac3bc4f3063d61d69e287e2b0e70b2484d587180c25252c37c2e5053961b6031833ab01f603c248586b8a461332c34d2c710594b760c4817b25b9610e0c5817f25c56106c209842b0cf0a94a1d5843a23e610c8a05865895e0ceac31c44b087a0f9ac30c2af0201617e15c86deab17562c421507ba0f61242c2ec47127a60b2cad0d5a10fc9616e144827f0439616623882cb2875615e0fc83b88123024405b585588d2) (ReplayFast.packedGroup 6 0x3d7c03184d50a0605dc7b383ff02b23ddc34c880f0a7a0cfc7ed94b71ee5056636286c30a3e5234343833f0d26150202fc4d50a0605dc02f8343101e3ddc0ac94bb28963d9c7ed8f751ef61004a8e8f7282b313541a1805f101e3ddc28186c30ffa1754a2c81592a1e0cac0e4822707de53346d8415b8f4e05dc18e815b00a60d2c19480351017540cc7043298696014c2809003065240e44058b910a85202e1a580530a021b0c3fe85d528b20564a87832b0392089c1f794cd206a202c7cf4329a9be51bc410415b863a1e9c0278177024e0ca4801805102b6537c2ea87fd10420d4c81248218a0620845c8d4cf0bb238ac819415ba03a1b1436190391fca100c28f948d099e1a4419f822702b50ca618e804f02ee13541a883291a7a2e449ec87ff0a82637cc72833d202d2e460bb804f063a0ca469e83511c123f9c6fc901517223eca6fcc35109aa1b14361805102b6089c0768df91f721004c3f4e0989aa00d41a8945b06ea159c1e28177009e0c741948d3d0d8e1b040938043011e3824028815b044e02ec0a2813f0b623e848298faf1f113e8636384510536111c21f82f32ec218241ff90829c13023c02186c708a20a6c223843f024e401480b82f30c12051405d4d3d86a2135414782950c9613fc11f85410ffe1ff49ec85d529be401480a8063172240247d983ff281d0ca61a884d502ee1b1436084f5065213fc2a087ff0ffa4f642ea856729be0f1432382191c110ca627a835109aa1b1c22886c50536111c21f86c1024e0ca417984cd0c1213ec2a087ff27b2159c7f383c50432191a194c35109aa1b14360900520b2637c3ff93d90ace0f147d0904a863b1e9c02781770d8a1b0436181270d261a6434d831d09ea18fcbf883c504325cdc69e83291fca0d442b3879d0baa3f9c200868b0d0e089c27d851f2e5e40127f3c0ed1f993f9636384510536111c21f9039203a0bcc3044d3d89aa134482090330bf638aa194c177009e1e9c34986990d360c7436286c12fe2086427a863f1c120d2c02997370d2605dc194881b893e1a3a194c5010d261b0cc79840106521a2a18ec6c50d8640dc84090af21624054200929700a21a1c854851f20ae0c7483747a790361e9c7f28d3d1f471a6c8404d3d9a7a206c3d38fe502ee40247f38fa309a642027d1c34b31be200412295851f453f966fc83e11fc93f9e3d38451088e10fc2268f8c9fcb13dc36286c10c8e08646fcc0ed1f7d1e9e69e881b0696014c27b81770d8a1b046fc87a7202a0f6431f86ab20311e9ec7384fb0f4e512a704c0ed1f6537e640d8d3d31ce13dc36286c11bf2146470483d91f431a8431f4e0982ee0d2cc7384fb1c1241b44058fa09c130d2c9c287fd289642a4b2a8f989bf334f440d834b00a60c84c7384fb0a4e05dc36185251bf23824857944b0ffa17540ac81c903da174a704c4f70d8a1b041ec863f0d5642ca6fcc34b00a61b0c407882109a2134c2ec8e2b0ba642840ee81531fcd206e69e84f7009e1b143608f591ece206c1ec863f0d563dea40dc05f31ce05dc14382951eea134c34d8fe529260f141ed8f4f043e082426e81e91bf23ddca428603103537e636086c30c9614642008f731fb6381c6e08e092bd637e27f2c05f067e203c7b18f771ff614647b94db19ee6202c7a64d3db1ce13dc17886c708a20a6c223828f087e0a540938d3d1eb23d7c304851b047e3ddc7b9822b1fb63d9c143829531ea0d6c7a7949307b23dd410f820909ba07a46d84d3d9a7a3f948298e2b0bf641727f2cd3d1fca41f40f68e2a9fcb0a1c14a98f506b6524c1ec821f09ba07047f34d3d82ee34f4027901300c63f94c73844709ee049c178843f0d8e114414d860909a213ec841900f2011404e26881771a7a639c27d804f200a0144807905920261ff42ea950f044e412c361840131de1a2a809d8e709f6134480790590a324154add9903067e1a6ca49904b07b2415a807c6992982537a69ed8e705f21764715900f200a414c02884d10bb6415428c9059101e0cfca498d3d07b603b47dc500fb1ce146c17c900f1a7a63d40768fc8a01f176c83e98f51fcf03b47e34fe587fe0d6c19b4fd78d865c927d7c02f09a258da3a6c38728b5013e0c9804f0e9a3ebc7ee4fd387b218fa7d7c04f0e9a3f4c7f28faf1c561a6427f874d02ee537c2ea87fd32063f827d7c6990e9a05dc2ec8fd70a860cfc1a98351204a524c0758fae9faf1ff42ea94df1fc93f4e027874d02ee3f5c7e98fe3a02617d480c4fd39fa60144410835301d63f627ebcfd31c563f5c2688fe181d63f827ebc69909fe14f43fe85d51fae537c7f390129faf3f94028880e9fa71a6427f85d91c563f5c8088fd3202613447f385410ffa51643f78fe29fcf0d2c7f1cfe720093f5e2ec8e2b0d3213fc02894850baa1ff40758fe31fc2533c1a58fe71fad38ae36386c11c553f9e36386c3201d34f6825902b20fe146cc73474d832605dc7b58f591ea21a6469e8fe71fb63dcc28d8f5f0e9a52247b34fe782ee530c2ea87fd00b61a6428188210a7a0cfc26a84d31eba3dd4a4983d91ecd3f6e36386c10bb2176c7b78e2b83825dea69ec177298617543fe85030d8e1b14361812731ce3d7426a98e10a7a3d7c2ec82f3099a13c47b785db0b9a3dca027c193052a0a3c11e81770d8a1b0c0278d3d1eee147c34883fd1ecd))) (q (ReplayFast.packedGroup 6 0x1c4a2b3c15110160f14027937d20de05047b1839b8ace0e6a405c04f02a24df469e832102821b047a7906f1ec6014c01a8f8b1f8e419c1b38c3f189218544054fc7809e4df483781410d8e1b14360812709d63f3483583871f923f1a7e6c4eb1f971b1c3608fb30b513f2662b88d1189e133430a854b18a93f1e3608c3f189218548308c470d5e41d23a6c03b0e993ece2fb90749e9f054469e8f4f07020e0c7dc8fb29f8717dc7cd4fb989d6050436386c11e963e5401a85a90bd655a47cb4fb38706013c9be81411f0230fc17f8f991f223d2c34d805310153e0619083669e9f34f40278c4f1a7a013c46886c118ae050461d83210d8e1b140938f4f0c2a31541b384eb0b153d3e0a8804f1a7a1b040a0937d0d8e3d3c84985011f02428427885a91f32176494c4f8189aa14042f0853f0ffe1ff49ec945900013d3e02788d10d8e1b141478295024e13ac26685170a2608fc80a90af0456305a0a8c1511f7a3e0469e8141009e10fc22683eb2e6e13d47d98f4f1f853e061c18f809f671ab43618c3b18aa31642098c510f3e19447e64f4f8d8e1b042808f81253217642f085a91f8d054669e8fbd1f723efc36286c102a218fc3558fd082a33ef41908141009e1b1c36282870d820a540938fcb043e3ecc0a88019099a3d3c1b38f812caa14447e44fb9809e0a1c21f86c1052a113427884f52eca3f1c7e583eb0702313c62b861d180538ae27a8e2a9f67312461f861d18013ebe806864b051e0a5411f817f045630827d0c6c70d86075cb904f89830640627a8c18b1edd3d360bf94de9c57013c36286c126fa5cdc31f4e099d8a16dc75f4db18e263dea2c5c54b0999050619f858b280e05046d88349068a40926d8cf6306823d720a0c33f0b16501c0a08f5f203a0d3c823458b867e162ca498d3d88a210fc1ca458b828236c4c7e858b009e0cfc69e85630d5e64026d8cdb10b160504a578df99bf2412a6d8c58b067e013c6d88d3d0ac537e67b3834920c134f60278451087e34f4aa783949b63162c0a0804f087e11346d8804729c263f26d8c287052a18dc10f4d3d88a210fc2cf83988b17162c0a088159ed6413c1a49066900b3f547af83431eb9162e0a084a9a8d23d8c1a59046828312a469e8159067e05048178531a80e14be0278451087e3da41cc41419a7a0cfc1a981410a6214bc0c1858b0ebe400a2c5c12709ee1a3c803453186721a6422382f3024e10fc3638451053613dc304907086731a4c36286c320561a6419c90388a5f4094c73851b20da639c27d804f0a62640c2974531a80e0dd4027954f03521ffc40285310ad2176c2c54531809e14be7b4906a828334f4179833f0d8e114414d8447087e049c26785310a5e1a3c3049007204a013c1478295008e524c0a0863707b208fc841852b8456308a254cd3d02b20cfc0278f6b1eba553c0239407292612a429884d109a614ac2978f6f1eea167c31b8c82895334f47ae98e70a363dcc22382f3024e10fc3638451053613dc3048f77067e524c1e2940706ea013c02382032a9e06a40ac8f6b1bf212a42558f630bbe3d9c1ec8f750d2a187c40a88070b1636c26fcc1271a7a3d7427b868f1eb2639c28d8f73088e0bcc21f86c708a20a6c3048f7702b23dac090833f29260f14c7384fb009e011c1018f6707b23dd434a86030c3e204c39085691b633da47b74d3f9eb2146c7b98f7705320a3c14a80631ea2091c0ed8ff31e9934f669e834d06a23d8a69ec1591a7a3daa0acc12709d6056269ec34f20cd08a636286c30a3e08a25c8c6030e5520be01a952e8d1f1b1c36282f330d5013e0c6804e8a7b100429e4567a79e0ca229ec6c50d86148411d869087371404a2543398a3e0ff4343432989aa0d442b3431d86a240920a0c4d320dd017e9e798de809f0a3c14a804f00be0c740c9900d06520ce411f853d209e05043478451087e07041cd88218732501a407c7190d650e6e1ad907882830bcc19c909504561b1c22886c5087e1b0c093902f0d1e07a40a081c103ba1334846839b1f22146c1c38d3f212238ec2db8e348d1f0cac04781530d6e0ffcbb0453d82ee017c0c9900d063a0ca419c909529be1de4122805106421a3c81780350a791a3e0c9805f063a0ca419c907906421b0cc7385250d1e203c0ee85d2901f1b0436180ed1f86054c35987a7893e1c62347c1e90bea1acc0a9832a895b17bc7154339b1d641e2194c193063a017c02781770d8e1b1436181270d1e639c81782e906520bcc26684cf09e213d40a0908d21260ce4201868686734034090828f0d820a5411f90950a1a08aca6f86970c061dec72d8cc70afa12b2194c19300be1a3cc73902f201a0c740bb828f0d820a5482798e3065208fc84a83390456537c27884f5028a1dd4846909327b21a5cc618e5b0c3a36ca194c6c50d861a1c34483ef044e0ca2347c31d00be064c0bb84af0672147c28c904f21223e44b2a90668a7b05dc036833f31c603b4a49990720f1022602880888673017c0c9900d063a0a3c14a823f212a08ac84c868f20ce391436286c10d2e424c83c863f083a0f64417834f205d0cae0768fc286530ce4733431d80be064c7b5415b88021a1a0acc6c70d8a0bccbde405f809e1e9c0ad8f591eba017c02b8f4c80bf017c7af850302ee1b1436181590ffa1754a42950f1eee089cc76415980be) (q (ReplayFast.packedGroup 6 0x41bc34d83270002411c0ac9067007e41bc34d902509aa050436386c30a360c0409085d90b9e075c7c5900700be1d32090c001208e05648338301007e41bc34d902509aa05040908542864f41b480581218ffe4f642b3403f8002411c0ac906705e6409436384510d8a0a6c223843f024e13d43478609099a13ec28d906d0bb641c480384d50302403c7b14001807e000409090670603062c7b14121800234f42758fcb09d600041938d3d02821b1c362812720d60c0483685070ad20fdc26685130a2e41c48038f8b0242136c17586c3070e1d343ce94590e42399c301864f0cb2418483786ad1de90fde000906b064e34f47c58387134d0c0600083010be241d2180c6c70a221b0c2e640018d8e1b0c00083010a2217cc2e64301864e0c041c083831a7a0e6c7ca430180020c9c69e83f7060201748468fa1201a136c0a094810f523e449ec874c86030fdc69e832102820c0400083f71f4234f402e803f0bc240440c18f6e87ef00042fa83f70bb2050484c8f7d2a3605421fbc5d9000217d4193803b1f550ed628084d52cbd016669e839a80770164a7440018076000401f83b50bfa42b21dacf730316424201dc001064e34f402e909d0702136c0a086c11f2e00ec3a687a10e8e3ea40378ed11daa160403d430186ce3ada000cd3d064e0c8418080010282235c02e908d0bbe0d9c75f405d8d8e1b04bed40019a7a0e6c69e8327060217641938d3d02821b0c40583811dae2684a8d856909b6141c175800128fe0c943ce805d08ea202439085bd0cb20ed416a83f690170c9c69e832102823e541c183671d690c0636386c5024e13ac18084cd134e0e041c1880b0d8e1b042d48f94860313ac0a086c70d8a1b0428b88cd0b52235c80894810f524f647ca803b07060c0475a945b0a960f1426f863f2141235e1c085dd1da1233627581410d8e1b1409385d90cb60e041c1880b9f863e52193cd3d0d8e1b04405902f09d60c9c81985a90bee4102193c80b205e409436386c3064e17642ee96452069196e7688eb5134e15242664327901640bc275902502823e7c19387ab0f82196a193c0590d8e1b14361948128fe0c9ca5f900309f6142c1f7903528ee40e42e6898f0aaa1a1a405d0251a7a05047cf81510f561f041cd90330bc2196e7c38579870a0eaa1cdc6c70d820e6a0a8c059298900fe01f8d3d0d8e1b040a89033073713c44054151807e409469e8141009e05442c58c3a82a33e0401f8d3d0282013c36386c50d82049c2758c3d0af2054481c8513099a238c468857f11b90546275803f204a013c36386c5024e15e40a8839b0bba40d42888fd709990546093804f007e13ac8128d3d064205442c5c3851f0d15e636386c50a92235c266439b873623742c58c82873715542a488e109990546349864b0d8e1b1422386c10d8611344688fcd099a101420b8f4f208100fe69e82eb0282013c36386c50d821b0c0938151007e0e6c26d865b09d623341c08c3b18ae23444678c5928b613343ce84fb0a961444289854918aa314c2ee85792156193439048cd82a203b47b1465b8736054401f80991a7a0504027843f0d82113432d84f507d6233428088d920de0f246378c4f0afe536246cd52f279e3f1a466d06721260e041e48c4e8cb70e6c26d8151007e34f41758141009e1b1c36286c10d86049c46c88cd20ce0e0462b88d1119e3164a2d8c530af213343ce85dd09f61754848872128ee146480690950cb65272466c8d9073634f402788cd0702178462948cd8a020e6c26d8151007e34f41758141009e1b1c36286c10d86049c4668f8b0bb60e1c3a6906d18ae23444678c590f3a4f642bc84cd0ffe1c8428c98e10c9a41c246cc39b02a200fc0a085d9119a0e6c69e83210282013c7e49066919b136c280853f0ffe4f64a9785678e9a3e2a1cdc1511a7a050436386c50d820e6c83584f10b5217647d990670a0253641e283c920c241bc256c63f0d5641d21cdcd3d0282013c093839b095a13d471586930ace1b1c36286c120fa41e42d485470aaa2334266456788a2111c21f844d29de3e32256c15101320e6cb9b8d3d064205040278fd51f320f241b28c3e8737054469e8141009e0e6c2b384ad1faa3e641e48c3f11b23f947dc908c9fcb1b1c36286c1024e13c47c884cd0a9216a27eac099009e0a1c21f8383020e313c0508a5a895b34f41cd856702a2013c2808fd507064a6462785df079242a425690a09fab05441cd85670a4e0c840a0804f1f320f241b38c3e8acf1b1436084f50c7e1a4c35586ad213253bc7cd439b82a2026469e8141087e11341f584f50736013c0a08fd50ace3f6e631842118793f562098c3c8acf013c2b38c5d0d8619446334fcd98b21944628456789ea1b1c3608567101707042d845678d8642343cf839c87370f1436386c10d861404a6c85d90b52429c355871482a334f4027856702a20e0c62641518ace013c0a8937d089a10fc40583e31a7a0e6a7e4c38106ce30ea7e3c5010bc252ea1cdc04f26fa3e647e383c502823d2c1cd8f909f8f3ee42758141009e1b1c36286c10d86049c1c08c3b11a231642108413083a133462a8c510a26152432887132165159e027815126fa113421f880b07c634f40a081270ace419c2758fcd20d63f1c1c38f8a9f8f1b1c36286c10d8630ec4688421083a133483a8f4f8a92) (ReplayFast.packedGroup 6 0x131c178880713b6269ca21863f0ca6270a403c3ab0e9e01dc1789313100e07ac47a48078d921c723a7c2f12626409481086088acf159c3a6c5cf131d1d1e04c94968cb71ee41c445678756159c4e746538c2a4c422b3c2f1093e4c4a1d5c98f0566173c1d585670e9a196c3a786530e8d1d3e15985cf0ace1d3432d874f09b51d3620d84230842281c3a689ec8cb7162c2b385cf0cb61d3c40389ed13d625bc3b09873023222b2403c5cf0ace1e8620e89ce8e9f173c2b3865b05665d04508874d87665cac05087178eae1f241e6465b882e104c50f974113d9159e2e785670b16196a2b3c5cf0ace196e3f3874d0b7a106c32d456785e24e7cb2e8577072e269a1d5c98f0b9e0bc42b387170e8e136c3a687e7273e59742bb83970af2263c2e785670e2e1d1c26d874d0fce4e7cb2e87552afe05643d087c10bb20eaa3a6c5bd0826270a3a3c5cf083a193c4d544db93da136c4d847178ace263c2e782b305e20f243f386530cb6106c2de89b12e561d7441c962e8cb75d044ed45bd8b7a123a329c5cf0846193cba089b48c9f116427a4609892e12749db45f1a9c626aa2e7c2f105e60d922dec46f1391162e1598755273e5ba4abf4579934e0e8c4ea45698eaa4e7cb3494968acf0e0c1c096c28a874f14b2e43c98eaa4e7ca4b83c9295114f617882f708ae14f41f2853f8c220264b56453d85e20bdcc634531893614be361847d276d13d617a82f10729136e17a82f108be0e52183c3c9060d13561a984d5006a516c95683f689a3389c1a69532899f12bc25c85ac895b028c04f8a5e87fb30140508a5487ef01341a9806c8737014c19ac03306690ce626b853e864f01bc3a7430581da4932180d031020d0a6e15885810da1056626d874c82830e8c75a4121873e0e94768405fa7b64afc22d811c807f01041824001807e0004830404f8ce61012000c03f0002013c8374001807e000427b86c50d820f64256404f8002013c0238287052a184410f83db02b10176614824f182d016634c9082807f016401f8001009e14c47b4905306b641f202cc03f0002639c02783210a6214bc7b492571ede3e5402c909d2caa3d440bf908d0a2e404202ccf6f051e0a54288851d0a324234c299011047e0e740c5982c807f00fc00098e709ee050436386c5024e14bc02c85111e963dcc1c285dd0cb50166000852f24ae14c401f80590242017c02e836880bf10741b4405d8d821b0c2108db080b30004298803f06b63d9a01fc001009e553c0f5803f0002639c29880590bba017c1b4851b00b9017e288907e80b300fc000852f009e14c402f98e709ee0bc4223843f0d821b0c093829b0a96016438a84a085371b1c228829b088e10fc1b4868f0c123ebc84a405f807e013c000804709ee0bc436384510536111c21f86c10d86049c293830106d2017c30484a10a5e495ca0b8714860314c4000405f888e0004178812709ee10fc36384510536149c01f83690c1217842bb804f008e1b04361839924ae505c389970d060100fe00098e7009e1b04361803f06c20d6c02f851d024214bc92b9853083a1c4c19383011f124262193c5e121310c0662983851f35056629792568243000402781eb2a9d017e000803f06b60d842bb86c10d8614bc92b9853083a017402c87170bfd01762f085dd2121016636186c10e263e6c1c28ed0807f15dc0008451087e2082000c141009e049c01f8d3d00be00040ac805900ba1d0c29180650d1e133c27a92ab0ebe4fac1b583fd083604842f083010672079478a43018bc20e04a95882e824340bc8499091212a0ba401a838128b615a42828603280a26843ee405d80b200040ac803f1a7a049c02e902f0702048417986c70d8a1b0c28d84cd278e17d484c41219f4a403414c828f2122076c0e68d6a80bb016402f803f0282178402e90030a06060c02895bb0ffa1754a87858b044e00040ac8d3d0282013c3618c3b18b20dac114833920723154330841b18a1017602f818b0282017c02c803f0bc220bc9ec87ff2b760e0469e804f18a652ec27e8fe280b300fc02e805920660e0c7ca405d9a7a01741cd903280bb00040ac8d3d00ba0e6c846405d80be00d40008159007e01741b58d3d009e1b0ca28879d27b217543ff812118b2016426a81210002017c0a083012022140c02898df2a1e089c329822907390c06090800100be0504093868f09ea42847e2839d0a7a3f82090c18b00bd0176000815900be34f40a0804f18760e6c84681830ebe4042000cd3d000201741cd905280bb000480e805d209e00fc02f83671a7a05040278381031630ea02ec05f0002407401a803f1a7a050402786c70d8a049c275805d20a6136c1c0945b0f42201c18081a9064e41542888121099a17644c5946120ba1abc1b243278bba45ea180c001203a00fc02e90530702017c01a814109b6516c3ce85d509d6013c36386c5024e555c00c84cd0a26145c82c8f4d2009017e000805f02b23d7a090c6c70d8a144426689b30be2417202ec00102b234f402e85f720b9017e0008f5f1a7a017c1cd8f6e80bf017c179803f0282013c36386c5024e3dac7b98f5d0a36133427a8f750d363d2c2f084d11c4e4f643ff853b0a063d6403292aa80bf00fc0a08f6b1eba3d2c71387a10f8217742bc403f9a7a00fc1cd906a807f4094000904702b2419c26a8141007e))))) (q (q (q (ReplayFast.packedGroup 6 0x3e1e15298da9ddb3bb43c949eb860e21e22b4c2a729490d0e17982f10ad2580c1a1899186964472396c6af0d4e41da2b4c2f305e24bf426d9328815f2644057889e8997132c17982f113d61cb42b4898e93d73f842658f8709120bcc17889eb08493f867f084cb0e0a27b47cbc02900320bc417b84610c5e3e5a7f2c7b90fd53f862658fe11f0f1c147c34fe19fc204544544fe192d23f947e4c2c9036d02be057987291fb031c0db44cb92d2132c01480211f923f84380976d1a7a120406f88a9057e551c23492bf0b3a23f40834fe5818e272247ec489284249f47f180c711f93f8e15194a49f130cfc7c44fe193b63f2408a8969115211cc4f0848f0fce4e7c83196e30d9e09444e186111252523c4a24fd7854e636a7ead8170fcd3e9607b8fa49f933f244f64fcd854a12347e5d3d52e553f26244811d01ee3e94435870112d23f243aa87e713b609442de944112893f264b4939308c2286a7e3c7552e553ebe17195f690933ebc4244fc5ad620e427e1d56d0fcd3f0623988a89f7312349ea9570815f02bc2464fb385a6629a7d7c30711813ea6285946a9f4b1b0cb994fa1aa8e17ec36f4f9f8b3a55827cdc59b2ac13e5e3f080b507d53e5615e859d0db13e3615e95929f170aacacf83ce9f1310b43964f87abee0b8c179802900420bdc3829441090219bc06e840e9f030bd4178846707293df6325957c9ee702ec0834f5f857e041a7a8c14f04413d3e232964a9d6b18c4733c2b9043d38ae0fa82dd2e8d36c617a82f10b4e4f4269ec6c101ea11a49db45b190ca220c26184b505e216c442787e30b1220dc99291b50f760e0c2494c51854e240251bc3071372130c25a82f10b62241c03b958d232a46d43aa8381100d287e09f8220935702844d54a1b8142270a503c471306527fe18380a113fd27b64df886a93d715541b349bf860e27824cdc2d52b4121ce43980c71091202e26f841d1336202c43049b58596422a4d8c13f02be069a4d7c2dd2df12686060939092df0284c57495b8e5a24362e7895a91c3173c470447f85ea0bc44448307146e116cace847f121a231c16493b92be626fa491c449094111fe22d86c105ea0bdc23f490388b611f438184a091ff03d422e852e91c31cb44c7447f81ee11fa46ec8dd1366162448148dd8afe160447848db90ba0c1c4c148d788b6233623d84a088ff11fc22a48adb00620da410c7c707991e9631782f105ee5fa22f8c4810be11cb617982f10e5a447c895834122691cb617982f10e5a0d241a792fe8e5b0bcc1789309068a4c9a304c473059e603a2b4c55506c514f614d884e87571164b10430787560c1c26fc4df05e60bd417b853d0f42127c24a849b0682416c82e84548a7b0bcc17885691f8214f22b4c2f305e263f229ec2f305e2182473544df85e60bd417882f7079239ac24e849731fa3f0422a43c985e2127c24a849b208240f49db430787560cfc25e84b505e622b4183834f06820d341e49133119a44b21e4c8ad07560c1c1a0834f05e644aa183c8ad10420c1c1e444db86a25c5a1e4c3ab0052008400c82f1004a0f2417d89af072e15dc3a743c990420acc26184bd096a131c26d83c90eba20e43f1964311fe07a450d43c989b6208426184bd096a131cac681e711fd0c1e0bb82f109261f9c3aa939f079215a4a4b957f2952597401b84df0aee0e5c18387a50e5a04e40ba9571124604fc47881ed0a7922b617888ad26260bcc97e930907560cfc25e84b5223a0d2c466930a915b0eac17982f1115a235c98088d986a6446a46bc8ad05e20bcc1d592ff260e12d419f84bd119b1abc2fe855a915b0eac1788349224e0eac1a3834905e244841d588ad06920cfc25e84b50d5e156c2fb82f122460e5c85d8385134d22b61a482f1223d20861d588cd067e12f425a82f305e2208489a911d227e44a41a188ac90430cfc25e84b505e6235c1a0834d225644cc410912c91af0cfc25e84b505e60bc4893911f22360d1c4109120919b0eac19f84bd096a0bcc17888d7119a1f9c249834f06920d4c98392ff10424c02466c3ab05e24e7c466965d0aee0e5c03588d091af0eac03588da919b0eac19f84bd096a0bcc178858b0ad24c4c97e834b261222b6b0188218d5e15822a1c543292d1d36c3a958c8a7b52a4308949701321b2426184b505e206a42d5958d053626ccbc789f284fb048c092827c878f1e3cb2e43ab87560f1c29e874d101627b407e8029003202dc0509244901714f41e3874d13da02841e3874d0a7a27b41d5898f01fa0bcc014801905e256fc50f80b724961abc1b3474d87561d343d0c49f092a126c8399075276d1d3eb80965c8ca707d4a7245678c225ab229ec5670a7917c617982f72c99159e1e387a1131d14f61e3853d139d0f1e1d58493078e269c17897b0878f0f1c2b387e70ad31d549cf957f070e59722b3c3ab092511aec3c87e6878f0eac3a789cf07560bc49898567131e11ac1e384f5087215a4bd884908ad30bcc17b846f08e2272432989e688d70eac4c782f305e20bdc210856906c61f9c351849108da11bc20289c8878f0eac1789021204a1d3c07e80f10d921af423593b708da12443f287e70eaa4e7ca4b957f295259742f8837f0f160f1c4e14569884215a2329c41b2c99159e1d585670ca655fc404c755100f1f9c24946538756263c36484b505ea) (ReplayFast.packedGroup 6 0xa400c82bf08d213d4b6f8f7285e7099c4ed4133854a3f2a01dc8e10236126c24a803b276e1b044f6403b8052006408d80b7015e176417982f110d6270c0508f9d1f6e3ed47dd803b1efd02be0108133015e238424f849b092a14bc14686fa815f270c0998021098612d426389cf004a02bc38e863f288e047417a897b12fa260c7c086150b524e0c4b042f58042511c01284871f020bd2243ca271172289483184730e5d0bd626184b50b520084a23802505ea22f446088a30c2a4e0a17ac2c9315a15a40db8955018e510450b40af939e04cc0128021015e0474b3885bd139e009401096711f8a256a057c9cf026600947c48d3d0902109c4868133139e009469e82f5090211b408a8f89015e273c09980251a7a120421385ce868700847b08ff2826700a400c813311c2046c24f849b092a02dc1a18a1b10d50d0e7e88fcf276d04ce4b489e705962364444811d1a7a273c46393d30fca1fc49cd883b0e6e222c2438133113e21f41a18db12ed223d21a1c11d057e11a425e89cf109e077cbb4834311dd21f623484c3096a3e0420d871b10fa077c2d64889939e04544448471111b22342474889822a222446493930eaa0f24a2f48d992d2236446dc11513d923664e788c713c222a4468c2c901b904ce46389170266550a183c30701fa00a400c82f105ee25dc4c489830d821c2c23083eb12f6026405a947502025bc449f82af121e4ac447548c98142280a458c47d0de9227e17995c10c96102c0609391115122363f3875510d65cb44e1456183da158243ed3db0dae0ae4c0042f58af236c417a45bd84ce093c43e8951054a1a0c2de8a110fca1f9c9cd875530e65cac45e89f908c23e9242ec2dd0df504ce41d891902662172445d59913a9220e238959890e70b54c6e4865818a1822430d58b2a191e8616b909a8b6322f40638a108a8b5b9c0bd818925e114c60c58187221112f625e84b52c72156a17ac2f505e20e54494839688ff0abcb9543c988e2279a1d5c72f0da1087e1a388d8826716dc48940218b62273c08d821f004216c44e785ef075500864b485b1139e23843d080210b62273c08c821f11c216d426f83c90266107420b842308fe0b2c298883f10861d543b28545070626ac4324545859614f423c810d308a21ca29ec267117914c6aef86e908ea22c2099c99f1316218444f8383054a577cb9d81028043220c10f85b1139e1c2425a802100320bc42f785f303da07ac955853d029e14c44458133070a0e048c9918502fa45da099c019043e07ac25a81ed029e008495585f305e60bc44788133252a0d9c4c541338b62087c2ec82f305e204cc0d7888d02fa46142a29186911b16c410f85d905e60bc48c9919b0a8b0d042a245318b62273c470809d0a61222e46888e30b122322441c5b1139e1e84470485dabbe223437445b18b6216d4c2e8968909f269c1cf898e909345a41c192148c9f63ec10d45b1843e132c4f34499901255c210fc2f505e2087c24c8465072912664df821f1f0221aa10fc499139e15e410f4499ae4a23fc327886b11c2126421184f593b6099c4b4449991c25c9410f849909ea263c1d089a689eb26cc27a89950b6212f425a82f305e2107c22b855b1f4e14ba2d8c8ff05e227ccb9180a105f63ed429844f5917223fc0148021083a105cb9189f301be283405080c71f5a14c224cd7251fce238210fc49909ea3fecb9288e1043e26e429ec45b1fe60a149ed421f843e13d47fd85b5139e16c429e88eb109e3e1c445453d89261fc439b87e7273e14f4424875505ea0bc442e93d12005217617a82f127a22172424c8db1092241c43cc2c92ed116c624c84f51ff60bd417897570b611bc6378869b0d2e4dea378d38b0d324de22d8d2bf11ba4d5a10fc4991ff65c942da8119139e045424987e7273e1d547d285b108be119429e8883043e260a29ec9eb060e14f22d8cfa50b62118443c449989ea3fecb9288e10b6a1bc48038499139e2514012871d08c2119443cc4930fce1d5442e88f910f256344d5c9ab272523e6427972d11f1400e24987e70eaa21e4ac6900490f321e48018fe090bb2174475958d12c1401e3618fa5276e03d404e962111ba1c0c4e784930fe21cdc803897b11d6160c4b05007a00a401c45c85831115401e1648f872ed2213a802c8651f0e228a27acffb1252130c25a84f50b5924a626184b5125216b2801c8790b0621924dcc6c308fa126c26184b50b560bd417893b7013a0e4c46ec8dd144e241c2c189b89ff7130c25e81df0ba13fce22d852e9fcf126c7d24fe1b13a124a51bc2d72b4116c651b85b09f83580498e49ff85725732402c80531c526c615795d4929b028492848c788e211cc4634945939e00943788d3d0e3924a623285aa846b03b490d4025804a00a40108391022a08d437f89ec8be30a9cb21421f93fe4e4a06ec2a728890096012896904b624a2012c489004a0adc08e4025805200844a686ff01ba1b0c26184bd096a00a40108019004a0b743388e2b282a07d406f85f1082a1aac10f821d2c7a554c4d8928c81bb03747e08944929b00a4010894d05120b7406e8fc1128a5dac3f097231d693f0617982f7090219bc207494d80520084afb80df1c5612244a2976b023925167e088a9128a4e744a6494592d2251462889e0929b50fc4a682c9127d2536a1f909b1299)) (q (ReplayFast.packedGroup 6 0x194287819102ee148c295852f0aa6420c297855321020a54147823f00020a1c10e9009040e08ac6d44553851e0a54a46823d065514be01990812096559c02994728a570ca403285fd0d821b0c35487148a4737e419480650bfa1b0436187150bfa1454aba850f03221b1c36286a30aa63dc441583ef2102420c3fc90088a1f17f4a8585630d52148c295850f1bf20d3c940902a8a1f000414a8287043a42040c2850e8a5700047fa4523aa16418227ac3811875082600084f51ffa08247d844f5840e519a269c4e50bee16aa195c6a30a5d0ca60008ff900ca3dac0c280330656403402884f50652148c84a94850eea500cab3909320ce0d3c83c902f0d56134a291d48d1fb913d619580011ff23dac0c2819518790cae7b58fdd065620c41ff907886573dac27a8001050e0a54291832b2b0e087402280bb07b641e2291c08f065513d67b5904f00a640bc4028f9100023fe40c290672af64ab4ac844df96e616045bb40bd80a202f2256c0011eaa1b1c228843f0d823d2c01c81390fda3dbc0d485fb095a16aa18ec31d06a60d347ae431d863a3d8a269c6c50d8213cc7e944cb8002135c2698ffc898f3d9c1a99060865312a440a423b9e1635ec2db8f04845b38246b2422987321c92032cf7b045208ec26f909900ca08b482e948d0b7908b6000900109ae0614019834b293e1ffc844940306510196000900109be426426b8229047601947bd8185216613fc116875f20ba0d2ca4f80eb01da1ff47f48fd128b2023c954963e845b137c859822d0d66426400090011ef6061480c81951e9a131c3ba835128064104a2695871fa108b626f9099045208ec7bd80012002132c82e84f5045a422227ac23b000240047bd81852032065429544cb89ae0614019834b293e38a4125954c845b04a426584df213208a411d8f7b0a461a3cc4784f31fd2410411683511c51132e26f9099045208ec00090011ef606141438295216208741038dd31b6630341a5822d032a417484484cb1fd1137e844822909be42cc353852e89bf00641148065000240047bd818500661b1c14a844d09be1ab485895670ed217547a690190252145ca12817289bf00642d482290476000436386c5050e0a542bc821d1ba636cc49a822b045a40647f48517311e133482e84e931fd08ee349823b0a5e42cc34b90b10af2422211dc69300021b1414386c10d860a5484c869b31e6422485886890aca12bc27a4229845208ec82e85231ef603ac7f4988f211108ee00c822902521b1c362823b2132145c26681910b6108ee7bd823b0b790ca626f813a84771404000900109ae3dec1a5822900ca0614019823b31e6527c07687ff0ffa42247e8940328b2023cab3813b2c7e42c410183ef07ba037c2128117017108a6113800120023dec0c28033051e1b0c14a9019047e08f4a46905d293a1dd4a0195672162422426f840102761e7c26b909880cb00048008f7b030a00cc14786c3052a08a4113832900ca406411e80db00c64174a4e87752806559c85890890f3e137cbce909880cb08a400090011ef6061401986c70d8a0584032816b20ba3dc42d8909906961404a3545b1800240047bd8185050e0a5427384e9307242c4c7f850f840e3002194c28f052a08fc030824084533dec11480610b7908a62d890b3065241741149088865316c48599019000240047bd81850d8e1b0c1948779236607247d581cd31d242b2194d0190a1e16c4859800120023dec0c280330d8a1b0ca029089065242c4ab387690baa46ccaaf8fe908023eac34881cd0a3242b2194c6c10d861a842b294db0a5e0f148208329213116c680c804b000240047bd8185006652143ba877928061eb4ab390b10b9e018c82e85b12901173e7bd85bd81d63fa22d8d8ff29b642220adc6c5051e1b0c14a823f047a144c0ad457980021b1414386c1052a15e22d4c00120021b143608203040e42c435697a88af3139c32797a88a7b1a5c1158db28a5f1b14361970a89eb526c1ee821a89bf000480086c10406081c10290b11fa21a8497944cb8a46623a263c28f052a192c11f945489870edc20883e281ff028407f44bd85220a0c10d44b58ac6144c708855e895b16bc2778394890f1b0436186af0e2906ce09881b287930f241fec26104b630d21e4cbff04ce30321a1c4ad07f9050600a94ac824304840a08eb6860f0dd41cf81411d7d0bde17b830723460e048c84307870a0e1c98442f7a68a469c1c1931685eb02649c942f3823e138c02095c285e31944ae040af8e165b2201dc2cb08e20372012c7e1308e1c6a010d5210fcd006601d811510d600ec08c89cf003200841e49619007604644e78115003213d40128021079203dc17882f713da3e5c3d2862f082a0fac24780990fce1d549c98306804b00ec00c846111b500864e780210996511c7d2802508c21c7201dc969007602bc47f89cf004a14f401d80af11fe273c012801908c61b0c07a93b70902132c7c0857909261f949cd939104ce16c2057c03b003204744708343101500ee4b4803b0032238420a82f2807722a44e488e1003200ec4e7841f083a137c4cb96c7133d00ee23b848f0fca4e6cc39898911361e844bb40198076273c05784cb003227b408a88c7091e1fc439b896913ce5d344f04019803200ec4e780af09960f244468968805304cc2474019815e) (q (ReplayFast.packedGroup 6 0x4e6c45c81290bee507c49c80c12f4d227e463892b0252007c013892d0232223c46e889f0586037c45486a52b8e246a46ec70d111e236c3a9939b2cae246c2fb87a11271236e42988c712565cb448e48b99172246a46ccfc70ec1231e00b80272bfe02d446348c98c5e5d2a463c70d08b618bc20f88c1b17a0f9a45ec4812f9922a612588a89173092c45188a9849e2472451c017004e04b4093821d043618dc05b489f81ea1b0415f93be913712fc09484c9025a08f412182dd0d0d223638d93da91171a8c2ae488988e611e4789487d926e096c4bf45758cda199c19c9890887b163421e86fb087211149ed82830ae910f613f828b27b610f42ba486b898e508a33fc67f0f3d213e2e386fc9063057ca0a482f905e43c40769218905f03a407590e290531af43c24823858e4ee240dc7552e59068e0d1984c902b15340ca480b8b121fe2402c66d0b96625a400d5350f211ffe1df80d108111ff633f867902b11fe615395ab05cd0d7eafd835f21351fbe3aa939f2f711eb604c98cc8f4b0f9cb2083e28f3f120437a479d88d24afcaa386232ff51e6613c909a8ef31d549cf949727624eea3bac70305721b6a371c47d08b61be405f86fa8dbb02947c546a5818e5cc21afc7c90ec50716019817b00a20d7ca8741bd837a071414e469b88ae62fc25084432c820f9a347c5130c16056233ac47d0ba5193e36d843908821be49df84ac874f0d1c1d3946d298900d601a834f00a255e2313c06f0f325612226c4b903ea12ec257844c8c470af4bef966727b6164c0ac40bf8a324f6c2b580be8bef19c4a2b45cf8ad6146c0ac45c184f66244140827f285e1bdc2e183388b7b0a9cc1145b3a6e208ac97545b1876611bc1fa45a98fde0fc4411458f8d1a4a3434344f389e61b7a00cc0192f8d15e600c95248acb0064b3a4553803260ba2a0c0192d1114f600c97f68a770064b53452f8032188a295c0192fb1143e00c977089ff006436e44fd80325de227ac0192cdd134600c9538899b006482444cb80325b62263c0192cd912b600c904c89530064b1d44878032410a226c0192c210f9600c85c0875b006433a43ab8032589a1c9c0192c550ce600c961e865700642c7431d80325872054c01901510a6600c9424852b006494e428f8032521a143c01928ed05b600c8626817f006405f415980321332015c019005504ee281805109ae0614019813b2a1e095c125954d31bd04ee28184d7030a00cc3ba85d528061ff409d82610a8104e60f681e503d6176409c93650bf24d740ac818b228905668a2935d268e48148d483532b0a1cec39c824527b251644008e2702a24c64999954f0e864ae49728503067104e69a381ed03d648140b6914502b24ae401991a9070a01bc09c4229890219bc37a4159aa9e4c648d4834f02b24ab4ac24139835e513c09c416d83da07940f5816d26ba17f49b6416da68e05b495c954f263245141a68183105e4b943ce874328b20544999416d831245120adc347075a0542032c0432aa900fe01f806510360a1c0ad816d007e01943528451088e0a3c21f86c10d86113424f87a70bf612a418e98f102260a5420a811d04524ff214ac4a931e20c7419b8225095e34fc9448353090d0a1e0b6815b0a4e00040ca815b02da143c01f806506561b0c0ad816d0a1e312c3608c49007e01940008287051e0a54238848f0fca1f9c41d939f0532192c11f8c152c3651d46238c410d56105410e84c685331b0c0ad816d0a1e312c238848f0fca20ec14c828f2fd61b8cbe08bec8657127c621420988e20eaa0b6c001052a0a1c0b6821b0726019401f86c10d860cac1048dd51bae127c6e8803b1b6d05b6032803f00020a1c14a816d043a0cae355881a82db01940ad803f06560e4c1f286c109ea132c36187a7103617642fd85f50d261a940b6853b0ffe500c26884cb030e12b4019956728a63e640d790a089a300047f7817509a23e1227ac6ab25e50f961478295008a0f6ca7c84af2826007404793f304821a9440d439382b61d7c254432b80ca00fc36086c303ca1e9a0b6c4ff09fa42aa02cd53d048205b2020c2cb272a570201fc03f07ca0e4c0ad80011fea135c0c384f520960164a4f87ff280651347df95872102559c0198f66807f0f941c9815b20561d7c0008ff50082061c26b86c50d82412c02c955d293e080c19587ff27b200fc1e2864709da41f4a97906080b31b1422386c3089a1a4c414805889eb1d7c1c944c7980256f461f43e582b60e4c3af8527320a412a1c9c15b098e056c2938001032a143c03283e50a5e17ec2958c4720fa114421f8fa32b0e4184815839309e914ae0ad852700020654361850f18961b046248287052a14aa297c15b0a4e00040ca86c30a1e312c3608c4900ca0a1c14a87150a57309c2958c01043a1844c18452b82b6149c00081950d86143c62586c118920a3c14a8249182a08fc33b864b2bd631021f2c06502b6143c2938001032a1b0414a828704363004104828f089a10fc1f2823f182a148e1248c268a1f00040c381811fd90f9634e85b329320f92243cfd901d23ef2195c20721010ca6194832b195615fc659432b8b1216046ef43299bc632dc2c18e0682b70ca403284871ece00047aa8287052a1abca858579032208747ba8f5902b6081c195853d1eed121e19480650bfa121c0008ff50652) (ReplayFast.packedGroup 6 0x255e09481270bfa44424aac129024e4be4964817b22b115162a296e72526060c96149538b024e8a4a8c6c305ba4efa4a2c83b273611e44a2810c929f0ad4946423d85c208f24a4c2bb038d2516ad794fc927f0edc2088408927b14bc49e460998622c343048c12927b118c054974a9273119436f4937ab46579c37a49358e222332496c70d2a4515060a38540925708dc119829c801f0154037800e83f707ecaf244a3894601ea1dcc4610c5e1c2cc4885970b1a1b6c35882810a8e0ee40ac49298d6a62cc35d49238c5e5b7248fc2bf30a9247627384e50dad005600a801101c51dde28884eb032653d2044c1cd01121ddc8d9491b8592628248ccc1114d2320463d8917b1a255c2489c46f18b923fe15294448b83120433786ff05c21be22bac6ff0aea18bc2e048c78b360e5a02dc05b11fd06f600081bc860f1c3c4634121860e0482178c47105e101960008064921f03dcb77490d8882248a26dc34d09b502d615e80b4887b1c0421e468f825a1a3a464c5eb2fe5213e23088c88fff120c3ff463985c2213a261c457098505461a381508417119431c413d841604f22fbc7070bed24262ca966a920b0accbdc42738d825b320e7c273039d23fe0c08ff089fb0b6427e422f8d7e08ba47cc293305523860e0983c91970af4b9444cd8e0a133245ac4812852068c3fe48a389021ff437c489b83fa183a44bc6ff04f5224e38096c890db0b24c1246e38e061b8a429c6c12fb918fe01c944f28a500d62718034816b04ac09380b48c2f0a94b5d4567857e11a47d0423d88fa1bea052d5cf014902d62d381c6804f09fc0958127038e077c0f38027023602d44b240b7a3ca05ec8ea40b5897e12dc0948127002e1c3446a855d2221009e4b28577058624444e889cb004e1fe44ee40278586169c4d183a331ba278c16e86ff0f59007ebbf95de802f005c013801f016a104405b823d10da10642088897096e132431f849f24b108f600f80b5082210642b340b5803e219c11e89dd016a185c3d6c26711fd185e094812d024e243413f9715047e1a0c44987ac8acf12dc00b80270992049c05b96a2816b277411e801f10ce12dc00b8027099202d211ec9dd10ce007c05288a304fe0ad411e80a5024e1c44383890f0c2e0b14429856712ad08f6052847b024e57dc48794310479224e16282cb10a603644ab488f8e1241da320c61111c108f64dd874d121102d632080b5274e08f23d6c2a505ce1eb49d44617824e243c47c40418e0e57da00fc0410232007c01380df04ce093c44d894e847b185c43696ac80830104383847d2bae046411e88cb111e1be432580a5120a228c15a88931153115c2504893912622d4c5088a8916b22d450486a513dd223e13f888e920b1c1c23e89052ffe228a482c017004e049c48248cb80821c1c23e80a5002e009c093888f04fe1be44658905883e02dc36e48cb8e0e11f425b8017004e049c2508457291602dc110801f097e4fac09481270d3e0dac0f698412222232a447c8a301491b7635082208d0f0ecc36e423d847a099c516423d80821c1c02085f7049e254a020c687014a228c15a823d1226284c4828475049e254c447864b0081244e11e8687014a219c093890fb0625d343d6c6110f261eb4110423d8d0e0294451827f0252007c013812d049e08f44ab48f99452628447c890d825a049c483c21d0a7e086a47cc2b5121108f611e811901bd1a1e25f84c90d0e23e4447c129111e090a47cc8f912ae094451848f991f223fe127894e91f309444a989490ca257aa47ac711286123c63ea90a291df11cca1f48c381ee230a475c7532b1923a6232989891270b24162889290b3104442c48e588e6123a471c49f2a8d238604c93a691bb11c437448db856e62aa461c6c305c64efa436c8e110da24aa45cc4691ebd22a6474824f11c9227e37485dd0921225e30b8a2d126e18644fd46178c2e24ac30a89348c2f185c30e89f490db027c436488f8252007c013812d01be5d8c071488587420bec985487f8aee1fe243ec7071f5d214e16482cb1185159e094812d05b6036433b824686770b64be440a5814a046c19d809f1249029608d80a50677237442940a58236046419d8027002e02d4052856704b625fc4b58897292e115c3a9939b10fa1c1cb5689850c220b5cba598a712e521f620f8859117225cc2fb909b05ae261242cc4571199191e22b841f0941159e052892b123a223c49b8457292e1d4c9cd9873125a159cba5433b814a04a419d87070c8e216448e888f126e24e41648479315222a406080c71236507c49648599fd621f2323c85310b221fc442861d30610cee0138017016a2494052833b0c3a21f219dc4b7099202941e2864724b10296052841f0832108c44f88db003e12fc19d84b7002e53e401380bb02362304470c0a10146214a46dc91f04b62562460c8c111b649041a7923891b70d141a4923a9183438486f834121c5227e052841f11c624aa052c11b113e005c01380b511b6230447080a511c7096c4b540a58e1a116c46680a50212007c01380df2436031c12d897291c3237444f48c18e1a116c46048dd84b6216246dc8db113d230631788c091b7046412d8896918f116ca18859b2b6922e6c13893c913f227c094812d118e19dc11f96ed1172223a463c8a9123522e6386889f023609fc16188db0ea6)))) (q (q (ReplayFast.packedGroup 6 0x31c4ac4437886e277c3e8c9c708ee03cc17782ed10521f4221bc8d50f3211ec250845d08b210ec42c83ef13be10dc437891113b2095c4a0486f8d7a03cc17782ed0f161d4c41688a510de26a4159957f2dd24d22452c6bd05de0bb43c5875329c6229443d443788f6277c35e879901e60bbc176895b12221e2c21b87530ece50fc4a3867708120304bc98a0129c6221a4a3c85729c6251a4adc8d52882259c127894292b303cc17782ed086e1d9c086495188ee61cc3b18731114523564ef8951122223524aac0b1274d23564a8895512b2046c44380f311a925664aa811b10b5255e08d886e92ab1af407982ef05da1e2c3c287530ec2525c0749793021a0b244c349518e0e25264b3826713b11f463e888a29283271ca208942927b25e4479885a926b15fcad84925859212ac253883f0ec253f4a69810c922311e44f248f38afe5972471c57f078d237e17482ef0c2a519483148d58d7a0bbc17684370e6e5d32219c47d0e0e1282065c657059e032c21948b58586426a3ccc423082e107446a873f116a11dc45187d70ece03cc3cc87bc916b0ba417789e9141e22d450a86150795235620e84170846235423b89c691ab1f443b080f305de0bb445189e9141e229450a88b50f8a1f343c5875d0d7e28644ba972d287e21c44a582bf11870b7427f48b585d20bbc1e583cd0c2202844718870914b0ba417782ed0d7a1854aa587d891470bbc17580c707e9227e0af82d92f66076a118c2b90c625b4a0e2c2310389219e8a9817f25e1211620c89348ffb07d473347f78b3a1c0495f47bd85da0bbc3c247ad8b2204b2374d5bd2b9220dc21798d6881f092c1278dc286b70afc234859b2eaa231cb6083992ba6112cb04835b081d188eb4f81028a9b2024a714325808e18dca4940438dd2010c35786a90f7a153428985170d261eb4974923317224b3c19280472a9e06fcadc82530c451eb635786e502fe1abc35487bd0a9a144c349914921ca2e44115911f0f5a188a3dec51725ce05fc8a347ad808e553c0df95b88f2b07d4c0e40438d5e1ba428b879500860c96192910e8087144428b86af0f2a010c97247958d5e1ba4288817f0dca4514021c54d00851b960bc817f22010c960c2928a8087010caab854b0a8e077c19286ff04590c96374854b0a2e144428a84fb0d26149c3d687f70ffa211416582e70f221e4c3ca883b273e1ccc43384891aca0b2c2db96f10dca179c76196432dc60ea430187bd28b22074192866502ae4b5a433c2cb05ce1e4441d88671d7a21ae3cb87bb0f2220ec1658471113e1fe2433cd6911063b1a422c2a71d851ff63d687f70a96077c6718ec305960b9c3c9939f03be152c14d8ce08fef152c73047ad8a9639842a58ec30a96144c28887ad0f3a3b123d6c54b1d8a152c75e85130a2259c4153854b294a2e3a3cec70711611ba62a6854b18791b8e2bf87f88c8b098c60a46238a9638922e7cff7153a02846e64017802e24f21dcc017077115d600b85748af3005c4514553802e22d229ec01710d514ee00b85ce8a5f005c3fe40bf802e02fa295c0170c45143e00b879c89ff005c371444d802e113200cc017003113f600b857889eb005c2a944cd802e6142265c0170a79132600b853a84e7005c13944c7802e14ba262c0170a5512fe00b850e896f005c27f44ad802e13f221ac01709e90f9600b84cc875b005c26543ab802e131a1c9c01709590cee00b83e48673005c1d6432b802e0eaa18ec01707250a6600b8338852b005c195422f802e0c72054c017015106be00b82988357005c14a416d802e1fda0acc01702d904b600b81588057005c0154129adbe0472093c4d712d1009e3379670802f005c0f6802711a9029688a818925dd009e00b80270bf617e44ac4027814a005c0948027035617f497a4027814a005c09685f3024e05ec86b802722a9049e0948127251e474c01392c483570294096c129024e04ae21a812b25da05ec8a6412b831205f488940b585721912052c01712ae005c05289550be62562052c129024e029494991d9004f005c0f28026814b005c0f588f3025206bc862817b231d009e0e68910802f27444b280270256029408d8016814b272c45282c9016a219c4ee87f9035615dc4a44027804e04ac052811d01ea0afc4a8824f1281029626284bf096e0294381812d0ba207842ae895904ce237a096c0a51ec2528c4a887ac8257009c09688c3057204aa096c9dd004e0b8c09681ab058a2504133895b13ad06aec5088f2825b0b8c07b86c3097e12dc264812d0aca04ae12d8924816b0a94a5288a4804f278c4b282cb2fa604a409580270b6e24440ef822f11e62294bb4824f03561e42013c02712ca278c08d82cb139611c43748843108a1eec39b952d2e9a5da44d189dd016a23ca013c9e312ca009c19d82cb1396219c23888fe8677029400b402793c6259401385b713ae24440f0826511a908be094812b2cc106ae19d8940804f5f4c25f84b7025604b44eb81ab03ce157446a8535211e4ddc38a802710a506ae4eb896505965f4c47982a303561c6c17387911076577c08c88a4835723cc09392c902524be415182cb05ce1e448db883b0356577cacd822f114a2714b18894092d701dc882958c92d301bc31f4961a63a3f049a88351227d252609581271291256e094812d2ded256609481270a89) (q (ReplayFast.packedGroup 6 0x259a21bc36f025910a630c83d0878f4e7c3aa94970c8252a2009c26700250dce23d893e8027004c4ec433b8c7a4ef2009c01302360cec08c8373085210cc1e389bc8853004c22b84591352250443143738832107c1b98876878f116408d833b023223141648887054a25044a88a01143221643868a350fde5ae219dc11b002604641e388a110c625444a0833b135a26a44db83f38e1a21621e3c11b08b225dc1f9837308f61064250870d078e25e21b9c95113d225041b943f392ee107c1f9847b076e216438695350f2216f44ef43f392a2271a1e3c869067711e407986bf05de0bb43c584290ea65cb2146c6210675039e386905e8027046c14683c701ce004c383826714450c6e1128337095e004418d401387e6115c073847d002612821f9c28d0f6a0f1e08d80e708fa1c241e38013086e240c2508859087625e44e088df109608a433785c30812101403193f6878f0f1c08c83f30026039c48188770fa221521f9c0e7002611f4384845d09410f1e073847d0e12004c45440e7851a039c1e383f314561c3c08c8859118a254450c43f3878e039c1468375086e0b2c3c286950e1a288c1f98a0b09865e4412e893289871b4c2619321274d1a563c2869487cf115c38784a1088618bcc4898bf26420f9a3c2c0e700260f1c38787e10232216c12d88908d2b0a3407383c70fc2096c4994429854e0bb417786bf01e61e1c41b93bb0596210c37387850ec212ac252909b04b6628c49294e70c3d0f1e08c89e5078e1e44ba689de878f1afc17782ed0f1e229a1abc2e905de56f430e946481cf04641468851078e039c455895708f203cc35f82ef05da1e2c3a9958d03d623da073c3c701ce046c17782e90d7e0bb443b80f308f21e2c3e283cb0c221e143b087530e220b2c00989591282031446a88570cee1ad2073c0e70236212a073c3c70d7e004c146843705de0bb446f80e713321a5444e80f308f20d5c3c588eb10bd039e46f83c70026039c43b89790e1e216a073c8df002610dc17480e7117e1c3c15f954728124c6a073c3c705961afc17482ef05d60bb407984790f161e143d887c5107e0f2c1e694fd01ce25621e3ca01118a0f1c4a08886878f03cc500828d1456004c17482ef05da0d5c51a86bd12221e2c3e283cb079a187404c88db12750d5e079843705d20bbc176870f057e551c3089409079640a43e289110f15004e1ab83c7002628644a8811911890dce4a8887080270d5c08d801310e2254408c8846802710dc1ab887b085211f424f886f2bda22044a8845710de127c23e86c306ea10dc17482eb103603dca23888f0b7e4c1c1e9932d08aa0dcc00991a128660e1499f488f87be223a440c915104607ac47d487b883e046c4348941138121de4b2884690df0a341ab8a0b0232254445b4855942a254445f485182361ed21abc41106ad212e4a3887a8f6b1ed443b478f81e611e43c543c7878e1e3c20f8411023222ec4ad88ae8f7b0c6418b801130c91e3e1e38119115625043c747b5928227c234ac43713262664ace88ec878f0f1c3da83578832046c1ab8267128d0d5e133887a81cf1a5407383568f6b254423c80f305961afc17482ef05da27a44a0878b12b221c43e280c504b60f2c1e6894b125e184404c85db856e56e21e3c41f082221ba146c2e9051a1afc17682ef0bb611e4079878b0f6a21441c485830aee1ef441f95e10f220f1c4ef845b059210dc173829f054a4f6c36f870d109622e424f958705ed212e425826510f5214614685db08f203cc35f82ed05de1e2c3c882c9086e0e8417382a50236217a1e3c2ef05da24d2146c11b05190d5650c892f2c96283a146c5db06ea0a341e383551282254424f825b10a224bc3f089e890a310444e043c7886e176c1aa83c706ea0a344bc841f04ce28ba1e3c3750afe0f1a1aac8870bb610dc42f83a105920d54371888086ab11f421b885f05d20bac22d870310a20d54299887b2c96575c42a824910ad214616487b12736426c4389441049e215a2edc1190bb61e3e08d88468bb710dc3c785db023222fc12d88912b9e206e13388ba8f1f0e8408c889c8bb70ba417688e2851b1e3c4d285db10d2176421b89df12060a34386881b12fa1afc4ce8a33074214cc17482eb208a408c1819064903711e4428428d8fc20a34488897c851b1afc12d893a850b0a3414284fe8bb7176c434897908f2240c4a08a008bb7176c40d89031101206e481881b13f9176e079843705d20bbc17582ed1306217c44383a10d7e1e1c3c588430f621ed4aef83890bb60d524c1c97d0d7e280440dc81b12ff0a94c11497d854a0b2407982ef05da1e2c4ac875312f703a4080478f854e10dc17482ed12f6217c43196430afe0e843c7497b886e0f1c2bf89a4878f26344d282e905da0e841e34979910225044fe4437886e25de08c88a692e7108c1834965928222aa4adc2cb07e5251e4fb894185d20bbc38bc0a10e2e5cb21f9c2ef05d611d432883f32b352296ba6881b90361e4a3ccc1f52dd910de21b8799120622944f248518e1a099c519484d8e6e21e2425c84d10a2077442548d5a13625d4b968870914b1e6421b88a510b7116c250847b023621bc4ff88d510b6096c42a48d588f20b5c35f80f305de0bb43c589590ea6031cab8892e914b10dc386894890df21bc4ba8267141d21be23c82d70d7e) (ReplayFast.packedGroup 6 0x223a44ac6ff2cce511c44790768a571bfcb33852b2fbe10d4336989691231bfc295488f8cce10d2443c5a30b2604b2440c6312c1521ee15080e290ef12cca6b48758d6a24a465486ba8faf0b2c3eb48718b1e0a449d547b78f6e33d23eec473174d1ca639487dc90df12443ea87e290d7062c88c4869837206fc14e4863832a217e354822090b70ad42c748578aae1aca42ac24f19852146133825b1bf5205e30f88170fb51d2616582c91775003e1648748800b001400742f3800a0bca3eec0050fb91fd600287f48fb700143ed4721800a1c82394c0050e511c8e00287229097067425f484785920b1c5a3482588465d12410c0a13151207622c881b884610ca403c2f907a11f66131825b180d1f5e1638d98819b0adc0fa95b92f0603323e8cd0f0e9a3b923e6c42b30c5163eb3d858e8f970ab47a947b798ba04c46f44749858a2dc238fcfc311c917a629a85e88cc75e24015465b8c225b8a2bac2b5027e07d448340e385964e5cacc40938466024c07144ab90d65042253c72f08611296163943a81c701840714357829208721aac05501021d549cf80050566525c0819643011600dc38f430183ea3baa177c86b2e990bb67ea952c85d70a2c96342e984fe4b1a043c2a71021004e1869612800b00144a4400981b20e42002c7b713ca00144e0865b12cd001604389df00121f2c00288bd01b2259c6288942800b021c4ef86bd000a004c07882ef05da55043e68012810f1f2c17482eb0dfe5cfc2ba84610032511c83b88cb0ad616b4277878f260d002e152890080131e4c3aa800500260d5c9c980990fa21e5c3dd8693214655c4004800b109e277a005c7b7142a11841aa400980261e5c3dd90a3138e129c34984ab002600143cb87bb21461edc25287d1078a1e4c3aa9571273e52a430f8813103a198c3a48301001600243378415010e481a1abc7d10f2e1eec3c9939f0eaa1f2c009800501fa428c4ba88bd1f5e0edc20a83570e0a260449e890508be257a3e8c7970f761e4c3aa87cb000a1f447d786ff0fae0acc3ec972b12d91f6632d89c08faf260432d89fc8fa3004c85189e90cb625d23e6c46f138d1f2e18088a68f8f121c0964301802611cc0028301091e09e413887e7036e1d544bd47c585925aea3dbc01308e2001417782ed0d7e03c4aa047b58c6e5dda0acc46102b21b5a3c7c33d07211e1e359854f113604b23bdc4c70d66153cbda812c8ecf19c4aeb84430e820394a5385c30b7e0a64b70812c8e8307f4b2346f58d82592c83482b90c6210ec21c85970b1a193c1c982890c1e1bd42e182988cd30ee42cb858d0cbb19cc334812c8cb725040024641834212fa31cc4cf28c5176ebcb84be89870b7433d86fc890f0ef4b4843dd8b7e10f21e5c6830c710efe24184868713067c0ce933c86af1184317964b0f4909de15f86ff045212dc18e856b0a1d003600688b8817f1bb405f426f861208aec608394800b130c434822b0026001413786bf0602190417782e908e2123c3f3873f079618443f887370d7e196c04c83570602314408a88910bb62252137c6bf0602190417782ed0d7e11c4aa0826f091e1f9c9cf93bb0fe21cdc13b908b0956129c252825b314a3144a76861e800b130c4e389df0456004c238886909861d9c04c8967000a0e2432d89c106ea0afc17483dd2eaa0efc1d289d287130e24b3b825b124d0e2624980990fce1cfc4e082e905de0f32066d7890991003602295872b66247a002c09908e21afc17482ef05da0014006848b0fca1f9c3c587b7071215dc48f9031203d003632d89a92cee096c4904005813226941cf84710d7e1e1c255800d00120014253848f136a1fa4133824f04c61d4433288250e82197403680cd01dd1d9e45c88688cb70ba41778821091d08ae11589488c330b74b9e453b8b8619fa243c32b02250efe4d289c12eee2632115c869098608ac4ef83bf0027004c4e643bf8f1e0454453430185de0bb407984732a8108ae11586ff13c908ae180846913fe08ac4de893b20be242c154898700262884a5286188457551c30882bf04f60c0417482ef2fde259c11589e9135a22bc1e5905f0f9a213447d422baa8e4afc15f827b08d227fc36080f50456120434a838f11720efca0943018f6a0afc00982e905da0c0437f8a2114560e8c29d8a01286a15dc24383888a770ba417782ed090e0e242bb891f0c220f2c3e38492890f1edc40343018f6a0dd415f846900264afcaa3827b0aee184418084872fde08ac4578a0508e61d9a243c01305d20bbc1768a21140228ac1e583a30cb61f2a115c62109da1a4c25582e90012129c175866f2bee08a4170853b090e103498292cb2602198c412877b04560604a8747b586ea004c17482ef05da558449196dd063a1c2c2bb86950c221f141e587cb0f720e243da8a050f6228823e2c9e90f6228023dac39f138e1ec44ce841b2c1d1ec62e182288f1f11cc07982ed05de1af4aa0478785de0bb40799540898721a408a84c28f0b23c4367476785d20bbc176903f20765502261c4c3018e229a1eec3dd07c20e5c369931a8987130c23782eb05de0fd439887e9091d1a5645c804520620c7c277891e8987004c26188b3022a21d2320c1151131186608a88c48853028c21444c385de0bb40798477018e228c3eb87310ece043413c87d888bb1cfc1e840138026))) (q (ReplayFast.packedGroup 6 0x4340608e2a9407179c00489fd09221f943f3939b273e280ca208b7f05a604347438e6d01821f8c66881eb1d0e1224741871d0f9638ac6dd467f8b063f82139c67f04fe09cc08e45e7890200242f38a032882551438085b51cda27f424887eb0e663a0c2f28cd08bcf120424480090fee280caa289410bcd282607a82dd0d061204aa286c303ea4a3405680a727560a3c28e80db1165179e4fe85e709212816521957116a9179e3f587330b6a079c7428e830bce14d461547f78fee0472501c00913fa12443f2939b1c2a50fc5bf4a0183ce2c324fec47316fd27ee11185772bf927e666f8acf0e9a39ea4fbc0a10c2d27661278cc68de7124c3f287e710761d54c0c86f31cf6586c70946f3ab1a103ca868cde8a9b5634ab88ca6881f61f4555400993b2103c004854d1dae22ac76a454d801235ac00489d9081e0b1c2a68ce51daa26b4c50892f1da1153600489d9081e045424180f715a63b5412d854d04ce37647658ed3056a0edc0f5866f1f5e009c31b8415080a146c379946311d6079c35b928107d127c678e89f119f9278615189008013103c4ec8115001227844a88d85151611c4c3349e193c22bac4558aec93c30b1c12d89e113ee12442388df30f32093c72449f7854a50e24fac799010f093c72340098012021c64b8d830e9a2a2a043c2c704ce270c49780270b6a021c4118aeb13af6284573408799fa021c67c49c399f63c643a68ae88013270c004824f1a81270e4e1892f004e16d44eb8aeb010e2b9a4ebc2a513ae27ce16382e6938707ac4e149ef84c6099c0f38c629387122438e82671e2a511c4e18f1893d3314472149e793ce12340f58aff1f9a3caa4f3cb011e8a3e342308fcd1e59276608a89d893cb0b1cbb449d993b2103c24189e71ad6279476b89f119c9279616389e493cf276420789e913ce27bc53a8aed13e30a8cc2c49ef904633fc23884910fce1d549c9972d04ce0264679884f19f527b641193932e5a02646848267109e348a4f5ccf910e633fa4f4c9d9081e120c4a889e713cb07ac4f249e79516361423884910fce1d549c9972d04ce02646bc884f1b0127964f089e515ce21cc57649e584b624942388df3127a278e30b80a11e0527861338f1b08e227524efd72d2ae234ba4eec24f1575276608a8929081e27644edc2671b01276649482c704ce2ba415282e713af600c3cb49d584ce249457449d384ce2a4a4e8c25b1505273eb968d42881f04542078e6d15823a1c3a68493056633443f3939f2c8625be0f58e82881f04547368d55081e273c5608669125207ac7448cd11cfa11c403b896e939f103c49489cd9d0621cc74449c584a6079c61c440f881e3552430c861159d103e20789b7ac6226da207c2e3138a1c041ee94410af2165c20789cb857218ec36c49c9814236f24e2c4831d0a2b04741849313621fac6688733138a179c2da9545138f095c70a49c58a6a079c61545e58b061792334c4150cd262424e1c5b5010d270670a824b1b7521865558acb08e221824dfcd1f0afe34924decef105363bda4ddcd551d1226e62db8e82936f3a1474489b3ac3638524d6c2671da526ae1338ef29353616c4d3d71b0c6a04b24d2c4c91171268e9b7935e933f1204a208936933716dc4cd499d8b6e28da4ccc3a510e5265e26b839a838b14340e249958a62454a4c9c5d31eda57d24c8c4812a89263e1b4836509d251824c6cc8d29ca29a24c5c0eb24d9262653284991819261e5498a950d9e2a0a4c2c32f00cd07ee06981fa809f10ec21c804e8dcb1b940c2817f2515260eac184048dcb1b948874981963e2c1c4398b1892fb10ec4769589080925ee0b280db283d25e65648e8f29c63aaa4bbc3a310e511ae235848e92db18c44b68eb492eb0ad49d9496daf2e51224b3c51f0a260da24b2c3b7080a018ca63493d882a5c6c1db9791127a221c196804e92bf0b2c1628b7892b708e41724959974a2ebc8318bac92af3c0c77f950d1c79254616582c71b09252eb958efc92930284770494788ca13d22d4c50b0b51250e21a85528a7f5ddc29f97849283120437f95d6879712041e5493f97022d541558a42927b10541db8461057a18bc4279435277a4c8a49dc4152f8a22de20a8673116d24d6385905e92670a94553492f8e0a3eba494c6ff1f5d249e15e854b0d52221c36f4925854a1292491c2a109491bce36186f32d7e0a740cd94b4924311ccc0349078dfa214c28e819b0ba123ee483840f881e23ec70f4907881e241a48ac0db01a600aa488cb45169e418c5a6490b88e62e52483c26704b636ca482c24f1a9523ee1308da691ef30d412b8c1291db10ecaac440f84ae103a475c2912a9122ce0fa82468b2b16942ca812c90d722cc015467d8d0a19f47b8486790d6219a471c5a7277a1dc40e348df8c624ef21ebc39507ae0e6246dc20f10a5235630a83ce841b000410648cbac06136c4c892fc918b035c195828f00e122fe2a5855102591ba605186e8917758a448448b7876e131c32e8311317522ce1479500877b0ef430748af9d0a543470a48ab854e6162454c61d0c2a2d8205dc32f06c9007600e80110175229e3a183669147093c12d8dae891b0af413d443d8b8e10f4af6843920a219b433388a105325b821c6c2fb091a3f941c64623854a188a450c393312d2276151944491331bfca2390772f7e) (q (ReplayFast.packedGroup 6 0x35fc152882304b627cc67c8ded0f2624f43aa894a8acf020c08a8567144615e4209848327a626d43f8864b0e6e531c06c82671c8a002c5744579a7a61f9c3aa826715d25cb477f45678012020c15484cb84ce4e321bbcb8703e762b47214083810600240f981551cda3a1c5bf88e50fce4e7c3f18a1685fb027cc5441f3822a00240aa80831cda3a1c560874d142d020e7368009073e15e41bb960503e63a245bf8d551cc254c42b380830cd2106c2aa81cb863a1a54b064083a57e163415f82d71d0a5684b0381b7091e422c2dc85bb0106020406080c30fce192c326873f0396104cb9a84ca8397551c4b18e7d05fa072a2b3ce8905ae5684b0381b7091e422c2dc85bb0106020406187e70e7e3a243858e850c9a159cb3b87f68acf258c73e82fd0396159a1bbc3771cd9181615c822f0db50dde004857903e60e7c7448e610d7e11c408a8ac101e218144db86690836155473e80a10cca36ecab887530eae1f241bb878b076258b4339c24b1c291996318971b20d21ac433982988c0b1c2c4db460387463a0a2bcc1f30e0215e437a8701288227022bcc701288214164e38e84855324a4380944105c60f742bc8597139623ea0f9c00902ab3a0c1d18e6c8253563466f40098012055409482a90c0a22ac437872903e63f5c6ba41f38d26632cc2785050d7e0b2423984910fca4e6c08680c304b650fc3f3939f01e60fbc6c182a72fc65b8c2bd85850c06199440f81f30fea048c3c4486f88e6124412d87e5273650fc3f3939f1aee353c69c8da503ea21bcb718ca30c22098cacb8bfc91572d045a88b4f08e221bc590826303ce2c1a302c2a90252181439488ab04b634b2455c2c908e612443f2939b287e1fc439b88ab2ed2325a455cd411102229e1318bf08e530aa409489da8c0b04a40048b42855304a46aa41cb9172184404c83d08253072c0aa8129055211c443984910fe21cdc4f282631156181445581eb13e1181668e81e719090f3e0f58b2a855304a40e5815500120aa41e7847309221fc439b89e503d633fa2f3cb0314d22a0455d8aa92dc604fc0fa82b52e390f3e5e68ba3101607ac59c42a9855211cc24887f10e6e279413189eb2822079c64642a9858e2f345d186e3178d04a60e5872902aa002424482a908e612443f287f127361cdca1f89e504c6096c1e785e7025204747cf8cac8bcf21cc7218ded10e633e42f2c88118c10f3e0e5800902aa1ca4154847309221fc439b825b13ca1f9c3aa8693079e176438585e519723e7c4f345e593ca5b6cb6f8cf113da2a021e7c1cb0012055439482a908e612443f2939b0fe21cdc12d826313ca50fc6f989eb18ce220472442f394d22a044408aba85532ec4238887309221f9c3f887550e6e279412d8bab0cd20aa45ae8b232e5a3e7c51f42a9adb65b7c596972d1475072e2f381cb00120554b028a1c83971794453800902aa581424887e527365e4c06182d5285a24840e58081010603cc2dd85b90d7e1f9c3948489139a19a4094873f0efa1d5473e8dbb014655c45608f9f2ac25b7466885770c220aa4b8183d1079e06c430282f28e531ca4512847109221fc439b89e51452099c0f58cfa945321cc1338f14944f079c58c4a258e520554511c2671e351ca600481550e5258144e68a1d9d0e39b44378a1783d63342453c1551d111ca62f282d300120554b0284910fca4e6c49080830bce3a2483d942d039a16ec2dc810d018602043f3875509123a1432687290fef09846dd47299cda258c0f58cd12b1a2b04b3b86951cfa0bf498992cd261207b42fe88a708590bf617f82fd0e51179e0aa89cc8bcb00245bf41558bce179423982c90fee055424887e527360434060920f04b6285c7eb8a1b9a9a38ac69b4a1784b6099c6a586191a6905563fb85e70bca285c239849105921f949cd920f021a03042408a1b2a8a16d424887e50f0212941368155283d286e24887f10e6e50447234a178bce179423984910fca4e6c3fb8481241e286c50b94410bea551250bc47309221f949cd920f142d286e24887f10e6e122438e94412822099c72d4925849e38b23fbc5e70bca0b2423984910fca1f9c9cd8755021a0304907825b0fee24944a088bd1a4e350cbb5972d150924963fb89db0bcd1fde2f2847309221f949cd85e7241e1fc439b80090912279449287010fee510465f49258bce1794239849104b61f949cd920f143625044928dad2ed62ac250dc5e70bca11cc24887f10e6e2794164825b0fca4e6c907810d0182286c50e868305ba2886133957d196928761338cc6943717942f384730922096c3f2939b241e0af44ea88b9142e282450cc2671bdd285e1338e448f3f022c00245e580122e540048b430bce00242f2879f142e1c14a2084930fe21cdc0f589e5164a314459b4a178f3e07ac508880b142b099c5e44a1184ce2cd2405c2c710151e7e3cf8baa941f50dca08479f858e1b8c5d745e58bce00242448a0f0bca1c0450887b1063a0472139c3dd0e0212043cf82732fd917962408a03128255142da8a1304ce2cd44f28a1d0bc9284e1338bc29423099c3ad8b3505461292507c5e70012280c4a08a0a941b099c3ad4a0b84c6099c0f38b1a9407093c5b645e78012179c5018d531ac22cfc239849110de1f94649939b287e34eca2081eb08e635842448d5d0e3a3d4c3e5826b1a52) (ReplayFast.packedGroup 6 0x2a740ef894111665da416581e1163d22ce582857911652a760f08b1c944306cc3f8873704c601c400481df14225da41658267153a2f2c58d86830af1284e0d987e7273e01c4a988009142619dc510846903be079412d8b5f0c6207d457fc5792f31288633b8a210fc6096c5b182630af22c72509c1b300e200240f28a12953b099c12d8b609443077c0f28b329167096c59141b396fe01c62398abb00e206cca9684639c86093c74141b380e211cc00487e50fe24e6c39b943f036621e40ef8cbe836701c423987e5273650fc70a410783be0022038c8e5020e0b2400487e50fe24e6c39b939104b603040ef80710cee57c4aad976904c62f42038c0092a62041c3f2939b03be4e4406082d9157603d424481b30d820afc03881f528e20a745b8871b0d0626440ec88b280e31224004953115761f9408381b300e20b249cd81df272203043f8873704b62ae4341976905b228820d9c4730592077c3f8873709121c74a208a9d05925d3413397691a41041e55d847315fe0024a98846303be2aec08389410cee3a243f3877d0fca4e6c0e497932cc6030406195f12ab6334474189631b7630ac2c18075836601d4002410788e6123c24480090fca01c43f5873303be041a5b8c469257e133c302410782aa041a260c1e11871041e7448cd11d0626442c193e280e320ec9cd82d90dc2077cbc995df29fa1c6c06085b50c964afcaa393c109da05940e885ad2ab615b426080710152041a57fd52d1d05118e55d88e50fce4e7c00481df15fd041e231810705024b1a57fce831d0e0a6c6684abb83ca002255cc2c904b611cc44e8cb8953b511406e82a31a4928d604c95b8946729bc3f18ab8946354b45d54a2f854628ea094c129159d28b6ac68cdf2e5a3422515c3c90c93097c3244a29aae2563465b4131814604c49174a25aae2563465a4a1d9012563250bd5712b1a2c8a4f9d5712b1a32e2456c3a3115a23ca4f8c74d05663d4c68d42cd859a578a4f7c2b3278527b62c1956293d716247a349e787462b9a4edd58d00ee5d424e6c48f27aa11fa4e3c2b1094d1ee62db95a0865b34acab88a88809f0cb4027438b8f720e2a4e1cbcd0fc62ce24dbc4711761261e69995711521249e15989268933126469b495f89ae0d2c1cd494d8fce4e7c52e8c6511e631824a5c51d2d5124f65e887e3181d249e1568a3e91d72d8c24c8a4e918b15fc2c18b36917b60fc59048ab950a56346484887930e126469b88f31a6520c655d958d1995209659c958d14a1202e599958d14991fbe6f6849915cd189eac68c9684df117c137403582f600d2109c02f0c4d0836109820c8f630ad447547678e222092119c23327e11d06164895e887b1bfc21e46f58dfe1bd2334c7050f61199633587408c9f1c043b3457985b220c2226c2d90899143e15987ee87d31bfc327431d863a143a1dac34707690f3e15294a4873f099c5cf42a9858e0b245a041cb84ce093c71b4133858e0b245a64121858e0b2c1648b5081070b1c1648b4a801304cc00481cb0242020c154839f172a0f3c2b48ed4879f2e54a5282a305423394b6d8dd8873f0aa409981cb01060024090892f1dae0e7c01d8ed4873f04cc1548009039604844978ed708e2020c33481151d9600a456942a98af204ce0418009073e072c6b2812102663b0c40582a88267020c004839f039635940908133171e11cc24787f10e6e2794154c1eb19c104ce004839f039604841e786691d72020c15481151d8a2b4409993d2879f020c004839f03960c3e1338ec083970f3c0e5830f010635ac5ca8ed5058e11cc06e43cf83960c3c0418d6b172a0f3c20d83e91da2155438586650cb7096c6ec43e988e624944a08ed701c60a8c150826319ca37644408c4c879f072c2bc42738e020f741f441cb84e6106c041830f0012072c1e788870aaa22ac32d472984b637c232dc72908e6123cc56803b0fce39249cf86770cb61ada394d4a505461ca2455c555083619bc38286b8910f0e8c34ac5691e2d0f3e1d18b43175e2eac40583ce84e7020c18781cb04e652942f2c2a704ce3c62139c2671759072e139841b00120e8c18780830bca19a42aa81cb2a6117965d58d7f0bca2b9c34a87f79fc633e234ac469083652941508ded2cee5c6cc4f89ff0d2a221c493960c8bcb096c411824f1bda33e472182630bc909ce0418009061e09cc4a884cb03d61fdc2b382a30fff099c67d47f7976233fc239889c8feb099c574456788e25112139c00901061224a9884cb04e61c042f792be87d30ae4302822f08761b642cb82990a5e5a42187c7f70ace020c3fa830f1daa00ec76b430f9ad63b5416394110f261d54187811515a50c3e4978ed1314233949d48611083619bc3ff861729c6026476583e930c622f418788c490df0a9c1528ade903f4f5424747f78ace020c08a87f51252106c6b58ad31dae0a9412d847101c63764768870b0aaa19923fac5670af326b404145678ace00240418579022a0e8c3fb87f507461fdc497881f0b161e4c628974d0c9a1e64724481f9b06208c39447f795ce35fc78b82a50b161e4c4f94579822a159c2bc80828feb2bac545880b03d629d22bcc2670af11ca60f58cfc8af327bc4e145678ace0024041811508360e8c2bc86690e16155433280b90e52096c550472984b625346f3464d84b637ca2bcc48315ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec0f382e704c6603230fc5852e9a3c222c2c7970f764f4a2bdc37d1165155e03a80090af6096c40b93d30fe21cdc3ca82cb0aae16145fe8115140e0a8c1528a6c8b0b1e542c2811516be0e8c43981df1675161650382a51541155e4da86510f2a16140f58557140e0a8c08a8b228aaf4f4c3f887370fce1d544da864b04c6155c4f2958d1506078452a45578e1629b45e8848b0aae32bc31786b28b0b4f4c3f3875516c207ac5128115154915ee03a80090912205c4da86510cb2197c12d88650e3237c49e9825b0fce4e7c4da864b091217c4153820927763814498857b0b0a184413187210d6a1acc60588130ab263e430f486580ea4f4c3f8873704b61f9c9cf81eb04c624f44328cb713ca078c69b4865a7a61f9c9cf87e31959205e12d8de88ffb227c2da8fe08fd318c43fe44c18c9615e2138c3cd04e25942245c73f0eaa0ecc05080ff2c4a0df41e642ed8c7a1ff2094cc9b2b1a2a3203ac2ed022a002409482ed00ea585c74f8ead0746122c3f487510fd61ccc6598b8d11fa09ac7a981df1d66337c23482bf0b065e1c06380ef274a130203ac2ed0252002403a811508e2348c1d188170f2a122c5b397130fc9205e5c188651c3101d61768129001204546918817074611c45c1897105ae50aca968873124250b432587e50fce35642da939b0efa077cbc98cd50182030c2c197bb185e556c03a8dbe9a472e1c3ca8e989a371f8c6cb4ce39a8a50fc5a349c58fc63432176c129001212246719617159e3a7c756811d21460e8c17687e71f72337c9cf8dc711e63acc68d89c51c45346e36082b501ee0b6c0fa96652d7e067468d8d1d8c625af4bcb8339097e55f268dc00909121c6c3f084272691342604c863d2b71338e0948ac108e2123c3f387552b1a338c0ef8cd099c73a0c1d188731aa9249e49396428beb17bc2fa92be93f333d43f18f08825307940948009022a27e2665ce870fc633424fcccb31cfe205e3ca8b7e8fa32d54ba98b80825307940948ac08f2b0b5c47e41298fa200243ca81292a621c2c40b90a30fca1f9c41d875528ea56340f58cbb19261534bf582b90fc207d4325896d0b89205eb0b81eb102e123a3cac0090f2a04a674f90a30fce1d540f581288f2b00243e8879511ce428c3f2883b28ea3852473c0091cfd205e3f387552b1a33523cac8171d3e3acc85182b313f21f9c3aa939f2ae2525c9dd8dc7013218443ca48178d2639fc85187e70eaa4e7cab8958d03d63374bea88e71926635410493bb2fd615ec2c286590cbe205a1dcd8910772165c2c68338935b1ae4120823f0aae151cb5447d1801226b43e8800901e2585c24787e50fce20ec3aa873f2ae23a1466581291b8e3a7c2ce97911d2a0ecc050972b01fe0f34138837d2a81332eac695711cfe5c14acd8c931a5209ac2ce97912e56355a659ce9f1953358c1f18b8c97773954c568bba8fa300240f589ad0fa232a465990a30fce1d540944cb39e761d346894ca988e2123c3f287e710761d54ac68cd52e0a324a3e8c7d121461f9c3aa98188fa31f4479c49ad959e11c4565848f0fca20ec5629705150d249632897ea87c70b4c47e407184b62d62004c07107c632a400489ad124a034c32d4bd7874a124a4bdc26304b6300a0a5c25b17ad034e33b82d901ea0adc22681f52e36556c4bd9471025a034c2569765029600ac10e81a1041932ae15182a119552aee16282c916d526b665480711359287606e8ed48b8362b470943e380e232a4a98963107c6093c55743e3801254c4b188ca91576287403883e31966170465cc24f1c7532ceb1881df1da232cc1628e2c87c732a4a98800905be5d24b188abb143a01c423881df19720f8c663cc81091d32e61658ed119673b54c508ce4995301c47364c97aae236e2640c7e70eaa5cb41278e2e98632afc73d8ccf1cde11c44e64bd7849e36aa50ed5312c6201c40e58e6c873f0e7c5be49db8af22f5a404c8e50fab1f5414d460395ba55c46f041078b06276a038c10700e200240f296310746390c12786028717160c7554107871601c40049631022a2024083892903be093c6188cbe820f202403881152c62041c3ff82671c8a602c574480980e204544048a1d158131366e08a9b11e63712404c10719a11d661d8878a8de711c4744438b80e258c455d838b0de60e8c1278e428de70024038838b03be1bcc08a96310eb220221f1c6c1090603dc1db841508c218bc22a87a507c6627c277856d0b591d6608a963108e20b2c24887e70fe21d5439b8759189a093cbb48a6e989b5cb49c9958d0132093c4278cc08eb36044c2c438b9576180c00480711576077c08a8c4d1d5a2b3c66f81290b060bb403b838b0eb13136004807103be045423884910fce1d54621ccd110c3563456046f3957601c400481152c621bcc08388609877099c68d46f383be1bcc1d18e1d1d52586c7564c319c8e1d345584809849e2024418486190c23034133824f1cb930361518a0693b3093c55b486184ce2762379c6f310c1276e15193b904ea276a603cb330b122f12501c2cb2ed10f2e67e857f19f106ce16c947a80e306cc1e5807114052ff6bb48b2297232d8c131813f163928861518b2a9167574445c43cb916601c41e583a309250f2e0048bab0796284e9e98bb0916701c400487e70fe24e7c39b81b3142617c41318a210cee) (ReplayFast.packedGroup 6 0x3dcb5f8269185e0bceacb822f0d02058ca0a427183be00940048271022a39fc3ed867105760bcc37f8469112e224445c95d7294e007428e97f485e7176c0f582f28fb704543ebc5db04c2357c1f18b8884e30094473846f091e1f9c3aa939f0f961f5cb5582712de91f5e32481e707911f2e237848f0fce1d5450285db07c655c45434641930e0e8c44345db96aa0f8c69442f388de123c3f3939f05e60f8c6b087cb1ab90bce5c397cf171509c6382818f989a55c456497cf159903fe07883b32e5603fc050827082532934ab88b5e80eb2b8cab88de8804b009409480750012063c17985db11fa04541278b788bb704545dd42f3822a1d020c7c025025201d400485db031e1904179846f091e1f943f3939b273e61cc0fa80f505b20adca388115138611a41338bcb095a0794c4f97952f310bce68982f3022a63643a497688c83176c3eb846f091e1f943f8939b0e6e61cc32047d79a261f5c179889c831f002403a8129004a063c237848f0fca4e6cc39811504b62d92320c115167227945a845db9e1611bc24787e5273661cc2ed45e783ea04fc10d97672b2d176e0f3811504c62c7a179c11530f500960948075001200942ed89dd054a0bcc85187e70fe21d5439b89011061176e004807502520094785846f091e1f943f387f127361d549cf873730e620942f38a810fc627945818a970d8219040fa82b92cca06841338263160229a431885db2905190612d8aa88bcf04a403a8009004a3c2c237848f0fce1d5424489f3145a4e4c04c85e72f221f843f485fb0e35179e03a846f091e1f9c3aa81292b1a4e7c69285f11a3e155c0f28ca28aaf11bc507848e804b0094179846f0aae179c152944503be622a2abc46f05ea0a944ee42f5858e5112179c24f1ca9009617a81f51e1611bc24787e50fce4e6c3aa987305e6155c360802514a2243c54b40258d8207d424482a527265cac04c87e90c82243c0128d8e8c83077c5a8455788de0bcc2ab85e783be2a5a2abc46f091e0bcc3f382b503be07d4a728da485e707d411381a9058e098c2ab88ff05e6099c5804557891e098c3f3939f040606a42f3848f0fce1d5415a93930132086c09f898c891707d416d80f710a6067415a96bf1a390bd678582f508de123c3f38755091612240ee82631231122e69c9571152d0bd6163818f08de123c3f8873704b65f44554418f84b637f2094c07502524f4c3f8873705960bd42ab8009031e122cbb489b50cc21e5408a8b24891701d49e987f10e6e0b2cbb4855703ea002403a82f50252063c15b80f527a61f9c9cf89b50ca2192c3ca84890c82122c3ed846910160b642bc9471113e2dc2405c11516411f6e13187270af22f7c2f88be28e4f327c2f88ca089174f4c3f88737091519069e987f10e6e1f9441d888309160454599448b89165b7c08a8b3489175d3408a8b36831f4f4c3f88737136a1984165818f2ed24f4c3f8873705965f44537418fa7a61fc439b82cb10965da40fa93d30fce1d544da864b0f2a063c39386c105721f6c31887e92f2e02649c98a3b14d617143209664831f07d49e987e70eaa1f9441d89b50c961e54244826311062f7c53d880b1876122c9c982db1a06026411f86370fd208840c7880e90974f4c3f8873705965da40fa89b50c96122439382b90fb618c43859797043a1f8435a86b32d2a10923edc2b927a61f9c3aa89b50ca229f424593931a123412393c2cb27a61fc439b981105cd187e39387da82530bd403a80090252093c71f41298aae01d40048129110216142ab8075001207d415b82cb0c3e219416c80f528e212244da884b0c9611a45b88579113f1c6c31897989103161444081e5181a326a425d3d30fce4e7c4da864b0596227c2bc97691095227e68d8c9a910304a44f28115165e529415382671a225b7c6874865aed2326a30fc9e512ee3432094c61f0b0a0b2c4da93d30c961f9c3aa81290af22194bb48a7690cb5634425c26317b5187e2c289e519e90bd62ab80750012187c17a884b0f2a26d49e986510cc21f9441d888110ca390c1318883022a2cf40ee8b0a90cb5b6c4324881909626d4330888104c6077c0f38be8910326d4328866127a61f9c44087e51076098c44181e718412206b6d9847156e122c726484b88e207ac425811527a61f949cd883b1102220c0ef8ce291033944c568bb6909711c442587970f7621cea968f049097212c1d1887303be35140058a8c909739440058af085eb187c360855700ea00244258795136a4f4c32887e5107607ac17a80f525620454131889f0746220c4c088811699227e5e1888116310bd642593d30fce1d543f2883b136a194413182f51106227c44087e901324e4c0ef8a52913f1b04244871b0fc2109c84392b11526122c6c542f5a7a61f9c3aa89b50ca2227c44087e905ea298a44fc4890e362bec3f0848b1e4d219608a8bac909707ac9e987e51076212c131886503be2fd2432c1dd1102099c6ca484b9106098c63a826711023cca30fc075001207ac30f884b136a4f4c33087f10e6e079cba682631849212e2c284710e42093c7294721854e3d4c4f4461f8aae07d403a82b50012187c3ca89b527a6192c3f387f10e7e1cdc39096772e9a5bf4425821d0436079c30880992bf6098c637484b856a080c0008b912cca204e42585c48e434f4c3f887370596)) (q (ReplayFast.packedGroup 6 0x1d543f280ff03be123c3f38755272602643f88737054a24046a082e301ee0af40fa81472d7e088c179863d17e50dde1bb8009004a042c09481eb00ea05541c683c913a50e360128009021604a403a846f06ee098c0f58155071a0f261318267074607744c4438d891e1f9c3aa957103ce2f9a1bbc009004a042c09481eb00ea0554237848f0fe21cdc3f3873f0eaa1f94361953101ee0ddc1c68afb15224ac412b8e42871b0a9407f9393120202640ef82bd1b12352431e81f5028e088a1bbc46f091e1f9c3aa81df130d055623782c713aa23fc4f3407583d6066c03a815505c622541f4825b1a6101d603a82e32d560fa445140758f961f7443984a500ea0a94118824f156509c60fa96bf05e505560ef81548337099c783418f8b8604b2094c10b004a00241bb81eb031e04a40cd81df04e2098c0f38a6684e311bc24787e70e7e1d543f282a501fe4e4c04c8f170746098c2528bfb06f636320cdc46f091e1f9c3aa82710746098c0cd838d03ba299a1c6d57103ba303a0cdc19b152a248c553419b854a129424c412983be11bc24787e7273e5b8c30887f10e6e04a40cd872101ee253c0a39692833711bc24787e7054e3d4c3aa8557130d04a6237848f0fce4e7cb718611054e3d4c3f8873718a21f949cd987302522dcc13181f52b2e25320c7c1df03d6042c244871d004a00241bb846f091e1f9c9cf818f2a6241dca23851901ee1d5426594ff1eda1a340cf894f0c82129412d8932831f122438e837708de123c3f887370fce4e7c3aa86c3054e31447a9953101ee0b8ca2390770a32155c1c6819b10b611bc24787e7054e3d4c0c7858b0fdd0e367b686411a92067c15a966486f718dc50f437783d6077c1b6cf091af63c1413cc2c70dc505565a383cf151905263198390816304fc0fa85e7043602c45da410b829200940048155021639fc08a827908de123c3f3875510c109e640782b908de123c3f3873f0eaa1f9453880ff19a6225cc0c827904ae103a13cc7e10e025e4431e82b90d8607d4b32856f0b5a13c410e410b804a0dec0aa95312ed6239c23481490792042c13c8b6704ae2e2213cc0252ed60ddc237848f0fca4e6c13c858307461fac3998489018e595c2628e1f0bd207843044279964e595c65d410b804a05541bd95312ed611a447383c902922dfcb3b8cd12ed6031c0858e830b060e8c237848f0fd61ccc3f287cf1d0a39f42f4902d098230aa085c8fd04f211bc24787e52736042c1f180c701e61f9c39f87cf1abe214c6ae83b3205a16c41d185830f1619541b6857b071a53da1e4c46f091e1f943e783dd0e0218143f084af0b8614f40f2865686f70524004880f1706335474e84730e5e1f8a0aac54d022a00940a4854d11ce11bc24787e70e7e0dec41286f702aa0f2237bc2bf00121bfc13d9547257e184431685ad0ad6529c07087d111fa031c161927d0d421bda1e4c7d708de123c3f587330792370c6538dc10b0617a40f08bfe8793097c0f083c890530cfcab7437b91ce009441288290c9e10f41bd482983ca1f5a412c8e70292203e237848f0fce4e7c665454d8292002473f846f091e1f9c3aa854d1581202e5149571065259723edca3b0fc6293a367ccf51e121d3457140758fce1d5403a418fa73e1d541388aa30d9e2bea0a4c149031e045400487da8caf131442980c9315a40b432b8b888fb739fc0ef84c5315a2dfa0c7c149031e0094004953105c607ac40583e90fb611bc24787e7273e203c0f382531049164e0dc84bc87d30ad436186ff0c6241a4b33859307d1209661b8a5911e630ca407ce1d155623cc710480b83ce202c12982571869202e70f826918251f6e5628e99115a3a72249c4930f970e8c782418f82920094004818f1cfe04540ef837a898b34ec1f18b6686f719cc2ed418f83be39fc23787cb091e1f943f387cf0eaa4e7c1bd80c903d6063c26286ff091a41dc32593b5049636f2262c46f091e1f9c3aa837b0496370c13481e717fd0dee6d39571155509c6703957115f904a6237848f0fce4e7c3aa81290746249c4754149804a1b0c244827103ea0524958890f01ea04720a4c2710012131473f846f091e1f9c39f80f503ea0ad401282dd022a59dc429814911720264afd8611123e06f410e4149822a59dc42981e7004a0b7436182b503ea03d414e819d101607ac0a4837b1c5626bc10d96a902d613221bdc3b308de002424484270e3a42148d5882906f20dec742414983ce0b7436182b503ea03d414e819d2d7e05241d5957d282a5aa40b5851d09925a8437e44c584e2009400487db08de123c3f3873f0eaa1f940fa82b5004a0b7436188310462131407b9665028e5afc0ce880f05e6209407f8acb04d22962412ce9104d230b2179c1f505ba0bca407c1f50c7a209411144c5804a20c4237848f0fce1cfc3aa87e5056a0b74004880f01fe214c31e97910b46164c262953b025a56e4a0a957d02d65252429cb8107c6355a418c1eb08de123c3f3939f0eaa1f940fa82b50d8620c4b328147033a214c4bc8865159a15fcb8e86ca90cb1cfc3aa80ff10963a4a429c1f5104a086a425d39f0eaa5a0a418c80b101e23cc6ae83e3170d20960598824828f1b0c15a9665033a051c412c4bf0721203e54383e31485202e6b083e317151f6e0fa82b505ba2b140f58e99115a3a741188e9b2a62) (q (ReplayFast.packedGroup 6 0x2e8a0f1c1970446003c0f183cb2dbe124c3ca89b50ca204545cf4493832e078c0078009140e0a8c0f58ce88797078c007800905423e7c6558a0685430a844da865104b63782150cddd0542281a111c00f0012088c1e58ee921461f949cd9873174604540cb43cb8446065c08a83ca891b33bc4f28d748797003c00483cb0f2a00ec5d043cb9dce15a45cc438d84b63772111c00f1cf6065c0f1c00f001239c43ca811516f906b65d08785173d065e0d6800f0012078c0cb8ad715c226d4328866115ba2abc12d870b153e5b6c05841978012003c0d681e30d820a941e7838d21461f9c3f887550efa1cdc9c99571120202641e58ba31bca252471d82b92f22611c31e81f52cca15dc678819704450f2e3f387552726026415287f10e6e2404ab8972d04ce26d432583cb0572123438587e904f63202246ce37081f0bb476e43cb9bb6180c4bd862f0e16215a1c6cee908e2099c12d8ee51bba1c2cb6d87e10162331a0f1c1e315c200ec56f41e390de0f3c1c690a30fce1fc43aa87372e5a55c448083e91746379471d82671dea0f2c67889e51aee098c0f18c5887d321bc50343cb804a0ad431b86531dbd0e365038ee885e70bcc3a941ad87d2239c00790a30fce1d540d6870b07465b6c3f08c30835b239c85187e7273e1d543f2883b0fe20fa41c6800f081e080c4ae8e7b157e39e4a3a80f10566525cabf965d2952384c04d84d90c22009466781ad0afa0f2c21ec6bf05aa5fac3c686590cbe187a207c8e721461f9c3aa800f07450fa600788e721461f9441d8e7b1cee5c141e5c1e51aa50e8e64b8abe871b239c0078b7d21461f949cd87a11cf50db6570879514890c7606493b485e71f3c9da4149a88e16fcb62907705c603dc36186070c163e5414e8149034d055606480c716cd04a60fa82dd0ce25adcb5290510b7e170c3bd84251359042e0648661276903fea3c822081630ae4318906903ea165c2c6975b0672215a03ac61d2ea5009615a80f705b607d4adc9797043a5afcb5e820d0672204a007c009004a042c03a80ff016204a4007811505e5003e03a811500120094085807501fe02c4094800f21461f943f3939b0e7e4e7cc39815508d20afcbb586ff112e4f6caa384cf0c220c742b594a706da0b145a9975316dd0db612d8bfc82ab05541d18263153905562f88baa801f04a40aa87e50fce4e6c9cf83c907960db437f95470c4218b421a94a7001e5da41c643cb9a2221e45dc43c98be22712094c11502510e36597920f198504a609487910f261e5c9cd939f0f76428c5d389f9241e193c71f41298252428c3f287e727364e7cc39838d175e5dac327825b16a6278459143a3966e279445e438d8fc62caa094c12906da10f42e38d112d6e0a8c4808e5286db096c15d976b1962279469842bb9a2227946cb412998a21f740948e3e816301d408a8075057603fc0858025001207ac17980b1117211a4bb586ff091a026436d8611102e11bc24787e50fce4e6c39f98732bf62e92179c7910f2e4e6c3dd815508de61cc51841558fba21ca058c15508de123c3f2939b30e61f9c9cf873f04c6096c0588721049e2dda058c0b10be2289a0aac7dd10e61f9c9cf815503be364c2f88d9682ab07241b640b1963a02c45b141298e0a19c4aeb94a7088616fc2e187870c221cbcb7140ff80ea04540858009033611bc24787e50fe24e6c39b987301fe099c59a89e5169a098c0f08b1a81ff0024085819b08de123c3f2939b30e6282a058c2bb016101d601280ff05e61bfc09480750216002453a82a32a625aaca2385b515c611bc24787e70fe21d5439b89e51202055472189e70cfd0bce094807502160024571846f091e1fc439b8a7513ca274c131826703c22992094c0ff00ea042c012800902521bfc15282f32d560e3485187e70fe21d5439b958d2ae25cb44808ca50fc233021c6c2a519ea56343aa8793120238fa179c3cf174e428c3f387552b1a5cb450b87e1165904a6085807501fe0024012812908de428c3f387550fe21cdc128939301320a94480972d2ae25634179826304ce56340f08be085e722ac64782ed1931094615282f482530f3c5d3812919ea56343aa87e71af65e8c2494129904633d207fc07502160094004981101fe04a4367846f091e1f943f387f127364e7c39b98730fb6240451996f50ce21c1424787e7273e60443f88737120228cc4f38ae71ea612941318a7f152a299c4f687fc825303fc03a810b004a0024367953121461f9c3aa98110fe21cdc480958d273e09440948155101632fc39389af02be0bcc1bbc26317c50bce3aa958d273e0f2cbf14155a13e1c14b7a88aa825311bc25240ff82161fd4085807500121b3c07f846f091e1f9c3aa958d0252099c0aa42518eaa56342c58cfc82ab34840f289f0825311bc24787e70eaa189a07fd81108de0bd203ac009004a042c09481eb091201d4237848f0fce1d540aa86ff091a03fc08e82e3112a0fa44ef89d081ff1bfc246846f091e1f949cd98730fce1cfc3aa82bd04c6096c07f83a3094a093c152825105c65aac1f48a9884a3292451f8a410bce28e207fc6ff091a4e6cc3980ff05c60fa46fa972d154503fe52680ff176505560048025021604a403a81eb02aa098ca9880f705c60ddc17981df1526294c1388251150909c615e827085e711bc24787e70e7e) (ReplayFast.packedGroup 6 0x54d2178c2b30ef106b634181ac85db495c0e342d1857a168c27386de859b0a94138c47901c509ae26b98df00723d5a124c175227606249a6424786d614541b241e38c2225520e5c7072bf10526337879c828f03041b9413fa0ee052434640718042052c094813f00e2003cbb58115048e093cc568b7c827f54c40a58129057201c4010800f092611bc09f80c9028e1bfc44b90770c96428c3f287f10f9e1cdc0f193b5001639ba0a3c13f0926003c0a3824f157d051e85187f10e6e002c135413f8926052c09482b900e200840078e13155e0a9485187e70eaa5cac7178897039504a6038800f001204fc08a814702522aec12788fd16d5051e718824f1ce104fe249824900e2003c85187e50fe24e6c39b8147027e09c456f800b1cf109c685187f10e6e1f9c9cf87550fca1e040a58021001e314455f9497013209c419681e704a630a2138cf8f213e0f940f585b51aa65b4466782cd185104fe00780710926428c3f2939b0fe21cdc0a387e7273e1d54124814b004238e47098aaf2dc64e4c308809904c6088460b8145027e0f9465e879b1c69051e094814705da4e446288b6a849301c40078249039609ae12b8e768493003c03882479c26099c71b41e3955e0c7456a414b80e2003c00481e3022a09c4123814b1b71091e48b8aaf04922afa0f1c071001e052c09441478192031c5b541298b822df2038c071022a051a038c071028e0084007800902525dac1cf824703c5088e38083dd0c0a077625781dc825301c40a380f500421b0c00780090252088c5cc8b7d17422e7485187e70fe24e7c39b829b28222ca49588b40848f23f41648e6c844711cc0078e6d05922872094c071028e00840078009091204a4485822316fa2e7c5d082a7094e59dc5cb4223801e01c4010890b00121224094814703c659dc47e826b059239e473b84a71cdd06b616e86fd2c6a091a038c00f00e200240078021028e06b41788ecd21461f9c39f87e5273611a4c3982d1044614ac37b42238012003c76687e5273661cc6dc826104450bc60a380210e020f7495f954709da17bc29e41ad8012003c0d68ecd21461f943f387f127364e7c39b82ed05e20a6c1948b7d165250440ef8b408653428c3f3939f0fca4e6c007987305a2077c19641ad8042003c004827121461f949cd81ad0ce21c1482882d100e106b61768223035a1e14c398db884e30e3473841ad835a2d620a3c021001e00240a3953106522b4cb55836d21461f9c3aa827127265cb404c8267081d09c63f3875507461b0c15c966503ea09c466782af08fe040473780992f2218f42b796cf0b5909c6b558e7701ee0b74138826918510e8e38083dd288e41dc2e1837b8cf60eac14c89ca86db5aac0f14329828e0084a98800f00125aac76690a30fce1d541b683a283bb170c29e414780421b0c00780091d9a428c3f287e70fe24e6c9cf8737028e2b7c55f9873148a03dc24c81dd15b60a6ca088a7325622a220eec00f004200247668147157e428c3f2939b30e62914bdb826715b9051e004800f00423b3485187f10e6e54c40ee8329028e39e41318c57135619c40cb85790919051e3f3939f028e0cb413387e7273e1fc439b837b0f3627947778d710ce2098c2bc8c5286f733b4a0882630ce2276c64a432d9cea0a6c6674329aa62003c01097b706523bcc1338e788653077401095310012003c76690a30fe21cdc3f381470652099cbdb8ced13ca07946b94329801e39b20a3c1f5028e0ad442541dd8012003c76690a30fce1d54ab887f10e6e4e7c6dc8de32fc60dec194941104c60cb40ee8c0286f7002400780211d9a428c3f387552ae236e4a9897b706db099c30142f1973a61cc73a41298e0a04a2176cba130e639e2168d87307c6354a111ce7730e62e7a0cbc6712ce226bc28e81f501ee0b7436193aa8043003c0108e7b19720084007819715c200241118ee8832f003c0cb802100123ba41688e7b21460a943f38755020255c404c894905da3792168ce7b08de3bdc24787e70fe24e7c39b89bd2822098c6788d7703ba3162010c021001e002476682a1001e38b2150c2d10cc2422a010c19700420a8408a800f1cda0b2c178837b0f2a26d4ad0864b0b6e2d04131857916210bc6007865a8543003c0cb802100123b8c73882a1022a2e62150c2cb001e002412d8ddd146e06dc4da85b70182192caad8d6c83c739c41338ee48043124c15081e30d82065c007802101ee0b6c17882b903ea599424581bd186225b47be89b485e3003c85187e70eaa196c1d1402185e21fa404c836d0f2a428c0108b7c8933096c54f42f18f2a01c60388b7c8543078c0cb800f0012122438d82a10fc2428c3f287e710761d5424c82f11cd9126673b8add2e5a3b72150d0a305424f541d14493801e002476641bdaf2218f42b7821d037a4fea1f4c4610c7a5e621e5d4eb08fd0dee3ca8b9c83c70f2c08a8009001e065c1e581e321461f9441d94750fe21cdc3f3875506f60fa470982ef1c690dee56f8e792e5a55c49c9826705965da41318edf1bc602647798cef06f6315a1f4d39f0eaa03dc1f4888305360bbc55f83a31aa6333c0fa92b1056a000442543e987d239d21e5c00f032e0f2c3ca8b9d17420bbc5be43cb801e065c00481e39dce3b8c1778e70832f002400781e31dd2065c111d0a30fca4e6c73d9873022a)))) (q (q (ReplayFast.packedGroup 6 0x1ed445b86b101ae5004202456785ea155c08a8aeb095607ac5734557854a0b1c2b342f5822a0bd453a855715d90bd6c0880710c0616b417a46038aae3c6c4f287970f76428c16386170142026478585851e0517a631e87e12eaa1c6a2e3cca1314a328a2e0c651211516c61518a748b5b11c467f45a3b14232b22c9c66b2f69162e15180e28b0b18dcbb7457d8e1615ee23289fe8aaf16144f245538d0219ec14a84fc8a9b518c25793cc8a7b060c8e3453b86a6084a295c421061214aca21452f859250443c887932736043c1aa810c8a570dbc1cb978104dd13fe2bb941889fb0e5ca0c8311086d13c6b608328898b511cb3886a30e3913060eb97188583069c160829c830313040c0818b22251306976817f229912dec44913489175a04c3b43d180c6037a1bfd3af02e90d5e0e6832685db493c076914485d75b542c988da811f023ca3c41258b4e0af40e3819f052e0a2c82f870103be1194b6081252222579c483427b85ba0af49be81c7033e0d5c168957d21fe1204c3840d981b20bac176810504f6122c60f42eb85d6307c176c1e701b10bae08e827b01b204140fa8631123e0af40e0821c84f703640f38c7e84e7604c176416184e61d5a082c3d11d01036674084b7020a119406c859b313e0dfa09fc1a3128d042e175894502c2041ea80802a820b33dc06c84c1096e02c408281071ce5041609f80d909821c2c25b82b904f613142788105049e3a32082c077055e131405081050ea61f3c08580d90e1612dc83485970b1a18c427e971b0cba0a642a386b289fb093c74b410b88ea042a278c0d9098212dcb6f8ae4898b036438584b720d215dcb6f80b11c362ad44b584c4827f036426084b70dea02c472c824f1d4d039638080e50572511c11185c3027d139eb3b811c89b30ae4b6544c388ca1c2c2cd86d70c425b2413f97bf07ba0e4cb9c812c88c3118426144cbad820e5c0b686f8898b07946a344c38b36121a25bce81096e098c12d8c08898331fc25bc1ed01b11296b09806306c908c61188f1289335a4c0ed4455aa0e615c21a440f882a0edc3d242318b6e35f206cce811e1a33dc06c840e820f093c71940d98932041c767846501b208c416d80f707a20ae40fa849328e216841d5837e84630b6c07b848504620ae40fa928d28e20df42d081d309f90df6232985f128e18ec2e584fc8463226470040d98932041c1188ecf08ca036416d80f714f21b046be82c72ed21e4c3aa877d2c620df41e8972d057207d424985771df618f4baf40d9893212140838ecf08ca0b6c07b86c1094a0ae40fa928d2cfe1154246839101b2033c1e1979104161644138812d2ce2147411f44a5ad56380224cc2310239124e15c989f111902fe15c82e10c7602fa1becaf906fa11d4577448da9fe130a243c39707320c4c1b8802a875718c40fa833915fd0df657c80e3151d0dce1b985910b42250c2978629090d0dce232985f0782251c31d85cb0aa5059e2d084f4817f18a405f8435282a068c0b3822e817f119405f81a3075509de17086ff2f7e09dc25b828106e610d40d1812c86e71bfc310942e84ef12e42e588a084e316442d083aa846333dc1388231022a2ea408a8bc12ed21e449cd8277111250fc7204277822a2f04bb487912736222408680c104ee35f4bc4825b1bd607d4ae289a484ef222415180e31e2509c61bf976b07a108c60838ece837b16844a34107820e3454151823115ea56343aa8793037a240472b41bd820e0dfc68a823115ea0dd413b82711e820b2c07b958d0ea620ec36082db04b637fc15c863103ea59943f487992f2e06f4797944908ea4d9cabe4271ad5609c213bcd1515ea56343a9939b177a0b2484d8f2f04ee3d041b996eb2f26395c06086772ab657c46ff825918f909de4a082708463041c1188115177908c6083823104e3093c72b423186fe041c16482711e820afc2348d1504ee18c4c4f81f5046215dc10e8d9b025e0dee0cc89e52cb65e8213bc25b1bfd09c615f83750dfe5dac44b92bf2a8e37fc79184cf04ee1844051835f1e5d041e0838cf6846307d431883012f31041e0838115046209c4be597690f224e6c1bd824f1cb10dee5d496eb1c8109c6083811504e208c45e082bf0b060dfcbb487930efa0dec0fa863101a6087409797a1033235f21bdcba904622f04bb4879127360dfc13886770546222408680c106f657c462f825f1bd509c61188bc1057e03d42c182a306fe1b04bb487910f264e6c3be827103ea18c4baf821d05b204bcbd081991b3e2d243d08d9084e308c45e097690f2220ec9cd82a31752426c138837d1bed08c61bf8231081f093c720423184620f4612d8dea820f041c572427184e236421bfc2671e1d0df679884790dce5e4caef864b018216d412f97bb18e50dee6be88891e26038c78642719e6209c4797437986fe0de41be930c84e71f241e840b18e1602c2111c7010a7609ca072c3dd0e02088c072868106f50e8e369975a873f07e409642eb85220baa1b9c39f074634541b98af4874729e40718479166226c4525439f993a0dcc547435783ea0af434083ab045e0d5a0e7c1cf0f110e3616e97d685a30b74a0a957d12961bf2092d70f05a21572091c123024a1e221b9c3731ab6041c6cd43739362208c750436d87662352196c2b909fd0ca638295d6863b11e407986bf0eb2) (q (ReplayFast.packedGroup 6 0x1234055860701ca0ae4bc8820b04e2164409696710a3a5052072d79f08be1c74a23854d090d02ae242848d2c6207d408a82e30d8603dc0a182b908ca0094055839080cb01c403280e5022a050a16dc04f0a09094622f8755273e525ca5482db2cb9050e7438ac11cfa5d04742404f822a01c424282e30d86094402797b70f3238ac4d78671071a023473f8163065652d431b8142835f0bccb95404f84a206bc08a804f1d0e39fc56090a30fce4e7c741879b19a10cae23790a30fce1d549cf897906562b34749847f19b90cae560846b0536334a027c251035e1fec03880270a9a013c195839101ee19bc24280270d86182c08a860501ee19bc24280270d86182c7d7983d10c50cae0f781af822a01c449783e50c6a16641c88397002a0c441859493289208820cfc2e301ee511c83b8f6d0a32067c2c7408d8ce20b4200cc00b00320454560402588a25d6200cc00b003201c474482d5004a15f404640259d1211c40388489019e123c3f287e710761d54742814b1cfa22bcb8281eb08fe58c467a40198042002c7448471035e0cac23886371d0e0f4c73f82a1003238540128cd087a7117c287945e86573a1c2358e7c835f002c74481af03d63a147438cd12c36006470a96311cfd09f667d961b197d06be744814b85aa02363dc8e8280330b5435f8199055e03c485195a12fd608243f287e70fe216e433085870f121d5413e843d011a0402005c00b003234b2094c70102510066133800b0032052a094d44720ee146417183dd11d2166c2654019822a002c550800b025206bc6f780190656379a0d7c1af00160f4c6f894110f2e1eec8518de887a7002c09482c707a6185c0508de687a71214361800b01ee0edca05836f1bde24bc3378027082a174428d8404825304a40d7c00b022a2a82094c00b0aae37ca005c2670015033e15c85e88157033cb8440658aa641dcb3885c30bda13f4315953a801701c4094800b022a2a2a005c129001601940d78d8108c202ac1e94461890a18dc2308e2b135e19c41c6851d05a217440a1c1430ae6540425f44618b8a0f4e8518d7a835f019424480e5035e18246d0848f0fce11ac3aa939f1b164e4cb7197e308be0b6e04c86110aee0e64b4d87cc835f12242b3406588c23604032861d015716143f34065891218dc2e980ab03ea0094032861d0fce1d549cf939301321fa4adc82210e320a0c6c197e30aee5e3cac0831107a6553c19c81af0d65019631b80ab004a07d407b82db0d820ae4bc8820b0fd20fa4b32821d0b2256b419c90ff00ca1ada16dc2db015517163f887370c81118632a8da31b2a428c15087e7136a352c1318755273e192c0fa8bf92e5a1714ad68d8b019e117c23084870ca2368232ac57d01560b6c30e87e70eaa4e4c0508d8f0076363216dc61d0fce1fc49cf87370c0e18dc012845f05b61954bf185772d82121c06a81128cab36945018ca08ca315dcbf140abb1160a94a1c861c812b546405580952991002e094800b1b0258c4361848301ee19bc013860b0ca216163aa96592725002e00587991b01002e32a9393013218743f88737120a161400589ce8cab1d54328c7930c83002c6a0461da7a63612094c2670251180e83b94470a32121417186c301ee187433c85951326079c258819f072225d42018401131e53e41cb42f588e22bb2094c2f500e204a43018639a77a18f431382e305d5189e2d3811507221816047839685d7169c9de80f705d5180e0388129022a0944c1a8603058e0b9c3cb87bb21463c1a301c12904a2045424286c301ee2ba41958465058e185c04c8eff0c7a5e441db838f27c1094607282b90c621bfc36c94472d5e18e2072c6f501c904a60948251056a181417186c301ee1224301871d288e41dc28c8871288e045424282e30d8603dcb18861d13b20b1c30b80a1049e3932301c6030c4e190408a94110f2e1eec8518ae28c83189c08a82c70c8250443fc87970aee1eec0278bd715a1190608a8ae68c4f079c31394110f2e1eec851826318b9189e07b86c3090a009c337860b058e189ca0886170ff21e5c05085770f76013c5eb8eb88c4f009c07b86c3090a19bc3058197058e185c9d48099014218447258a1f04a631aa301c197010d094630282510c051876a05836f132509460948251058e0454575811513ae29d2128c2c70c3a189c128846f19ea6284782462784a211bc784461d890a1b0c16380f70cde009c30589f5034a0cae16389f6834b3bf4c508cf2809f009c20d8391072e0c3419583712a0206941cc804f0ba100a60148f008c17502c3da841512ca4ad4a6a4605825212242b386038c060b1c30288ff0c1311bc7834607819e5462302d631049e39122b3c3e5125e1c1425984af0962153c31a859920ee1e3c26684fd084a1aea17ac56705e916b623285a70925159e2d685670912181438d905f00e1181646f80708b5b07ac2b3c5670c0a16b4163848919fe279430b89e30f2e02643f087bb0e36428c4278f0a8c0b1814038857d022a2c02302c071058e15f42cd979113ee3cb22b3c5670aae04542388ae70b62038a2b3c5570ace180e08a8ae88acf15f403842f58ace0bd42d6c11515d90bd6038856705ea122478e81eb0e32174c48486030b5a50443cb87bb21463c2a2d6c5ad1e35180e16389e2833b0674a8045ad890618dc20a893b076e) (ReplayFast.packedGroup 6 0x3a24a7e864b06b62b040f5847f19a106b60838029001e07ac24082d308e6123c0db87e5018233443c098ad033206b470a41f183d611cc7428e871cfa271c668410780162e9c014800b001e041c00581f1001d088eb8d87050cde19a411485bf134e04b42a786b083e307ac5bf81f1136e123c3f8873703f7279459541f1ae361c14334822903d60a542df81ed072e04b44cf954f0a9e15145894107974e07c408381eb058e099c59a875b17920ac4a2241f1820e2e2c244811d171259dc5c08615056e5a144fe8099091e129c3f382b10e7e0bcc593410b858e511447f8a2e820f2dfc111810b03d64f4c3f88737020d042e1338bca8053042c007800b005207ec74c8bb700e207c42b48f3483e303cc16382b90c62119446f8f4f12721b6c6868f3703320a8c4f286bf0f221e4c3c4877d03e213620fdc0710052042c007800b174e39fc0fd828f8ad23c220fdc8df1e9e266ca5282a31a25021eb4888be80530024005810b00523a0c5d5869511be1fda014c10b001e002c147800903f610f4014856913363c72014c32b08a211cc043856900522baa043c2b52fce28242b4808688a33f8c2b48cfc887b237c7a7899b294a0a8c67f41fb887a07ec5d784ab176107ee21e82c7065607ec5d289f7148d07ee22882b5058e5a1404c8baf174a0a9ca0887f90f2615dca22873f03f60e5a228c2c7175e6284595443d91be3d3c4db8bb11442038a147c0090016003c085828f16fd0aee66e8e93139a2b32147c28f133a3a22147cf4f0dc211cc19582bb056a3a1c73e846b15820a3cb42432b890219bc3da82ef876e10544b284052802505a15dc4731d0e33443ea848e851711cc47f856915e506b60fa81ac8217002c007810b2a61052eb2487a88217042c15d819b0516052c16984730bca51120a5c2b700125a140a5828fb15a0adc7448a091c290a2e15b80092d0a029c3e9967705a603d424486c10b5a169c9de88e3090228240f387b10c7618a4145828f0aca5eb4199982900cd0aee08582bb0337066c73f42bb85760bae169847331b25da43ff42bb9d0611ccaa182d308e64e6c41d810d11063a2406080c50c323852085c10b174d07ee21796f28217042cb3b8b7f03f6504450a41fb8f264e7c4ac410b856e12240049685021616b42d393bd0f62079c5048219024a2c4a085cb7f020e1e5c3dd8a0d091d041e16397691421036e14d83a527d1013e02780ce81631204194400f801e34b200cd6db0161003e007800b003207ac5a1847300e215f42478d550ad21fc439b810a8033002ca988071001e002c06d8019020e07ec0f388a71aa907ee239848f0fe21cdc3f3939f057615a40fd42bb9ac2042e43c8ca0820f2cfc5a58b4f05de2d4200cc2b72d0a029c23387d311be27fcc4f810708e6237cc56848f0fca1fc439b801903ea0e8c0858d6310f2328a085c2d70215041e59f8b5116420484238889c81b701c43e982b701ea003c0058f4f2d0a029c5a18473315a123c3f287e727364e7c06d81071c564a344d780c100c24e4414781fb9aba0a6c649410788e662b44688d3a81b735844d08a1a80330bac69d400f801601c4007801901b610f45a140db856e5a14b3b809901b6099c2b48da081b72d3c5a68b4512220a9c30a8833094e1f24ae54019820e003c0f582b9112600641ee83cf14d6303454b40198572224c09097550b36119407a96852ba60e64108815306e20dbc01289a5128e0b940f6854902d64444c41889d179d003e0838489167e003c6af82bb1ac22394c5687e71a761d5439f939f00322a1cab2965d2952525c6ab85770c22026422f82512d365064bc796c103f60dbc18884870cfa036ca9d9623066613f200ccd611abe0adcb4296770132355c00c861505e7167c403839685772cfc239800f057207ac2cd97552f2218446ab832b091e5a1446387e701320be422e4107820e0bcc15d443d88e60b241e780dd15290bce1ee8473059203746c142bb8576079c21e42bb820e0aecb3b82f307ba0f3c5358a9110122a52179cb3f1aba324c4048d608577122438e801907ba11cc16482bb05e6368c01d8da085e722742e342bb859211cc24798ad11fa1fc439b82eb28820aec6c988091935006659f84730031041e0388489020e16b40f382f3087a0f741e789d2887b357c1348bea85e7169c0f393bd06760ae4b4280a70ee2084413d812517d6093c5f4410789120474244846505e6124c2c882b90e361b6c11796851aaa0f7423980a70fa6123c3f287f1273620ec39b939130e623bc06082eb020e192c34294fd1b31041eabe8243051605ac08343dd84ce2d321e9d6772a610cae59f832b08e6207a195cc931aae11fc54342f39aaa2d0c1648473091e23f43f8832b0e6e0bca195c7e50fe24e6c39b88ef27220bac060861885e721e464d42eb90f2324200ccd5f1aae3584b3984a6801f003c6a9400b8032002c6aa40198032002c6dd42db81da03ac910419fa1f203a487541438f1e547cb3840e581ca2b22027c7010fc1006600c800b009d03965668a71158a23c414d404f80e2122402782b503d603940a1819f0e3a4ef431e80e5009e07ac24482b500e2050c0cf871d0c4e122417182b5033e1c741758070828718e438e860281cb013c0f5819703ce02ae70a82531855019674394e31cf9013e038848505c6122402782db00ca))) (q (ReplayFast.packedGroup 6 0x2161d28c6080ab122438c8465092616442d080092e3604b432e820300360b7cba4848303c218c415c81df01ee0e8c14880790d6e0ffc02a40798a9653c428b81da80ab122438c86c108361abc1fc838f00aa232c1d2846280ab398412786448013080c00d81e5001201c2009c8672aae5bfa004c12500120fbc101801b05be03dc0e484890026511c83b839103a6075c2e5878f0b1e0ae415a81e100aa00fc215856325d64cd4a3e88670f5d0156244842725d64cd4a3e914b02fe1eba009c1150406006c0f08375024a00241f7820300360b7c08480f70392122400981130872111422380b125625e241cc83951ed201543f0951928860c4ca48842b0ac600ac9b691ab22964d2495e93630096563a02ac3ef0912109c851927d241246ac8a592bd0fce0154017806f023e1d54042874b0e8a1c8c03d807901166182058c3ef0406006c34581df07320e5427780b10fc2510c2d5816709720892009c12500120fbc101801b0912004c3f080d103be5e2425f80b3062600fc215951281a3004c092800907de080c00d868b03be1f8408481c9091200fc215856302ba4dc48a591ab26c6062c01793d722964cd4a3e8fa8807f034401f4013824a00241f781090406006c0e48489084e48240bb80d52f1246ac8a584bf00de013404294b10f56004a0a8c30d072d004e9a480130ac60cdc9b18151266905de00482030036077c058c0b12145059e1f78489085649f499a83f126e10496038848900120fbc101801b03c21c7438d812508ca0ae416f83910982059c31e979104160cec22a81db05225e620b3c3910982121415c82df02ce243c08a83a302ed059e232829103f223e40ed836f0b96059c21a40bf88ca07d405f9798824b1b0c360871281b710d4b3840b18fce1d543f2883b12ae02c406d847f04f90026101801b03ca0494004819a81a3018c1849443072e4fac1b784af0b5500fe1849443072e0dbc43b85ab095e1394266400989121c74101801b05be042407b81c909060024ba4963101ae0344bc483bf03be00fc0f081ad08064f5c0aed20923564dc497585b300de015c28694b302b906b6244871d28fa06b476082671cc100fe101801b0012077c24483ff03c206b401f842d2816117c24380b306260dbcbc093e0835b0c341cb977506cd0496092819a82ef077c1c8848508ca0ae416f985f078218ec314822f06fa10d400a9671289214840ed829103c25df20a1c0630285049608a8203003600241b99631024a11c40bb82cb11fe036a0bbc9b31d0904965118e8882170edc9f64107896612bc34840c3846a43ca046c4250d4e1b74aa78367072e4fac00895dc809f2ecc14d8b2c80530a6c158804e804303245b6401b803600a4007800b0041009615b968480430f8c0108025058e11bc85187f10e6e098c04680dd03d22c72046c021300a00961f18b7e804307ac1f180710afa0ae4449802108de042c038857d05725d5431e83ef0912030a010c3e3171a24945c4401b8052003c005801b0042009404683e308de428c3f88737058e504447f8a4e811b59dc1f190a30fce1fc439f873704c60ad4a08824f176a2c742f38b76804b01c401283e321462e2c5218b870fce1facc6a82b30eaa4e7c3d98b8102021b449dd80990aee1844b3c978f161a0be41848b7b074a01ac29b8358804b01c415a83ef2cee5f9c04c83e321462e2c5c081770fce1cfc1b68b89004a179c71589af011a0184a5c402596ce094c5004021803600a4007800b09120474244807111be0cec2d393bd2fce16b40f38211043209ec09283e3020d006e014800f0016006c1f190a30fce1fc49cf8737300a2e1c593829b1715006e0058489023a003c00d83e30051006e2348021003618c424484930aee0ae4014800f001600940fa821d025e05dc1bd8b3913362cca0bbcb8713362e32012c00b001e11bc0bb824f004905de5b382a1171900967218b250b162de2010c02907de006c244871b0fc2109c07e802103de0dd40bb9209229646ac10996fb067e43b4a3e401b8016122408e800b0052003c1f1976b08d203d415c83ef2cee07bc0bb80712d0a041c0fa82dd251a00941cc859104e2069cabe801b2929041e03883ef0912109c070810706ea03f48b9926d238243cc10983a51755041e5ba826702a9036e574961b1561033e5378e4301b62ab2058cf0315da11fc67f4065976216dc5d5404f9786129c5d9402980e200a40838065009e39fc2be828e809f01940838029001e02c402780cf05a60a2a067c4732cee123c3f3939f1df23c1c8318f08809f122402780c303d607c2061c2b92eaa11942cd84270732574c1b8836f134a251c198854906d102c673f80658052033c0f580650afa041c00780ab08e6123c3f8873713ca33fc01d8cfc81575c6c382866f0cd208a42df812d0a9e5a1a032c029019e041c055857d00ca0edc20a845f08e6123c3f38ac105e23a1a032c473091e1f9c3aa8065158102ae00780ab2eba39f42be81eb05a611cc079848f036e1f943f389631d123344743883b273e1afc46e98ad0186066415898850b7616e43c4861b0c26187a055c0b103da02aa067c00f0052041c0d680ce83e311cc24787f10e6e27941e78a74835b07ac17540cf820e00a400781ad019e07c400583d2819f0b4c2398489019e39f424781b70fca1f9c060883b0eaa) (q (ReplayFast.packedGroup 6 0x34407080b30406006c244871d023a22e4bc489a50572119405880f50fa65a3406b81a3001a01240b4839e801b068cbc489a505c2019c00681db045e5a4a06bc2e1086a074cb3d400d88ca172c28f833128520034bd240d18912080c00d80b306e61c72059c4890e3502c625784b1037901e603c9710810b5c7c03cc36109ca0e5a02ac06104664fbcbbe4029b106123c3f3939f005262b460c4029963a00a4582404987465df427a8169099100fe0fa81b300020872004c2030036077c00480158406079400d400980e2080c00d80090092078406b863705be021400a80551e9e0e44260803f00f221d405898212ce2505c2e588c909f902c631b866d0cce1bb427e81db17b25a4a03ccf4f022a18dc39680792a9e0f6c1104079872e54445ec809922222974489848f2faa55443f340558406006c02480090c6e02140f080d705be122402a80b101ca01e4137887529e2593c09f8718816318dc35d871901a25e4202ac20300360b7c02480090c6e035c042801503c2108402a80e52aae01e4110964f07b60e5a042c0ff062602cca8840558406006c16f8049001218dc06b801503c2117c24480550e32036c3598107029e0884b4983db03b614843488877072d0156101801b05be0124004863701ae005421081e108be122415c87e12f22082c2c883a3309601545ec829103f20f6c09680b1010a1d7c28d81da816344440b48662810b02c404288ca802b117c18980b3002a5e341f540b18162310207fc1f50c0e5e0c33140db81b603fa06bc4150216035a07fd3c90d65022e31a808b086a511a024c0710406006c0f28048819b0d2499740b1982a0a84625408d887656a2024c0090406006c16f8489009202c4b7a8faf2d16511c83b85cb086a18d4708811503be0e4400a94492da2023435d40b18406006c0f082030036122407b8009009202c406681f52f0611343cc83ad0af64fac08f80ff02761224101801b01ee002402480b1075a07d43cc80cd089a5e0c9f5857b023e03fc0a198b90aa2047c1b086ad072e5a3c2bb8124828700242448203003603dc02480b1075a07d43cc82df019a1134bc193eb0af6047c07f85510002553c1cb857710ee1344092c29f024a11bc85187e7273e1b4413182ba824b098c37982bb04123a7a07fd70d01fe219c09293ff084a085443a413b884a157c31a8874824b553c1b3411f9226316c52e848f2faa3f2a066c1f505be03dc15b80cd28e212b2089c6ad044104460e493d703ae51f499a832726d904262a293d701ff07242a281d701fe43148c18189235d03fe084915321ba44cc89f80ff22b10426084933b241a4ddc9a88349064d04260c491d902ea4a9c96480ff868e0c9a058c2030036078405840d785be5e241df40b1822a02c2067c2db033d02c6101801b03be0024024857b0406006c16f80cf0162044cba4843901ae036c08f80e585220a0c07f40d78406006c16f80090092033c058811308da10e42bd86b3091e1f9c09285212f4a05ccaa7979b044102c605880d7002a512408840d78af60b7c06b9789077e039403c817303b623240a894f081cb0a44141979681631aec3598401020e005405840cf8406006c00480490392033c34f86ad02125bec0ae806107d9033e101801b05be033c08984392e92002430880490af6039417c97a4824b219c09d40cf80121844024857b024a01840b984b92f02033c1cb82f901cb050c0b0826301c9033e00480490af60494030817309725e041fd86b9083618441cb82f90286058417a8aeb04a6033a0b0d7d502c21f9c247842f08e21bcc38b8f0282c31d549cf972b2952098c749414394ba316cbea972b0142058209dc75514ba316cbea972a824b002431a8049028604ec00a9449029e04920a1c217042a04962a28a5d024a316a09dc0090c6a080c00d804905be03dc09d86b90cba100ca38820f0a8a0da4a3e8c3c8277002430880490af6106c4338a5d18b65f54050972b2d5a1d546428c490fce2f5a092c0a121d6492c92a922f246e0d4c09d411f83b601e40b980112f360446aab822081ff60e4b4740db8a222324a7893c90b9a1ad41b0938e816351247a8408b8c6a189434e80da80ab1c6431884932bba0882024c0090406006c244804900aa12144d781d7071901560fa81df0e320ae4232849303c20e8a024c2030036077c004848900aa3d3c045804911921312024c203003601541c881e10982022c08a81df00123d3c1c8820300360b7c02480152bba512411084bd0c6a4f340ed4049af1215dc7a782df24b60efc058974f0092444404c8a5d2faa04043ae88392cba3192045c203003601541c8800903be04540f083972f12553c04780b1002a050c07f885f011503feaa780d58fe60882058c2df2e36496c1df83150869022e1b483670d565b5a02ac2030036077c00482df09121c6415c8465092616840f080b100aa157c03c829107450156101801b09121c64232849300aa0b7c00481df03c2022c068c63105720e8c35b829103f2541c348852103b502c6101801b03c2122438c84650926164415c81df001202c445f81f9074502c6244820300360b7c00481df0e32119424981e100aa022c318836906d64f9c80d954f0931022e232863105721b0408a86af084a0e8c0fc81f70786022c0898445072a553c07f408b81ee0444bb0838f06cd) (ReplayFast.packedGroup 6 0x1f9c9cf810b05363a0a085cb2707c6324a083ce7f03be2dfc1f18d5481cb055407281071d0d03960aa80e50216123c3f3939f1d0e56f473e40e580e21bfc13b80e51cfd02eea2183712f0a104c18480bb01510556130825b1d0904ee0048de8826347fc8df83f123e5047e4e480a3813e028c56140e580360fbc4e080dbafde0afcb428107003a525495f85912a8e13b41c98621294e12a412140d7a8860c24210836f098e630201dc0150262002408f807101ca119c00a813108de035c24787e7273e1f949cd803b0012093c15398732dc65f8c5a986110aee0b7406d83972d820e645ae831108960dbc2a9889b031e1bf2072c01502620024072811f83ca176a072c015026211bc06b848f0fce1f949cd803b001201c41f78489049e61cc51f8b5308d62d7408f825081af00ec0728015026200245b18dc530e64e6c3c881e503d6003c4f28cb68077005409880d7001200ec6e38015026200243ca8b54807711bc24787e527360024c39803b16c9035e00a8131001201c406b813b16aa371c6e296c71f36370a09dc0d7002a0024038813b1f3637c209dc015001204ec1338e0c8277005409882cb027505462cd88c7123e0f8445c413b80121e542e08b6081af0054098800901ae2d543ca8dc681af005409880090276428c1e787f10e6e07ac0f281fb03da035a09dca3f0f2a2aa2098c01501670794005401580e211bc1f78203002a0ab409880b3022a123c3f3939f0da24eec2bb83972d8204ec38281eb06521374070825b02aa081c92f413b816600543c2811504b62e241f181e51abd02cea988015055a11bc24787e7273e4eec30886d10aee04c4101807107de1224059870507ca07b42a7813b2c6613e435d8311084902ce00a8785122e02ca098c131022a05440f2825b1951054609881150f2a053e12d8b7e8263245c094c25b1581005600a814f01cb01c409480e4802b005403881311f36053e12d8e868263245c00a807104b6080c566893531361c2c0f68a7101722b0c09d813114b100560a78015022a054412d8eb282a3096c5c596c71d5d0056038859b022a231c48f88b905f218441f0801502a2096c74a415184b62e04b638e90829f245c0a780b381662b2a0a7c25d1581047e38296b7065219c408f85bf2d82131ca9d829481cb01c424480e50239050e3198201058103460688e8280ab106c02a407fb13601fa09fc00110d104ee0f597f8824b5edc0cb40d38592034a08fc4b903b9006e101801a822310e44be407f883e0f9a03ec07f000601f2032c0651685042e2378473170504262c4838a820f0afc44b40ff8b023bda072c2bf1125036ebf193bb0aee13c445440d7801e096458340d385ae0b4c6b140d1874a398205fcc431cd902ce12e8ae881630b146d640a78562254a045c2e90ca502164df8cf080f31d041734055ae3619bc92d96b30869013e4ca81850a624b0a024c625011500fe10b93f4802b428c1d991cc8013002410181df0035004ead0908b2f8606da004c015001201c2006c36f117d002603c8489004a029c00487d3056e03d4009800d0406006cc5680491c860b640fa9471095a00fc10e81a100560594ae289af282a030438c864b0672384443394ab028a321a024c009091201e40128049009e62b405387d3056e03d4009800d0406006c02a82d903ea51c4256803f043a068401581652b8a26bca0a80c10e32192c19c8e1110ce52ac0a28be5123630e202ac473091e1f943f3939b273e0a6c66198731975013e0248079004a029c00487d3056e03d4009800d009e080c00d848905b207d4a3884ad007e08740d0802b02ca57144d7941501821c6432583391c22219ca5581451919013ec5680551c41012603c8009001a080c00d80d303e6080c00d800d002601e400480d3009262b465f829b1072213470a4049b15a38847f18cc8801301240048baa8093002403c8025013259dc15b80f5001a080c00d80850162012424787e70e7e4e7c14d804f165e2c9c12795fb04c62c943088b0505b207d42bc9471043a051419c40b18012080c00d80d316560a6c41c873716fe31445b64085802600245d74079801254c2014c415282d004e0388465001a02c4101801b057218c449c859107563d3c014801280ab0b24239848f11fa1fc44268cc2805300a41278473091e1fc439b8879197d00a6c568e14802700245bf80091656002400987970f76284a009c7412ed1003603880090912139c006820300365e241ba8009091200a408e80fd056e1f4cb4284c902ca078402a842d0ac64d248a5801306a64d8a02ac489067e01542138013a35648248a580130425015648a89848053003400484890052109c07096fa8053080c00d97890912002408e82b72d0a13243e980fd001a0dd401482e12fda12042e485cb0df219e40f081d7002601542168563235648249a4914b0a764d8a02ac481065e133403c898e8053080c00d81e10406006c2448009023a03f40068375005210b42b191ab24124d248a593630222610c29d402980120034244811d0406006cbc482b72d0a13243e980f5065e02cc0ea81d103ae01540b4967b041a1a242058085021213340d180288167261400980c1162606dc7e482cf18250036244800909ce0032024c46f0fb90036101801b03c2122438e800d0406006c05f80b2801b080c00d81e10012))))) (q (q (q (ReplayFast.packedGroup 6 0x434ae080c10c9609ecaad811b01a109ee08d8210842f085c13d8b2b054e0b2c173808b83ea1e44045879284f72154af58661197d085e08c80ba840f4e84b2e4201895e5dca07fc0ff243e03b487a40ff81d603a48744085810a08042c180fe840327ac77841d594e6160456f41b7918a2ca42c08ba08343301c5ce418f94f627b456d415f86d25324a49415d8132033a0abc15704ce005a0abc21703da06dc10b81e70342055c0ae81e102bd057606c8207058e62820aac1450f8d048e100818f0dc60572087c15503a607542bf80090ff100de15988f30a865b0c41680372736048c086879f021d09de23c852e84e317bc1cb425d8a0e014ca3f425188ee031c410400980125a5a118c00904610416004810481b3002406c424d80120e9a0adc00902b508d60048cea8467002460f4217801231fa10ac0092cf9084e00495288423002464e420b80122d22104c0090751081e0048f428403002457b41fb80123b3a0fbc009075d07ce0048e3283e3002476c41e980123a320eec0091b0d076e0048f2483ab00245cd41d380122e120e8c0091d4907260048e72837b002475041b780123a8a0d9c0091c0506b60048d188357002459841a38012335a0d0c0091a2d067e0048bdc8337002458b419780122b1a0c7c00915b105de0048f1082e70024786416f80122b920b4c00918bd059e0048d6e82cb00245474161801235f20afc0091b3905760048af482af002479e415580122efa0a8c0091d79051e16b8479078e20fc3b094fd021a192c0a3414f883a495a0a1c45b0e1a1282085c6c50d8e04b2083ce231556384c70e8b671c4203de23c89ee81cb046408d81070bee1544072881d0aaa03dc0858b3d169e2d2c5a08b3f058a1b8a085cd831aaa0b246bf86e31ad503de40e85590aa215542fb854b01ca05bc08384230866115c38380f7021604a409dc13b1d0e0934723413b82763a0c1268e4282770b4c2bf87f9158239f415982d301425cac3a9875527361e4c84d94111cfe385433782290222055c9599234825338b41268e6c82172dfc1268b6c81ef041c2aa85591856319463080f714b9041e211890281ef156408340e58e0e039407b41078d9217dc40e80fd084610cc22b824f182e306c52b8c2511e64f14b9640f785c2455a072c88f2bdd037600487c3075d036e1d0881081a3002466286611a1502ee0048cf68167002472040b188da4f0a054c59b2d8101c626f8b248077268c013c6110d2e4dbc9b0401d896e00749a1834f262900761a99848803714cca2e401780123a0200ac66b1135004e76d85810afe339a005c5810afe333a004c009004e11c400581df002a004c24787f10e6e280c6dd4015995a004e00e84712a12004a002d39b0d7e0b5cb31979302460012009c129022a002c0ef80170026002400a801b181a005a00dc00b03be004c0048cac802b005455c8b64802f00246dd801384b619cc08a8b7f002e0b5c005801302be097c615400f84be2c32005c0a9001e002c00d8471091e1f9c3aa95710251007612d801680370454007c00f00362d6c0a7800f803a003c12d8d54803b006c00e80b100e2006c00e80a900761c7c15680b304b60b4c74284152fd606dc104864b018215dcb04941881671e54a528e7e807700ec058c5691b7500ee374825b1cf90076a98801b00e2007401d81510e523a1a01dc01d015211cc00d8071007602c405980bb04b637b44cc8dca81673c1443d8de88163006c12d80c7273216dc6f6403b80e200ec73f80bb13720344c4995de8077031c4dc9398803b02a400d8071016202cc01d87290b36231c15f8f9b11725d5400e80452c2a4d540d5816d06b500ee01d801b102d02ce03884731cfa3a1c24788c71f361f9c17c8e850e7e10a46dd40b188e6006c058825b1bda586444140b1937228da054c01b004f005432680179d1200560048027002a02cc01381e5002a005a013c009002a37b401380dd002a036c07280b10151039606e8027002a03dc06d810701ca58c409d90a30fce4e7c14d8cac820f00546f840e596b6041c16498a101c9036e0ef80da820f2d8c1e78aa681ef005407b811516b503de00a802701b6077c06e82c9015103961e78a6c804f036c0388277004e037600a8dba81b7005400d800b002f005c5ad40a98b4637c200bc015001e005c00d80a908e60b1c00a80dd1be102a600b80a900e21bfc1e7801b002a2a841278dad1282036a054c0170036009e00a8a18802f005400d8dba802b009c0f2815500e2009c2618705002a080c361801701ee0b8c7c7892f2f6e41dc1c885bf03d6050a013c25b00e2080c0549571004e055413b8e870dd239f422f875d107259742bb83c1013e5ab43088917002a057473f840f1275009e054891700e20554072810b020e009c73f410b81ca042c0aec0a92ae21d543f3891700e227f473f84910a7e0342085c10701cb02a448b801702aa3a1c4948e7e8153096c072402785c6121407b86c30cde02a401340e5802a2b02054d40b082a0dbca6a851b2969005ea98801584b60554038801501ca19bc24080f50d860edca058415080a0dbc1b88965002e02a428d981b2d09039607281078dd239f2072ce8702aa005410189411381005608a80e5002a39fa072c0e5020e39fc85187e7273e042c0ae829b03c2097c619415d83c2097c5e9410ba146) (ReplayFast.packedGroup 6 0x13ec137807b006601bc1ad91872ad6467203dd2a3039a4a1a037c03302f6461c037807a829701340ba94bd037a549c1bd817b25a6462496f806f029652fa1bdc06d06ef1ceca0183fd026907a61ab81df03ce07ac1ac811b024e01a41508247066a0dda0dec1e903790dde22c81f7067e0dd40d4837703524634888835a86ef07348d692c102f60d6a1abc1e706520d640f381eb00d20a84156833f06ee07a488690bf066a549c894835722750dde034911103be079c0f5835900d20a84156833f06ea0cd4a938377042644bc0e6c1cd1b02099c6aa4377a2164454a5f8373a8da0822156c5a505590cd60f581e70a2a4a042ae85a5072d091e19f84590352149c0019111026f0dd409b817521f642e4123806f27f2441c0fbd4f329fe409c28d8437073104de26b8969217e060ca298137007a080c05c90b683071db4018c7c10411000e19f8375035201340c1800309ae0cd2001c33f06ea06a40ba84d506b645dc8ba830b061a140c001826f22f1000e0d4837506b63e0c22c81f7000600c49fc916b2302024433a94ff0a3622ec09641f787ee55ac39e91810f82409c0fb85e122fd0d6e026806f005e128cac841838a4e07a40c4818322ea01bc017807b80f61d143df820885770aec86a91e302f6474215dc2bb219605f486442bb831214f2150c56322220ca20e2d1df23fa46fc8ff84d70389092615d8c328317127c2a2832880d30d6422c8375023207ac0f381df03521d0c0e882a100d211f41c4849f06b6158c0c5856304910d6e1ad836880d311640e8874300d20d6c1b4849f254e4cec996934106f6177c630406988b207443a183750352158c034849f07160df41bb8c3d06a64cea034c5630e860dd40d4806904930df41bb80cd187901a62b18743049201a41b980cd031208b499b437ba266062499d42a183be07ac1ac81e706520a841c585630e860e341bd818502e90e361c6981501010e360408347868e4502124c5d304926054116438b8ac6127c02742a18e8611641ba833f06b60da424f81d105420e2c1c6826f02ea06249a8438da41a06248ec438b8a0e14049bb42a1a27e454c86e82a122b10e2642e893686b75c7c3d182ad861652820e8cf5b0a3a17442b88398837b52f48d291fd00da01bc251412786ea0d6408c81eb03ce077c0d481bd0ac607443a1835b187a087c1568377024e0dfe868834721a9049e09390c3220625a48a084e107b24542093c34702ea049c85f4377a25a42f4867812721f90ab610f837706fa03341a982ad07b24a848fb896909c24ce21bec175265247cc093919686ef0ddc1a4834b23f90dde1bb834918790dde0ba895f234a25a427184e1187a4c2c9a783d930290d6e1ad8175030a158c89b80810a7214dc78a435b80d20d6c3a18563030a0dda1bdc34901010dde1b98081068e450424f915286e744b489785df21de02021add4ff1eb6147427e408184d23b02034c7430ac601a487e90c922060d1c0ad85351d8101a63a1856306ea06a4040849f23b24a9c1a4806881031d0c1bf8373239e01a61ad826f171e3afc6b287bf0a5201a4040874500f645f21b9c743253d09be026953706b507460f581e706b206f42b1911103a1091e87d821321f907a60ba92dd2fca4432066c353019907460f3832883930384033886a837b1074184824704dd065e0de81d1032e07240f4857f0e9d0b0615382c086db009408e435b869208221acc01703ce05a219bc0e52f561e72197d4f30657549c0729380865330ac193c26718c50c5617488f683170c5487e818b25410c560c3818522590a862ef815a843f0a8446584db043d0c4e23c93c285ff437c871834d21cd0bee1338c4685eb29646168c352e823a1a179cb67155634ec70b82d304a23862175c26304d2094c70f414f829e501a094c3612a150176094805c85d3099c131824f18450b8e1648b0685c30b24c5b413f8a8204fa16fcacb04a23a6a16dcd5705a62e02162c8f3105a20ec5bf8d552bc23a2206dc2a701b50b0677685bc840f0e842bf82068577099c64142ada1860d248cd42a191960a841a7834122590a86890834926010a6e1ef94d111610a5e9bf93770bc24d62123c24728360daa14ac297071109965888265173d0a3e49595da83f707ec564428b878e1e4a141c457086509f611295730a361e7213dd8730ec61cc43a887610e7e031c23b83b3276a0f341fa80ef0cbe0bec17f826328d507ee1338afa835b116c3ba40b38166093c00b4125846206b4092810482c304540b74125802e04940fd80bb03c262841638160846303640bb42178b02150a0d6c1ad046207840fd41ab8bb206aa0fdc01702d3098c0b441ad81c606b40fd80bb01b2005c0bb8951314107ee2ec85d301b21c640f381fa835b06b407181e10bb2036438c81fb82d201ac8ac41ad8bb2036438c80e303be075c0f094f102d22584aa78544835708d42d7935702ff0e840fd4117a25605fc96a40e38232054201bc0f10afe00da068ccf901a206b4ae78d11022e60440718119166d038e0d695cf08ea038c65082cb2e0e33240fa82d9258e545a08bc1ad2b9e34440d58117166e5c1c664830106ed06ae0d581ad81b206b20d5d5cf1a223284b78811710862cdc3b297fc81a3085c53a8115042e29d4068811b0355034610b8a7519f216f4153847901c60b2c3c8939b1076)) (q (ReplayFast.packedGroup 6 0x17dc49b911118c1019e63085d300ce01a403d815b06a644bc883874302fa0292033c175030e035a01cc03900ce14dc05b80d780d644da05bc5370ba601a403dd2c1229e05ec1a480a50e864cda033c0b7185500e619f845908fa1c1c2fb8433126e106420f829b043e0be401c805194ba316c62e8c2b07661c5a01cc7070a89000e015800706b200c408d81eb03ce077c0018c3d0067098c730400388b2206c211836906d61d0c18491110ba611641ba81a918c201ec0198003026d00ce8a7835b235900ae00383590062039c08d81eb03ce077c0d48033067e00aa019c05306ea046425a803900a21e740198067017b30ac63080b7962601f652e8bf118ca319c469827680f72fc42db8c6680cf1e74033806984c626ea01ec55f2c9e00f2033c06702ea441c1a492a280cf019c0bc911480cf05ec96b834925bd00ce0198c3c80a70cbc2e940338f3a08b401940518a2e3f7c2af803d89d20e5a019c033007a05ec96b92df00a64bda01ec069225d00ce883807b254500ae1ac80310d2611641ba811b03d6079c0ef81a901ca108c2a585d301ae242445f860100ce02e401582f927be0d94222874309421aa4019803d0e564aea01ec6e51ec900ce8729229030a3d92015c0310a96035c1ac811b03be07ac07285d3121222fc0f384590846019c05c800706ea06a401580330d52128422293df250201f4872924f006a4912019c02b0062152c06b83590236077c0f580e50ba6242445f81e708460ab403380b9021604640d4803d00a2125c05b8291052607f4306937300660a041c781c6806748c486f8033244502de01881df06b204640728423055a152c08581eb0ba624240f388bf007a1a8c06b811b00ce02e400383750352183c22593df250201f487280b702ea00d491640b789c206141cd407da44a438403e916e80cf0ad40fc8625043900ae0f381eb06b21164018842303be03942a5800706ea06a401580510d52128422293df25020574b54806701da44ca033c0ed00cd01ee0ba8213006a4a42033c5d300d2019c8804069a22a084c89d4067a97e1ea4a0186e529b901460f381eb06b200c421182ad03be03942e98909117e18042a5810b000e1a4c1ba8119035200f424b86a303fe0144113889b08964f7c94080672d5201a403d919f254a01f60c2835a80f701ec9c3803526b501ee28585a904de49ca034d13121ee16a48ad406780ce44c489e8213222d019e033803302ea084c9524067a5c24bec96c80538a1609ba028c5d3121222fc0d4937300a24a0418697e103910146968929b0066449201ec45909421ad422496c10d1e0ce40dd81c330dd00ae2e9802b01da440201ac50704dd00ae09e803d0ed21db43b794590f8209140158035225652fc8a24035809a01b410498c480571d0c94086e5223e0d6c8c8400786b200c43498459023607ac0f381df0352001c01587432502145401c839727be035c2ca833f0846112c222860109421a8c3549691017200d402880530e56472401991da80a746e401991ba80a3475c01991e6806b433486d872b218d00ae0ef81e703d60d6408d8031000e11640d4802b072e4f7c2d2844500de00d435186a7094100d61cb840d00a2108c7ef803521a2433c86c90cd068208b201ac375006901461cb837506ca3f7c8698035806a0142015c1df03ce07ac1ac811b0062001c01590d302524372015c1df03d6079c1ac80310236046400384e900de174c484819d08b20dd40d4806900f6108c2a5830d117e1804029866b0d4619749b982e501c2128403396c1005606ec0e180f880a71a4c0289373283a5aa4113804b29f647d42e98053242216a48e140538a0e08ec03e813080a3014c019805102e9014e8ef91e923ba142c029807daa6e0822019c03302f602f439d8c2b2806096c09a407b8ba630f42af822d0a2e02da037c32b066d01a603491f5025247e2034c34923f604a49004035867e0dd41cb8fdf006a0d241a291ec806b472c8ee91f3006a47aa01cd2811f260e5a003c375035200e40ba90d122c647f4019818909ae18fca2980070ede0914036833f23f60d2c20c837d21da55cc3a181c4807311641ba81a900721d0c0e8806900de435486c85df1d7e108c1b4406f80f601bc0a5920a80df014c037818923aa177c126406f932e01ba03dd1f7239645840c4807c80d301a41a9834923ed01a61bf90ce807300e403490d3093e4372034c3532406127c906403985760dd40d4806f0072432c8f1807d22bd00e615d8693035201a401c406f8d26474406e85df23aa476438385d280d30dd40d480331eca02f439d94030fda01ec8f78309187900e686490b504d64352018c37503d6079c0d4806905420cfc037803121a2432c86490b50072049c15d90d503061fb2093d0d106ea0cd410990ce806301bc0f381eb00d20a8419f81a9006205d4a5e91df02f60ddc05e403180de0d640f381eb0236049c03482a1055a0cfc1ba81a900620cd4a93832900a205ec8ee91e502970dcc12e4051a38e084c8e54031857601ec018915f22ba02f4019876a806301f48e380512b2200c439e407d805e135c3f6863f0ede001caca407ba3c6459c8e880bd005e1cec3a2940300fa04d404f8203017246f2037c35903be079c0f5811b024e01a415082ad067e0dd40d4824706ae07a40a5806f03160da2037c55d2a4e) (q (ReplayFast.packedGroup 6 0x5ff4af080311d963b341e38ed48063240c76b40059aa6098c5f7400186b2001c0e081190236079c0ef800100620014381870707ba0b243718032800b048437180050067098c5fd4005800a098c5294005824203c4152862304b60b9c03987910f261d54b969393013600cc0028d392f22363a019cb3b2f222d12018c00106b2001c08c811b03ce077c59f8beb150e00cc6b180d3006e3a1c3868030806f11e435f803680670d6400081df03ce2fac0038707006309a46af400186b2001c24f81bf037207040018119023607ac0f381df0066014c0008e86803f1c5400f8031058a290a018c31305662b0200fc57f171a2b3c16988f30a8620b404c80a1013e4e6c74a8dc7213618dcba58e9e800315fc04e80310e2a1a4c000806f04be094c0838081003e2b3c02d8dc68103290c5aa805b946a150a00fc5b705aa15fcaf083132732007c420826d0a6e14b402d878280df2c3452c80f71871000638a809d000218449be86cb01fe20b4147883b00de1aa4af08181161900c63838a2b129e0bac6098257006101be38a8c390d520602029c70d14565e4492b82f6806700cc386805304c6019e1338b1a80a7240c023c26704c629941668c8a806700cc1338263006100ce16386e30e0e00cc1318b1c8067098c53382cd1919001e0df81c100060d6408c811b03ce077c0d4805f000e00cc023826300a62c1c5fd886d0dc5014e16380530dc6299a029c2c7054a5d0c16382e70f221e4c9cd939f0be22c74637909b10b231e2023c2a904c6296c5f788cf18ae2c44c5b852f014211b43238c4e8067001c1ac8119037e070402f80030236079c0ef8e871856011c20c841f0846014c035806716fa354c55f80331cdd019e2bf83a12271014e7318d51157a2dec05082d30179011e1ac8119037e070402f8e87000e000c08d81df008e115c2198ac1058a39b2023c1df03ce07ac1ac8119000606fc0e0805f000e3a1c92b8e6d0afe011c00e836b1cc1011e275806f00a626ec9a991b107064c7a019c2d304a239c2003c359023206fc0e0805f0006079c0ef8007002a00cc61498b11d0d00ce133803198aa30d4644857f02661fe200ac2690071001e1ac8119037e070402f811b03ce077c0038015082e00c4019803984c63a12019c26900630bd41338c8918ee299458d8c6d0266094200ac00706b2000c0a78119037e070402f811b03d6079c2b1801505ea258417d40158ac62584019400786b2000c0a781eb03ce10742b1800712c2309c1338fda800f2584040400380720d6422c800303820e641b781e7072e5b040dc811903d6077c00a84a100ce001c0e0839906de114c02381b90062174c0e88f6d129e219c07080cf18c64df43784031806201ee124803b84c609a47544031852e010c4a789bb0057098c194401580720d6422c800303820e641b78453072e13dc0f380470372067408c81eb03be127c0158015006200ec03d807d8e2a0b9419c80b68077077c0f381eb06b2046c08c800303820e5c22c8399093e011c018801508a606e40d4803b00f7253c38382e880d303845b480c28077011c10c85d305da0194034807d18c100c602395cf277a240c10c85d300f500561ac849f03ce000c0e08397008e07ac0ef8015277a240c10c80d6802b067400181c1072e0d6422c839903ce011c01c849f0056046400a8b7e80570dbc229844b09ee06fc0dc8001027e59ec14e820d025a083cc31803102bd00561ac849f1d0e00e40158459000607041cc844b03ce0e5cb60819d02360a2416180a500760052018c33111c100561ac8459000607041cc836f08960e5c27b81e7008e04640f581df025a00540189690802b1bbc0b68715002a0b9201dc09701324df401d84070a3e102201dc0bd0612259c35b803b05be3a4205ece65157a11dc06398a8812f025c061940d018e02f41b484071cc902f619883331cc902961ac849f007200ac22c800303820e641b7845308960e5c27b81e7008e06e408c81eb03be029410c8031017a035e2e989bb05d902f64a780e12f163982052c0a50512183c09680b7129e1c1c070978b007639a205bc6b70e290296377895a8063000c0e0839709ee0d6422c839906de04b40f5845303ce011c0dc811b0c4a18ac38a803105e9019e22c84a110b2105c47040078846001a01cc02b06b2116400181c107320dbc225839703ce011cb6081eb03be014c01c856306c2019c9de8903043201ee194806980d20bb2033c35908b2000c0e096c1072e07ac0f3839908960dbc01580390ac60d842508453008e06e438a894f00870bac194403989ee011c01c94930abe107c25080431d7d00e621188bf094207e4312883c8057000c0e0839709ee079c02383590232046c0f581df03520cfca49833b005600e42b1806f017900e6023833f29260cec22c81c107320dbc22996c10372001c01c84a10e2a253c18a403988b2127c630803922a64dd49a883490bba4cec0fb9376807331842998c628057079c00181c1072e011c19f949306760d6422c839906de06e408c81eb03be00ac19f949309ee158c3bb806f083e01ac034914480570cfc2298047000e00ac018c94f05d500ae2e9871500d601a48ac4007a926114c27b8047064a107cc318433041a1adc19c82e480070d6408c811b03d6079c0ef81a90062039c003802b000600e4033847d0e0e) (ReplayFast.packedGroup 6 0xa7401181a68153046406c40739822096c61c405980921c2c0f280d900e624b49ed80590bfd012602480d880b31ab434f828104fe26b2024c5ef015224b42f9870b2e7e0164037897306d6012424540a98e16116c496862d2ac217ccb9f8059094201bcae7869329a202a418b81ed0172020c2e780b680b301642f586ad125902c621195cf0bb2046408087570ea202c490b921d2426429407740b18162031c73298d31b9d02c65878b5704b22dea02cc0590bde24b202cc1ed0d261c2cae7806f0846107c316862101621a84066845b0bde4f6c2fa959d0232108ca68821f029a09fc140841f08460be43f994db02820164028d11100a1033622d85ef27b609fc140959d019a137418b83990ae20a1c11f9111032a30542918c00819b17bc2fa94d104e2173c05c81ed016f56742ec814d016e02f40669171070245b2066c387070a48ea05ece5f04b6372205bd24324a648ac924923f214a0ed485b40b18c5a0a32052c41f0771028ea499886813f0a9c164969d30e5027615282e727521e4c30887550e8e287a04dc70f11ad025e15382b10345014e15b80f503ea0b7494694410d06264487f871d04821474029857300c205c44d381550439020ec0a80cd068e44aa010c7b7018e0082040d8cf29f901ce22d80d880cf0ef40ff80de80a7076487f404f8e2215541b186b9287a61fa024c5550a360da201bc509100500ce08f80a3153500c618b981309e5007e92e80eb2201006e93480eb2255001e2d087ac8007005c1188003058e0004002d8a10175000e0028003022a0592001c0050002084411898a10462001400082110f3620dc39a88350efe160415380d90bb209d410a81b500ee059cb9681dd0006055a002c005000202ea002c2310b020ac4002801702c21e6c2a198a1106a026413a82cb0efe06c4097820502ae06cc05082210c6e076a002c00503be02ea002c105002e08c42c082a702c21e6c2a198a1106a055c04c82750efe0124af48220800714ac092400180060014018800700a63a1c00f800129c61d7441c82b32e82590c73b4001800e0d6408c8b7f000e014c7438031000a000c0ef81a90066001c0018e6d000e077c6aa800700a63a1c002857f06b211f4361801f00620acc000800303d6079c1698e7d08ae006c24f96430a8620b404f939b213630ac7a48e7f1b760edc15a82952a0a071a00dc45708fa3a1c250841d006e30d4613801b040d00de2b1804e803f00c400380531d0e001400183590232046c0f581df0352019c00f847d0e0e191c73e401f8566007c019c0d31d1200dc4ae80331aa500de1598313006d007e5be8b81167e115c20f8433003e2e34058864680cf00c400380531d0e0acc002800306b20464a71875d1072019c0ef81e703d60d6408d81190006001400380531d0e00c415994e30eba20e403980810ea620ecaf08e7f078a3a2420c85f708660524383899f185639b4a79813a8103590c6a94073a9c61d7441c875327360acc03382512ffa595c06985f71a75019eb218b7c80a7001c01883590232079c0ef80532b9e56dcad3861100de020403982ab0ea6019c9cd8beb161a5ff46174073ab9e01bc040807317fd020616d8b811b7a629c745406f88f601ba039c07300cf573c3ab87c904be5c9c6df806700dd01ceae782ab1b7501be20c814280cf11ec73f4053800e079c029405b84d230aa029cc2b04d23a12003c03106b2046408d81e7000e016c131805330e61d843aa83292726573cadb834280b7098c02d405f92f6099cae78c5480b7116c19495cf0e1a1f6423d84190941014e12d8b092b9e019a003c031000a000400183590232079c0ef8263008e319412d86e31806001cc5b4047858e0b8a018c031000a000c1ac81190236077c5608ad3008e0b045754047947a09e45274031800a0d6408c811b03ce077c018870d0e06011c1318ac0808f29645298047147100c61ac811b03ce297415e835908b6046402f81bb000a000c08d81eb03ce00c423d88590942106420b856304e6098c55f8acb15862af429a888480630d6408d8ac106b2046c3fa82bd06b2116c36d86110232046c0ef95cf2b6e00c45218259147d00c61318a8715362b1456182d31e7d00160f58e8303d600141ac81e704b637b4ae7826704c6320a002c1eb06b204640f3800500622e1a003c09900a500160f5835902362b9c4b781eb03be079c1ac800705a6096c6f682a500020b9c3c8879327361d54bfe972d272602640298f35000a3ca2029c2b527521fe430889fa800b0f1c78b400183d6079c0ef8001000a001e6ae826317ed001600181eb000206fc0e083590232046c0f381df1d06020c003849f092e0014481803115ce3b44152825b0c460b9c6f687910f265e449cd875524ae5ff4b9683791e3e0c74795403184c62c62002c35903ce07ac08d8119038206fc0008e83000e2eac12d826704c6093c6f68c83190a298c61087070009001e02f98c904b6099c131824f1bda2c646418a63184217dc002cc8701165042000c1b900060d6408c811b03ce077c003849f093a000400280311cd900ce2db95e1273255dc1aa883e80632b4c0188b1100662e84386826480670b1c15282e70f261d54b968b970f2220ec12d83c705e22d645cc844f2de22e8c383894f173e09545b54031858e0a9417387930eaa5cb43c8883b2736)))) (q (q (ReplayFast.packedGroup 6 0x4d42071d42701c5037606e8003093a126c071d349263602d48a540dd8006116422b983a81b707d40c9819130b608fa06cc4e5009d035e3868019083e18bc35a86bb317e144c184803c819f117c11540cd80ba013c20f94f880b30164609824b17fd032642c802108f60e3cc0940c58236000a05dcc8d18e229a41288c7a812f02649d640178f22608a002c2c90ff1000e1188017000605cc0f681688007000404b8003000a005a04bc097018a1b442c080ba800b0b2400240038006074c10581e104c6066a062c8390e6e504400b40c390761e043758788818317bca4840bda4da0f4499340b7923a4f2a036c33f00d9008e1a88022816b0d3c01140b3869a008a058c349004502b61a2802281570c8c01140a786a6008a04ec5330045015e1a4826e806b0d2401a4055801209f201bc057006d014e0d680d880830cb406c4029ab9e0362012c1410c85002600484190e0e1204250800902921064240866f087623b42028063256a0024383866f01ca3ffa004c10500aa02c402080ab02e6000c01480d9014e00940bb8009054e0b9c3c9939f0139009606c805300490276004817302de02743cd80ba804b05cc0018009004a02b2053c0ab015201560588041015605cc01480d92e361204337805524b6000401182ef0b6a10d4b688177014e098c0cf40a781b6000c053836d03e1029e2c082a70da2029c41b817f0e6a0094b96816e8163010400b4029808200a420d822302e6000c08e80410052106c11180d900a602ca056c17304621b8c12781f2805300a492d81d7005201044d781e1046500a602080b10e0a05cc001811d01621c1401484810cde1b0c07a975d08ce02d4056971b07ae0dbc05b8333025a26a40a280a8816f535435786ab30b6524c02740ad80520104056975d01621c1406c84810cde1bf4a7994f9072e00042a640b588ce03d436184c906e20f5a014c04101621c1433780b500521c94011817302fe036400085af046a4c349a58351227102d602080b10e0a05cc001802302fe026406c84810cde1abc05b80b500a6036411981e70b5e08d49a240b7a98e0edc4c140b582e6043c0cb82c90c2e048a058c0b12bee09fc1448faf2bf208a4020971b0cde02d4359958712c2008a05ac02301b21ab428894af3072103409685710b7e05cc2af959703565d5c08e40b18452008c02080d90cde088c35c86b502e61444ac389a71cd615acac1800111da4e3c0d54041890219bc38385f7083221f40208111094102be2ea9484808319bc38384190396088c020828904fe02a435c8193043502a600081ee814b4f6c05a86d6812715842ad408b8a26222a041c1b70341019e03380c280ff144422d849f123a125420e855b0bd61b5c0ac83d52c5101ae4c59134803b00741b5802280d30e84011406781d203ac872401f8046007c41588c080bf01ac011405d86d2020c011404f86ce087c011404988be4e7c178965d089613fa011c0231cc100c620f82828047008c0a88267049e00c2011c0231d89001e00384fc80633b042fb8e248047008c0008ce080470c3c01180e305966284bb48791273605445c78ec3213601bc75d4023804600c400c830e806300c40a8802302360c3c024826303da3122024cad1059662dc56882630046012405081ed187d012623c81510e220b2c22b8647083e110c178883f0ec253f4086864b0d6a184407496ac80630544011811904c607b45874023861e008c764815104b600c2011c15101c62e4c1278e2504c6311412d8ded0602008c6b34031ab9e372a011c11b15a215d4670808b13c9008621d98bc803f0bfc00f923b06a648f200fc351069e491a00cc6c9003208c4ace95cf023201bc070802303da00c426e801f0062008c3648231060e573c08d80b920621d9c03f401f803e1b2400c823100de5674ae78021018500c601186c9003208c4ae781ed0236240c037811901c25674027807f0172030c034801d24c2008400f40238d920064118841f084601bc08c80e12b3a573c22d870b00924f6c05786db00621ab40f281ed2bb2017c08d805d22224f9410f80bd0b9e2da4011405f8d9208c4ae792ae80bb1b2411881ed0232038408d805c80931b2400c8231083e108c037811901c25674ae780490e160afc05c80670bfe166cc0986d503ca07b435995e72bb2444402ec05f00b9019e36482310d5a17e4496405f8686008c02f8b0b01922c5202fc0c7018a307202cc25f04a6369a011c8492431006638580590b2e163419c80d908b602a405b80190a8e1ab414c86db03fa09fc11f824100c2019a00cc05901b202942cd80b70846604c00c859d03da576403780a90aee193c0f280b10182046c011821f0e864444049805f1851024e0498b05161a2c1c4b58a3881270d0c0498a5914d2298413d8a5e812701ccbc987610eaa61849c98bd28047036400c811b016e108c02c859d03da1c2c0f295d90b36165c2c683390aee02f456886b300461d0c8888bed184e25ac5ea402381b201bc05480b1028201240f280590b2e163419c859d0d82188436a82990a4a05ac11b809301be1dcc01140b181b2029400c92af00b2167400c80d903da07942cb858d067202dc1218743014a166c21198132bb201bc10f811b15a2173c05882af054a333205bc0590b2e163419c870b01b2116c25084430cca0a642a386b88047) (q (ReplayFast.packedGroup 6 0x3e401a81412a2a000401485af0006046c17b8ed107de041c00b800f018e00cc006803d000200a42d7804b00a2021402cc5dd2731014602c9142809700042d79135268a03b4041403d8636007428a986d24c649b405a90f2801b041c00b800f018e0fbc07c80010006003420f8637012a033c184803d06420f44c4a80bd21e6029c93b403d86120c4420f8637012a1f7c01483ef019a00d407080df00c2089c2c9804b007a014489a934725b64c9c8fd91a300be0222028c051015602c4869910f228a489c8604051a33247d496a811731ee4cca01ec0c10a2213f201ad26924da02c4879401b88460d92006c003002e046c22c8033020e00a400780c701f2000401e842300a20034185830d00e201742ac854b0216006c0828399011a1aa4045836f010d006e01480c7018216ac1ba806700d6006cbcd809101f60e3c24b91c521f200d494240718006000407c8107001e031c00b8033023600f4014800d06ba0c2c028842308b201c4082839908a60dbc03a954f03c259fc033820d02a601f203ac3ef27ce031c23b806722220654bcd80a927d61134c4682c900f101c61f7802904024facbcd8066801b108c1cb93df003a21dc0064051820e000c00080f9001e031c00b8033023600f421183ef094a005c001811b07de03e40a09449020e000400780c7006600f421180512a9e078406985d321360bb49cd89bb0f22039cc114051802e000c08d83ef01f20504a24810701c207d4000800f018e00cc01e84232a7e014402e885f3169014613f80e1067a4f9c11f403d86ea00a41f78051292600f40a0944901a901461cb93df040221dc1b7822501b204b201ec3ef292600f4c1b8011008a20ac417811324d243cc8e080ab00ad00f6014803d24da1e9c93a403d805200f493b87a724fd00f605390f30f4e43e2019c107002e0fbc0018707006203140388459103a00cc21981e1047a201414d803d03ae013c17c949300a101c61f780f90006041c2fb80e10e0e003c0638001002e00a42d7807101d24a0a02ad0f524de015405380b10f7a509c93540718002041c00b80290b5e03141f780f9000617dc0708031001e031c03a9279084601c203ad8730ec21d5407a972d049e004c7274071b0760156932926f016a43d2019c033015200c4001870708b2207408283970732524c1b7805503a220542e840558e0e11f43ce86fb0d42616a019c03100061c1c23e8029000216bc22c881d086601542a6879d0df61a9c144827f0146013a00bc0c50066003c0018001020e005c038809f018e11dc03a80d313764e6405cc0f105fa2b3a03ac47707de03e400186e10bee00c4078824b05e500ce001811b006501660589330806707840018001020e003c00b807100b202e40198a9b04be2962019c033018e11dc00198a9292e0b5c167875701e21f2403a8e950bee385a05cd8730ec2098c12d875514aa538c602405980060004083800f002e01c40f0805930e61d84131825b273e37b452a879b17a10166083803100060784000800f002e01c423b8059018e11dc00082d70f421d849cf8ac105fa37b43cd8ca680b303c412f8c38802f003c0838001018a005c02c80b901de035c3d087610eaa02fa06bc1e101ae000a077c003020e02e420f870d0c5e01643708017018a003c06389bb0ba61a6c93d40b980b2005c08380c50006003c01980b9084639f41d980c708ee1e843b087630e7e1d4439880ef07ea02b41e640b9820e031400b8033001e016416b86e100061c3405c81e102021a94bd7835e820336f412f8c2c817300cc05c89bb0ba6493a02cc107001e11dc062801701e23a2412580030bee016455581e11f6634ea078c00100062a6c6538dc7055e17dc0188da71b7a2364a1f4017818a003c000987301ce005a038ce8730e64e6c127825b0f2236d465b85f71406383a007c00f018a03e4523400f820e0fbc07c8003001e00a4012810d00e202640508ba508ae18dc9d683bb018603e4110819300ce0f4402e4071849e098c07c800100e207840784071800203e400181010eaa1e4c038410180025f54080410d80025f5407c8003083e2e94050972b049e1d543c9826301e20784038c071166e2ddc50185f7179901c6ba6854300e217dcc4040f1963a2c6410b8b04818703e4000809901422e9431b9698804b03e45bf400f820e03e40018025174a04340878b8716aa003c5c685f704962d9a007c0f916aa2e941258b6708ea000459382af01fa000c38680f1127e1a1c3a986112b4a09fc00786bf01f2000459381e1167e0b540cc85b70185043e07c8107004a2e9400080032e5a093c3aa879304b62c8c5a98a030bee2d92086c0f900020434b96875d1072096c6f68b630f362c8a086c0f900022e1c5938b55104e3a1a032c2cb3141009607e802501f22c4c1318b7e804b00c40f085d303c200c4001841f07de03e403280f905da451401280eb24f500c60188002820f041c07c8bac820f3a14c39939b0f220434000800310f2041a086d87327361e444bf4017a736005a083c11b14e9041600184592d82128203cc0e700f102ce0598023227103fe03b8cd080f35ad403c408381f20004074808301ea039c3e240a5897612bc26780a481f3046400140f784c6093c52b40f5831e29d42c181d481d30004743800b19b216040848ed081cf0a942d840e580d2) (ReplayFast.packedGroup 6 0x7c001847b0046046ca18802708b603e400085af000a3a1c9b480e7036e03d4c1187930eaa5cb40818d0700ee3b7a002c0010b5e03e4005800526d206dc2bf802503a9001607c8001174a004c0024027803e2334001400b8b5e002c9b440219d06000c08d800101ce03e40108009003e000c23d8ae7004e115c1db83f30056608c3c887932a6a143c7a3402b978e2f14145974c804f2b9c00080e701f20084004800300de009c5d28bc7114a2f12013d82305921e4c3aa972d034a3ca2012c0a105c1008e42c8002804300ec007401f8006106400ac015001d006e9ef856d09a5005e6688ac11d122dfc2c08543028e028473e400f800e03e4000800f002e006c0f0804314562c6c5f08c7705b207d443c8791258e322c341899103ae505200dc01704b6003c006800701f200040018133003621446f688fb196a2d8469a819901e60a8c43c879110761e04af08e0d28821c0c16e86831322382c2da86bd039d006e006800f0002000c00d8f151b0233ec76989b102362ba200dc00f01f22eb407c8007001e003400b81330002000c08d80e705ce1e44783883b049e391400d8d811e2a578478d401b8006116416e868313220744a0a40179d0a003e13382611b76099c0038e7f001e095c1338e14801f0034007801b002e0b740f085d304ce078400b82dd1376000c20b827f03ea104405180dd0002127c8ac80eb003e63c402781933072616c04984fb301202941ba8021260647c402b930e804302b405a932a803f49c405a926680370034007801705ba0784133801b0ba626ec8a29205235203ac026802f24f601b411b82390e724b94057936a8037174c4dd9145268e029c05a80b126ba4c641819332802f07d4001801700365c54a0a84010806046c00f8715316a11ec42c84a1011e0d9406e401f8572100c200805d032660e410e821b279618f404783648037005c0fa81e104ce058c0c6819100363a1c15c821d045e174c13380030236006c74381f50572087431e821b003e008424f89bb26b900860fa821b0132099c07c800100061a640108023082e02745c38cd91d5a2b241578080804726ec8a240218436000c075849f003a26ec047927a803f1b049ee85910ade40c401f890d212e3de481e84170045006e13386c90e2a174c4dd937722b21a64075938926da1004942401783ea078413380010d0651044c88041047e064466882671d0e00040018e830562160400b880d273e1b3424f8026802f16d42f186990a9a0e72007c267001a001c0548043145630bc16c81f5001e1a0cb728990801f28ac02181f5001a02a416c826700022f4c07c8b0d000e30bc03d80031872003c743986905621604218879b0d9a30b40f18a58801f07d416c800117a603e4586800307d230b4963875308fe046c52c400d801a07b4615400d83da0c9a003c00f001a001c0f6802a801f003400381ed0006006400b8263001e046c533400f801a098c00b800703da000c00d987327361e44ba6811b001e03da00dc00d04c6005c001800703da03e408d8a38802f0034003801903da098c632800d000e07b400c825b049e098c00180f9002e5cb400d987327361e44063847703ca011c07e83ef31525d3404c801f183617dc05d401f80061c440f684570c8e107c0188443275a01ca00dc0f900062e945848b1d083e030ca4b401784c6093c3a9875527361e4cc398b0b163a17dcba68b1e801f17dc534400d801e009400381e50002000c00680c519a2005c73e87091582031c23b82af035e11fc325875322ae4e6c45a4017818e034c74a8acf0796594a006c0c5000e003474280191d0e2b0401282d7001e094473e400f800e003c0f6805a801f000c22b8025018e11dc00381e5018a003c00b80190e2200c420f8e8701a62b3c01098a9012e02e200bc007004a11dc06380c5001e000c0f281ed000230d46af8eb12ffa11f43b0875530321924175855305a1003e16b800308ae3a1400c8711083e3a1c0108ac105fa62a404c93ad1b750036b638024800f005c00682671d06003c00d800119a2001c743879b105a4e6cbfe8d548037078402d800c801f03145604007801a003c00380172d8e3a22003c00f00060314006869308fa1c0c00d81fb003e1f8447d945710ba19ec34080030e060a143498903000e107403f8abf013a039200fc01b002e003c062800d15860ecc0658aab05ba01041308a9a8037005c0638477001e0034001801b003e0ae4029804111861844161909b0ec21cfcb9382571c2d007e381869311f6230ca2b829f0c9609840d78dbc8037240c381845b0d261f8420e88fb28ae19ec3408261000e37b404e8693016e09849a880691b71005e012800f84ce003602581070006006c211841f0002005c014800d0b5e003c06383ef01f2031402a80e10282512418c8033009e018c00f80ed224602cc8a640338d4e1ab408980db2aad006e00180350002041c00b8029001a16bc019800f018e0fbc07c803d01c205040fa80510036017427485592d2a0c7c054863705b20884a4a8061047e012c351936880a30fbc08380f9002e003c06380290066003401e80010b5e018ca4a804b060a450a025c00d0066041c00b8029001e0fbc00080e9010a61cc068939b0f22280a01ec0010b5e45cc9369279070a021402c8ed0806b00341f78107001e031c00b803d00ba))) (q (ReplayFast.packedGroup 5 0x1d241738793273e003c00683c90022012457140119da2246c5cc400f800200140038cf4801b000c08d8005000e000400480e70026003477c8005000e0004001972b0eaa096c005824f0f2632c46d78a030bee37f2006c009000a001c07c800d03c2003c1318b14801f00340f0801100120014003800f04c631d2007c009059200340f080130002039c0038005000600540058029001e3c82006c0090016002407c8005000e211c00880010052003400b8b2f31422ee2006c00d1e3d005e014800901f200140038847002600440008015001a3c8200ad8a105c202846804013800e001457140118012001c00281ed0022098c5304011802a00640018009000a001c0f6800101ce003c1318c68801f5cac131800f0eaa31e42fb87932e9a31ea007c263049e3072006c0e705ce1e4c3aa972b14ea2bc4c508af2801300140038e7e800b000c23d801f000a002447a80148013003c0098577003e000c00281e5001a002442287110aaa007402e85ff2f16175c258948b008a3ffc2018066801b00140068013003e000c002809b0002002c1348e8719b6162473b400f803e003c01180e3000a004c2bb800f0bfe008c00f801d0632004495a805c801f00140f681e5003e17f402e874300020074aa792b7000a000c388800e8027007c001847b000a07940f680010026128442285fb0bfa007402e954f0e8604ac0064013803e000c002843f0882115c24e80130bde17e400e80c924ae2064016800503da079400f805d0e8604e400b91fb22ca434c90191e1303e473a00bd2b7002e013441487390baa00dc8c592e325b6563c9454017a18263dc88740138006127400f9368800b009c0028021003e03e40008003023600cc1d883b70026006c01c8009005e005c743402f804e0084000802f006a0be438b4039804e00f2009c0030236009c010801f01f200042d7803f005e00e4004803b04ce004a01cc039006a5f54b9587550eba1e4c41c98232c863a1a009ccd10212004a01fced519ca2e5448d8e6c8067009c019803d804203e4000802500773c645d68cfb12363a1200dc01d00360e5a019c0090006046c0138021003e11ec07c8001007200cc53a8ac115da20045014033800203e401080270006046c01c847b003e00cc01797d500763a1c78e8801304500ee1e380170f26608a01ccbaf16562ec40328b7e806700d4bea972b00661d745d78b2b10721e6a01aca7515d62b040328aec80675f54b9587530eaa54d43c998231d1100be07c80011e0239f45d2891b19e5009e00180050e1a009c015c039001d009e00180050e1a0096134800e8027469c07f8ac08017098c00740058042) (q (ReplayFast.packedGroup 2 0x1400381e5108e21fc0824001801200340008031001500060048007000a002c12d8001005237a2000c00d00060024005841f04c6003c002800701f200040f08b1518ea246c63c400181f2001c00280c500020024073874905ce1e4441d801117723cd479d95e11b2d004607c8007000a0314000800901ce) (ReplayFast.packedGroup 1 0x869300490006000802b0032001c00280c515c63c240078007000a00ac001874d1d99000e0018001001a107c388800901f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38285 : (runProg 6 (evenMask 217) (s38285,get4 s38285 0) p38285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h39 h44 h46 h64 h72 h76 h80 h88 h96 h103
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38285 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R Z6400 u64 64),(R u1 Z3 1)⟩,⟨Z1304,Z4671,(R (R (R Z7151 u64 64) u71 71) u104 104),Z1304⟩,⟨Z2225,Z5342,Z2225,Z2225⟩,⟨Z2893,Z5644,Z2893,Z2893⟩⟩,⟨⟨Z314,Z4183,(R Z6644 u44 44),Z314⟩,⟨(R u93 Z1485 93),Z5101,Z7390,(R u93 Z1485 93)⟩,⟨(R u109 Z2420 109),Z5411,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3043,(R (R (R Z5727 u39 39) u96 96) u103 103),Z3043,Z3043⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4352,(R (R Z6799 u44 44) u68 68),(R (R Z694 u16 16) u46 46)⟩,⟨Z1734,Z5191,Z7735,Z1734⟩,⟨(R u49 Z2578 49),Z5488,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3292,(R (R Z5821 u39 39) u103 103),Z3292,Z3292⟩⟩,⟨⟨(R u28 Z998 28),(R Z4547 u96 96),(R Z6955 u70 70),(R u28 Z998 28)⟩,⟨Z1936,(R Z5261 u96 96),Z7846,Z1936⟩,⟨Z2749,(R (R Z5563 u39 39) u103 103),Z2749,Z2749⟩,⟨Z3536,(R Z6036 u70 70),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R Z6538 u104 104),(R u65 Z27 65)⟩,⟨(R Z1357 u92 92),Z4707,(R Z7187 u64 64),(R Z1357 u92 92)⟩,⟨Z2282,Z5359,Z2282,Z2282⟩,⟨Z2973,(R Z5661 u96 96),Z2973,Z2973⟩⟩,⟨⟨(R u12 Z472 12),Z4219,Z6680,(R u12 Z472 12)⟩,⟨(R u29 Z1501 29),(R (R Z5119 u39 39) u103 103),Z7533,(R u29 Z1501 29)⟩,⟨(R Z2482 u104 104),Z5429,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3081,(R Z5743 u96 96),Z3081,Z3081⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4435,(R Z6842 u68 68),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,Z5208,Z7760,Z1765⟩,⟨(R u113 Z2616 113),Z5506,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3318,Z5841,Z3318,Z3318⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4589 u39 39) u103 103),(R (R Z7008 u64 64) u70 70),(R u93 Z1082 93)⟩,⟨Z2042,Z5283,Z2042,Z2042⟩,⟨Z2777,Z5584,Z2777,Z2777⟩,⟨Z3635,(R (R Z6140 u71 71) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R Z6568 u64 64),(R u1 Z45 1)⟩,⟨(R Z1409 u92 92),Z5061,(R Z7257 u104 104),(R Z1409 u92 92)⟩,⟨(R u109 Z2317 109),Z5376,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2994,(R (R Z5682 u39 39) u103 103),Z2994,Z2994⟩⟩,⟨⟨Z512,Z4248,(R (R (R Z6724 u44 44) u68 68) u70 70),Z512⟩,⟨(R Z1552 u96 96),(R (R (R Z5140 u39 39) u96 96) u103 103),Z7553,(R Z1552 u96 96)⟩,⟨(R u113 Z2515 113),Z5447,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z5765 u39 39) u103 103),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z922,(R (R Z4482 u39 39) u103 103),(R (R Z6863 u44 44) u68 68),Z922⟩,⟨Z1819,Z5226,(R Z7793 u64 64),Z1819⟩,⟨Z2652,(R (R Z5524 u39 39) u103 103),Z2652,Z2652⟩,⟨Z3359,Z5865,Z3359,Z3359⟩⟩,⟨⟨(R u88 Z1134 88),(R (R Z4623 u39 39) u103 103),(R (R Z7061 u44 44) u71 71),(R u88 Z1134 88)⟩,⟨(R u109 Z2128 109),Z5306,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2817,(R Z5604 u96 96),Z2817,Z2817⟩,⟨Z3691,Z6210,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R (R Z6604 u44 44) u104 104),(R u65 Z128 65)⟩,⟨(R u28 (R u12 Z1429 12) 28),Z5082,Z7323,(R u28 (R u12 Z1429 12) 28)⟩,⟨(R u109 Z2361 109),(R (R Z5393 u39 39) u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3018,(R (R (R Z5709 u39 39) u96 96) u103 103),Z3018,Z3018⟩⟩,⟨⟨(R Z561 u76 76),Z4304,(R Z6755 u68 68),(R Z561 u76 76)⟩,⟨(R u93 Z1594 93),Z5164,(R Z7609 u104 104),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),(R (R Z5465 u39 39) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3211,Z5801,Z3211,Z3211⟩⟩,⟨⟨Z970,(R Z4520 u96 96),(R (R Z6892 u70 70) u71 71),Z970⟩,⟨Z1858,Z5244,(R Z7821 u44 44),Z1858⟩,⟨Z2678,(R Z5540 u96 96),Z2678,Z2678⟩,⟨Z3462,(R (R Z5998 u68 68) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R (R Z4644 u39 39) u103 103),(R (R Z7100 u44 44) u71 71),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2182,Z5324,Z2182,Z2182⟩,⟨Z2852,Z5622,Z2852,Z2852⟩,⟨Z3741,Z6276,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3818,(R Z6424 u44 44),(R u1 Z11 1)⟩,⟨(R u28 Z1323 28),Z4678,(R (R (R Z7157 u44 44) u64 64) u71 71),(R u28 Z1323 28)⟩,⟨Z2238,Z5347,Z2238,Z2238⟩,⟨(R u113 Z2933 113),Z5649,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4188,(R (R Z6652 u44 44) u64 64),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1489 93),Z5106,(R Z7493 u104 104),(R u93 Z1489 93)⟩,⟨Z2435,Z5415,Z2435,Z2435⟩,⟨Z3047,(R (R (R Z5731 u39 39) u96 96) u103 103),Z3047,Z3047⟩⟩,⟨⟨Z724,Z4366,(R (R Z6805 u64 64) u68 68),Z724⟩,⟨Z1749,Z5195,(R (R Z7741 u44 44) u104 104),Z1749⟩,⟨(R u49 Z2588 49),Z5493,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3298,(R (R Z5826 u39 39) u103 103),Z3298,Z3298⟩⟩,⟨⟨Z1005,(R Z4552 u96 96),(R (R Z6963 u70 70) u104 104),Z1005⟩,⟨(R Z1945 u46 46),(R Z5265 u96 96),(R Z7851 u64 64),(R Z1945 u46 46)⟩,⟨Z2754,Z5568,Z2754,Z2754⟩,⟨Z3589,(R Z6068 u70 70),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R Z6543 u44 44),(R u65 Z32 65)⟩,⟨(R u28 Z1368 28),Z4718,(R Z7208 u44 44),(R u28 Z1368 28)⟩,⟨(R Z2292 u76 76),(R Z5364 u96 96),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2979,Z5669,Z2979,Z2979⟩⟩,⟨⟨Z492,(R (R Z4224 u39 39) u103 103),Z6692,Z492⟩,⟨(R u29 Z1505 29),Z5126,(R (R Z7539 u44 44) u104 104),(R u29 Z1505 29)⟩,⟨(R u49 Z2500 49),Z5433,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3089,(R Z5747 u96 96),Z3089,Z3089⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4440 u39 39) u103 103),(R (R Z6848 u68 68) u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1788 u39 39),Z5213,(R Z7770 u104 104),(R Z1788 u39 39)⟩,⟨Z2635,(R Z5510 u96 96),Z2635,Z2635⟩,⟨Z3325,Z5848,Z3325,Z3325⟩⟩,⟨⟨Z1095,Z4595,(R (R Z7018 u44 44) u70 70),Z1095⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5287 u39 39) u103 103),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2781,Z5588,Z2781,Z2781⟩,⟨Z3644,(R Z6156 u71 71),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4124,(R Z6574 u44 44),(R (R Z87 u68 68) u70 70)⟩,⟨(R u28 Z1414 28),Z5066,(R Z7267 u104 104),(R u28 Z1414 28)⟩,⟨(R u109 Z2321 109),Z5380,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2998,(R (R Z5686 u39 39) u103 103),Z2998,Z2998⟩⟩,⟨⟨(R u12 Z522 12),Z4256,(R (R Z6734 u68 68) u71 71),(R u12 Z522 12)⟩,⟨(R u29 Z1556 29),(R Z5144 u96 96),(R Z7563 u64 64),(R u29 Z1556 29)⟩,⟨(R u113 Z2519 113),Z5452,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3158,Z5784,Z3158,Z3158⟩⟩,⟨⟨Z927,Z4490,(R (R Z6867 u44 44) u68 68),Z927⟩,⟨Z1825,Z5230,(R (R (R Z7802 u44 44) u64 64) u104 104),Z1825⟩,⟨Z2660,Z5528,Z2660,Z2660⟩,⟨Z3382,(R (R Z5954 u68 68) u70 70),Z3382,Z3382⟩⟩,⟨⟨Z1148,(R (R Z4628 u39 39) u103 103),(R Z7085 u71 71),Z1148⟩,⟨Z2156,Z5310,Z2156,Z2156⟩,⟨Z2828,Z5608,Z2828,Z2828⟩,⟨Z3710,Z6220,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4159 u39 39) u103 103),(R Z6610 u104 104),(R u12 Z155 12)⟩,⟨(R u28 (R u12 Z1433 12) 28),Z5087,(R Z7363 u44 44),(R u28 (R u12 Z1433 12) 28)⟩,⟨(R u109 Z2365 109),Z5397,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3028,(R Z5714 u96 96),Z3028,Z3028⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z4326 u96 96),(R Z6759 u68 68),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5169 u39 39) u103 103),(R Z7616 u44 44),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),Z5475,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3235 u64 64),Z5806,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z981,(R (R (R Z4524 u39 39) u96 96) u103 103),(R Z6901 u70 70),Z981⟩,⟨(R (R Z1869 u68 68) u104 104),Z5248,(R (R Z7826 u44 44) u64 64),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u49 Z2682 49),Z5549,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3488,(R Z6006 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R u88 Z1240 88),Z4651,(R Z7105 u71 71),(R u88 Z1240 88)⟩,⟨Z2186,Z5328,Z2186,Z2186⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z5626 u39 39) u103 103),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨Z3760,(R Z6292 u64 64),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,Z6432,(R u65 Z19 65)⟩,⟨Z1343,Z4684,(R Z7168 u71 71),Z1343⟩,⟨Z2269,Z5351,Z2269,Z2269⟩,⟨Z2946,(R Z5653 u96 96),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z441 65),Z4203,Z6660,(R u65 Z441 65)⟩,⟨(R u93 Z1493 93),Z5111,Z7497,(R u93 Z1493 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5419,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3051,(R Z5735 u96 96),Z3051,Z3051⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4390 u39 39) u103 103),(R Z6812 u68 68),(R u80 Z757 80)⟩,⟨Z1755,Z5199,(R Z7745 u104 104),Z1755⟩,⟨(R u113 Z2602 113),Z5497,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3307,(R (R Z5830 u39 39) u103 103),Z3307,Z3307⟩⟩,⟨⟨(R u88 Z1022 88),Z4568,(R (R Z6994 u44 44) u70 70),(R u88 Z1022 88)⟩,⟨Z1967,Z5271,Z1967,Z1967⟩,⟨Z2768,Z5572,Z2768,Z2768⟩,⟨Z3614,(R Z6080 u70 70),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,Z6550,(R u1 Z37 1)⟩,⟨Z1380,Z4726,Z7217,Z1380⟩,⟨(R u45 Z2303 45),(R Z5368 u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2985,Z5674,Z2985,Z2985⟩⟩,⟨⟨Z504,Z4232,(R Z6708 u64 64),Z504⟩,⟨(R u29 Z1509 29),(R (R Z5130 u39 39) u103 103),(R Z7543 u104 104),(R u29 Z1509 29)⟩,⟨(R u113 Z2507 113),Z5437,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3099,(R Z5751 u96 96),Z3099,Z3099⟩⟩,⟨⟨Z894,Z4453,(R Z6853 u68 68),Z894⟩,⟨Z1801,Z5217,(R Z7777 u44 44),Z1801⟩,⟨Z2644,Z5515,Z2644,Z2644⟩,⟨Z3333,Z5856,Z3333,Z3333⟩⟩,⟨⟨(R Z1117 u24 24),Z4604,(R Z7027 u70 70),(R Z1117 u24 24)⟩,⟨Z2083,(R (R Z5291 u39 39) u103 103),Z2083,Z2083⟩,⟨Z2785,Z5594,Z2785,Z2785⟩,⟨Z3652,Z6180,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4135,Z6582,(R u1 Z91 1)⟩,⟨(R u28 Z1420 28),Z5072,(R (R Z7277 u44 44) u64 64),(R u28 Z1420 28)⟩,⟨(R u109 Z2325 109),Z5384,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3005,Z5694,Z3005,Z3005⟩⟩,⟨⟨Z551,Z4280,(R (R (R Z6740 u68 68) u71 71) u104 104),Z551⟩,⟨(R u29 Z1566 29),(R (R Z5149 u39 39) u103 103),Z7594,(R u29 Z1566 29)⟩,⟨(R u49 Z2523 49),(R (R (R Z5456 u39 39) u96 96) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z5792 u39 39) u103 103),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z933,Z4504,(R Z6871 u68 68),Z933⟩,⟨Z1834,Z5234,(R (R Z7807 u64 64) u104 104),Z1834⟩,⟨Z2668,(R Z5532 u96 96),Z2668,Z2668⟩,⟨Z3434,(R Z5968 u68 68),Z3434,Z3434⟩⟩,⟨⟨(R u88 Z1175 88),(R (R Z4634 u39 39) u103 103),(R Z7089 u71 71),(R u88 Z1175 88)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5314,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R Z2836 u103 103),Z5612,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3718,(R Z6232 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z4167,(R Z6624 u104 104),(R (R Z244 u70 70) u71 71)⟩,⟨(R u29 Z1472 29),(R Z5091 u96 96),(R Z7373 u104 104),(R u29 Z1472 29)⟩,⟨(R u45 Z2385 45),Z5402,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3032,(R Z5719 u96 96),Z3032,Z3032⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4336,(R (R Z6771 u68 68) u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5179,(R Z7622 u64 64),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),Z5480,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3245,Z5813,Z3245,Z3245⟩⟩,⟨⟨Z985,(R Z4529 u96 96),(R (R Z6909 u70 70) u104 104),Z985⟩,⟨(R u109 Z1906 109),Z5252,(R (R Z7832 u44 44) u64 64),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),Z5555,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3496,(R Z6014 u68 68),Z3496,Z3496⟩⟩,⟨⟨Z1254,Z4659,(R Z7133 u71 71),Z1254⟩,⟨Z2209,(R (R Z5332 u39 39) u103 103),Z2209,Z2209⟩,⟨Z2871,(R (R Z5630 u39 39) u103 103),Z2871,Z2871⟩,⟨Z3764,(R Z6372 u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3848,(R Z6448 u64 64),(R u65 Z23 65)⟩,⟨Z1353,Z4691,(R Z7180 u104 104),Z1353⟩,⟨Z2274,(R (R Z5355 u39 39) u103 103),Z2274,Z2274⟩,⟨Z2962,(R Z5657 u96 96),Z2962,Z2962⟩⟩,⟨⟨Z459,(R Z4211 u96 96),(R Z6672 u64 64),Z459⟩,⟨(R u93 Z1497 93),Z5115,Z7525,(R u93 Z1497 93)⟩,⟨Z2473,Z5424,Z2473,Z2473⟩,⟨(R u28 Z3061 28),(R Z5739 u96 96),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4420,(R (R Z6817 u64 64) u68 68),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1760,Z5204,(R Z7750 u44 44),Z1760⟩,⟨(R u113 Z2612 113),Z5501,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R Z3314 u96 96),(R (R Z5835 u39 39) u103 103),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u29 Z1044 29),Z4583,(R (R Z7002 u44 44) u70 70),(R u29 Z1044 29)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5279,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2772,Z5576,Z2772,Z2772⟩,⟨Z3619,(R Z6092 u70 70),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,Z6564,(R u1 Z41 1)⟩,⟨Z1405,Z5057,Z7248,Z1405⟩,⟨(R u109 Z2313 109),(R Z5372 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2989,Z5678,Z2989,Z2989⟩⟩,⟨⟨(R Z508 u76 76),Z4240,(R (R Z6717 u68 68) u70 70),(R Z508 u76 76)⟩,⟨(R u93 Z1533 93),Z5136,(R Z7548 u44 44),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),Z5442,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3103 u92 92),(R (R Z5761 u39 39) u103 103),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z906,Z4466,(R (R Z6858 u68 68) u104 104),Z906⟩,⟨(R Z1814 u103 103),Z5221,Z7784,(R Z1814 u103 103)⟩,⟨Z2648,Z5520,Z2648,Z2648⟩,⟨Z3351,Z5860,Z3351,Z3351⟩⟩,⟨⟨(R u88 Z1122 88),Z4616,(R Z7039 u71 71),(R u88 Z1122 88)⟩,⟨(R u109 Z2115 109),Z5301,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2802,(R Z5599 u96 96),Z2802,Z2802⟩,⟨Z3675,Z6200,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4146 u96 96),Z6596,(R u1 Z101 1)⟩,⟨(R u28 Z1424 28),(R Z5077 u96 96),(R Z7291 u64 64),(R u28 Z1424 28)⟩,⟨(R u109 Z2357 109),Z5389,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3011,Z5701,Z3011,Z3011⟩⟩,⟨⟨Z557,Z4288,(R (R Z6744 u68 68) u71 71),Z557⟩,⟨(R u93 Z1590 93),Z5160,Z7602,(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),(R Z5460 u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3206,Z5797,Z3206,Z3206⟩⟩,⟨⟨Z959,(R Z4514 u96 96),(R (R Z6880 u64 64) u68 68),Z959⟩,⟨(R Z1844 u44 44),Z5238,(R (R Z7814 u64 64) u104 104),(R Z1844 u44 44)⟩,⟨Z2674,(R Z5536 u96 96),Z2674,Z2674⟩,⟨Z3455,(R Z5980 u68 68),Z3455,Z3455⟩⟩,⟨⟨Z1187,(R (R Z4639 u39 39) u103 103),(R (R Z7094 u64 64) u71 71),Z1187⟩,⟨Z2176,(R (R Z5319 u39 39) u103 103),Z2176,Z2176⟩,⟨Z2840,(R (R Z5617 u39 39) u103 103),Z2840,Z2840⟩,⟨Z3733,(R Z6264 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4176,(R Z6632 u44 44),(R Z269 u8 8)⟩,⟨(R u29 Z1476 29),Z5097,(R Z7378 u44 44),(R u29 Z1476 29)⟩,⟨(R u45 Z2398 45),Z5406,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3037,(R Z5723 u96 96),Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4344,(R (R Z6778 u64 64) u68 68),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1712,Z5186,(R Z7629 u64 64),Z1712⟩,⟨Z2574,(R (R Z5484 u39 39) u103 103),Z2574,Z2574⟩,⟨Z3260,(R (R Z5817 u39 39) u103 103),Z3260,Z3260⟩⟩,⟨⟨(R u28 Z991 28),(R Z4539 u96 96),(R Z6950 u70 70),(R u28 Z991 28)⟩,⟨Z1928,Z5257,(R Z7841 u64 64),Z1928⟩,⟨Z2736,(R (R Z5559 u39 39) u103 103),Z2736,Z2736⟩,⟨Z3505,(R (R Z6026 u64 64) u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u93 Z1287 93),Z4664,(R (R Z7144 u64 64) u71 71),(R u93 Z1287 93)⟩,⟨Z2219,Z5337,Z2219,Z2219⟩,⟨(R u88 Z2879 88),Z5639,(R u88 Z2879 88),(R u88 Z2879 88)⟩,⟨Z3773,Z6380,Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,Z6412,(R u1 Z4 1)⟩,⟨Z1307,Z4672,(R (R Z7152 u44 44) u71 71),Z1307⟩,⟨Z2235,Z5343,Z2235,Z2235⟩,⟨(R u49 Z2895 49),Z5646,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z317,Z4184,(R Z6648 u44 44),Z317⟩,⟨(R u93 Z1486 93),Z5102,(R Z7391 u64 64),(R u93 Z1486 93)⟩,⟨(R u109 Z2421 109),Z5412,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3044,(R (R (R Z5728 u39 39) u96 96) u103 103),Z3044,Z3044⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4356,(R Z6800 u68 68),(R (R Z695 u16 16) u46 46)⟩,⟨Z1735,Z5192,Z7737,Z1735⟩,⟨(R u49 Z2579 49),Z5490,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3293,(R (R Z5822 u39 39) u103 103),Z3293,Z3293⟩⟩,⟨⟨Z999,(R Z4548 u96 96),(R (R Z6958 u64 64) u70 70),Z999⟩,⟨Z1937,(R Z5262 u96 96),(R Z7847 u64 64),Z1937⟩,⟨Z2750,(R (R Z5564 u39 39) u103 103),Z2750,Z2750⟩,⟨Z3540,(R Z6046 u70 70),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3856,(R Z6539 u104 104),(R u65 Z28 65)⟩,⟨Z1358,Z4711,Z7205,Z1358⟩,⟨Z2285,Z5360,Z2285,Z2285⟩,⟨Z2975,(R Z5662 u96 96),Z2975,Z2975⟩⟩,⟨⟨(R u12 Z475 12),Z4220,Z6682,(R u12 Z475 12)⟩,⟨(R u29 Z1502 29),Z5123,Z7535,(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),Z5430,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3083,(R Z5744 u96 96),Z3083,Z3083⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4436,(R Z6843 u68 68),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1773,Z5209,Z7761,Z1773⟩,⟨(R u113 Z2617 113),Z5507,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3319,Z5843,Z3319,Z3319⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4590 u39 39) u103 103),(R (R (R Z7009 u44 44) u70 70) u104 104),(R u93 Z1083 93)⟩,⟨Z2044,Z5284,Z2044,Z2044⟩,⟨Z2778,Z5585,Z2778,Z2778⟩,⟨Z3639,(R (R Z6144 u44 44) u71 71),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R Z6570 u104 104),(R u65 Z69 65)⟩,⟨(R Z1410 u92 92),(R Z5062 u96 96),Z7260,(R Z1410 u92 92)⟩,⟨(R u109 Z2318 109),Z5377,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2995,(R (R Z5683 u39 39) u103 103),Z2995,Z2995⟩⟩,⟨⟨(R u12 Z513 12),Z4250,(R (R Z6725 u68 68) u70 70),(R u12 Z513 12)⟩,⟨Z1553,(R Z5141 u96 96),(R Z7556 u64 64),Z1553⟩,⟨(R u113 Z2516 113),Z5448,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z5766 u39 39) u103 103),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z923,(R (R Z4483 u39 39) u103 103),(R (R Z6864 u44 44) u68 68),Z923⟩,⟨Z1821,(R (R Z5227 u39 39) u103 103),(R (R Z7797 u44 44) u104 104),Z1821⟩,⟨Z2653,Z5525,Z2653,Z2653⟩,⟨Z3372,Z5866,Z3372,Z3372⟩⟩,⟨⟨(R u88 Z1136 88),(R (R Z4624 u39 39) u103 103),(R Z7064 u71 71),(R u88 Z1136 88)⟩,⟨Z2133,Z5307,Z2133,Z2133⟩,⟨Z2818,(R Z5605 u96 96),Z2818,Z2818⟩,⟨Z3694,Z6212,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4155,(R Z6606 u104 104),(R u65 Z129 65)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5084,(R Z7355 u44 44),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u109 Z2362 109),(R (R Z5394 u39 39) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3020,(R Z5710 u96 96),Z3020,Z3020⟩⟩,⟨⟨(R Z562 u76 76),Z4308,(R (R Z6756 u68 68) u104 104),(R Z562 u76 76)⟩,⟨(R u93 Z1595 93),(R (R Z5166 u39 39) u103 103),(R Z7612 u44 44),(R u93 Z1595 93)⟩,⟨(R u49 Z2532 49),Z5471,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3232 u64 64),Z5803,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z971,(R (R (R Z4521 u39 39) u96 96) u103 103),(R (R (R Z6893 u70 70) u71 71) u104 104),Z971⟩,⟨(R Z1865 u104 104),Z5245,(R (R Z7822 u44 44) u64 64),(R Z1865 u104 104)⟩,⟨Z2679,(R Z5541 u96 96),Z2679,Z2679⟩,⟨Z3463,(R (R Z6000 u68 68) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u88 Z1234 88),(R (R Z4646 u39 39) u103 103),(R Z7101 u71 71),(R u88 Z1234 88)⟩,⟨Z2183,Z5325,Z2183,Z2183⟩,⟨(R (R Z2862 u24 24) u64 64),Z5623,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,⟨Z3756,Z6280,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,Z6426,(R u1 Z14 1)⟩,⟨Z1327,Z4679,(R Z7159 u71 71),Z1327⟩,⟨Z2239,Z5348,Z2239,Z2239⟩,⟨(R u113 Z2934 113),Z5650,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4196,Z6654,(R u1 Z408 1)⟩,⟨(R u93 Z1490 93),(R (R Z5107 u39 39) u103 103),(R Z7494 u44 44),(R u93 Z1490 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z5416,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3048,(R Z5732 u96 96),Z3048,Z3048⟩⟩,⟨⟨(R Z746 u16 16),Z4367,(R Z6809 u68 68),(R Z746 u16 16)⟩,⟨Z1750,Z5196,(R Z7742 u104 104),Z1750⟩,⟨(R u49 Z2589 49),Z5494,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3301,(R (R Z5827 u39 39) u103 103),Z3301,Z3301⟩⟩,⟨⟨(R u28 Z1009 28),Z4556,(R (R Z6964 u44 44) u70 70),(R u28 Z1009 28)⟩,⟨(R Z1948 u46 46),(R Z5266 u96 96),(R Z7852 u64 64),(R Z1948 u46 46)⟩,⟨Z2757,Z5569,Z2757,Z2757⟩,⟨Z3591,(R (R Z6072 u70 70) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R Z6544 u44 44),(R u65 Z34 65)⟩,⟨(R u28 Z1369 28),Z4719,Z7210,(R u28 Z1369 28)⟩,⟨(R Z2293 u76 76),(R (R (R Z5365 u39 39) u96 96) u103 103),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2982,Z5671,Z2982,Z2982⟩⟩,⟨⟨Z495,Z4227,Z6696,Z495⟩,⟨(R u29 Z1506 29),(R Z5127 u96 96),(R Z7540 u104 104),(R u29 Z1506 29)⟩,⟨(R u49 Z2502 49),Z5434,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3090,(R Z5748 u96 96),Z3090,Z3090⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4442,(R (R Z6849 u44 44) u68 68),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,(R (R Z5214 u39 39) u103 103),(R Z7772 u104 104),Z1789⟩,⟨Z2640,Z5512,Z2640,Z2640⟩,⟨Z3326,Z5849,Z3326,Z3326⟩⟩,⟨⟨Z1101,Z4596,(R (R (R Z7021 u44 44) u64 64) u70 70),Z1101⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5288 u39 39) u103 103),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2782,Z5589,Z2782,Z2782⟩,⟨Z3645,(R (R Z6168 u64 64) u71 71),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z4127,(R Z6576 u44 44),Z88⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5068,(R (R Z7271 u64 64) u104 104),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 Z2322 109),Z5381,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,Z5689,Z2999,Z2999⟩⟩,⟨⟨Z531,Z4274,(R (R Z6735 u68 68) u71 71),Z531⟩,⟨(R u29 Z1557 29),(R Z5145 u96 96),Z7588,(R u29 Z1557 29)⟩,⟨(R u113 Z2520 113),Z5453,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z5789 u39 39) u103 103),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z929,Z4491,(R (R (R Z6868 u44 44) u64 64) u68 68),Z929⟩,⟨Z1828,Z5231,(R Z7803 u104 104),Z1828⟩,⟨Z2662,Z5529,Z2662,Z2662⟩,⟨Z3384,(R (R Z5956 u68 68) u70 70),Z3384,Z3384⟩⟩,⟨⟨Z1164,(R (R Z4630 u39 39) u103 103),(R Z7086 u71 71),Z1164⟩,⟨(R (R Z2157 u44 44) u46 46),Z5311,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2831,(R (R Z5609 u39 39) u103 103),Z2831,Z2831⟩,⟨Z3712,Z6224,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4160 u39 39) u103 103),(R Z6612 u104 104),(R u12 Z161 12)⟩,⟨(R u29 Z1468 29),Z5088,Z7364,(R u29 Z1468 29)⟩,⟨Z2381,Z5399,Z2381,Z2381⟩,⟨Z3029,(R Z5715 u96 96),Z3029,Z3029⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z4328 u96 96),(R (R Z6763 u64 64) u68 68),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5170 u39 39) u103 103),(R (R Z7617 u44 44) u64 64),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),Z5476,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3237,Z5807,Z3237,Z3237⟩⟩,⟨⟨Z982,(R Z4526 u96 96),(R Z6903 u70 70),Z982⟩,⟨(R (R Z1870 u68 68) u104 104),Z5249,(R Z7828 u44 44),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u113 Z2708 113),(R (R Z5551 u39 39) u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3489,(R Z6008 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z4652,(R Z7128 u71 71),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2187,(R Z5329 u96 96),Z2187,Z2187⟩,⟨Z2867,(R (R Z5627 u39 39) u103 103),Z2867,Z2867⟩,⟨Z3761,Z6350,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3842,Z6436,(R u65 Z20 65)⟩,⟨Z1350,Z4686,Z7174,Z1350⟩,⟨Z2270,(R Z5352 u96 96),Z2270,Z2270⟩,⟨Z2952,(R Z5654 u96 96),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z446 65),Z4206,Z6664,(R u65 Z446 65)⟩,⟨(R u93 Z1494 93),Z5112,(R Z7500 u64 64),(R u93 Z1494 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z5420 u96 96),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3052,(R Z5736 u96 96),Z3052,Z3052⟩⟩,⟨⟨(R Z776 u71 71),(R (R Z4392 u39 39) u103 103),(R Z6813 u68 68),(R Z776 u71 71)⟩,⟨Z1756,(R (R Z5200 u39 39) u103 103),(R (R Z7747 u64 64) u104 104),Z1756⟩,⟨(R u113 Z2603 113),Z5498,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3311,(R (R Z5831 u39 39) u103 103),Z3311,Z3311⟩⟩,⟨⟨(R u88 Z1028 88),Z4575,(R Z6995 u70 70),(R u88 Z1028 88)⟩,⟨(R Z1971 u104 104),Z5273,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2769,Z5573,Z2769,Z2769⟩,⟨Z3615,(R Z6082 u70 70),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,Z6552,(R u1 Z38 1)⟩,⟨Z1400,Z4727,(R Z7220 u44 44),Z1400⟩,⟨(R u45 Z2305 45),(R Z5369 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2986,Z5675,Z2986,Z2986⟩⟩,⟨⟨Z505,Z4235,(R Z6712 u64 64),Z505⟩,⟨(R u29 Z1510 29),Z5132,(R Z7544 u104 104),(R u29 Z1510 29)⟩,⟨(R u113 Z2508 113),Z5439,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3100 u92 92),(R Z5752 u96 96),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z895,Z4455,(R (R Z6855 u64 64) u68 68),Z895⟩,⟨Z1811,Z5218,(R Z7778 u44 44),Z1811⟩,⟨Z2645,Z5517,Z2645,Z2645⟩,⟨Z3335,Z5857,Z3335,Z3335⟩⟩,⟨⟨(R Z1118 u24 24),Z4608,(R Z7029 u70 70),(R Z1118 u24 24)⟩,⟨(R u45 Z2084 45),Z5294,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2786,Z5595,Z2786,Z2786⟩,⟨Z3656,Z6184,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4138,Z6584,(R u1 Z92 1)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5074,Z7278,(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2326 109),Z5386,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3006,Z5696,Z3006,Z3006⟩⟩,⟨⟨Z554,(R (R Z4281 u39 39) u103 103),(R (R (R Z6741 u44 44) u68 68) u71 71),Z554⟩,⟨(R u29 Z1567 29),(R (R Z5157 u39 39) u103 103),(R Z7597 u104 104),(R u29 Z1567 29)⟩,⟨(R u49 Z2524 49),(R Z5457 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3195,(R (R Z5793 u39 39) u103 103),Z3195,Z3195⟩⟩,⟨⟨Z934,Z4506,(R (R Z6873 u64 64) u68 68),Z934⟩,⟨Z1837,Z5235,(R Z7808 u104 104),Z1837⟩,⟨Z2669,(R Z5533 u96 96),Z2669,Z2669⟩,⟨Z3451,(R Z5974 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u88 Z1178 88),(R (R Z4635 u39 39) u103 103),(R Z7090 u71 71),(R u88 Z1178 88)⟩,⟨Z2164,(R Z5316 u96 96),Z2164,Z2164⟩,⟨(R Z2837 u103 103),Z5614,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3719,Z6244,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z265,Z4168,(R (R Z6626 u64 64) u104 104),Z265⟩,⟨(R u29 Z1473 29),Z5093,(R Z7374 u104 104),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),Z5403,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3033,(R Z5720 u96 96),Z3033,Z3033⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4338 u39 39) u103 103),(R (R Z6772 u44 44) u68 68),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5181,Z7625,(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z5481 u39 39) u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3246,Z5814,Z3246,Z3246⟩⟩,⟨⟨Z986,(R Z4530 u96 96),(R (R Z6925 u44 44) u70 70),Z986⟩,⟨(R Z1920 u103 103),Z5254,Z7835,(R Z1920 u103 103)⟩,⟨(R u113 Z2720 113),Z5556,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3498,(R Z6016 u68 68),Z3498,Z3498⟩⟩,⟨⟨Z1278,Z4660,(R (R Z7137 u71 71) u104 104),Z1278⟩,⟨(R Z2210 u44 44),Z5333,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u88 Z2873 88),(R (R Z5631 u39 39) u103 103),(R u88 Z2873 88),(R u88 Z2873 88)⟩,⟨Z3765,(R Z6374 u44 44),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3849,Z6534,(R u65 Z24 65)⟩,⟨(R Z1354 u92 92),Z4694,(R Z7181 u44 44),(R Z1354 u92 92)⟩,⟨Z2276,Z5356,Z2276,Z2276⟩,⟨Z2963,(R Z5658 u96 96),Z2963,Z2963⟩⟩,⟨⟨(R u12 Z460 12),(R Z4212 u96 96),Z6674,(R u12 Z460 12)⟩,⟨(R u93 Z1498 93),(R Z5116 u96 96),Z7528,(R u93 Z1498 93)⟩,⟨(R u80 Z2474 80),Z5425,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u28 Z3067 28),(R Z5740 u96 96),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4422,(R Z6839 u68 68),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1761,Z5205,(R (R Z7753 u44 44) u64 64),Z1761⟩,⟨(R u113 Z2613 113),Z5503,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R Z3315 u96 96),(R (R Z5836 u39 39) u103 103),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨(R u93 Z1070 93),Z4584,(R Z7003 u70 70),(R u93 Z1070 93)⟩,⟨(R Z1975 u70 70),Z5280,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2774,Z5577,Z2774,Z2774⟩,⟨Z3620,(R (R Z6100 u64 64) u70 70),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R Z6565 u64 64),(R u1 Z42 1)⟩,⟨Z1406,Z5058,(R Z7249 u104 104),Z1406⟩,⟨(R u109 Z2314 109),Z5373,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2990,Z5679,Z2990,Z2990⟩⟩,⟨⟨(R Z509 u76 76),Z4243,(R (R Z6721 u68 68) u70 70),(R Z509 u76 76)⟩,⟨(R u93 Z1534 93),Z5137,(R Z7549 u44 44),(R u93 Z1534 93)⟩,⟨(R u113 Z2512 113),(R Z5443 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3104 u92 92),(R (R Z5762 u39 39) u103 103),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z907,Z4467,(R (R Z6859 u68 68) u104 104),Z907⟩,⟨Z1815,Z5222,(R Z7786 u64 64),Z1815⟩,⟨Z2649,(R Z5521 u96 96),Z2649,Z2649⟩,⟨Z3352,Z5862,Z3352,Z3352⟩⟩,⟨⟨(R u88 Z1125 88),Z4618,(R Z7040 u71 71),(R u88 Z1125 88)⟩,⟨(R u109 Z2116 109),Z5302,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2805,(R (R (R Z5600 u39 39) u96 96) u103 103),Z2805,Z2805⟩,⟨Z3677,(R Z6202 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4147 u96 96),(R Z6598 u64 64),(R u1 Z102 1)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5079,(R Z7312 u104 104),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2358 109),(R (R Z5390 u39 39) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3012,Z5705,Z3012,Z3012⟩⟩,⟨⟨Z558,Z4296,(R (R Z6745 u68 68) u71 71),Z558⟩,⟨(R u93 Z1591 93),Z5161,(R (R Z7605 u44 44) u104 104),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),(R Z5461 u96 96),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3207,Z5798,Z3207,Z3207⟩⟩,⟨⟨Z960,(R Z4516 u96 96),(R Z6881 u68 68),Z960⟩,⟨Z1846,(R (R Z5239 u39 39) u103 103),(R Z7815 u104 104),Z1846⟩,⟨Z2675,(R Z5537 u96 96),Z2675,Z2675⟩,⟨Z3456,(R Z5990 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R Z1200 u71 71),(R (R Z4640 u39 39) u103 103),(R Z7097 u71 71),(R Z1200 u71 71)⟩,⟨Z2177,Z5321,Z2177,Z2177⟩,⟨Z2841,Z5618,Z2841,Z2841⟩,⟨Z3735,(R Z6268 u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4179,(R Z6634 u44 44),(R Z270 u8 8)⟩,⟨(R u29 Z1477 29),Z5098,(R Z7379 u44 44),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),Z5407,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3038,(R Z5724 u96 96),Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4347,(R Z6793 u68 68),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1723,Z5187,Z7630,Z1723⟩,⟨Z2575,(R (R Z5485 u39 39) u103 103),Z2575,Z2575⟩,⟨Z3261,(R (R Z5818 u39 39) u103 103),Z3261,Z3261⟩⟩,⟨⟨Z992,(R Z4540 u96 96),(R (R Z6951 u70 70) u104 104),Z992⟩,⟨Z1930,(R Z5258 u96 96),(R Z7842 u64 64),Z1930⟩,⟨Z2742,(R (R Z5560 u39 39) u103 103),Z2742,Z2742⟩,⟨Z3506,(R (R Z6028 u64 64) u68 68),Z3506,Z3506⟩⟩,⟨⟨(R u93 Z1292 93),Z4666,(R (R (R Z7145 u44 44) u71 71) u104 104),(R u93 Z1292 93)⟩,⟨Z2221,Z5338,Z2221,Z2221⟩,⟨(R u88 Z2881 88),Z5640,(R u88 Z2881 88),(R u88 Z2881 88)⟩,⟨Z3774,Z6382,Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3811,Z6416,(R u1 Z7 1)⟩,⟨(R u28 Z1321 28),Z4675,(R (R Z7154 u44 44) u71 71),(R u28 Z1321 28)⟩,⟨Z2236,Z5345,Z2236,Z2236⟩,⟨(R u49 Z2913 49),Z5647,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R Z321 u8 8),Z4186,(R (R Z6649 u44 44) u64 64),(R Z321 u8 8)⟩,⟨(R u93 Z1487 93),Z5103,(R Z7394 u64 64),(R u93 Z1487 93)⟩,⟨(R u109 Z2424 109),Z5413,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3045,(R (R (R Z5729 u39 39) u96 96) u103 103),Z3045,Z3045⟩⟩,⟨⟨(R Z696 u46 46),Z4362,(R Z6801 u68 68),(R Z696 u46 46)⟩,⟨Z1736,Z5193,Z7739,Z1736⟩,⟨(R u49 Z2586 49),Z5491,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3295,(R (R Z5824 u39 39) u103 103),Z3295,Z3295⟩⟩,⟨⟨(R u28 Z1003 28),(R Z4550 u96 96),(R Z6961 u70 70),(R u28 Z1003 28)⟩,⟨Z1940,(R Z5263 u96 96),(R Z7848 u64 64),Z1940⟩,⟨Z2751,(R (R Z5565 u39 39) u103 103),Z2751,Z2751⟩,⟨Z3555,(R Z6048 u70 70),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3857,(R Z6540 u104 104),(R u65 Z30 65)⟩,⟨(R Z1359 u92 92),Z4712,Z7206,(R Z1359 u92 92)⟩,⟨(R Z2290 u76 76),Z5361,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2976,(R (R Z5664 u39 39) u103 103),Z2976,Z2976⟩⟩,⟨⟨Z478,(R (R Z4222 u39 39) u103 103),Z6684,Z478⟩,⟨(R u29 Z1503 29),Z5124,Z7536,(R u29 Z1503 29)⟩,⟨(R u49 Z2493 49),Z5431,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3084,(R Z5745 u96 96),Z3084,Z3084⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4438 u39 39) u103 103),(R Z6845 u68 68),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1786 u39 39),Z5210,(R Z7762 u64 64),(R Z1786 u39 39)⟩,⟨Z2626,Z5508,Z2626,Z2626⟩,⟨Z3320,Z5846,Z3320,Z3320⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z4591 u39 39) u103 103),(R (R Z7010 u70 70) u104 104),(R u93 Z1088 93)⟩,⟨Z2047,(R (R Z5285 u39 39) u103 103),Z2047,Z2047⟩,⟨Z2779,Z5586,Z2779,Z2779⟩,⟨Z3641,(R Z6148 u71 71),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R Z6571 u104 104),(R u65 Z70 65)⟩,⟨(R Z1411 u92 92),Z5064,(R (R Z7265 u44 44) u104 104),(R Z1411 u92 92)⟩,⟨(R u109 Z2319 109),Z5378,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2996,(R (R Z5684 u39 39) u103 103),Z2996,Z2996⟩⟩,⟨⟨(R u12 Z518 12),Z4251,(R (R (R Z6730 u64 64) u68 68) u70 70),(R u12 Z518 12)⟩,⟨(R u29 Z1554 29),(R Z5142 u96 96),Z7557,(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),Z5449,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z5767 u39 39) u103 103),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z924,(R (R Z4484 u39 39) u103 103),(R (R Z6865 u44 44) u68 68),Z924⟩,⟨Z1822,Z5228,(R (R Z7798 u44 44) u104 104),Z1822⟩,⟨Z2654,Z5526,Z2654,Z2654⟩,⟨Z3373,Z5870,Z3373,Z3373⟩⟩,⟨⟨Z1139,(R (R Z4626 u39 39) u103 103),(R (R Z7067 u64 64) u71 71),Z1139⟩,⟨Z2136,Z5308,Z2136,Z2136⟩,⟨Z2820,(R Z5606 u96 96),Z2820,Z2820⟩,⟨Z3707,Z6214,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4156,(R Z6607 u104 104),(R u65 Z130 65)⟩,⟨(R u28 Z1431 28),Z5085,Z7357,(R u28 Z1431 28)⟩,⟨(R u109 Z2363 109),(R (R Z5395 u39 39) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3023,(R Z5711 u96 96),Z3023,Z3023⟩⟩,⟨⟨(R Z563 u76 76),Z4322,(R (R Z6757 u44 44) u68 68),(R Z563 u76 76)⟩,⟨(R Z1604 u96 96),(R (R Z5167 u39 39) u103 103),(R Z7614 u44 44),(R Z1604 u96 96)⟩,⟨(R u113 Z2549 113),(R (R Z5473 u39 39) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3233 u64 64),Z5804,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z979,(R (R (R Z4522 u39 39) u96 96) u103 103),(R (R (R Z6894 u44 44) u70 70) u71 71),Z979⟩,⟨(R (R Z1866 u68 68) u104 104),Z5246,(R Z7823 u44 44),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2680,(R (R Z5543 u39 39) u103 103),Z2680,Z2680⟩,⟨Z3465,(R (R Z6002 u44 44) u68 68),Z3465,Z3465⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),(R (R Z4647 u39 39) u103 103),(R Z7103 u71 71),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2184,Z5326,Z2184,Z2184⟩,⟨(R (R Z2864 u24 24) u64 64),Z5624,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3758,Z6284,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,Z6428,(R u1 Z16 1)⟩,⟨Z1341,Z4680,(R (R Z7162 u64 64) u71 71),Z1341⟩,⟨Z2240,Z5349,Z2240,Z2240⟩,⟨(R u113 Z2939 113),Z5651,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4200,Z6656,(R u1 Z414 1)⟩,⟨(R u93 Z1491 93),Z5109,Z7495,(R u93 Z1491 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z5417,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3049,(R Z5733 u96 96),Z3049,Z3049⟩⟩,⟨⟨(R Z747 u16 16),Z4368,(R (R Z6810 u68 68) u104 104),(R Z747 u16 16)⟩,⟨Z1751,(R Z5197 u96 96),(R Z7743 u104 104),Z1751⟩,⟨(R u49 Z2590 49),Z5495,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3302,(R (R Z5828 u39 39) u103 103),Z3302,Z3302⟩⟩,⟨⟨(R u88 Z1016 88),(R (R Z4559 u39 39) u103 103),(R Z6965 u70 70),(R u88 Z1016 88)⟩,⟨(R Z1950 u46 46),(R Z5267 u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2762,Z5570,Z2762,Z2762⟩,⟨Z3596,(R (R Z6074 u44 44) u70 70),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3873,Z6546,Z35⟩,⟨(R u28 Z1370 28),Z4722,Z7211,(R u28 Z1370 28)⟩,⟨(R Z2294 u76 76),(R Z5366 u96 96),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2983,(R (R Z5672 u39 39) u103 103),Z2983,Z2983⟩⟩,⟨⟨Z502,Z4228,(R Z6700 u64 64),Z502⟩,⟨(R u29 Z1507 29),Z5128,(R Z7541 u104 104),(R u29 Z1507 29)⟩,⟨(R u49 Z2505 49),(R (R Z5435 u39 39) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3092,(R Z5749 u96 96),Z3092,Z3092⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4446,(R Z6850 u68 68),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1799,Z5215,(R (R Z7775 u64 64) u104 104),Z1799⟩,⟨Z2641,(R (R Z5513 u39 39) u103 103),Z2641,Z2641⟩,⟨Z3328,Z5851,Z3328,Z3328⟩⟩,⟨⟨Z1105,Z4599,(R Z7023 u70 70),Z1105⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z5289 u39 39) u103 103),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2783,(R (R Z5590 u39 39) u103 103),Z2783,Z2783⟩,⟨Z3649,Z6170,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4131,Z6578,(R u1 Z89 1)⟩,⟨(R u28 Z1418 28),Z5069,(R Z7273 u44 44),(R u28 Z1418 28)⟩,⟨(R u109 Z2323 109),(R (R Z5382 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3000,Z5690,Z3000,Z3000⟩⟩,⟨⟨Z538,Z4276,(R (R Z6738 u68 68) u71 71),Z538⟩,⟨(R u29 Z1564 29),(R Z5146 u96 96),(R Z7589 u104 104),(R u29 Z1564 29)⟩,⟨(R u113 Z2521 113),(R Z5454 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3180 u64 64),(R (R Z5790 u39 39) u103 103),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z931,Z4492,(R Z6869 u68 68),Z931⟩,⟨Z1830,Z5232,(R Z7804 u104 104),Z1830⟩,⟨Z2663,Z5530,Z2663,Z2663⟩,⟨Z3385,(R (R Z5960 u68 68) u71 71),Z3385,Z3385⟩⟩,⟨⟨Z1167,(R (R Z4631 u39 39) u103 103),(R (R Z7087 u71 71) u104 104),Z1167⟩,⟨(R (R Z2158 u44 44) u46 46),Z5312,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R Z2834 u103 103),Z5610,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3715,Z6228,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4162,(R Z6616 u104 104),(R Z164 u8 8)⟩,⟨(R u29 Z1470 29),Z5089,(R (R Z7370 u44 44) u104 104),(R u29 Z1470 29)⟩,⟨Z2382,Z5400,Z2382,Z2382⟩,⟨Z3030,(R (R (R Z5717 u39 39) u96 96) u103 103),Z3030,Z3030⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4331,(R Z6766 u68 68),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5171 u39 39) u103 103),Z7618,(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),Z5478,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3242,Z5809,Z3242,Z3242⟩⟩,⟨⟨Z983,(R Z4527 u96 96),(R Z6907 u70 70),Z983⟩,⟨(R u45 Z1880 45),(R (R Z5250 u39 39) u103 103),(R (R Z7829 u44 44) u64 64),(R u45 Z1880 45)⟩,⟨(R u113 Z2713 113),Z5553,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3491,(R Z6010 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z4656,(R (R Z7129 u71 71) u104 104),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2188,Z5330,Z2188,Z2188⟩,⟨Z2868,(R (R Z5628 u39 39) u103 103),Z2868,Z2868⟩,⟨Z3762,Z6352,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3845,Z6440,(R u65 Z21 65)⟩,⟨Z1351,Z4687,Z7178,Z1351⟩,⟨Z2271,Z5353,Z2271,Z2271⟩,⟨Z2958,(R (R (R Z5655 u39 39) u96 96) u103 103),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z447 65),Z4207,Z6668,(R u65 Z447 65)⟩,⟨(R u93 Z1495 93),Z5113,Z7522,(R u93 Z1495 93)⟩,⟨(R u80 Z2468 80),Z5422,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3054,(R Z5737 u96 96),Z3054,Z3054⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4399,(R Z6814 u68 68),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1757,Z5202,(R Z7748 u44 44),Z1757⟩,⟨(R u113 Z2604 113),Z5499,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R Z3312 u96 96),(R (R Z5832 u39 39) u103 103),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4576,(R (R Z7000 u64 64) u70 70),(R (R Z1039 u68 68) u92 92)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z5277 u39 39) u103 103),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2770,Z5574,Z2770,Z2770⟩,⟨Z3617,(R Z6084 u70 70),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,Z6556,(R u1 Z39 1)⟩,⟨Z1402,Z4731,Z7222,Z1402⟩,⟨(R u45 Z2306 45),(R Z5370 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2987,Z5676,Z2987,Z2987⟩⟩,⟨⟨(R Z506 u76 76),Z4238,(R (R (R Z6713 u68 68) u70 70) u71 71),(R Z506 u76 76)⟩,⟨(R u93 Z1531 93),Z5133,(R (R Z7545 u64 64) u104 104),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z5440,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3101 u92 92),(R (R Z5753 u39 39) u103 103),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z904,Z4458,(R (R (R Z6856 u44 44) u68 68) u104 104),Z904⟩,⟨(R Z1812 u103 103),Z5219,(R (R Z7781 u44 44) u64 64),(R Z1812 u103 103)⟩,⟨Z2646,Z5518,Z2646,Z2646⟩,⟨Z3337,Z5858,Z3337,Z3337⟩⟩,⟨⟨(R Z1119 u24 24),Z4612,(R (R Z7030 u64 64) u70 70),(R Z1119 u24 24)⟩,⟨(R u45 Z2095 45),Z5296,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2787,Z5596,Z2787,Z2787⟩,⟨Z3671,Z6194,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4139,Z6588,(R u1 Z99 1)⟩,⟨(R u28 Z1422 28),Z5075,(R Z7282 u64 64),(R u28 Z1422 28)⟩,⟨(R u109 Z2328 109),Z5387,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3007,Z5697,Z3007,Z3007⟩⟩,⟨⟨Z555,(R (R Z4282 u39 39) u103 103),(R (R Z6742 u68 68) u71 71),Z555⟩,⟨(R u29 Z1568 29),Z5158,(R Z7598 u44 44),(R u29 Z1568 29)⟩,⟨(R u49 Z2525 49),(R Z5458 u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3202,(R (R Z5794 u39 39) u103 103),Z3202,Z3202⟩⟩,⟨⟨Z936,Z4508,(R Z6874 u68 68),Z936⟩,⟨(R Z1839 u44 44),(R Z5236 u96 96),(R Z7810 u104 104),(R Z1839 u44 44)⟩,⟨Z2671,(R (R (R Z5534 u39 39) u96 96) u103 103),Z2671,Z2671⟩,⟨Z3452,(R Z5976 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u88 Z1179 88),(R (R Z4636 u39 39) u103 103),(R Z7091 u71 71),(R u88 Z1179 88)⟩,⟨Z2165,Z5317,Z2165,Z2165⟩,⟨(R Z2838 u103 103),Z5615,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3722,Z6256,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z266,Z4171,(R (R Z6628 u64 64) u104 104),Z266⟩,⟨(R u29 Z1474 29),(R (R Z5094 u39 39) u103 103),(R (R Z7376 u64 64) u104 104),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),Z5404,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3034,(R Z5721 u96 96),Z3034,Z3034⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4340 u39 39) u103 103),(R Z6774 u68 68),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5183,(R Z7626 u64 64),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z5482 u39 39) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3258,Z5815,Z3258,Z3258⟩⟩,⟨⟨Z988,(R Z4531 u96 96),(R Z6946 u70 70),Z988⟩,⟨Z1924,Z5255,(R Z7836 u64 64),Z1924⟩,⟨Z2731,Z5557,Z2731,Z2731⟩,⟨Z3500,(R Z6020 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u93 Z1281 93),Z4662,(R (R Z7138 u44 44) u71 71),(R u93 Z1281 93)⟩,⟨(R Z2211 u44 44),Z5334,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u88 Z2875 88),Z5634,(R u88 Z2875 88),(R u88 Z2875 88)⟩,⟨Z3767,(R Z6376 u44 44),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3850,Z6536,(R u65 Z25 65)⟩,⟨(R Z1355 u92 92),Z4696,Z7182,(R Z1355 u92 92)⟩,⟨Z2279,Z5357,Z2279,Z2279⟩,⟨Z2965,(R Z5659 u96 96),Z2965,Z2965⟩⟩,⟨⟨Z466,Z4215,Z6676,Z466⟩,⟨(R u93 Z1499 93),Z5117,(R Z7531 u104 104),(R u93 Z1499 93)⟩,⟨(R u80 Z2477 80),Z5426,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3079,(R Z5741 u96 96),Z3079,Z3079⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R Z4426 u96 96),(R (R Z6840 u68 68) u104 104),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨Z1762,Z5206,(R Z7758 u64 64),Z1762⟩,⟨(R u113 Z2614 113),Z5504,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R Z3316 u96 96),(R (R Z5837 u39 39) u103 103),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u93 Z1076 93),Z4587,(R Z7005 u70 70),(R u93 Z1076 93)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5281,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2775,Z5578,Z2775,Z2775⟩,⟨Z3632,(R Z6102 u71 71),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R Z6566 u64 64),(R u1 Z43 1)⟩,⟨(R Z1407 u92 92),Z5059,Z7251,(R Z1407 u92 92)⟩,⟨(R u109 Z2315 109),(R (R Z5374 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2991,(R (R Z5680 u39 39) u103 103),Z2991,Z2991⟩⟩,⟨⟨Z510,Z4244,(R (R Z6722 u68 68) u70 70),Z510⟩,⟨(R u93 Z1535 93),(R Z5138 u96 96),(R (R Z7551 u44 44) u64 64),(R u93 Z1535 93)⟩,⟨(R u113 Z2513 113),Z5445,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z5763 u39 39) u103 103),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z908,(R Z4470 u96 96),(R (R Z6860 u68 68) u104 104),Z908⟩,⟨(R Z1817 u103 103),Z5223,Z7789,(R Z1817 u103 103)⟩,⟨Z2650,Z5522,Z2650,Z2650⟩,⟨Z3353,Z5863,Z3353,Z3353⟩⟩,⟨⟨Z1128,Z4619,(R Z7047 u71 71),Z1128⟩,⟨(R u109 Z2121 109),Z5303,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2810 u39 39),(R Z5601 u96 96),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3689,(R Z6204 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4148 u96 96),(R Z6600 u64 64),(R u1 Z103 1)⟩,⟨(R u28 Z1426 28),(R (R Z5080 u39 39) u103 103),(R Z7313 u44 44),(R u28 Z1426 28)⟩,⟨(R u109 Z2359 109),(R (R Z5391 u39 39) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3015,Z5706,Z3015,Z3015⟩⟩,⟨⟨(R Z559 u76 76),Z4300,(R (R (R Z6747 u64 64) u68 68) u71 71),(R Z559 u76 76)⟩,⟨(R u93 Z1592 93),Z5162,(R Z7606 u104 104),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),(R Z5462 u96 96),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3208,Z5799,Z3208,Z3208⟩⟩,⟨⟨Z962,(R Z4517 u96 96),(R (R Z6887 u70 70) u71 71),Z962⟩,⟨Z1847,Z5240,(R Z7819 u44 44),Z1847⟩,⟨Z2676,(R Z5538 u96 96),Z2676,Z2676⟩,⟨Z3458,(R Z5992 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R u88 Z1228 88),(R (R Z4642 u39 39) u103 103),(R Z7098 u71 71),(R u88 Z1228 88)⟩,⟨Z2178,Z5322,Z2178,Z2178⟩,⟨Z2843,Z5619,Z2843,Z2843⟩,⟨Z3737,Z6272,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z271 u8 8),Z4180,(R Z6636 u44 44),(R Z271 u8 8)⟩,⟨(R u29 Z1483 29),Z5099,(R (R Z7382 u44 44) u64 64),(R u29 Z1483 29)⟩,⟨(R u109 Z2411 109),Z5408,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3041,(R (R (R Z5725 u39 39) u96 96) u103 103),Z3041,Z3041⟩⟩,⟨⟨Z671,Z4348,(R Z6797 u68 68),Z671⟩,⟨Z1729,Z5188,(R Z7733 u104 104),Z1729⟩,⟨(R u49 Z2576 49),(R (R Z5486 u39 39) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3263,(R (R Z5819 u39 39) u103 103),Z3263,Z3263⟩⟩,⟨⟨Z993,(R Z4544 u96 96),(R Z6953 u70 70),Z993⟩,⟨Z1931,(R Z5259 u96 96),Z7844,Z1931⟩,⟨Z2743,(R (R Z5561 u39 39) u103 103),Z2743,Z2743⟩,⟨Z3528,(R (R Z6032 u70 70) u71 71),Z3528,Z3528⟩⟩,⟨⟨(R u93 Z1293 93),Z4667,(R (R Z7146 u71 71) u104 104),(R u93 Z1293 93)⟩,⟨Z2223,Z5339,Z2223,Z2223⟩,⟨(R u88 Z2884 88),Z5642,(R u88 Z2884 88),(R u88 Z2884 88)⟩,⟨Z3793,Z6392,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R Z6420 u104 104),(R u1 Z8 1)⟩,⟨(R u28 Z1322 28),Z4676,(R (R Z7156 u44 44) u71 71),(R u28 Z1322 28)⟩,⟨Z2237,Z5346,Z2237,Z2237⟩,⟨(R u113 Z2921 113),Z5648,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4187,(R (R Z6650 u44 44) u64 64),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1488 93),(R Z5104 u96 96),Z7492,(R u93 Z1488 93)⟩,⟨(R Z2433 u103 103),Z5414,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3046,(R (R (R Z5730 u39 39) u96 96) u103 103),Z3046,Z3046⟩⟩,⟨⟨(R Z722 u70 70),Z4364,(R Z6802 u68 68),(R Z722 u70 70)⟩,⟨Z1737,Z5194,(R Z7740 u64 64),Z1737⟩,⟨(R u49 Z2587 49),Z5492,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3296,(R (R Z5825 u39 39) u103 103),Z3296,Z3296⟩⟩,⟨⟨(R u28 Z1004 28),(R Z4551 u96 96),(R Z6962 u70 70),(R u28 Z1004 28)⟩,⟨Z1943,(R Z5264 u96 96),Z7849,Z1943⟩,⟨Z2752,Z5567,Z2752,Z2752⟩,⟨Z3559,(R Z6064 u70 70),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R Z6542 u44 44),(R u65 Z31 65)⟩,⟨Z1360,Z4716,(R Z7207 u104 104),Z1360⟩,⟨(R Z2291 u76 76),(R Z5363 u96 96),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2978,Z5666,Z2978,Z2978⟩⟩,⟨⟨Z491,(R (R Z4223 u39 39) u103 103),(R Z6688 u64 64),Z491⟩,⟨(R u29 Z1504 29),Z5125,(R Z7538 u64 64),(R u29 Z1504 29)⟩,⟨(R u49 Z2497 49),(R Z5432 u96 96),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3086,(R Z5746 u96 96),Z3086,Z3086⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4439 u39 39) u103 103),(R (R Z6847 u64 64) u68 68),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1787 u39 39),(R Z5211 u96 96),(R (R Z7769 u44 44) u104 104),(R Z1787 u39 39)⟩,⟨Z2628,Z5509,Z2628,Z2628⟩,⟨Z3321,Z5847,Z3321,Z3321⟩⟩,⟨⟨Z1091,(R (R Z4592 u39 39) u103 103),(R (R Z7017 u44 44) u70 70),Z1091⟩,⟨(R Z2051 u39 39),(R (R Z5286 u39 39) u103 103),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2780,(R Z5587 u96 96),Z2780,Z2780⟩,⟨Z3642,(R Z6150 u71 71),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4123,(R Z6572 u104 104),(R u65 Z71 65)⟩,⟨Z1412,(R (R Z5065 u39 39) u103 103),(R Z7266 u104 104),Z1412⟩,⟨(R u109 Z2320 109),Z5379,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2997,(R (R Z5685 u39 39) u103 103),Z2997,Z2997⟩⟩,⟨⟨(R u12 Z519 12),Z4252,(R (R Z6731 u68 68) u71 71),(R u12 Z519 12)⟩,⟨(R u29 Z1555 29),(R Z5143 u96 96),Z7559,(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),Z5451,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z5781,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z926,Z4487,(R (R Z6866 u44 44) u68 68),Z926⟩,⟨Z1824,Z5229,(R (R Z7799 u44 44) u104 104),Z1824⟩,⟨Z2659,Z5527,Z2659,Z2659⟩,⟨Z3375,Z5871,Z3375,Z3375⟩⟩,⟨⟨(R Z1146 u70 70),(R (R Z4627 u39 39) u103 103),(R Z7082 u71 71),(R Z1146 u70 70)⟩,⟨Z2146,Z5309,Z2146,Z2146⟩,⟨Z2822,(R Z5607 u96 96),Z2822,Z2822⟩,⟨Z3708,Z6216,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R Z4158 u39 39) u103 103),(R Z6608 u104 104),(R (R Z139 u68 68) u71 71)⟩,⟨(R u28 (R u12 Z1432 12) 28),Z5086,Z7358,(R u28 (R u12 Z1432 12) 28)⟩,⟨(R u109 Z2364 109),(R (R Z5396 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3026,(R Z5713 u96 96),Z3026,Z3026⟩⟩,⟨⟨(R u12 Z567 12),(R Z4325 u96 96),(R Z6758 u68 68),(R u12 Z567 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5168 u39 39) u103 103),(R Z7615 u44 44),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2550 113),Z5474,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3234 u64 64),Z5805,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z980,(R (R (R Z4523 u39 39) u96 96) u103 103),(R (R Z6895 u70 70) u71 71),Z980⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5247 u96 96),(R Z7825 u44 44),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2681,Z5547,Z2681,Z2681⟩,⟨Z3467,(R (R Z6004 u44 44) u68 68),Z3467,Z3467⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R (R Z4648 u39 39) u103 103),(R Z7104 u71 71),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2185,Z5327,Z2185,Z2185⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z5625 u39 39) u103 103),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,⟨Z3759,Z6288,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,Z6430,(R u1 Z18 1)⟩,⟨Z1342,Z4683,(R Z7165 u71 71),Z1342⟩,⟨Z2241,Z5350,Z2241,Z2241⟩,⟨Z2942,Z5652,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z434 65),Z4202,Z6658,(R u65 Z434 65)⟩,⟨(R u93 Z1492 93),Z5110,Z7496,(R u93 Z1492 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z5418,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3050,(R Z5734 u96 96),Z3050,Z3050⟩⟩,⟨⟨(R Z748 u16 16),(R Z4380 u96 96),(R (R Z6811 u44 44) u68 68),(R Z748 u16 16)⟩,⟨Z1753,Z5198,(R Z7744 u104 104),Z1753⟩,⟨(R u49 Z2591 49),Z5496,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3304,(R (R Z5829 u39 39) u103 103),Z3304,Z3304⟩⟩,⟨⟨Z1019,(R (R Z4560 u39 39) u103 103),(R (R Z6970 u64 64) u70 70),Z1019⟩,⟨Z1956,(R (R Z5269 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2763,Z5571,Z2763,Z2763⟩,⟨Z3613,(R (R Z6076 u44 44) u70 70),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,Z6548,(R u1 Z36 1)⟩,⟨Z1375,Z4723,(R Z7214 u64 64),Z1375⟩,⟨(R u45 Z2302 45),(R Z5367 u96 96),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2984,Z5673,Z2984,Z2984⟩⟩,⟨⟨Z503,Z4231,Z6704,Z503⟩,⟨(R u29 Z1508 29),Z5129,(R Z7542 u104 104),(R u29 Z1508 29)⟩,⟨(R u113 Z2506 113),Z5436,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3095,(R Z5750 u96 96),Z3095,Z3095⟩⟩,⟨⟨Z883,Z4447,(R Z6852 u68 68),Z883⟩,⟨Z1800,Z5216,(R Z7776 u44 44),Z1800⟩,⟨Z2642,Z5514,Z2642,Z2642⟩,⟨Z3331,Z5853,Z3331,Z3331⟩⟩,⟨⟨Z1114,Z4602,(R (R Z7026 u64 64) u70 70),Z1114⟩,⟨(R Z2056 u8 8),(R (R Z5290 u39 39) u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2784,Z5592,Z2784,Z2784⟩,⟨Z3651,Z6172,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4132,Z6580,(R u1 Z90 1)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5071,(R Z7274 u44 44),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 Z2324 109),Z5383,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3002,Z5691,Z3002,Z3002⟩⟩,⟨⟨Z550,Z4277,(R (R Z6739 u68 68) u71 71),Z550⟩,⟨(R u29 Z1565 29),(R Z5147 u96 96),(R Z7590 u44 44),(R u29 Z1565 29)⟩,⟨Z2522,(R Z5455 u96 96),Z2522,Z2522⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z5791 u39 39) u103 103),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z932,Z4502,(R Z6870 u68 68),Z932⟩,⟨Z1831,Z5233,(R Z7805 u104 104),Z1831⟩,⟨Z2665,Z5531,Z2665,Z2665⟩,⟨Z3430,(R Z5964 u68 68),Z3430,Z3430⟩⟩,⟨⟨(R Z1170 u24 24),(R (R Z4632 u39 39) u103 103),(R (R Z7088 u44 44) u71 71),(R Z1170 u24 24)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5313,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2835,Z5611,Z2835,Z2835⟩,⟨Z3716,(R Z6230 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4163,(R Z6620 u104 104),(R u1 Z195 1)⟩,⟨(R u29 Z1471 29),Z5090,(R Z7372 u104 104),(R u29 Z1471 29)⟩,⟨(R u45 Z2383 45),Z5401,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3031,(R Z5718 u96 96),Z3031,Z3031⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4332,(R Z6770 u68 68),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5178,Z7619,(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z5479,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3244,Z5811,Z3244,Z3244⟩⟩,⟨⟨Z984,(R Z4528 u96 96),(R Z6908 u70 70),Z984⟩,⟨(R u109 Z1905 109),Z5251,(R Z7830 u44 44),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),Z5554,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3495,(R Z6012 u68 68),Z3495,Z3495⟩⟩,⟨⟨(R (R u88 Z1249 88) u96 96),Z4658,(R Z7131 u71 71),(R (R u88 Z1249 88) u96 96)⟩,⟨Z2189,Z5331,Z2189,Z2189⟩,⟨(R u88 Z2870 88),(R (R Z5629 u39 39) u103 103),(R u88 Z2870 88),(R u88 Z2870 88)⟩,⟨Z3763,Z6364,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3847,Z6444,(R u65 Z22 65)⟩,⟨Z1352,Z4688,Z7179,Z1352⟩,⟨Z2273,Z5354,Z2273,Z2273⟩,⟨Z2959,(R Z5656 u96 96),Z2959,Z2959⟩⟩,⟨⟨Z455,(R Z4210 u96 96),(R Z6670 u64 64),Z455⟩,⟨(R u93 Z1496 93),Z5114,(R Z7523 u104 104),(R u93 Z1496 93)⟩,⟨(R u80 Z2471 80),(R (R Z5423 u39 39) u103 103),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u28 Z3056 28),(R Z5738 u96 96),(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨(R u80 Z807 80),Z4408,(R Z6815 u68 68),(R u80 Z807 80)⟩,⟨Z1759,Z5203,(R Z7749 u44 44),Z1759⟩,⟨(R u113 Z2605 113),Z5500,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R Z3313 u96 96),(R (R Z5833 u39 39) u103 103),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨Z1042,Z4580,(R (R Z7001 u70 70) u104 104),Z1042⟩,⟨(R (R Z1973 u70 70) u104 104),Z5278,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2771,Z5575,Z2771,Z2771⟩,⟨Z3618,(R Z6088 u70 70),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,Z6560,(R u1 Z40 1)⟩,⟨Z1403,Z4732,(R Z7226 u64 64),Z1403⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z5371 u96 96),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z2988,Z5677,Z2988,Z2988⟩⟩,⟨⟨(R Z507 u76 76),Z4239,(R (R Z6714 u68 68) u70 70),(R Z507 u76 76)⟩,⟨(R u93 Z1532 93),Z5135,(R Z7546 u44 44),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),Z5441,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3102 u92 92),Z5757,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z905,Z4462,(R (R Z6857 u68 68) u104 104),Z905⟩,⟨(R Z1813 u103 103),Z5220,Z7783,(R Z1813 u103 103)⟩,⟨Z2647,Z5519,Z2647,Z2647⟩,⟨Z3339,Z5859,Z3339,Z3339⟩⟩,⟨⟨(R Z1121 u24 24),Z4615,(R (R Z7033 u64 64) u70 70),(R Z1121 u24 24)⟩,⟨(R u109 Z2110 109),Z5299,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2796,(R Z5598 u96 96),Z2796,Z2796⟩,⟨Z3672,Z6198,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4143,Z6592,(R u1 Z100 1)⟩,⟨(R u28 (R u12 Z1423 12) 28),Z5076,Z7285,(R u28 (R u12 Z1423 12) 28)⟩,⟨(R u109 Z2356 109),Z5388,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3009,Z5698,Z3009,Z3009⟩⟩,⟨⟨Z556,(R (R Z4284 u39 39) u103 103),(R (R Z6743 u68 68) u71 71),Z556⟩,⟨(R u29 Z1569 29),Z5159,Z7601,(R u29 Z1569 29)⟩,⟨(R u49 Z2526 49),(R Z5459 u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3205,(R (R Z5795 u39 39) u103 103),Z3205,Z3205⟩⟩,⟨⟨Z941,Z4510,(R Z6876 u68 68),Z941⟩,⟨(R Z1842 u44 44),Z5237,(R (R Z7811 u64 64) u104 104),(R Z1842 u44 44)⟩,⟨Z2672,(R Z5535 u96 96),Z2672,Z2672⟩,⟨Z3454,(R Z5978 u68 68),Z3454,Z3454⟩⟩,⟨⟨(R u88 Z1181 88),(R (R Z4638 u39 39) u103 103),(R Z7092 u71 71),(R u88 Z1181 88)⟩,⟨Z2171,Z5318,Z2171,Z2171⟩,⟨(R Z2839 u103 103),Z5616,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3724,Z6260,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z267,Z4175,(R Z6630 u44 44),Z267⟩,⟨(R u29 Z1475 29),Z5096,(R Z7377 u44 44),(R u29 Z1475 29)⟩,⟨(R u45 Z2395 45),Z5405,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3035,(R Z5722 u96 96),Z3035,Z3035⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4343,(R Z6776 u68 68),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5185,Z7628,(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z5483 u39 39) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3259,Z5816,Z3259,Z3259⟩⟩,⟨⟨Z989,(R Z4532 u96 96),(R Z6949 u70 70),Z989⟩,⟨Z1925,Z5256,(R Z7839 u64 64),Z1925⟩,⟨Z2734,Z5558,Z2734,Z2734⟩,⟨Z3501,(R Z6024 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u93 Z1286 93),Z4663,(R Z7139 u71 71),(R u93 Z1286 93)⟩,⟨(R Z2212 u44 44),Z5336,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2877,Z5638,Z2877,Z2877⟩,⟨Z3771,Z6378,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3852,(R Z6537 u104 104),(R u65 Z26 65)⟩,⟨(R Z1356 u92 92),Z4700,Z7183,(R Z1356 u92 92)⟩,⟨Z2280,Z5358,Z2280,Z2280⟩,⟨Z2970,(R Z5660 u96 96),Z2970,Z2970⟩⟩,⟨⟨(R u12 Z471 12),Z4216,Z6678,(R u12 Z471 12)⟩,⟨Z1500,Z5118,(R Z7532 u44 44),Z1500⟩,⟨(R u80 Z2480 80),Z5427,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3080,(R Z5742 u96 96),Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4430,(R (R Z6841 u44 44) u68 68),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1763,Z5207,Z7759,Z1763⟩,⟨(R u113 Z2615 113),Z5505,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3317,Z5839,Z3317,Z3317⟩⟩,⟨⟨(R u93 Z1077 93),Z4588,(R Z7006 u70 70),(R u93 Z1077 93)⟩,⟨Z2041,Z5282,Z2041,Z2041⟩,⟨Z2776,Z5580,Z2776,Z2776⟩,⟨Z3633,(R Z6132 u71 71),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R Z6567 u64 64),(R u1 Z44 1)⟩,⟨(R Z1408 u92 92),Z5060,Z7252,(R Z1408 u92 92)⟩,⟨(R u109 Z2316 109),Z5375,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2993,(R (R Z5681 u39 39) u103 103),Z2993,Z2993⟩⟩,⟨⟨(R Z511 u76 76),Z4247,(R (R (R Z6723 u68 68) u70 70) u104 104),(R Z511 u76 76)⟩,⟨(R u93 Z1536 93),(R Z5139 u96 96),Z7552,(R u93 Z1536 93)⟩,⟨(R u113 Z2514 113),(R (R Z5446 u39 39) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z5764 u39 39) u103 103),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z920,(R Z4472 u96 96),(R (R (R Z6862 u64 64) u68 68) u104 104),Z920⟩,⟨Z1818,(R Z5224 u96 96),(R Z7790 u64 64),Z1818⟩,⟨Z2651,Z5523,Z2651,Z2651⟩,⟨Z3357,Z5864,Z3357,Z3357⟩⟩,⟨⟨(R u88 Z1132 88),Z4620,(R (R Z7060 u71 71) u104 104),(R u88 Z1132 88)⟩,⟨(R u109 Z2122 109),Z5305,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2815,(R Z5602 u96 96),Z2815,Z2815⟩,⟨Z3690,(R Z6208 u44 44),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4151,(R (R Z6602 u44 44) u104 104),(R u1 Z104 1)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5081,(R Z7319 u64 64),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u109 Z2360 109),(R (R Z5392 u39 39) u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3016,(R Z5708 u96 96),Z3016,Z3016⟩⟩,⟨⟨(R Z560 u76 76),Z4302,(R Z6754 u68 68),(R Z560 u76 76)⟩,⟨(R u93 Z1593 93),Z5163,(R Z7608 u104 104),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),(R Z5463 u96 96),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3209,Z5800,Z3209,Z3209⟩⟩,⟨⟨Z967,(R Z4519 u96 96),(R (R Z6888 u70 70) u71 71),Z967⟩,⟨Z1852,Z5243,(R Z7820 u44 44),Z1852⟩,⟨Z2677,(R Z5539 u96 96),Z2677,Z2677⟩,⟨Z3460,(R Z5996 u68 68),Z3460,Z3460⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R (R Z4643 u39 39) u103 103),(R (R Z7099 u71 71) u104 104),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2180,Z5323,Z2180,Z2180⟩,⟨Z2846,Z5621,Z2846,Z2846⟩,⟨Z3739,Z6274,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z273 u8 8),Z4182,(R Z6640 u44 44),(R Z273 u8 8)⟩,⟨(R u93 Z1484 93),Z5100,(R Z7387 u64 64),(R u93 Z1484 93)⟩,⟨(R u109 Z2412 109),Z5409,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3042,(R (R (R Z5726 u39 39) u96 96) u103 103),Z3042,Z3042⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4350,(R (R Z6798 u68 68) u104 104),(R (R Z693 u16 16) u46 46)⟩,⟨Z1730,Z5189,(R Z7734 u44 44),Z1730⟩,⟨(R u49 Z2577 49),(R (R Z5487 u39 39) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3291,(R (R Z5820 u39 39) u103 103),Z3291,Z3291⟩⟩,⟨⟨(R u28 Z997 28),(R Z4546 u96 96),(R Z6954 u70 70),(R u28 Z997 28)⟩,⟨Z1934,(R (R (R Z5260 u39 39) u96 96) u103 103),(R Z7845 u64 64),Z1934⟩,⟨Z2748,(R (R Z5562 u39 39) u103 103),Z2748,Z2748⟩,⟨Z3531,(R Z6034 u70 70),Z3531,Z3531⟩⟩,⟨⟨(R u93 Z1299 93),Z4668,(R (R Z7150 u71 71) u104 104),(R u93 Z1299 93)⟩,⟨Z2224,(R Z5341 u96 96),Z2224,Z2224⟩,⟨(R Z2887 u104 104),Z5643,(R Z2887 u104 104),(R Z2887 u104 104)⟩,⟨Z3794,(R Z6398 u64 64),Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38285 ok38285)
