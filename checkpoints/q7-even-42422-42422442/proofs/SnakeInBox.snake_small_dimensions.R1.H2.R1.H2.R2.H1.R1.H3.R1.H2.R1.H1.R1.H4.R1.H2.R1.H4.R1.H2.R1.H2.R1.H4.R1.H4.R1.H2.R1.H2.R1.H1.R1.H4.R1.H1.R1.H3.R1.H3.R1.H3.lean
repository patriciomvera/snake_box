import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s42543 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16376365244) (lf 7674737325460087685134) (lf 57349)) (node (lf 1288081172555022350) (lf 109964250382408) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 106115288703145) (lf 1008898686111711262) (lf 106115288703145) (lf 106115288703145)) (node (lf 14430036119) (lf 9371954913417183887446) (lf 14430036119) (lf 14430036119))) (node (node (lf 7305658333200028598407) (lf 3490079) (lf 107763145932836) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 954870335600754742) (lf 128104447402121) (lf 128104447402121)) (node (lf 70922862583865) (lf 11678318638) (lf 70922862583865) (lf 70922862583865)) (node (lf 8523604055) (lf 792714906532446228) (lf 8523604055) (lf 8523604055))) (node (node (lf 81604190059559036492267526) (lf 3359055) (lf 16509829238) (lf 81604190059559036492267526)) (node (lf 34637770711055) (lf 7379409277394614468624) (lf 34637770711055) (lf 34637770711055)) (node (lf 13490512009) (lf 109962706092076) (lf 13490512009) (lf 13490512009)) (node (lf 16443547813) (lf 882806692436803640) (lf 16443547813) (lf 16443547813))) (node (node (lf 810731505810817156) (lf 107213659176976) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987297813) (lf 819747501359153176) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920481182422974478) (lf 116560312827956) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1990771) (lf 792708309798223880) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1204363) (lf 70927023611969) (lf 9933160468) (lf 1204363)) (node (lf 1368227) (lf 878301994438541356) (lf 1368227) (lf 1368227)) (node (lf 417835) (lf 95668115193886) (lf 417835) (lf 417835)) (node (lf 1843413) (lf 738675560167014408) (lf 1843413) (lf 1843413))) (node (node (lf 92918464454789) (lf 3457325) (lf 101166881374256) (lf 92918464454789)) (node (lf 8560118009301034107016) (lf 918844288233209928) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 680003) (lf 1144014372185554998) (lf 680003) (lf 680003)) (node (lf 1585337444088922192) (lf 1071941933532561430) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 26939175854093) (lf 3391835) (lf 7305793459875714990136) (lf 26939175854093)) (node (lf 8781505959783715651750) (lf 7822194185559232315408) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772262603) (lf 98967723868206) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 1071965573368102982) (lf 15638257831) (lf 15638257831))) (node (node (lf 47832447049751) (lf 13087408144) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424645268) (lf 6715398552731947221016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085524113) (lf 7822338321638029361206) (lf 123709085524113) (lf 123709085524113)) (node (lf 1675403389523623988) (lf 78074720927756) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 7674737328758622568468) (lf 4630814725)) (node (lf 125906229502117) (lf 878301994572759086) (lf 125906229502117) (lf 125906229502117)) (node (lf 532541) (lf 7896071241543333707806) (lf 532541) (lf 532541)) (node (lf 680011) (lf 792718755963994124) (lf 680011) (lf 680011))) (node (node (lf 11476770955) (lf 3506487) (lf 135252279214136) (lf 11476770955)) (node (lf 59926672416805) (lf 14227767363) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670170696942895236) (lf 14362673238) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 16510050422) (lf 1876163) (lf 1876163))) (node (node (lf 114910844559503) (lf 3260777) (lf 8560226106682844512324) (lf 114910844559503)) (node (lf 106114751783081) (lf 9371756716550672252944) (lf 106114751783081) (lf 106114751783081)) (node (lf 114912724082885) (lf 8265060175009817395246) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638012073) (lf 1108016360619688046) (lf 15638012073) (lf 15638012073))) (node (node (lf 7895918115861830975622) (lf 954870333587488792) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107957911) (lf 7822239225953552613400) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158341) (lf 7896125303430559924288) (lf 64327135158341) (lf 64327135158341)) (node (lf 13798732086116386390102) (lf 129751768203276) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4764803079) (lf 3277077) (lf 135249997512726) (lf 4764803079)) (node (lf 100617059360903) (lf 900818892459933748) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309023) (lf 9371954882630858309662) (lf 4228309023) (lf 4228309023)) (node (lf 794717) (lf 747682759824424974) (lf 794717) (lf 794717))) (node (node (lf 112709673787525) (lf 3547567) (lf 127557308317776) (lf 112709673787525)) (node (lf 130304812884133) (lf 17047249022) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874311) (lf 7822230229749414133804) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 891803996086911014) (lf 7047258181) (lf 7047258181))) (node (node (lf 14161207443) (lf 3277175) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 9371900831738748370960) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 7527136372163099492404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 8559964864919107715080) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12416393367) (lf 963857187447791646) (lf 12416393367) (lf 12416393367)) (node (lf 31339772813337) (lf 9371864807339775852568) (lf 31339772813337) (lf 31339772813337)) (node (lf 134705007206597) (lf 117661166649416) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896681) (lf 8781587004781436207116) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 155659) (lf 70927023792239) (lf 7305586274501646270484) (lf 155659)) (node (lf 105014031999119) (lf 117660831776854) (lf 105014031999119) (lf 105014031999119)) (node (lf 12416622761) (lf 6715389548831227346974) (lf 12416622761) (lf 12416622761)) (node (lf 122609976533143) (lf 85221681618958) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 40133852274697) (lf 3227941) (lf 129753378816036) (lf 40133852274697)) (node (lf 101716168319113) (lf 12214362166) (lf 101716168319113) (lf 101716168319113)) (node (lf 11806492703664705601584) (lf 900818892795478068) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 8523603999) (lf 1044920335634071572) (lf 8523603999) (lf 8523603999))) (node (node (lf 96216999387271) (lf 3342675) (lf 8707800042780114944038) (lf 96216999387271)) (node (lf 91277957943850287122169870) (lf 774711504548495376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455598217) (lf 9371864818334892130348) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986815079) (lf 891820488761327684) (lf 7986815079) (lf 7986815079))) (node (node (lf 954862087049461892) (lf 783715955024183312) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740197) (lf 963862689435271192) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 123157382692916) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 8560117987306438590472) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597587) (lf 3195139) (lf 8781442893991406600212) (lf 1597587)) (node (lf 10773132750418740527108) (lf 918828892922937388) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1548459) (lf 7896017198347805163550) (lf 1548459) (lf 1548459)) (node (lf 1745049) (lf 891797947497889800) (lf 1745049) (lf 1745049))) (node (node (lf 92919001391241) (lf 3457327) (lf 127555160834096) (lf 92919001391241)) (node (lf 11611234443) (lf 963880284506996808) (lf 11611234443) (lf 11611234443)) (node (lf 1728707) (lf 1144019869743693888) (lf 1728707) (lf 1728707)) (node (lf 123709958095056) (lf 11141341222) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 44533509398543) (lf 3539291) (lf 882806690624864312) (lf 44533509398543)) (node (lf 8781505959233624260750) (lf 6715398548333900709904) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388921925) (lf 7896026214343152943150) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781959) (lf 1044949473161969744) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615582834835) (lf 783709901133471768) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638441930791) (lf 7895990173451506008088) (lf 34638441930791) (lf 34638441930791)) (node (lf 123159329702032) (lf 9371864823832450269238) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443662549) (lf 6789068428839538032652) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13221568645) (lf 3326217) (lf 9076734914359372414996) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 918829992434565166) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559221) (lf 7527172388865490616350) (lf 12953559221) (lf 12953559221)) (node (lf 1810635) (lf 891797947766325260) (lf 1810635) (lf 1810635))) (node (node (lf 7453250302387237781643) (lf 3359035) (lf 127556503011396) (lf 7453250302387237781643)) (node (lf 90671650296583557193433100) (lf 1144030866671910996) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217821732469624815622) (lf 6715398563727063498796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 747687708499165220) (lf 1892547) (lf 1892547))) (node (node (lf 114910844559497) (lf 3244397) (lf 8560226107782356140102) (lf 114910844559497)) (node (lf 97318390276241) (lf 9371765723749927010320) (lf 97318390276241) (lf 97318390276241)) (node (lf 112713566560397) (lf 116559910174766) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 81372987424776) (lf 15906726091) (lf 15906726091))) (node (node (lf 7896026205551422750854) (lf 13087473688) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 7527136356769936703512) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544200348022960848916) (lf 7896161332227578953792) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880247) (lf 9396289548) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4764917767) (lf 3408153) (lf 7674674279463350894614) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 954870335466537012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523341855) (lf 864785697729937452) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 891797947900542990) (lf 15101305045) (lf 15101305045))) (node (node (lf 7527046280383705464964) (lf 3260741) (lf 13959692368) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 6420151563962208682000) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120437257) (lf 7084369473998944649260) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 1071947981182058534) (lf 7315693605) (lf 7315693605))) (node (node (lf 3556941843) (lf 3416479) (lf 3556941843) (lf 3556941843)) (node (lf 16308953267) (lf 756691609017630744) (lf 16308953267) (lf 16308953267)) (node (lf 5436432455) (lf 105565196386356) (lf 5436432455) (lf 5436432455)) (node (lf 15906480301) (lf 107761266884616) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416393353) (lf 10603749406) (lf 12416393353) (lf 12416393353)) (node (lf 1405158271937331224) (lf 8265105198911463276568) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 47834326425623) (lf 116561923440716) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023609) (lf 90169483231246) (lf 2023609) (lf 2023609))))) (node (node (node (node (lf 1138821) (lf 115457138711704186097745982) (lf 96766955749396) (lf 1138821)) (node (lf 999903581552459926) (lf 783720904101576748) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953526425) (lf 94568603549726) (lf 12953526425) (lf 12953526425)) (node (lf 14430150857) (lf 129752774959212) (lf 14430150857) (lf 14430150857))) (node (node (lf 9740205143286557491204) (lf 3162407) (lf 96768163708966) (lf 9740205143286557491204)) (node (lf 128105521225897) (lf 900827140743299136) (lf 128105521225897) (lf 128105521225897)) (node (lf 869299194305118384) (lf 12080971828) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14967038111) (lf 738675561106538518) (lf 14967038111) (lf 14967038111))) (node (node (lf 6420178585566483398790) (lf 3539285) (lf 7305793455477668479024) (lf 6420178585566483398790)) (node (lf 105015240155303) (lf 918826692624613392) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638077641) (lf 117659287601196) (lf 15638077641) (lf 15638077641)) (node (lf 7449927751) (lf 1062957274601717828) (lf 7449927751) (lf 7449927751))) (node (node (lf 47830433718291) (lf 900827137522073616) (lf 47830433718291) (lf 47830433718291)) (node (lf 134702591025317) (lf 6641602569237720039448) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436416017) (lf 7527136373262611120182) (lf 5436416017) (lf 5436416017)) (node (lf 16577880243) (lf 8560172030501967134728) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409359877) (lf 3326211) (lf 8781478922788425629716) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 954870334929666092) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564827) (lf 7084369466302363254814) (lf 1564827) (lf 1564827)) (node (lf 1008923978503880856) (lf 1107970729612066824) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 7379382255801213173892) (lf 3244337) (lf 135251742343216) (lf 7379382255801213173892)) (node (lf 8633859947400709554314) (lf 13691543628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681079912863791333380) (lf 963882481718313036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 12349038648) (lf 843843) (lf 843843))) (node (node (lf 44533509398537) (lf 3473761) (lf 8560226100085774745656) (lf 44533509398537)) (node (lf 35737416622097) (lf 7895990169053459496976) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535388872717) (lf 7527136368864564609070) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 1098992668690514000) (lf 1908841) (lf 1908841))) (node (node (lf 100615582834823) (lf 810731500307120152) (lf 100615582834823) (lf 100615582834823)) (node (lf 30239992635415) (lf 7084360455804573614104) (lf 30239992635415) (lf 30239992635415)) (node (lf 7718215763) (lf 8265105215404137693238) (lf 7718215763) (lf 7718215763)) (node (lf 2007221) (lf 82472767504396) (lf 2007221) (lf 2007221)))) (node (node (node (lf 11074183301) (lf 3244301) (lf 96767089967126) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 954870335063883822) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1548469) (lf 7896125284738862252062) (lf 1548469) (lf 1548469)) (node (lf 1826971) (lf 1071941932861472780) (lf 1826971) (lf 1826971))) (node (node (lf 3020038157) (lf 3522875) (lf 13154385988) (lf 3020038157)) (node (lf 97318390292645) (lf 1144031966183538774) (lf 97318390292645) (lf 97318390292645)) (node (lf 963880284776317062) (lf 7895990184446622285868) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925283) (lf 891802896575283236) (lf 1925283) (lf 1925283))) (node (node (lf 936845489248256140) (lf 3482023) (lf 8707908152260916215888) (lf 936845489248256140)) (node (lf 864788446912544936) (lf 105562780467216) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 114912724033677) (lf 139649654702126) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071986469458493610) (lf 7305577260705321746440) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 31337759301641) (lf 774708756708950046) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010591510958326464662) (lf 105563317338136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916741) (lf 8265105220901695832128) (lf 14295916741) (lf 14295916741)) (node (lf 16577781975) (lf 6789194529629104635916) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11208302727) (lf 3440925) (lf 7674737329858134196246) (lf 11208302727)) (node (lf 101716168335525) (lf 12080930868) (lf 101716168335525) (lf 101716168335525)) (node (lf 17114341567) (lf 963864889532268588) (lf 17114341567) (lf 17114341567)) (node (lf 1810645) (lf 1071941932995690510) (lf 1810645) (lf 1810645))) (node (node (lf 1171471) (lf 3211591) (lf 15570305128) (lf 1171471)) (node (lf 1433647) (lf 7526956208386795044880) (lf 1433647) (lf 1433647)) (node (lf 114912455614661) (lf 9371765739143089799212) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709733) (lf 882802294390292528) (lf 15906709733) (lf 15906709733))) (node (node (lf 46732801155093) (lf 3441023) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579237) (lf 7084261376612771282968) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449698375) (lf 109963242962996) (lf 7449698375) (lf 7449698375)) (node (lf 8523735087) (lf 130851011411976) (lf 8523735087) (lf 8523735087))) (node (node (lf 1269899) (lf 94569275613228) (lf 1269899) (lf 1269899)) (node (lf 101717107974297) (lf 9371954879332323426328) (lf 101717107974297) (lf 101717107974297)) (node (lf 12618104422856248672326) (lf 123158993305676) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1908921) (lf 107761669537806) (lf 1908921) (lf 1908921))))) (node (node (node (node (lf 1138823) (lf 140204243271870) (lf 114359142055956) (lf 1138823)) (node (lf 319523) (lf 810742501865848876) (lf 319523) (lf 319523)) (node (lf 1007677) (lf 7084333437505344225310) (lf 1007677) (lf 1007677)) (node (lf 1843415) (lf 698136016694919176) (lf 1843415) (lf 1843415))) (node (node (lf 110510650499207) (lf 3309863) (lf 114360350015526) (lf 110510650499207)) (node (lf 8560118009301034123428) (lf 12886237248) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115490054320) (lf 954863187835650102) (lf 106115490054320) (lf 106115490054320)) (node (lf 12987084341976450695248) (lf 882790749182656534) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 783713206245908614) (lf 3473751) (lf 891809491833110576) (lf 783713206245908614)) (node (lf 131403384971407) (lf 6641602564839673528336) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560226109437932765320) (lf 6715425586424339398702) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6912794663) (lf 107760730464324) (lf 6912794663) (lf 6912794663))) (node (node (lf 47832447000599) (lf 963877532305375248) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 7895981166252251250712) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395921) (lf 105565330604086) (lf 53331750395921) (lf 53331750395921)) (node (lf 64329148440629) (lf 891787501600555016) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 8560172037099036901396) (lf 2483134469)) (node (lf 99517145063557) (lf 13087637548) (lf 99517145063557) (lf 99517145063557)) (node (lf 855787295240175770) (lf 7896026205547059920926) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1007709) (lf 698140415009931276) (lf 1007709) (lf 1007709))) (node (node (lf 7379454317793767399556) (lf 3391797) (lf 114361557975096) (lf 7379454317793767399556)) (node (lf 24741897609229) (lf 963886879429279828) (lf 24741897609229) (lf 24741897609229)) (node (lf 125907840344261) (lf 1008922876038611028) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 13959651408) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 97316511015053) (lf 3162467) (lf 8560181070686570725444) (lf 97316511015053)) (node (lf 1369129474381414416) (lf 7084360451406527102992) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 100344237589254090412032012) (lf 105564793733166) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 197919140266056) (lf 1099005862830047336) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 100615985488007) (lf 900809545872900120) (lf 100615985488007) (lf 100615985488007)) (node (lf 93694038668630720082395158) (lf 98966247473176) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309215443) (lf 9371954895824997842998) (lf 16309215443) (lf 16309215443)) (node (lf 16443416757) (lf 107761535320076) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1105927) (lf 3457297) (lf 114359276273686) (lf 1105927)) (node (lf 96218610196615) (lf 13087653934) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362592303) (lf 8265105202209998159902) (lf 4362592303) (lf 4362592303)) (node (lf 999920077649821850) (lf 698140415144149006) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 81000834017446539126980612) (lf 3440961) (lf 130855172161606) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 1144037461594194016) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646665) (lf 6715425585324827770924) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 1098968479434702884) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10134659219) (lf 3228021) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 7822338300747308433424) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 7896026217641687826484) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639370194860933196) (lf 82472499068936) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 1261038683667202056) (lf 819741998096760862) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 9076653869361651826838) (lf 7822338305145354944536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443482325) (lf 9371954901322555981888) (lf 16443482325) (lf 16443482325)) (node (lf 140204310421687) (lf 828739305840508940) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13355835527) (lf 3359007) (lf 9076734915458884042774) (lf 13355835527)) (node (lf 97318121824393) (lf 878307492667850806) (lf 97318121824393) (lf 97318121824393)) (node (lf 12819226783) (lf 900815594260594734) (lf 12819226783) (lf 12819226783)) (node (lf 794719) (lf 10403086356) (lf 794719) (lf 794719))) (node (node (lf 25840603750411) (lf 3375437) (lf 135255903092846) (lf 25840603750411)) (node (lf 61026184060967) (lf 756691608480759824) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027399367) (lf 8265006130714777223212) (lf 14027399367) (lf 14027399367)) (node (lf 16443613413) (lf 1062946279485440048) (lf 16443613413) (lf 16443613413))) (node (node (lf 83418980840614172431630340) (lf 3178881) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286629) (lf 86871619387416) (lf 33538930286629) (lf 33538930286629)) (node (lf 6375923727) (lf 8265060178308352278580) (lf 6375923727) (lf 6375923727)) (node (lf 131407344877742) (lf 6789194527430081380360) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 156136825651212) (lf 100066832859171) (lf 156136825651212) (lf 156136825651212)) (node (lf 12953526455) (lf 864783498035593246) (lf 12953526455) (lf 12953526455)) (node (lf 14430134471) (lf 123159530176596) (lf 14430134471) (lf 14430134471)) (node (lf 1007723) (lf 130851414065166) (lf 1007723) (lf 1007723)))))) (node (node (node (node (node (lf 90119) (lf 15839494332) (lf 82473304375316) (lf 90119)) (node (lf 1288081174635470870) (lf 112161461657676) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 106115288703129) (lf 11275583518) (lf 106115288703129) (lf 106115288703129)) (node (lf 16577650839) (lf 139652339056726) (lf 16577650839) (lf 16577650839))) (node (node (lf 1122313) (lf 3522847) (lf 108862657576996) (lf 1122313)) (node (lf 101716705222821) (lf 963870381587324982) (lf 101716705222821) (lf 101716705222821)) (node (lf 70922862534705) (lf 1144009974139043886) (lf 70922862534705) (lf 70922862534705)) (node (lf 6376054815) (lf 882790749048438804) (lf 6376054815) (lf 6376054815))) (node (node (lf 87420906365067) (lf 3408207) (lf 6789194542823244169252) (lf 87420906365067)) (node (lf 61026049777679) (lf 7526983229984559317008) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 7896125292435443646508) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 891813891691561016) (lf 15369543845) (lf 15369543845))) (node (node (lf 954846693886673028) (lf 774708755769425936) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93089501971846011145191444) (lf 864783497632940056) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920488879407054862) (lf 9371900851529957670964) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7986913395) (lf 7231952413996934955016) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1335435) (lf 211114890608736) (lf 6789194534027151147028) (lf 1335435)) (node (lf 1400995) (lf 864785697394393132) (lf 1400995) (lf 1400995)) (node (lf 11585104751533025017898) (lf 9371729702649489375262) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101239449) (lf 747682759421771784) (lf 15101239449) (lf 15101239449))) (node (node (lf 110510650499205) (lf 3359023) (lf 107763951239216) (lf 110510650499205)) (node (lf 1400875) (lf 954873083104755784) (lf 1400875) (lf 1400875)) (node (lf 1614019) (lf 900825489865244736) (lf 1614019) (lf 1614019)) (node (lf 1585337444088905808) (lf 1098963531296833558) (lf 1585337444088905808) (lf 1585337444088905808))) (node (node (lf 44531361898509) (lf 3440987) (lf 7674728341350577111096) (lf 44531361898509)) (node (lf 8781442908838841073806) (lf 94567664025616) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980235) (lf 7084369475098456277038) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 1098987171132375110) (lf 16577847527) (lf 16577847527))) (node (node (lf 84022336846697872777953286) (lf 107213659242520) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 7084333434206809341976) (lf 1499191) (lf 1499191)) (node (lf 123159329734856) (lf 7896125297933001785398) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007283) (lf 81373255860236) (lf 2007283) (lf 2007283)))) (node (node (node (lf 9463472261) (lf 3227913) (lf 8560181044298291658772) (lf 9463472261)) (node (lf 125905692565637) (lf 900815593925050414) (lf 125905692565637) (lf 125905692565637)) (node (lf 4094074925) (lf 8265006123018195828766) (lf 4094074925) (lf 4094074925)) (node (lf 12765696389844770111562) (lf 792710508485935116) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 13624254603) (lf 3178809) (lf 12349079608) (lf 13624254603)) (node (lf 59926672416781) (lf 14228676692) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172895966150788) (lf 15033761888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 16509788278) (lf 1876131) (lf 1876131))) (node (node (lf 97316510998665) (lf 3309929) (lf 8707800059272789360708) (lf 97316510998665)) (node (lf 97318524493969) (lf 7084369458605781860368) (lf 97318524493969) (lf 97318524493969)) (node (lf 130306155323595) (lf 112161863598126) (lf 130306155323595) (lf 130306155323595)) (node (lf 1049465172316979368) (lf 76974940848136) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7896026205551489900690) (lf 963853888912908312) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015777091751) (lf 8264961083723387158552) (lf 105015777091751) (lf 105015777091751)) (node (lf 46734814781461) (lf 8265060184905422045248) (lf 46734814781461) (lf 46734814781461)) (node (lf 13798700558169410289718) (lf 130851279847436) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1543626759) (lf 3162391) (lf 10067378198) (lf 1543626759)) (node (lf 127005875364007) (lf 900818886352986164) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523341879) (lf 139648580960286) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 792718756098211854) (lf 6241820749) (lf 6241820749))) (node (node (lf 112711552868493) (lf 3178821) (lf 129756331606096) (lf 112711552868493)) (node (lf 130303739076749) (lf 5829855753602429288464) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453641) (lf 7896017206044386557996) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 936839992360697894) (lf 7047258149) (lf 7047258149))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 117657408552976) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 7822284277342989189172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 90169080578056) (lf 15906676941) (lf 15906676941))) (node (node (lf 101715094446217) (lf 963877533244899358) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558553) (lf 8265096191712208519192) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470204565) (lf 139651399532616) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023669) (lf 936825696897597452) (lf 2023669) (lf 2023669))))) (node (node (node (node (lf 548875) (lf 70927023792223) (lf 7674521155976508391444) (lf 548875)) (node (lf 122606218043535) (lf 1376419) (lf 122606218043535) (lf 122606218043535)) (node (lf 12416622745) (lf 7527046288075924013086) (lf 12416622745) (lf 12416622745)) (node (lf 135804116066455) (lf 90170356359204) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 9739988966106397196292) (lf 3260709) (lf 130852890460196) (lf 9739988966106397196292)) (node (lf 128105521160357) (lf 13087719478) (lf 128105521160357) (lf 128105521160357)) (node (lf 11806492703664705568816) (lf 954862088324022324) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 17114603743) (lf 1062934734143586324) (lf 17114603743) (lf 17114603743))) (node (node (lf 96217938927759) (lf 3375445) (lf 7305739412282139934768) (lf 96217938927759)) (node (lf 91277957943849737030778894) (lf 783718703803252752) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15638012101) (lf 7896161321232462676012) (lf 15638012101) (lf 15638012101)) (node (lf 7047274567) (lf 891820486613844036) (lf 7047274567) (lf 7047274567))) (node (node (lf 954862087250813060) (lf 810737552788455440) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 99517816152213) (lf 1008898685709058072) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223437) (lf 9371954894725486215220) (lf 6510223437) (lf 6510223437)) (node (lf 16443662547) (lf 828737106817253384) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7231952420594004721684) (lf 7158066364012550996100)) (node (lf 10773348927599370608674) (lf 918841537910636588) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1548443) (lf 8264952079822667284510) (lf 1548443) (lf 1548443)) (node (lf 1843401) (lf 936833943771676680) (lf 1843401) (lf 1843401))) (node (node (lf 110511187435657) (lf 3506479) (lf 129754184122416) (lf 110511187435657)) (node (lf 15772000427) (lf 13423370312) (lf 15772000427) (lf 15772000427)) (node (lf 1613893) (lf 918844286421270600) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 11812429872) (lf 843877) (lf 843877))) (node (node (lf 26939175837705) (lf 3318163) (lf 7674737348549831868472) (lf 26939175837705)) (node (lf 1450033) (lf 7379481334988652527632) (lf 1450033) (lf 1450033)) (node (lf 44535388921869) (lf 8264961095818015064110) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781927) (lf 1062963871671484496) (lf 16577781927) (lf 16577781927))) (node (node (lf 87421443301511) (lf 783715955561054232) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772698647) (lf 95667712540696) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008921229187940496) (lf 7896161326730020814902) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443662517) (lf 7305577262904345001996) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 10000375941) (lf 3457291) (lf 1044916486001197076) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 918829986596020270) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559213) (lf 7896107270340352737310) (lf 12953559213) (lf 12953559213)) (node (lf 1810587) (lf 936833944040112140) (lf 1810587) (lf 1810587))) (node (node (lf 1155085) (lf 3391803) (lf 129755526299716) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 14362632278) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 118210990497927) (lf 7084333445201925619756) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892515) (lf 792723704772952100) (lf 1892515) (lf 1892515))) (node (node (lf 792713258540826760) (lf 3260781) (lf 8707800060372300988486) (lf 792713258540826760)) (node (lf 106114751766673) (lf 7379562399781945344016) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886871693) (lf 9371900848231422787630) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 6051198663690790535176) (lf 15906726059) (lf 15906726059))) (node (node (lf 1253401) (lf 1143997876692082712) (lf 1253401) (lf 1253401)) (node (lf 135801968418967) (lf 7822284261949826400280) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544308438262509879316) (lf 8265096213702441074752) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114783975) (lf 6789140486433576091660) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4765048839) (lf 3424537) (lf 7305793441184017317910) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 963869282075697204) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575607) (lf 900814494748966956) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 936833944174329870) (lf 15101305037) (lf 15101305037))) (node (node (lf 918828891648401546) (lf 3293509) (lf 129757942218856) (lf 918828891648401546)) (node (lf 8707709976289488486540) (lf 6641512492847125954576) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259970569) (lf 7822239236948668891180) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 1098969578946330662) (lf 7852564549) (lf 7852564549))) (node (node (lf 5704425491) (lf 3359103) (lf 5704425491) (lf 5704425491)) (node (lf 16308920467) (lf 6346391613663047041048) (lf 16308920467) (lf 16308920467)) (node (lf 7449747527) (lf 9371810779537410097204) (lf 7449747527) (lf 7449747527)) (node (lf 1067481769849749676) (lf 108860778528776) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 828746454143238280) (lf 13087522846) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1405158271937314840) (lf 117657945423896) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 65426781003799) (lf 9371900864724097204300) (lf 65426781003799) (lf 65426781003799)) (node (lf 2007273) (lf 91268994875406) (lf 2007273) (lf 2007273))))) (node (node (node (node (lf 1204357) (lf 115457101795695841518534718) (lf 101165002326036) (lf 1204357)) (node (lf 999903581552459918) (lf 783720897659125804) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12416524441) (lf 9371720695450234617886) (lf 12416524441) (lf 12416524441)) (node (lf 1761493) (lf 130852286586990) (lf 1761493) (lf 1761493))) (node (node (lf 9740205143287027277830) (lf 3211559) (lf 101166210285606) (lf 9740205143287027277830)) (node (lf 128104984289417) (lf 954868685058244672) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115624304824) (lf 864791195288076342) (lf 106115624304824) (lf 106115624304824)) (node (lf 17114587295) (lf 747682760361295894) (lf 17114587295) (lf 17114587295))) (node (node (lf 711647915559436422) (lf 3359063) (lf 7674728336952530599984) (lf 711647915559436422)) (node (lf 97318524477583) (lf 963862688898400272) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399305) (lf 9371909854331165917228) (lf 14027399305) (lf 14027399305)) (node (lf 7449927719) (lf 1071964473856475204) (lf 7449927719) (lf 7449927719))) (node (node (lf 30238650343447) (lf 918841536031588368) (lf 30238650343447) (lf 30238650343447)) (node (lf 103915996881045) (lf 6715389545532692463640) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223377) (lf 7822284278442500816950) (lf 6510223377) (lf 6510223377)) (node (lf 16309182643) (lf 882780302345797640) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 828743703887020052) (lf 2483101701)) (node (lf 99517413531813) (lf 1008900885470511148) (lf 99517413531813) (lf 99517413531813)) (node (lf 1466539) (lf 7379517371482252951582) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 698136016963354636) (lf 778333) (lf 778333))) (node (node (lf 7379454313395251101828) (lf 3309873) (lf 11812208688) (lf 7379454313395251101828)) (node (lf 1417261) (lf 13690830915) (lf 1417261) (lf 1417261)) (node (lf 97926681115941660810297348) (lf 1008918477992099916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 13154607172) (lf 942187) (lf 942187))) (node (node (lf 10035389090457605750796) (lf 3490145) (lf 9076734934150581715000) (lf 10035389090457605750796)) (node (lf 35737416605713) (lf 95667175669776) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928820162573) (lf 7822284274044454305838) (lf 59928820162573) (lf 59928820162573)) (node (lf 197919140266084) (lf 1107999867945271376) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 118209782161559) (lf 878300893584719896) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424633258007) (lf 7379508360984463310872) (lf 65424633258007) (lf 65424633258007)) (node (lf 102158438002440724053245970) (lf 117659958689846) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443547829) (lf 90169349013516) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13221666949) (lf 3293453) (lf 101165136543766) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 11677319203) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1548461) (lf 112160789856286) (lf 1548461) (lf 1548461)) (node (lf 1728715) (lf 1098963530625744908) (lf 1728715) (lf 1728715))) (node (node (lf 5167521805) (lf 3350935) (lf 114362497499206) (lf 5167521805)) (node (lf 130304007577771) (lf 15033720928) (lf 130304007577771) (lf 130304007577771)) (node (lf 1035937878814244998) (lf 8264925065921484406828) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990851) (lf 1044925283906158628) (lf 1990851) (lf 1990851))) (node (node (lf 936845489248256136) (lf 3539315) (lf 8781713142954398154832) (lf 936845489248256136)) (node (lf 797232803100295312) (lf 9371810759746200797200) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121510062301325) (lf 7084369478396991160372) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 7674512142180183867400) (lf 1941613) (lf 1941613))) (node (node (lf 31337759285257) (lf 878296495940796446) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925158) (lf 9371810764144247308312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443416787) (lf 117660629778496) (lf 16443416787) (lf 16443416787)) (node (lf 16577781943) (lf 7674638245168773726220) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355786375) (lf 3473693) (lf 8560181045397803286550) (lf 13355786375)) (node (lf 92919941079177) (lf 12080144436) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819292335) (lf 11544100908) (lf 12819292335) (lf 12819292335)) (node (lf 1810637) (lf 1098963530759962638) (lf 1810637) (lf 1810637))) (node (node (lf 25840603766799) (lf 3293511) (lf 130857722298476) (lf 25840603766799)) (node (lf 26941189349415) (lf 7822104113566684741648) (lf 26941189349415) (lf 26941189349415)) (node (lf 13490512069) (lf 7527136367765052981292) (lf 13490512069) (lf 13490512069)) (node (lf 16443580645) (lf 891809493645049904) (lf 16443580645) (lf 16443580645))) (node (node (lf 3556941829) (lf 3473791) (lf 3556941829) (lf 3556941829)) (node (lf 31339638579221) (lf 7526983234382605828120) (lf 31339638579221) (lf 31339638579221)) (node (lf 5033746447) (lf 9371846808334429126708) (lf 5033746447) (lf 5033746447)) (node (lf 140203773485231) (lf 134149546344456) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 156134677839884) (lf 107213927809068) (lf 156134677839884) (lf 156134677839884)) (node (lf 12416639157) (lf 139648178307096) (lf 12416639157) (lf 12416639157)) (node (lf 12617996332616565440534) (lf 139651667968076) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 135256306679992) (lf 108861181181966) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 1204359) (lf 140204243140798) (lf 127553281785876) (lf 1204359)) (node (lf 352291) (lf 810742495423397932) (lf 352291) (lf 352291)) (node (lf 516147) (lf 7822203200455068467230) (lf 516147) (lf 516147)) (node (lf 15101255833) (lf 698139315229851656) (lf 15101255833) (lf 15101255833))) (node (node (lf 92919001325703) (lf 3326247) (lf 130853024677926) (lf 92919001325703)) (node (lf 8560081976655523119240) (lf 12885450816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 565315) (lf 963870387090407478) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 891797948437413910) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 783713206178758790) (lf 3490135) (lf 8560226095687728234544) (lf 783713206178758790)) (node (lf 131404458746023) (lf 7084324422609508073488) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663051) (lf 7527082325669036064814) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 936857584546742342) (lf 16040927463) (lf 16040927463))) (node (node (lf 30238650327059) (lf 9663963152) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759956) (lf 94568200896536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750363153) (lf 9371810780636921724982) (lf 53331750363153) (lf 53331750363153)) (node (lf 1675403390463148084) (lf 8560226073697495678984) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 8781532965983954173972) (lf 4630618117)) (node (lf 125906229469349) (lf 1144008874291871788) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548349) (lf 8264961087021922041886) (lf 1548349) (lf 1548349)) (node (lf 778323) (lf 10403020812) (lf 778323) (lf 778323))) (node (node (lf 1006739467) (lf 3424565) (lf 127555697705016) (lf 1006739467)) (node (lf 59926403964965) (lf 963886881576763476) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172896167502018) (lf 14228455508) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 15570526312) (lf 1892581) (lf 1892581))) (node (node (lf 114908697059469) (lf 3178857) (lf 8781541999571487998020) (lf 114908697059469)) (node (lf 97318524526761) (lf 7527082309176361648144) (lf 97318524526761) (lf 97318524526761)) (node (lf 100344827885064449117683724) (lf 7527172397661583638574) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 197919140249672) (lf 1108013062084804712) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 118208171532423) (lf 900803493190197272) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407855654) (lf 9371756720948718764056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309182611) (lf 139650191573046) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 108861046964236) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1006706695) (lf 3522833) (lf 127553416003606) (lf 1006706695)) (node (lf 127005338443943) (lf 1144009973803499566) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362592287) (lf 117658348077086) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 10403037198) (lf 1810525) (lf 1810525))) (node (node (lf 95117487743115) (lf 3473729) (lf 134153707094086) (lf 95117487743115)) (node (lf 97318390243469) (lf 1144037463741677664) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453701) (lf 7084360466799689891884) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 1107975678689460260) (lf 1876069) (lf 1876069))) (node (node (lf 12013707411) (lf 3277173) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 112159850332176) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 100067638165556) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429720636300764741676) (lf 7231799291609604079624) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 84122774184073) (lf 900827138461597726) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 7896125281440327368728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443416773) (lf 139650862661696) (lf 16443416773) (lf 16443416773)) (node (lf 140204310323415) (lf 7674737324360576057356) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11208417415) (lf 3408159) (lf 1044917585512824854) (lf 11208417415)) (node (lf 128104984289447) (lf 900819985864613942) (lf 128104984289447) (lf 128104984289447)) (node (lf 17114325167) (lf 918829992770109486) (lf 17114325167) (lf 17114325167)) (node (lf 8523620447) (lf 9933119508) (lf 8523620447) (lf 8523620447))) (node (node (lf 2080497675) (lf 3391821) (lf 15972958318) (lf 2080497675)) (node (lf 61026184060943) (lf 6346391609265000529936) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035271) (lf 105564659515436) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 1071953478740197424) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516071190675) (lf 878285499884830736) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 9371657641756916432920) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449665551) (lf 112162266251316) (lf 7449665551) (lf 7449665551)) (node (lf 139654017663150) (lf 7231916385199915925512) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1279072875734794252) (lf 107214598897718) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 101717107875993) (lf 900812295054622750) (lf 101717107875993) (lf 101717107875993)) (node (lf 14430134423) (lf 9371954912317672259668) (lf 14430134423) (lf 14430134423)) (node (lf 16443613405) (lf 135249460641806) (lf 16443613405) (lf 16443613405)))))) (node (node (node (node (node (lf 286727) (lf 134156258083004) (lf 6789077440436839301140) (lf 286727)) (node (lf 1288081174635470862) (lf 112163273637964) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953526453) (lf 6420241643651337650206) (lf 12953526453) (lf 12953526453)) (node (lf 118211661586583) (lf 139653010145376) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 13745036271623) (lf 3178789) (lf 114360215797796) (lf 13745036271623)) (node (lf 97318121808009) (lf 963877534855512118) (lf 97318121808009) (lf 97318121808009)) (node (lf 11806208975238779568176) (lf 819754099502661684) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1040479) (lf 891797948303196180) (lf 1040479) (lf 1040479))) (node (node (lf 96216999387275) (lf 3457359) (lf 8707691955289546227748) (lf 96216999387275)) (node (lf 91276186993368266130636814) (lf 86871082516496) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027399365) (lf 8265060173910305767468) (lf 14027399365) (lf 14027399365)) (node (lf 1892455) (lf 936849887965347896) (lf 1892455) (lf 1892455))) (node (node (lf 954862087250813074) (lf 774698305241579536) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93091568025198314593337364) (lf 900812294651969560) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879407022094) (lf 117659824472116) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7986896979) (lf 7305739390291907379208) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 1597579) (lf 3162371) (lf 7231916391796985692180) (lf 1597579)) (node (lf 1466531) (lf 900814494413422636) (lf 1466531) (lf 1466531)) (node (lf 1564861) (lf 7379508364282998194206) (lf 1564861) (lf 1564861)) (node (lf 1745097) (lf 792718755695558664) (lf 1745097) (lf 1745097))) (node (node (lf 92919001325701) (lf 3408175) (lf 108863462883376) (lf 92919001325701)) (node (lf 3154485291) (lf 954873085252239432) (lf 3154485291) (lf 3154485291)) (node (lf 1630403) (lf 1008911880922333248) (lf 1630403) (lf 1630403)) (node (lf 15101321425) (lf 1107970730551590934) (lf 15101321425) (lf 15101321425))) (node (node (lf 26939175854089) (lf 3473755) (lf 8560172056890246201400) (lf 26939175854089)) (node (lf 8781505959783715651726) (lf 9371720687753653223440) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1053954476615417994) (lf 7527091332868290822190) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 1107994370387132486) (lf 16040911047) (lf 16040911047))) (node (node (lf 84023517546404981246148614) (lf 774708756306296856) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772796967) (lf 7527055291976643887128) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912656949392) (lf 8265060179407863906358) (lf 114912656949392) (lf 114912656949392)) (node (lf 16443662549) (lf 6051198665889813790732) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10000343173) (lf 3260681) (lf 8560226080294565445652) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 900827139535339566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 499765) (lf 105563719991326) (lf 499765) (lf 499765)) (node (lf 1827037) (lf 828747552983023628) (lf 1827037) (lf 1827037))) (node (node (lf 11476787339) (lf 3211577) (lf 108864805060676) (lf 11476787339)) (node (lf 59927477723173) (lf 1144030864524427348) (lf 59927477723173) (lf 59927477723173)) (node (lf 1630279) (lf 17047027838) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 1269888) (lf 1925351) (lf 1925351))) (node (node (lf 114908697043081) (lf 3342697) (lf 8781587035567761784900) (lf 114908697043081)) (node (lf 106114751783057) (lf 7379517363785671557136) (lf 106114751783057) (lf 106114751783057)) (node (lf 114912724082829) (lf 7896161322331974303790) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 6789032397843495747592) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026202252887867526) (lf 10939990040) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 100065759117336) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 112163071557696) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 134149814779916) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2617368583) (lf 3277079) (lf 7231952421693516349462) (lf 2617368583)) (node (lf 6715398561535624495238) (lf 918833290969448500) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4228243487) (lf 783720904437121068) (lf 4228243487) (lf 4228243487)) (node (lf 761941) (lf 828747553117241358) (lf 761941) (lf 761941))) (node (node (lf 774698310208405636) (lf 3195205) (lf 130855843250256) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 756688309945827344) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259986953) (lf 98967589650476) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 1044926383417786406) (lf 7852630117) (lf 7852630117))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 16308936883) (lf 123154966773776) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 7896071253637961613364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 96766150443016) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268876937) (lf 1008913529518686238) (lf 10268876937) (lf 10268876937)) (node (lf 35737953542169) (lf 116558433779736) (lf 35737953542169) (lf 35737953542169)) (node (lf 9003002017000365523092) (lf 7896161338824648720460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896633) (lf 82472901722126) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 115457138711704186634747998) (lf 90169885884436) (lf 77978150488493595035746308)) (node (lf 855771350710796430) (lf 1597608) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288604825) (lf 7822194193255813709854) (lf 106115288604825) (lf 106115288604825)) (node (lf 9076798001593970114710) (lf 96767426125872) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 79791760533807327459983364) (lf 3309861) (lf 135250937036836) (lf 79791760533807327459983364)) (node (lf 128104447385737) (lf 1144014371850010678) (lf 128104447385737) (lf 128104447385737)) (node (lf 11806492703664571351088) (lf 963869287578779700) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15101321375) (lf 1071941933398343700) (lf 15101321375) (lf 15101321375))) (node (node (lf 96217938911371) (lf 3391829) (lf 8560118009296671146032) (lf 96217938911371)) (node (lf 97318524510375) (lf 864783497096069136) (lf 97318524510375) (lf 97318524510375)) (node (lf 13490495625) (lf 116559775957036) (lf 13490495625) (lf 13490495625)) (node (lf 7047274535) (lf 936856485035114564) (lf 7047274535) (lf 7047274535))) (node (node (lf 1237015) (lf 878307490117713936) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 11275534360) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436448785) (lf 139650057355316) (lf 5436448785) (lf 5436448785)) (node (lf 16443662515) (lf 7305793433487435923464) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1089541) (lf 3260675) (lf 7305739396888977145876) (lf 1089541)) (node (lf 10773348923200854310916) (lf 954857684640038947) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564851) (lf 98966650126366) (lf 1564851) (lf 1564851)) (node (lf 1843353) (lf 1062934733338279944) (lf 1843353) (lf 1843353))) (node (node (lf 110512261177481) (lf 3178801) (lf 130853695766576) (lf 110512261177481)) (node (lf 11745452171) (lf 1144024269602144328) (lf 11745452171) (lf 11745452171)) (node (lf 46734412161093) (lf 963880282695057480) (lf 46734412161093) (lf 46734412161093)) (node (lf 942181) (lf 11812167728) (lf 942181) (lf 942181))) (node (node (lf 44531361882121) (lf 3375457) (lf 8560181064089500958776) (lf 44531361882121)) (node (lf 35737416622125) (lf 7527055287578597376016) (lf 35737416622125) (lf 35737416622125)) (node (lf 42336231399437) (lf 100067235512366) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 1071971070926241872) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615985504407) (lf 878297595049787416) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424767508519) (lf 9371729699350954491928) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 116560447045686) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 7674512144379207122956) (lf 2007269) (lf 2007269)))) (node (node (node (lf 11074117765) (lf 3178765) (lf 90170020102166) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 918841538044854318) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581245) (lf 109961766567966) (lf 1581245) (lf 1581245)) (node (lf 1827027) (lf 1044920335097200652) (lf 1827027) (lf 1827027))) (node (node (lf 3020005387) (lf 3473723) (lf 130855037943876) (lf 3020005387)) (node (lf 90673421238059478307651596) (lf 14362001475) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023044231) (lf 7527055302971760164908) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990891) (lf 828752501791981604) (lf 1990891) (lf 1990891))) (node (node (lf 936828446616682632) (lf 3309933) (lf 8781587036667273412678) (lf 936828446616682632)) (node (lf 106114751733905) (lf 7527136352371890192400) (lf 106114751733905) (lf 106114751733905)) (node (lf 121510062301381) (lf 117659421818926) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943819) (lf 6789068426640514777096) (lf 16040943819) (lf 16040943819))) (node (node (lf 13745439023113) (lf 1144021517937393688) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 7896071238244798824472) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726246480931749908) (lf 116561118134336) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783959) (lf 7674584201973245181964) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 9597689991) (lf 3375389) (lf 7674728322658879438870) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 963877534721294388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 918828893258481708) (lf 12953575599) (lf 12953575599)) (node (lf 1843421) (lf 1044920335231418382) (lf 1843421) (lf 1843421))) (node (node (lf 918828891447050372) (lf 3342661) (lf 130857453863016) (lf 918828891447050372)) (node (lf 8707709974640019669132) (lf 6715299469142098378768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 7896026213243641315372) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 1107976778201088038) (lf 7852564517) (lf 7852564517))) (node (node (lf 3556974613) (lf 3383707) (lf 3556974613) (lf 3556974613)) (node (lf 8929043885775664726162) (lf 6420178589958019465240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436399631) (lf 7527172400960118521908) (lf 5436399631) (lf 5436399631)) (node (lf 1957999) (lf 114358336749576) (lf 1957999) (lf 1957999))) (node (node (lf 1302683) (lf 1144001175226966046) (lf 1302683) (lf 1302683)) (node (lf 106115288719541) (lf 9371909843336049639448) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232641372183) (lf 117661435084876) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443580601) (lf 96766553096206) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 1335429) (lf 140203773386943) (lf 107762072190996) (lf 1335429)) (node (lf 8191210140077751713934) (lf 878297596391964716) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7084382990303170461848) (lf 6641611579735509680158) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 14430150809) (lf 135250333098102) (lf 14430150809) (lf 14430150809))) (node (node (lf 9740205143287027277828) (lf 3227943) (lf 107763280150566) (lf 9740205143287027277828)) (node (lf 128105521160329) (lf 954870336271843392) (lf 128105521160329) (lf 128105521160329)) (node (lf 106115624304816) (lf 900819992307105846) (lf 106115624304816) (lf 106115624304816)) (node (lf 1144037465621446814) (lf 792718756635082774) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 783705509597364358) (lf 3408215) (lf 882802292578353200) (lf 783705509597364358)) (node (lf 131403519221927) (lf 11275468816) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035209) (lf 123156845821996) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798663) (lf 1098986071620747332) (lf 7986798663) (lf 7986798663))) (node (node (lf 47830836387863) (lf 954852740864573456) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322458773) (lf 7527046284777389129752) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395977) (lf 7896071254737473241142) (lf 53331750395977) (lf 53331750395977)) (node (lf 1108019665060905138) (lf 7674737322161552801800) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 7305793440084505690132) (lf 4630585349)) (node (lf 95119098552453) (lf 11544059948) (lf 95119098552453) (lf 95119098552453)) (node (lf 1466523) (lf 7527091324072197799966) (lf 1466523) (lf 1466523)) (node (lf 761939) (lf 698139315498287116) (lf 761939) (lf 761939))) (node (node (lf 7379454317793297612932) (lf 3277107) (lf 107764488110136) (lf 7379454317793297612932)) (node (lf 26941055131685) (lf 13691805772) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681115943859833552900) (lf 13691584588) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876611) (lf 13288824902) (lf 876611) (lf 876611))) (node (node (lf 10035389090457605734408) (lf 3514795) (lf 1044936277210497080) (lf 10035389090457605734408)) (node (lf 1369121227842879504) (lf 9371729694952907980816) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 59928551661581) (lf 7896071250339426730030) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621353597059760200) (lf 1062977065811017832) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 100615985488019) (lf 819738699561877528) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307581975) (lf 7527082313574408159256) (lf 34638307581975) (lf 34638307581975)) (node (lf 16309199059) (lf 9371909859828724056118) (lf 16309199059) (lf 16309199059)) (node (lf 16443416757) (lf 96766418878476) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13221798021) (lf 3162383) (lf 107762206408726) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 11678277678) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1564735) (lf 116558836432926) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 1107970729880502284) (lf 1728667) (lf 1728667))) (node (node (lf 42334217707533) (lf 3375425) (lf 127556637229126) (lf 42334217707533)) (node (lf 130303739125925) (lf 15033172035) (lf 130303739125925) (lf 130303739125925)) (node (lf 8486466154191170060422) (lf 95669054717996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 1062939682415673380) (lf 1990819) (lf 1990819))) (node (node (lf 936845489248239752) (lf 3178869) (lf 9003083079038570184784) (lf 936845489248239752)) (node (lf 864788446912544912) (lf 7527172381168909221904) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130306155323533) (lf 7527091336166825705524) (lf 130306155323533) (lf 130306155323533)) (node (lf 59930564993069) (lf 8559955857719852957704) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1261021641035644936) (lf 810737553727979550) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653869361651925142) (lf 7822320290746845429784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470319301) (lf 9371909865326282195008) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577650871) (lf 7305739392490930634764) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10134610055) (lf 3490077) (lf 8560226081394077073430) (lf 10134610055)) (node (lf 128104447402149) (lf 13087703092) (lf 128104447402149) (lf 128104447402149)) (node (lf 12819292319) (lf 1144008874627416108) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 1107970730014720014) (lf 1826911) (lf 1826911))) (node (node (lf 2080514063) (lf 3342663) (lf 135255768875116) (lf 2080514063)) (node (lf 61026184060971) (lf 83572547584016) (lf 61026184060971) (lf 61026184060971)) (node (lf 128106595147973) (lf 7822284272944942678060) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 936845489918836784) (lf 15638241477) (lf 15638241477))) (node (node (lf 5704425477) (lf 3506559) (lf 5704425477) (lf 5704425477)) (node (lf 29140480991253) (lf 7822131139562495524888) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449698319) (lf 7822338320538517733428) (lf 7449698319) (lf 7449698319)) (node (lf 140203773452463) (lf 135249057988616) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 156136825323532) (lf 95668787241006) (lf 156136825323532) (lf 156136825323532)) (node (lf 106115288719529) (lf 774711505488019486) (lf 106115288719529) (lf 106115288719529)) (node (lf 12618104422856248672278) (lf 117661971955796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1040507) (lf 114358739402766) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1335431) (lf 140203706269886) (lf 130851816718356) (lf 1335431)) (node (lf 417827) (lf 878300894926897196) (lf 417827) (lf 417827)) (node (lf 516139) (lf 7895990176750040891422) (lf 516139) (lf 516139)) (node (lf 1761481) (lf 698140414741495816) (lf 1761481) (lf 1761481))) (node (node (lf 110512261111943) (lf 3375405) (lf 135251071254566) (lf 110512261111943)) (node (lf 8560118005452542083208) (lf 13087801408) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 581699) (lf 1008906383364194358) (lf 581699) (lf 581699)) (node (lf 1585337444088922204) (lf 936833944711200790) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 1187857) (lf 3539287) (lf 8707800048277673082928) (lf 1187857)) (node (lf 131403384938639) (lf 7379472327789397770256) (lf 131403384938639) (lf 131403384938639)) (node (lf 630859) (lf 7896017207143898185774) (lf 630859) (lf 630859)) (node (lf 16577798375) (lf 1044943975603830854) (lf 16577798375) (lf 16577798375))) (node (node (lf 47830836371475) (lf 10939924496) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002839869819446395028) (lf 9371720692151699734552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 114912724066449) (lf 7896107283534492270646) (lf 114912724066449) (lf 114912724066449)) (node (lf 13724904574675183108148) (lf 8781587002582412951560) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 9076680871163843870740) (lf 2483200005)) (node (lf 125905424130181) (lf 810743601377476654) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362575925) (lf 100066161770526) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 738675560435449868) (lf 778315) (lf 778315))) (node (node (lf 9814001136676590682123) (lf 3359031) (lf 129754720993336) (lf 9814001136676590682123)) (node (lf 33538393350181) (lf 1008922875703066708) (lf 33538393350181) (lf 33538393350181)) (node (lf 7822338331541218279556) (lf 1144030864859971668) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 15838961772) (lf 1925349) (lf 1925349))) (node (node (lf 97316511015049) (lf 3211625) (lf 9076689904751377694788) (lf 97316511015049)) (node (lf 106114751783085) (lf 7822230214356251344912) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947084) (lf 109962840309806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257833) (lf 1071986464089030764) (lf 15638257833) (lf 15638257833))) (node (node (lf 118209782210711) (lf 900827138058944536) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407855638) (lf 7084369463003828371480) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929188018558074372242) (lf 109964048269376) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975260759) (lf 114358605185036) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1543577607) (lf 3195157) (lf 130851950936086) (lf 1543577607)) (node (lf 127005875314855) (lf 819754099167117364) (lf 127005875314855) (lf 127005875314855)) (node (lf 8523358271) (lf 9371909846634584522782) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 9530466318) (lf 6510321749) (lf 6510321749))) (node (node (lf 112709673787531) (lf 3506497) (lf 135253218738246) (lf 112709673787531)) (node (lf 130304007577765) (lf 17046986878) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259987013) (lf 7379508371979579588652) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 792724804284579878) (lf 7315726437) (lf 7315726437))) (node (node (lf 14161191059) (lf 3162487) (lf 14161191059) (lf 14161191059)) (node (lf 7717953587) (lf 9371864802941729341456) (lf 7717953587) (lf 7717953587)) (node (lf 8707854109071898132676) (lf 9371765743541136310324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726093) (lf 7305586267904576503816) (lf 15906726093) (lf 15906726093))) (node (node (lf 10268893333) (lf 954852741804097566) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 8265060162915189489688) (lf 1515577) (lf 1515577)) (node (lf 14295802005) (lf 112163608428616) (lf 14295802005) (lf 14295802005)) (node (lf 140204310192311) (lf 8560226075896518934540) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13355901063) (lf 3440927) (lf 91270471270436) (lf 13355901063)) (node (lf 101716168335497) (lf 918834390481076278) (lf 101716168335497) (lf 101716168335497)) (node (lf 17114325151) (lf 954858789789138990) (lf 17114325151) (lf 17114325151)) (node (lf 6510338079) (lf 738675560972320788) (lf 6510338079) (lf 6510338079))) (node (node (lf 2080497671) (lf 3440973) (lf 135256305746036) (lf 2080497671)) (node (lf 25841409253391) (lf 6420178585559972954128) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614601) (lf 9371810775139363586092) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 1098975076504469552) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136283283) (lf 878288798419763216) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325255864357) (lf 783718704340123672) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879407054918) (lf 7896161325630509187124) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139654017630382) (lf 7305703361494888349704) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1302559) (lf 109962438402120) (lf 1302559) (lf 1302559)) (node (lf 12416639145) (lf 954855490583167006) (lf 12416639145) (lf 12416639145)) (node (lf 14967038151) (lf 139652204838996) (lf 14967038151) (lf 14967038151)) (node (lf 16376496348) (lf 9530507278) (lf 16376496348) (lf 16376496348)))))) (node (node (node (node (node (lf 548871) (lf 2089087) (lf 7231799298206673846292) (lf 548871)) (node (lf 10551960982613777367054) (lf 116561320149076) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 101716973658265) (lf 6641602572536254922782) (lf 101716973658265) (lf 101716973658265)) (node (lf 135804116164759) (lf 85221547401228) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 40133315338247) (lf 3195173) (lf 127554355527716) (lf 40133315338247)) (node (lf 128104984289445) (lf 12215148598) (lf 128104984289445) (lf 128104984289445)) (node (lf 11806492703664705601592) (lf 864790095776448564) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 778271) (lf 936833944576983060) (lf 778271) (lf 778271))) (node (node (lf 87420906365063) (lf 3539279) (lf 7231952430489609371686) (lf 87420906365063)) (node (lf 91277957943850287122169894) (lf 9371657637358869921808) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035269) (lf 112161729380396) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 1071957876786708536) (lf 7449944167) (lf 7449944167))) (node (node (lf 7822230218758660702340) (lf 878296495001272336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568007182266614972436) (lf 954855490180513816) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1712209) (lf 9371909858729212428340) (lf 1712209) (lf 1712209)) (node (lf 111830139851395719213236274) (lf 7674674271766769500168) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1335443) (lf 3187075) (lf 7305703368091958116372) (lf 1335443)) (node (lf 1351717) (lf 900827139401121836) (lf 1351717) (lf 1351717)) (node (lf 1548467) (lf 7527082316872943042590) (lf 1548467) (lf 1548467)) (node (lf 14295834777) (lf 882790748243132424) (lf 14295834777) (lf 14295834777))) (node (node (lf 110512261111941) (lf 3440943) (lf 114361021104176) (lf 110512261111941)) (node (lf 11745468587) (lf 963880282359513160) (lf 11745468587) (lf 11745468587)) (node (lf 1663171) (lf 12886278208) (lf 1663171) (lf 1663171)) (node (lf 15101305041) (lf 11007123492) (lf 15101305041) (lf 15101305041))) (node (node (lf 44531361898505) (lf 3490139) (lf 9076680890955053170744) (lf 44531361898505)) (node (lf 8781505959783715618958) (lf 6641611572038928285712) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679437) (lf 7822239238048180518958) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 108860242092102) (lf 16040911015) (lf 16040911015))) (node (node (lf 87421443301523) (lf 878296495538143256) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772796951) (lf 7822203197156533583896) (lf 31339772796951) (lf 31339772796951)) (node (lf 123159329734800) (lf 112162400469046) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443662517) (lf 6493920523659648335884) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074084997) (lf 3293449) (lf 9002947938064399990804) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 918829986595848227) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 499757) (lf 9371810767442782191646) (lf 499757) (lf 499757)) (node (lf 1810643) (lf 882790748511567884) (lf 1810643) (lf 1810643))) (node (node (lf 13624270987) (lf 3277113) (lf 114362363281476) (lf 13624270987)) (node (lf 59926403915789) (lf 1144030862041055299) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839069255) (lf 6641611587432091074604) (lf 5839069255) (lf 5839069255)) (node (lf 1990887) (lf 1048699) (lf 1990887) (lf 1990887))) (node (node (lf 114910844559501) (lf 3195245) (lf 936856483223175236) (lf 114910844559501)) (node (lf 106114751766697) (lf 100065222246416) (lf 106114751766697) (lf 106114751766697)) (node (lf 130305886871749) (lf 8265096203806836424750) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 78074452492296) (lf 16040960235) (lf 16040960235))) (node (node (lf 7896026205551489900678) (lf 10201096216) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669479) (lf 9371765728147973521432) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262509879364) (lf 9371864829330008408128) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880279) (lf 135249326424076) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2617434119) (lf 3375385) (lf 7305739397988488773654) (lf 2617434119)) (node (lf 8486322024707362447522) (lf 954862087988478004) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8523341871) (lf 810742502201393196) (lf 8523341871) (lf 8523341871)) (node (lf 761933) (lf 882790748645785614) (lf 761933) (lf 761933))) (node (node (lf 918813498284261508) (lf 3227973) (lf 135253889826896) (lf 918813498284261508)) (node (lf 8707709976289488486564) (lf 6346364587667236257808) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874309) (lf 9371756731943835041836) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 1062940781927301158) (lf 7315693637) (lf 7315693637))) (node (node (lf 1677893651) (lf 3219847) (lf 1677893651) (lf 1677893651)) (node (lf 12282388627) (lf 139647641436176) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 8265006135112823734324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 101164197019656) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12416393365) (lf 10940039198) (lf 12416393365) (lf 12416393365)) (node (lf 1405154423445291032) (lf 9371900836136794882072) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1761367) (lf 8265096220299510841420) (lf 1761367) (lf 1761367)) (node (lf 2023657) (lf 7305586271203111387150) (lf 2023657) (lf 2023657))))) (node (node (node (node (lf 1106053) (lf 115457138711704186634616894) (lf 91269397528596) (lf 1106053)) (node (lf 999886538786652302) (lf 783720896249823267) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953526441) (lf 7895981169550786134046) (lf 12953526441) (lf 12953526441)) (node (lf 15101255893) (lf 107762542403652) (lf 15101255893) (lf 15101255893))) (node (node (lf 9740205138888510980100) (lf 3326245) (lf 11006902308) (lf 9740205138888510980100)) (node (lf 101716705222793) (lf 1144014369366499382) (lf 101716705222793) (lf 101716705222793)) (node (lf 869299194305118384) (lf 1008905283852566580) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114587351) (lf 10403102742) (lf 17114587351) (lf 17114587351))) (node (node (lf 96217938911367) (lf 3424597) (lf 8707691961886615994416) (lf 96217938911367)) (node (lf 97318524510351) (lf 900812294115098640) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595131529) (lf 9371900847131911159852) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986864231) (lf 1044942876092203076) (lf 7986864231) (lf 7986864231))) (node (node (lf 17044108140563) (lf 900809545336029200) (lf 17044108140563) (lf 17044108140563)) (node (lf 101716973625493) (lf 1144006674530418712) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223433) (lf 7379562420672666271798) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 7674728314962298044424) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 872488965) (lf 3285391) (lf 7674674278363839266836) (lf 872488965)) (node (lf 10773348927598900822020) (lf 954857689941966892) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564843) (lf 9371756724247253647390) (lf 1564843) (lf 1564843)) (node (lf 1646745) (lf 1071941932593037320) (lf 1646745) (lf 1646745))) (node (node (lf 6198790635083801870468) (lf 3211569) (lf 134152230699056) (lf 6198790635083801870468)) (node (lf 15772016811) (lf 954875282128011340) (lf 15772016811) (lf 15772016811)) (node (lf 97926090784102505085681668) (lf 13423149128) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827427) (lf 12349300792) (lf 827427) (lf 827427))) (node (node (lf 44533509398541) (lf 3408225) (lf 891813889879621688) (lf 44533509398541)) (node (lf 26941189365777) (lf 7822203192758487072784) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928820162629) (lf 9371765740242601426990) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 1071971068778758224) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118208171548823) (lf 810737553325326360) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424767508503) (lf 6715425574329711493144) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 9371900852629469298742) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 666609719254876172) (lf 2007253) (lf 2007253)))) (node (node (node (lf 13221601413) (lf 3195149) (lf 91269531746326) (lf 13221601413)) (node (lf 1368103) (lf 954858789453594670) (lf 1368103) (lf 1368103)) (node (lf 12685058221) (lf 7822338308443889827870) (lf 12685058221) (lf 12685058221)) (node (lf 1827019) (lf 1062934733606715404) (lf 1827019) (lf 1827019))) (node (node (lf 5167489035) (lf 3506491) (lf 135253084520516) (lf 5167489035)) (node (lf 90673421238057828838834188) (lf 14362894422) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1035945575462789314) (lf 7822203208151649861676) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925315) (lf 882795697320525860) (lf 1925315) (lf 1925315))) (node (node (lf 7674638247921714299016) (lf 3285391) (lf 936857582734803014) (lf 7674638247921714299016)) (node (lf 7084346957107568115856) (lf 7822284257551779889168) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 130306155323589) (lf 123156980039726) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 7231790284410349322248) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759301653) (lf 107213659291678) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968320663) (lf 8265006119719660945432) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308438262509764628) (lf 9371900858127027437632) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17114783927) (lf 7674593209172499939340) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 10134560903) (lf 3391773) (lf 8560172038198548529174) (lf 10134560903)) (node (lf 97318121824421) (lf 1008905283517022260) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953575583) (lf 954857690277511212) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 1062934733740933134) (lf 14832804045) (lf 14832804045))) (node (node (lf 918828891648401540) (lf 3162439) (lf 135255500439656) (lf 918828891648401540)) (node (lf 8707709976289488437388) (lf 7084234350616960499728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12101424440460528091144) (lf 100067101294636) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 6778560549) (lf 828759098861748272) (lf 6778560549) (lf 6778560549))) (node (node (lf 5704458261) (lf 3408255) (lf 5704458261) (lf 5704458261)) (node (lf 1482805) (lf 6641539518842936737816) (lf 1482805) (lf 1482805)) (node (lf 7449747471) (lf 7822320306140008218676) (lf 7449747471) (lf 7449747471)) (node (lf 69826438291503) (lf 127552476479496) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269907) (lf 1144021518340046878) (lf 1269907) (lf 1269907)) (node (lf 101717107974313) (lf 123155503644696) (lf 101717107974313) (lf 101717107974313)) (node (lf 65426780905495) (lf 9371909871923351961676) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007225) (lf 101164599672846) (lf 2007225) (lf 2007225))))) (node (node (node (node (lf 1597573) (lf 140204243271902) (lf 108861583835156) (lf 1597573)) (node (lf 303139) (lf 810742494416699427) (lf 303139) (lf 303139)) (node (lf 516157) (lf 6715398556030482104350) (lf 516157) (lf 516157)) (node (lf 15101255881) (lf 698134917183275016) (lf 15101255881) (lf 15101255881))) (node (node (lf 92918464454791) (lf 3260711) (lf 108862791794726) (lf 92918464454791)) (node (lf 6789194545579406164104) (lf 1008913531800387648) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115624272048) (lf 918834390816620598) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843297) (lf 828747553654112278) (lf 1843297) (lf 1843297))) (node (node (lf 783713206245908618) (lf 3424599) (lf 7674737344151785357360) (lf 783713206245908618)) (node (lf 131403519221903) (lf 1144006673993547792) (lf 131403519221903) (lf 131403519221903)) (node (lf 15638012041) (lf 139649520484396) (lf 15638012041) (lf 15638012041)) (node (lf 7986798631) (lf 1107993270875504708) (lf 7986798631) (lf 7986798631))) (node (node (lf 47830433718279) (lf 954870333050617872) (lf 47830433718279) (lf 47830433718279)) (node (lf 6936804533563976614036) (lf 7822194189957278826520) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535388905489) (lf 8265006136212335362102) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007157) (lf 8560181037701221892104) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 7674728321559367811092) (lf 1409392645)) (node (lf 125905692598437) (lf 11543273516) (lf 125905692598437) (lf 125905692598437)) (node (lf 1400987) (lf 7822239229252087496734) (lf 1400987) (lf 1400987)) (node (lf 761931) (lf 666609718919331852) (lf 761931) (lf 761931))) (node (node (lf 7379454317793767399558) (lf 3375413) (lf 108863999754296) (lf 7379454317793767399558)) (node (lf 26941055131661) (lf 1144026466477916236) (lf 26941055131661) (lf 26941055131661)) (node (lf 117111747322053) (lf 963886879764824148) (lf 117111747322053) (lf 117111747322053)) (node (lf 942115) (lf 13959913552) (lf 942115) (lf 942115))) (node (node (lf 79724190736521) (lf 3539297) (lf 7674737355146901635140) (lf 79724190736521)) (node (lf 1369129474381430800) (lf 6715425569931664982032) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 100344827939109294114947140) (lf 8265006131814288850990) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1621353597059760200) (lf 1071984265065775208) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118208171532435) (lf 878307490654584856) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633159703) (lf 7896017195049270280216) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916691) (lf 123157516910646) (lf 14295916691) (lf 14295916691)) (node (lf 16443547829) (lf 101164465455116) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 7231862348606289805445) (lf 3408145) (lf 108861718052886) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 11677491246) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592311) (lf 9371900839435329765406) (lf 4362592311) (lf 4362592311)) (node (lf 1663131) (lf 698139315632504846) (lf 1663131) (lf 1663131))) (node (node (lf 5167751181) (lf 3408193) (lf 129755660517446) (lf 5167751181)) (node (lf 130303739125901) (lf 15033983072) (lf 130303739125901) (lf 130303739125901)) (node (lf 1035945575395639430) (lf 9371729710346070769708) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1597603) (lf 1071946881670430756) (lf 1597603) (lf 1597603))) (node (node (lf 1543675923) (lf 3195253) (lf 9076870055333542608976) (lf 1543675923)) (node (lf 864788446778294416) (lf 109960827043856) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 130306960629957) (lf 7822239241346715402292) (lf 130306960629957) (lf 130306960629957)) (node (lf 59930162339885) (lf 9002677715489687502856) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1261038683667218452) (lf 810734798842003486) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9076626847213796245654) (lf 109961363914776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804037) (lf 123158187999296) (lf 14832804037) (lf 14832804037)) (node (lf 140204310421719) (lf 8707691942095406694412) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11208351879) (lf 3522845) (lf 9002947939163911618582) (lf 11208351879)) (node (lf 101716705222823) (lf 1144013272338382900) (lf 101716705222823) (lf 101716705222823)) (node (lf 17114325175) (lf 864786797241565230) (lf 17114325175) (lf 17114325175)) (node (lf 6510338135) (lf 698140415546802196) (lf 6510338135) (lf 6510338135))) (node (node (lf 3154255887) (lf 3375433) (lf 15838740588) (lf 3154255887)) (node (lf 26941189316623) (lf 9371630615761105649680) (lf 26941189316623) (lf 26941189316623)) (node (lf 110514274869385) (lf 7896071249239915102252) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 1044931880975925296) (lf 15638241445) (lf 15638241445))) (node (node (lf 5704687637) (lf 3539327) (lf 5704687637) (lf 5704687637)) (node (lf 64324987412517) (lf 8264852997332330070040) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449862215) (lf 7896125296833490157620) (lf 7449862215) (lf 7449862215)) (node (lf 139654017663206) (lf 9127854088) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 156136825651220) (lf 107214464679988) (lf 156136825651220) (lf 156136825651220)) (node (lf 106115288719513) (lf 783718704742776862) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038389123694614) (lf 9371909876321398472788) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007731) (lf 127552879132686) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1597575) (lf 1148553160883421374) (lf 135249863294996) (lf 1597575)) (node (lf 1351843) (lf 819749701120606252) (lf 1351843) (lf 1351843)) (node (lf 1007679) (lf 8264925058224903012382) (lf 1007679) (lf 1007679)) (node (lf 1761433) (lf 10402988040) (lf 1761433) (lf 1761433))) (node (node (lf 84122371432581) (lf 3391789) (lf 11141120038) (lf 84122371432581)) (node (lf 8560118009301034123400) (lf 1144019866924638272) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 614467) (lf 12215189558) (lf 614467) (lf 614467)) (node (lf 12987084341976450695248) (lf 1044920335768289302) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 9346855575561) (lf 3359067) (lf 8781587024572645507120) (lf 9346855575561)) (node (lf 7010555477762724118670) (lf 7527046280379342618640) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 614411) (lf 8264952088618760306734) (lf 614411) (lf 614411)) (node (lf 15638257863) (lf 1062958374113345606) (lf 15638257863) (lf 15638257863))) (node (node (lf 47832446984211) (lf 9664225296) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857884217955877012) (lf 6641611576436974796824) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556881) (lf 109963377180726) (lf 123709085556881) (lf 123709085556881)) (node (lf 13724904574675183108148) (lf 936823497874341896) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630683653) (lf 3178761) (lf 882786899415564308) (lf 4630683653)) (node (lf 99517413499013) (lf 819750800632234030) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575917) (lf 9371765731446508404766) (lf 4362575917) (lf 4362575917)) (node (lf 1007711) (lf 747682759690207244) (lf 1007711) (lf 1007711))) (node (node (lf 9597722763) (lf 3424567) (lf 130854232637496) (lf 9597722763)) (node (lf 26941055082509) (lf 14228414548) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412634141899923931268) (lf 1008923975550238806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 15973179502) (lf 1990885) (lf 1990885))) (node (node (lf 114908697059465) (lf 3228009) (lf 891820486949388356) (lf 114908697059465)) (node (lf 97318524526737) (lf 98965710602256) (lf 97318524526737) (lf 97318524526737)) (node (lf 100344827939109294114897932) (lf 7822338317239982850094) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638241449) (lf 1099008061853302892) (lf 15638241449) (lf 15638241449))) (node (node (lf 6715326495144419672198) (lf 954852741401444376) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957927) (lf 7527091320773662916632) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 7822338327135587500096) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 127552744914956) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2617319431) (lf 3227925) (lf 134150485868566) (lf 2617319431)) (node (lf 127004935774343) (lf 878301994975412276) (lf 127004935774343) (lf 127004935774343)) (node (lf 4228309039) (lf 123155906297886) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 738675560569667598) (lf 6510321741) (lf 6510321741))) (node (node (lf 95117487743109) (lf 3522881) (lf 13288603718) (lf 95117487743109)) (node (lf 130304007577741) (lf 17046683715) (lf 130304007577741) (lf 130304007577741)) (node (lf 40136939708425) (lf 7527082324569524437036) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 882796796832153638) (lf 7852597349) (lf 7852597349))) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 92487031301390908245950482) (lf 116557896908816) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8117504253868195217548) (lf 7379562419573154644020) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726061) (lf 7674521149379438624776) (lf 15906726061) (lf 15906726061))) (node (node (lf 10268893321) (lf 954870333990141982) (lf 10268893321) (lf 10268893321)) (node (lf 35737953558581) (lf 112160387203096) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443416725) (lf 116561655005256) (lf 16443416725) (lf 16443416725)) (node (lf 9372058511608756486326) (lf 8707800028486463782924) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13356032135) (lf 3473695) (lf 96768029491236) (lf 13356032135)) (node (lf 128105521160359) (lf 954863187500105782) (lf 128105521160359) (lf 128105521160359)) (node (lf 1581121) (lf 1008901985317683246) (lf 1581121) (lf 1581121)) (node (lf 778327) (lf 747682760227078164) (lf 778327) (lf 778327))) (node (node (lf 3154370575) (lf 3457357) (lf 16375611508) (lf 3154370575)) (node (lf 61026049810471) (lf 7084261372214724771856) (lf 61026049810471) (lf 61026049810471)) (node (lf 15638012103) (lf 7527172396562072010796) (lf 15638012103) (lf 15638012103)) (node (lf 16443547845) (lf 1107982275759226928) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516071190661) (lf 92369916657680) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864341) (lf 810740302104395800) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322848423588385046542) (lf 8265096207105371308084) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1144045712696983726) (lf 7674638242969750470664) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1288063580368977934) (lf 109962437656643) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12416639129) (lf 963862689837924382) (lf 12416639129) (lf 12416639129)) (node (lf 16577650887) (lf 123159664394326) (lf 16577650887) (lf 16577650887)) (node (lf 16376496316) (lf 8781388847497343172622) (lf 16376496316) (lf 16376496316)))))))
set_option maxRecDepth 524288 in
private def p42543 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c36c525f84aa49763be883e8bf705842fd85bca4b709f4393807104d149662e8924ea4af023c443c88712bf259c420493f927e22c64af88b0a4ab1cd412992538efa24ea456c965115923be04788ef12ca20fa928c2a7063d243e4b1890ea49f128c286924d80921302925c00d110a25944125249842e46e41185247925e1a72922c49b0961490e442924192ca23ba91fc64b0cae157a91ec00301b148ee10b822ca4730c7c3bc523789361b8427384b0a46b214444452338f161962918c37b0dc600f411748c387ce22444b288c2a45f1ee4400522d82b2060a915c21108fa11e43bd40ef8d2611f440e40eb81d6004407752298b3204ca8bcc47522f1487e90f869c8fbb1a3c3ee881aa44f11840c98202a44b119407f8204a44711c43e2881aa4431a7c90fc489243b24cc49a88dc842307b4108521b88e21a2c40d8723089a19b440187470315486634592148a7f0a9c19e83248a7714ec31b853ea42f19c43d78804a42b11c440e52138bea484641a887c893319cc401418b9002200c3c486f90db106160c280130315125e10f80470e020e44144824a817312642128496816f02e400780b6a41f014c25e52078042006c3488112905700344158828a3471d3429250998186151407444d780fa135a7f2c7c5103619343ca4b7d8d3e2044435c96b125920ce19e91a2905f258c43544d7894a182c39484d6823311ec40f40878dea12ea042c221078a09fc135400580ba017c030805b023a021c042812b10663f947f99057214a425c02c8313044220bc382872b0e4e43640028265079a0462463c6e30459046608c820b035a207c5be8771171d001602c920b21aa0014000826f04ee420c46390b6905f016490590d504420014000920704d209b485b826f079e420c86e86e30e1220ba7f2c12b023a017402f805b00b2129484c8e8f1fca413c82883130e5a046426b91c70d2211d410852078442483a8f4c4a523d14266252812b025a047402f805b00b2484c90390a71fea426490a872d2422471a90ad2151fd60c5c84d5215862a0c4c7fc5213906604ac0968085010e047402f805b00b200140009207214e3fd484c831304421cb490591c704d243841e2826f0e0e42e484288c78dc620be39b893d128220ac4178887118e08b41f482b308fe0d52908c119037a135a907c277078a09aa906c477103117862ff84d48bab17542f08658a4170884390827b04d148263838738a40b0da421c51ff86c20f4a462d1f11189474e4a788c6906704ac02e805f00b601641d18833240a3f9482790510626471a419c3a3025604b4043805f00c2016c02c80050002434c7f990a5212e0c4c110826d04ca1aec36287050e4e1c8413790d921aa420c37188330e6e474c49e882b110e08b415982c723fe435a903c05909a14816902805f00b204b484c84d1894a1342902c3a3025604b402d8059238e481485383131fe948163968059240713e48f252018946087c02a802aa3ff153c3b551fd89ea47aa8fdc54f0b4947e68fa873690bb259c42e51f79ce219628fad1f1127947ce3818055097d23ae49588eaa3e3259c44351ef87be2dfa268c60109f213428f6c4fb23d71c7c8f251e98c0213e426a51b182b610e2447c051072a061a419c7070dc2001400091b10e6e03544a2822d062320cc44740c983e20322186c311061a10e28f3c4a509a1479625284d2a3c71cb419051d5894a47528e7d1ad1cc520ee441869f107624da43cd1cf10f147863b68324a3bf15fc8eec83710fd476e496869ea2ef1bf43b54905a2ee24128ecc7470eed475e13687270e56207a8eac72d09a5474e86291c721294746110826ca39f25b449651cd854e0c928e5c4a509ad4726252872d09ad471e110872d04d94716473885192be21428e1c44d092946c638391b0920325b448048e982f223a4430c94f10c125264af8948a383259c47251bf8e5a09aa003c00700021b9c3ad84b11292257c47351bd925a244e4b68912a37721bc4974837906e241244fc969113d246e49a891a906b20d448b48c1923624d446051b991d624ac44651b78ce615928dac44b233946ce45d896310e146c600380010dc212c48d7c73711ca259c49e51ad83da07c408951ab8e461dda8d4c2a70641469e36386cd0eed469635d86bd0eed468e225848ea343100c8b3519f8446089421c519d854e0baa8cdcb57066634028ccc5230cb1465e22987691009465603a8112a2f7115c8bd5193906e2164099519191ae21be4b4886ea31f08cc22782e4a31b043c109518b82c2084245cc9691171462625384a90cb1461e4c8898f005546162d785caa30716bc2fa518186c245fe153844f08712c0607f8b00907b20f448985f4a2fb0c2421083bca2f70d6c1de517983da06b410849398dfe130246fc8850efb2594448477b8ef61b143be4117822e006408c48279076237a35cc82712721ae28bbc95112e545d618489731153254445448a392da228a8b9c159005545c60f68212a2df08e414e516d91aa45ae4b68878a2d325d4440c935110125ae4b6896a880310048b3c449091d459635c893b12ca24e28b1c48922c325ac4b688d4907320e443a515f81a207e442bc13310de25a442b448d8cf21a7a245c48d082e122a8aec661088207da8adc67d08b6080a351c5210ab91a8635186330d4145663a884370cb1) (q (ReplayFast.packedGroup 6 0x25a447d48cd92da233245ec96d11790d7e4a7835e923f253c4b0484f92ce213a412c96510491e1e4a987868c8724a432149099246190a467c9250c85233648f86429197249c32148b59242190a2d9c9090b65108e467842290972334211482d9196108a1afc8b506bd02f642580bc801b20b40064825904a0032418c83100194da639284cea54f07a495352df80d64b7a1d0c4a5074109b6110826ca533087c94c525b8442496a116c6e9045917ee25485faa53f1a2c94f51a3894e468a912c6872449483e251920e906711b441944d180fa1342043c4a3010d47a603e91e882c707bc0b142b184460ac2134c22104d1099e11082668a4b129c292424d843e0932125c21f0495091e10f82468493087c12442658442099225ec4a30979130e25184c289ab129426a436d844a0db22dec4a90b79091610f8244841f07b4107421583da0852106c1ed041912fe25184be8977128c25d460b8e52182a042c07b01090b4e11182d2a41701dc90547dd88ee1f728e3c07f238d47ce25191f2a32f19cc8cb53678aa212fa9b2c433085e0f4a9b1c1a700550bbe13c813d016509563868219268a0952174c2e908520bba9b0c72d0a0247929abc4f723c92576147813d015d20a6321842326ae249a3e1c13d25a91ade49e893b12ce2594414895d001a1adc3e1535f83024d7601080e4a6b701cc9acc72523c94bb637d92eca30311cc8c0487590ea108c9abc935119d4d561b78186a6a724bc34d43c780e209f41e3489b91a6226a9a8c5230ac50efe1df8438896300ec06a84b0a4ab086417c9254a69f012428683d8a69b07149a5c021022904663478118a69311fc1f553478e461d1c36c4b7d8cf62df29a2d2530e6d4d0e008811484d708841358269077e0c321e3c221078d4a9639492a4921b25a4486534186de05e299fc277237d4cf68c88484a39301f48e4533ba46619640b085bca673057432c44b3893612ca99bc21904a94bf610c870d25f90b4e3a582d2a66b047c047528380f608841e79282a37f08848df52c384324b0a48bc643122e258c49151bf878a46fa999c70d25b54cc6370932f8e0e1cd2996c12b011d4cae36f929c878f1cac1e3528f90924a3c39a5329a51e212298bc1e3262d4c9e92e808aa56301f4958460b894a01f430584d4912f019c44b44d38e3e129403984d287d3120c1f453258e361d0a991c2930e85251e4b38946a643012437a924f0c5202d242ac96510a94c7e16186e70a6a4bea98ec89106694c6e010811aa633079498bc04501694b7637a92dca62b1a2c3545313858614d406c52dd8bba4b72464c96d1192108a96dc21925b5211e24e8849108e234c49588f5113213240cc92dea6231bc404a530f8d9a1de2986c5c519154c2e1d592dea613079402280b0a60f1d040585305894a1c7c28184d2a60708848df53018faa0f5a260c4a3098122b635e8778912322b4448486392ca218a97fc6af0d564bf61d58254a5db128c02792ec8e2f086438b52fb8e8a1d6a97cc15703494ac638f84a509fe4ac2905c31324154bde36486cb00554bd61e08438a5e70bc408a52f1893a0edc38a92df25974b2c47952ef8042004c07252ed8ab612fa2f0c5590a921962187c4a50e3a13fc2f042d3861e0b4c06282b0a5d71f1436c52e989ea1d0a938c22104d51c5e38b9270812b1d1c3b540938126000404a43c7878e09aa973c49b006a12ca972c7470ef14b8e159876aa5bb128c96e495f90de21ea472c95f11c94b8638f84a509fe134a96ec05325b94b7e10c871904a902163908084a5bb142c260525f843207441d5925f01254b6e17b8252a5b30bc408d52d7809648b296ac1e9051e02da969c93b0e694b4623e8693042125164a2889aa5530eac1bf88c325514b3e007801f0dfe176c26052cd8bba060a965c92b11314b26327855ca58f0b7c2ad80e8a58b490449d52c385f2094a926c4a509ee4932960c07f23a94afe3c486ff0db14af637f85db249d24e62518938a5770edc954494591a625143994fcd806600bc7e647158e2a17bc26452b9a53a01844a192b781224ad6495884687b3077c03780b487af0f5c21683d8a567010c09b9286a463085c91852a984324aa2958c60109a94abe009800f037d4ab600781c0a5570864129925d01214aa6386806704a9133e25284ce912f08640ab81cf075609540d2889710cb253c43252a7852a145c05b43a180f2134a1cec3a1084e0e728dfc07f237d4a962ff84cea54719140e3c4771035070e0e3801b038548363e7920c9ee743fc847838120413d8e7a48f7307023d8a950c45b0cfa487a94fc425103922864a888a0a53b1c2c39b529b854a0c2294cc70304994a5e05f80e4842710ac212868d042509b623a847904d94a5623983d0a5271b54015529182b20702947c8d312894a362c68df0845b085c01c82c704594a2e05f8114a51302fc0885287817e03a28c5c1ed23161962942c22125071cac136453f88da14fa940c347081e02e293fc347092925de4bb88d188462384468527d877a25c445fc963117d49ee207848ea4f302fc073527783e2039a2dac5b50f29255e4b38956a4eb02fc089527384460aa40155271875a0952937c46d091d49b618a8778a4d7127403584c8a4d31bb4118879f8f3e222c4adc94f12b5499e1b08438a4cb10ac21b82e4a4c7014c0c152618442) (ReplayFast.packedGroup 6 0x250c94e5491890602e4651548f8d16206aa46c07926b1522e38d86f70e85312e2e28c4aa9134ad44a19408919f470402f8219006a1b8441584b3248a147c3318583106e233a955c0772555521e95a8943290b1c3439b489d8dc600cc386805b108220fc8f8877d118e08bc49a9377266e0d6c22182fd0602232444e82cca61f1b1c9874559809e156425f518d809a09220d1c83f10c61df4420821927f60eac0ab86b104a246340d1548389da1ce2a40c37b045151163819444a8ff1bb41c0808b110e08baa13c051284d4d563779354a8fb1a448b8547b82a603aaa3cc78d06d90fae24183eaa8ef012c0c454758e0601549ee547380f60f14938547180a21c041ca824aa8df162c5f7546d922a17c2a35c04f09794e6e279939aa8d300d4a33c08f28cb4ad44a19374a8c71b8c94e54618dc65002a2fc70300aa130aa2ed39f0125516e047939fa56a4e7aa2cc70b09ca00cca2bc6e3288151563a782b0a8a700d404854518cb2513e0ae85bca89b1b8c38391f928014cbe371932ea8974a3c99ac02f00b64cd28dfc271237d512630084f32435511e14183910495511602a84c0a88700bc383812d28834a3c047543f8bfa17e432c486190c208ba8e4c601239150f62788950a8771b84a1754398bba483aa1bc7030a0a2542a1ac6ef248a48ec29382b3250d50ce37a850712a150c602a93dea70f014c9c34951809e2542a17c4b3248a198c2d7942d8a7a50ae47f88cea8530afc19a53df84ea4f7a961c7132585509e14586f7284b0e3c125542380fe47f2a10c713126550761be941ca83f1bbc92254138e3e504aa0bc713005e047ca0b541d8dda08ba9bec6ef26f91d462908750918b0d841ea43e7918a0f9a430c86102f1506e3898252992b0f5c1d58c94a8331c4c02f8127282f0c0ca0ac08f24ba094aa09c4fb074150460a08114861b1c7c3a1426b848a09ac35d824b04920e24168830d08720f0c132424585b20e34122540f8e5a09a2a06c2d10871502e03880b4a813138439a54078a6232aaa02d1af2489500e0368137017e4f0295fc06d026e4afaa00c039057e48ea9ffc03f06f608ba9fec517008e0a341ec53fb80ce0eac99b53f98c024e129fbc90f12114fd6380824aa7e74f2c49e53f186c211cc1ea493f866a24fc39c53ef81c615829f6c2f718f14fae146804700e24f7a9f4c6f704914f9e3969356a7cb23b4188822ea7c71c349e253e1a3f2231a9efc7210dee4f7693882690496460412453db8e06092a0c7c18f10494f663818248a7af0b6c12453d5808e09129e9d23127a31b8c8fc53cfa3e224f439953cd80e209e405753cba3e208ba9e4c0732609222e29385a490c3218444553c78092143c05953c580821b8c39a893d238247c4922923b0a4e0acc95953c3862e04529d4c6e30e6d4d5602084b3045e16fc9aa45678e1a4ea22b0c5610c92159a0bec77d27824b7c010817ca7831c64035877d25e6094a9dfc31d0e4e4742955c31d25554ef623a83d4a77724f48e0858d246d068e0ab81cf03454db63d186d89fd34db47f442d787ee123a060c2d70e9603029dcc8a11095250634e88b5125d247e48f8940a76f0abc36c53b58bc6130a060c0c105614ece38d92e4a38b1b9c05d803b058603648e29244a76314bc91b538d85e20acc1a9536da71a4db29d7c66d0ff94eb6437915c87830f040e252fd80ce4bf29d5c3fd03854ea692993328e771cec99953a788fa4e963499170a71b14049c6455d8cd615729d1c93b25394e863a38928a73f250c39c473b8efa1cea0bec3a30389058e0be8162a6df1b7c39b4d9d80764dba625c6eb096530ce6198c4b03263672619c199032a30ca9cec19909914e6e2ee84c0a7331b844b15397850202d29cac42507b54e4e02486f5097d4e4632786a8a6db4db4842538f84f201c495c538d9fd242149c2936c8e7724ec39cc73b0d561ce29c5c68d041d4e260ab8037017620aa9c3c5e312714e1603991e6a70701cc8eb53818d2608529bfced10cb14df62989244a6f71bc43a15253a4a64dd29bcd3750dc200fc49e91c109654cce0329332a6ef1c3412953758dc21cd29b9c72509a94b2e96592dea6e30adc1b9882ca6df14c491b536d8ada420a9b5c6fb097d4d9e39f87e70fd61e5436c533b88e60f4a990c47526171a348b852ff8a6200ec37091af246d4bc603792bf83be02c27ffc56d0ad63ffa95cc31525571c9c13452698dc24a7292ac6dd0e65486e39684d4a3af1c7c26a518d81f220aa8bdc6610d39457e8c4933a84d709dc135496d80be4aaa4b4c4e52571259e10b926892cb111c8af49638e1a49524b0c6dd0e6912c624d84b092bb142c99049538442475a4a8c4a326cd0bbe03b82ee929f01b44ae493580b64cca499c05f25b524ae03392fe9253128c95f492780d64bc238ac49d0e292496035930a918f085c4634923a4364862115c217045508c610b82308453085c114422f842e08ba257c49b095d12d624d84b492430f7c8bd425184320942264c49d0991094e10c825291c311e48c648138fea204a407c7f5101d20363fa880c90231fd4408488391c2220a43bc8e110ed216e470885a919724d446548d3926a24ca418c8d310612126469884891e724ac47948539256214a05ec951017923fe4a888fe90b3254442c48bb92c622ea45ac969116920b64b4882c91f7))) (q (ReplayFast.packedGroup 6 0x46ec34f557781ea164c10288790d4155d642d8936aae70814ab8c8790d3955be22380d103f1311e33d867d188d3e6e8a08f9b09be4522ab6c4db09d23e128b2d1650e6955ae3a48524aac310fc1969560a9d710a4212825929d555a6380824caacf096414b55658c8214a42e4556388f60c9e3e6868f10350c8e193842f0645558615282ccaabf16bc466555d84ae0f5aaadc6632859556612b9557a6ca0c82aaac6191bc1554e345955188f62072aa7c66d2629553607f954b8ee20c22aa4c66d100545d63b891751025551e2368352aa8b104424954e7889a19b4a738800aa87113440155338d1211a43df95328c17182c90d83d2aa8311a43448810aa7f11c4249553d88da0d14247553b8dfa09228d0c46d234154e63c785bcaa6f0ad41c154a18f225282a9ac449092554ce0d0881322d2081aa98c0cb059d478607891e0aa5f5494184552d880a124aa95c07b04c9530e20794c2aa531bf412355278f9e206aa92c8811155548e2249228aa43095c190551f848e1c0437e8804aa3b0d0424a51a1868a4682a8dc51d0a7954661309294aa2f117440742d788d60b5aa8ac59f2969544e2c58698aa2352e42fa550f87ea123aa86c5a302a953d633684530d1611dc401881b103a1d7ca7a550b8a3a233206dc0df01b5542695583d681b7036c015550786c20e6aa82c64f0ac5540e2af95018df61302a7fc45329fb19b440054fb81c60552a7cc51d0a6d53de45f887ca9eb1c8c0c554f192d62042a75c109063d53a643b8910a2771a1c89d54e788e21a2c24987e51035538e1198398a9bf112c19e94dea9c314742c154db80ee00aaa67c411017153264698698a9770a24a5d51dd81c60baa89dc0ff040d25de8ee8582924711ac1fc848e920f1fd43df835b12ed23f623583f909251ca622694e08b9f11e4a6445c38e52133a1c3c59f0b42161c9c1892308960d2ca76866d070e367c6d38dbb0a3a200c3fa86850cce5384a7484950ea634b461e845501fe1dc42c18903120e20dc47d88b5110625cc29b8207102612b42f58dad0c1e36ca1c3c59f1246112c336838729ca199c3328de8870f248c225834b0b3e16842c3838729c253a424a84550b8637a46ef8d4918aa147407f94f10c3237d22e1c9230896539a1c3c92308960d2c24a85bf0cda248c225834b29da167c2d0858708aa11b423783871be6378c6318d510a3a200440180ff0f2e1d4ca788e030c3644ea24bc6850a3a24121c3c46f08da248c225866d0b3e16842c38497070e314c62688030a3a12b43a9853711f2244ca6d861918b5125e22594e31002200c3cb87530ee2350c28e84ad0a6e23e447e8913121e536c6a6861b0b9e05bc5d543878d12248c1a580b9089653b4236846f085e19b49c1859f0b42161c1c380cb0276125c2e180ff299d170e28e8583120623ec40187530a79125e3bd8d4301fe3fe21c3c68905ca0bac3a98497070e14742e143878fea160c48183870b871864a75449781e2052c24b8800870f089c1ee88b911f622d429b84ad0b86170440083911ae20d6c1c354f38ee22042a78c6870342131c8ef8206a9df05b40fb4905902224142c154ed88e21252a75cdf31b4e37746a18ded18a611843428771098e1efc07f8813120a1612a74c46f092a050498549238d4e248aa63c4050171248e4918449227b1ec4400513b9bc637cc6fe8bf30a3a198c256853711fa243c0b785ce9197232c4ba4923a706167c2d0866d089a200440186f90ed61b3c36886c50e8e248ca6394e1227a367c6dd8d2d0ee21ebc6d684bb095a18642678db3098e44ea89ec5a10b3e4e0c336844d1002200c37c876b0d9e1b4449194c70ea6161c89e8de30a3a1ebc3cb8dfd0cc612b430c85371c0623f42d7890f0b8d44f6226866d1002200c37c859f0ed61b3c368892327061b3436294e90c321f7c2d084cf09765384a6387470fde02e41a68cc10f7e43e4a718771098e3524256913ca9d31134a73c66d29cb1ebc400497792ee204aa71c7711a7953861a294df88da1252a65c5d30cb1531e3cb8da71bba35ec6838df306b6532ca6388b7122618846f494db29bb18646f654db8d0a131c3df85af0be153663108de8a9af1efc40754d58c423602a69c62117c953461bb88c8a99f103c64054cd8886198c06b817703f5532e1ee80b9069a32d2a64c10b2615531e223838502da2f7c65a94c5881a530e1a680b8a983042c19254bfa34a4c92a5ec8ff10e552ee02380b4a973246c4ba54b78e02091aa5ac5250cb121a64378868a967014c9b5516788d60fb48b354b1831a52be3dd83d4a95b095c18f54ab8dee091aa54c44d24514e0e23583f9089a124a974c07d23cd48a623583f709252ba606a80f3065e0814914885910fd2b8e377940090972ba407f8ae28a3f140c9c143e78dea4ba21dad41d06fa0f9a1d8c05b024a022a15ec1d327fe221c04940bd842e1274420883f23e21df4920923b25be132415e82b5076a0ec40cf884b1056147c05e517380ea45caa53c1310125529638c8252a94750040959256a943056c1b6549f80ee4efa447c5df111d4c6e03a931b039152763718033108220fc8f8877d118e08bc9bb8443054a525aa4dc0330256495ca3040058122001404954978e1a017c9bb9497266d52664528308a92f0d6c22f88a9861222a442554958e1a4ea2a49c08f256a) (q (ReplayFast.packedGroup 6 0x471c71a8e391c5b179c1d1805d039a4be2712c42b086e0bac0f881ed2b86319250aca151c7533360f881ed1d1528563258657072201242b2842b086e0bac4c38ebf0e8a56a40f881ed142a1ba41168889129222c498f875b1e5629347458e66949b0bec0908334942b01240f881ed1d9e14d46668c6d05f602840888e5e930f261c75f49d38e4209a24c3c64b0cae07c40f792010aca0e440288047005a10ac21b82eb13a628547238e171c6a1b9c4c38e3f04d21c14390959f1c9928561618c7293a7014402381f103de4804016823913a60b0c50a8e271d0604ac5268edf05f21c4c02f83351122094a526c1f103de480413882751e023c3c0e98707149a25849948004949b10c421a84d909ca13b47848f0d238e486c39691e90bfe0f5250ac2c30a6a1b9c98f8ccd19be253417c88eb248a12d40bb8e7f1c3609d42758e8893a7014402381f103de48040168e471c2e38d437389871c7e09d472687072b3d261e0f881ed05f21c4c02f825311324ad408d8e330af60ec42b78e49039a392c2688e38872310ac21b82eb03de10c40f88391130e087c11392012b5e389401595b913a60b0cad68e511c7e0c8417c8a5893a7129432586570aca10dc2188e4f1e7a3c4478f89d306423b9c17c80d71499274e388803b04e609d47168f350256137c0309466930f0e44215843705d607bc21881f1142a56ecad4898706420884adb4987ab5207bc0f881ed2b5657144e98f3d1daa0be417d80391dce39bc1108111005604744c349d3ab5607c40f6811b03de07c4ad982210056128c4e955c5ab5607c40f68e512b870bec08d8e32ab53570cad48e4eab7728541c8842b086e0bac32b81ef0862192c0f88565094600ac11083211df256ccad595c32b76393aae1c2bf05863b52ad9d5b305f60bdc77455b38cae194432586551cc20be48fb4ef983e207b408d4a15872210ac21b82eb0cae07bc218864b03e207b477c8e411df63b2cad982c70aca128c015822106423b74ad583030236398a1c8c42b086e0bac32b81ef0c9607c40f683911df239047128ecb058e56cc2b284a30056088436589d11dba27c450a822d1de6221438c806b0efa094c178811b01fe398aad9cecb058e07bc0f88f3f0a6614d477a8ef1094600ac11086c3097e1424283829b13e138967208ef9085610dc175865703de192c0f8821f240256bc01585651de2129429a86e700763bcc51580d11326570c5509245015a23b471288492b65570e26e84df1dee0a3471255c19dbe0bdc73355bb9c7e38cc71e82f7058256aaad7c1ef03e256ea1c8c391085610dc17595af0cae07bc32581f12b720b041618e3d043e480401585652b823cac55a55c18586129472481f103de0b0471e92011c8e38fcae0806b0e32384470b803509be56faae0c6cf0d9248e621b8431247156fe0f881ed023646b4178811d282956f692e808eab77092410f86c1005556e6215843705d607bc0f88a352b6f28e401555b188b6121a79fc1ef03e228a4515802a9e573cac299852f1c8d3cae72585351e19274e0f68a2b13a603fc73385351c65384609f91ac872307bc0f88e4f072200ac10f8ed5057e10ac21b82eb146928568f284f709ea0a6a1c8c42b086e0bacad78ee71c9e1db40f881ed094612947888f1f00761c6403583911daa0afc377923b142a22121c8cee7094a3c7c035871909463c4401d86c103e207b4124824d07223cd41468e2d0256137c047883f142b1df496d825325b239ba1c8cee7094a3c7c035871909463c4401d8e11086e10c426e86e107223cac47588f3096649146ce84c90cc614b42d7867f116a240c2c180f105ee0c7c06b8a149e5701ac38c81f103da22644a1933304a6502473782f11e563a2e09f81108723128c78884a51e3e13743988ee700d600ec716829f02560e3c1c8808f1d163cfc42091c1189556be32b81ef0c9607c4110802b0946129436085652b62393c7888f1f007656bc76a824904e609d47168f35025613acadac0610e16519aad7c4a31e2200ec15f8a2b01a6261e4c38f3509463c4437782bf0076129478f89f3050238b426f95ae930f261c2528f1f09463c4426e88c7144e27cc44680ad256a38b4ad9c061011d56c6ad682c1147156be03094a2ab5b1b0425284a32b5a0b0c51c55ad83de391c7248e3d0dce0924138827304ea391470b8e4d006a13ac030870b0e6a24f44a191c1256a12cc04885bf0396074c0c18e34ab5707bc0f88a15142200aaad4c2c11c79569e0f881ef2402391c38382212b3e00ac25286c11c92092426e857b04e61cd47198e17128600d403092b5011e569608e91acab3f07c40f792011c8e00b402380511c2e38d427593790e6a17144a18e53256a1c04ad181d31c8a09c4acf55a383e207b404983b1023a044c71955a1832a0802917c67108a248baa3ac72d00fe51d2acfc391048d567606b81f8a97b162c32f80d703f252f48b248d9917e2362acdc74d0cb156661118221063d565e33094eeab2b06dc0dd802aab2719ec3fa8661116955a61ca9568a2cb197ca8d47ab8f561edc36c47578eae1d548b2559188ea1a440de8210ab1f19dc33d8dd4ab1b1984ab7558b88ea06b410641af8d2206bc10755898afe561e41b8918ab0b1a440d78210ab0711d40dc820cab031984ab7957fa3761a72abec5930cf255ee330956f2af3) (ReplayFast.packedGroup 6 0x59c0e595a71d393d0699893750e0a1c24ae38f40abbf07bc0f8821f240200ac0288e871b3a3a0aaeec1ef03e23a4474e92011b3a3a62aedc02f000a4cd404781cb00be0174ad38e93142a3962aecc02f057e5184a4d8889111a016c02e88b1256a0cd400282f10396569c77c8e58ab47568c04781cb00ba575aaead469094a07bc0f8821f0dfa48040158e47005a014471a95d52b46059c0e595d7ab4e38e2aeac841256a47044a18c4b26624dd47298e510e121c343a38e551c7e1e24930546983de07c472495d10e16018490094691c8d574e098812b1c95574671e8e4928b30184a2c55cf805e4dd44a192b52b9b023c0308eb4969746b427c8eab086e10ac2188435064a572c5878b2b2b661cb48e8921b23d217fc1ea827107ea0b945a5832d1639572e092812b1c6557260358962ab8f17fc8e555c58a9e0252ae1ce551db6526ca26805f00b63d047768a151ce956eeadd87270e463bb2addcf410e563ba2adcc061099156de0f7805103050e561ca8188ab5b1d1c93055ab8df6512aad4c6c50ed5569e0f781ed0c020702ad2c6e10dc63bc402a8ecaab3f08fc172529383de07c43699292a9271bec282944b8a9e12fa989c55f0ed54bde0f781f125ed480e9018ef2a5f33bcc2b58ef4a4073bd42b68e62a38b10ac32587eb10014566443808a9dab3b541164f1f8fd60e6a001c0031d552c7e0978531163d0e4658e80d319fd000e0018ebc82cf01740e6808a800f02ec09080d8800710ac21b82eb0722000c0b38e1f000e0124759864b0cae01242b282c31e3d3cd675a84dd1d753cae0508b1f025e3ada003c02d1c2e012402380451c8e56a471e8f2b1c9a1fac71a8e3d1c8e10ac32584350caa394c1cf85e5000d3cae37388c7111a47c4475893d2762392c28993591c923c4626e929c9d17136439c4e6f8e4a480a0b3ce3b00060e44016842b086e0bac0958e6f1d163c4403081670ede39b477c82f1063a3b9438c82532b7e224c26f91f11e1e08b402a8ed28edf018436e84e52925059e030849d025600b405d8f2b0ede3c3c02a80531da63a2410b822d110a223441292b502ce022a3b7c12b09be1dba795c6dd09ca1c2ca254f11805a3c4409582c31e3a3cac4208893115e0cd41788f3500a63a1477c8e6926660ec477081cd03a61c9c8e88e9b1e7b0f147814f358cae192c2b28f1f1e113cae36e865703de1944325865503e247048f8822d26fe4804784853509d64912788c2c30cae192c0f881ed0e4a479426c84f10aca3c44795811b063a3c7c783cf0f1e0e3b7a795c2c31cce3c7e29a8d069e2304ac3b78f0f1d9b4e7c99a4e8b9cde04ac1618083072200b4215843705d6195c32585631d9a14cc7958f2900aa421410b9461110a222444688b1256a0cd41788ef9029e39ac02d8e8b07613b3632b864b0ac604ac1618083085610dc1758ecc9e0f017c38695be9dcf1364276948d1e393b5644692b500093b360aa8b1e9d1700b458f89850a663cac0678053104a059c7434e6f8fd6192c21588049c9f1fc414b4e25a48a23940474a1583e207b43c0c31d02351dbe29a91c4861f25344759244800f17141c08ce0800710dc218830f064a0bc41c8842b05d607c40f68003000e00b43b787811c2e01240238e472b5238f43738335247622ce8f888ae8f030b0c19a88af128e47c498f822d0f0201540248e208f03389c0238ece8edf195c3258e511c5e0b0c02485651e2614d463680a1163d000e21b8431061e0c8419282f1072200b400195a90ede1ba491d888911620cd421b84312b4a0c92001c43708620c3c1908325072210ac175865703de192c0f881ed240215940018007823a044a001c05103e207bc90082f1005a07b400180070f0228541618335115e22cc4a392b5263e022c74181cb039a074c74c8f0114370f149574a159c8e137c50d478183e207bc900808f1082210c8e088b1066a0b0c7238e350dce312c72995a70fd63932003c2f11ca23c4c161853518da09d479b84eb127d000e0f881ef2402000c3c08a150126210442191c1109e22c40038e5126263c4a003c05d00c2001c19a82c31c8e3924373872d248a47a47954a1580ba01840f881ef240207b40e58a15000e07040df8e25078a3a140e98f029c4b017430080078e8a38e474c82c30a6a001a50ac05d00c23a347908ea103a646fc783478180c2136450d8a150f023c8250dc4d90f02392250ac2c3066a22bc4a3931f1e121e0639683a08edf00b432b86510c961954ad48e3d1dae04ac3b78335115e22cc4a392b5263e3b3c0298e7d130e001404584d900c21e024c3c1ef03da072c0e981cd1d9a3a441e281be861f261c1878ea68fb319f4ab9478187424dfa3b7c7050e5a1c847688ed300c21b742729440861f0c3c4c38ebf2b5208b444488b1149a07c40f6811b1cb50c3e50a842b086e0bac1c889871d7e56a432586510cae19548ac802d1c7a385c374923b110a1df4712830f1c7e1c3e02f92c2861f1d1471e86e9005a48ec8f8893d110a218c10b8015002e10ac21a8e4f1c9a1c8413f91d11c8a1dbc723849b061e1ae43c086d90de6394c1cc837d19c90c3e38787111caa0c3c724476f9c8a38f410b8015002e10ac21a80530dea38d41cb86d906f61e0450d8cc70d721c3c3b78e550fb2339a727c7070e6a136427584e51c8e392402994492436)))) (q (q (ReplayFast.packedGroup 6 0x195c32591e3238a48d42af8a2509c2136c7874a25825e28945888b1d0142501c7594b1d96aa035c58e4b11814e028c58880d71611289609781ef03e228940155235825e07bc0f88049005648d4512ca251d4e0afc71880ad1305289651282bf1d4d48d6215843509b21384a808ed30bb6177415f8f391d120e7c1c08a18949710dc2188a4aa3c738fc71e91e3238a39328f1c71900d607c40f684e1292a24ec3be92d904a54756215843713260b9400186570c96128c36086cf2625456615f8ece9f9b15b47334a058ada38ca4c9ceb703e207bc90086570c96157c10f8005008e00ac7a08eab1c7607c40f7821f008e00ac9008eb3025e14c426d8993154202b45024f41894a3ad2718c1ef03e227c44f9802a9c5f0b943b54e2ba2b25202714c62f15c9389e724856b1ca1388e2b58f12895f4704415816b095d38863d188009c3b1e8c3ca4e1b811e49749614e19a8523b3a70bc05f264e4b0a68dc14b161500160028cc7a38a3aea0f3c1ef00a20e3c0f3818096971414a344a579dd23b842bd8e6094970c8477c4a47805e00d47234a139d66137c75a4a0f96662d444c2c32d164522be91a80d88db700cc0178e3c89a3549c3bb418f80a255a2002c003086e07bc21581f1000a13440c785ff24020b9478345ff89b24d642ff84eb09ca4efa2ffce2909ba389a0c7c00309a21d1c00284d91d5610dc0f7842b086a19540f8878109461bec90082e5031e385c7108e2b057e00e4a3084e1025e222471488510e4a52349b98e19029e17fc00389830a4e1b6425d87a90f29063e215843703e207bc002878124020b9426884d91d5607b427684e52ba6392c7e690851e36085c15f9461291a4dcc442888d029e39ac30092b5130a2bec05d805b1d3a063c1d844d1800a07bc0f884d10db648043c0c78109d613b478647819c56139c71346db89a2001475581f103da1b6c70b8e2f1c4238ac15f9461025e22244588a4d066a3864178815502211b6e0f781f109d613b427295d31e1a392c7e68f2d210a3c6c25182bf28c2222444688b1256a0cd417c8ee3044251240158e9d00a6059c74344d1800a13647558003086e10ac26882e50f0213ac27286db1c7a391c72480330df6153ca5984bb14a638d42ed95cb1c66394c02d947f03960734aeb46db8d6e3afc52986db1d9e22bc73346db94a610ac21a86fb2926153c02984bb0bb60e7c36d8e7d1cae22be15f94611166293236dc4370862294c192812b005e22bc15f8e5f0176016c17d80d71a36283c0b686da941f035c0b48a47149620aa457c02f115e47c4a308e5f0176016c17d8a0f1426331c0b4882a915f04ac0178841115e059c52683351cb25124ad946b78cae1944325865526fe1adc790478189a23aac70b8e2f1c421ade38386e3279e5182268c00509b207bc0f892010f02385c7178e270e0e13747148a531c3207c40f7821f094a00ac0288e1b01764804713803b0dc2126c95284d123ce47947188e1d0bce1cb403181571c461ccc1db86b68f0307c40f79201043e136475584eb09ca391c78484a500561e04529c437086207c40f6811b23c60e823c0c0511d0604ac0178f13086e10c41928e670176016c17d8a571902294c11c8d2102d205b441586db9082022a002ceab03de07c470f86db24023d04017812b23aa1e040028061011e4ad44a18b4aab8b4cc4ae1c57b1ccd2d2e75f93311d651e068ea8e1f0f0210dc21881f103da13e45a591e50e5a0c8408d814aa5c739c47468ea1126a055c0e68ee9034a0e8c8e84f3d80b601748f48e58800b04ac01781f103de48040f68f211e124cc4370893d1286470495a84b3000a023c2df81cb00be0174adb8ee11d363a140df81d31e7947563c086db23aa387c7558f4125c6000aadac77d12694b8e0f881ef24024efc3708747025600bc37e8e6f2b9e1c1438687791dc20bc418e8e69266a210442191c11162491419a852725c54efe7378f08a3ab387c75586db1e8204ac017806128b523be47795b89e833aac00193bf2ba93c1e37d95c48db71e047558e1f0e62000c7a0802f02561b6c78384f9195e475414d46db8e160184a2c808f256a250c39a93750db61b7c7678ed92b4714142a794698bb612ea7a0ceab1c7a1b8c0198f412ba24efe08e91ad2b953d067558e6f1ca22d2c383811d0e6a4ca4ad147819d56387c00195d30f0251a4aea8e3d0dc600ccad192b512861cd438287092b8e570a3c0ceab1c3e4efc3c086570c9607c40f793bf2402157c00186fd043e387c75595d3094a00ac7a087470ed60acc11a95db108622c47558b15066a053c1788ef89e833aac70f95d31e824efaa26d5a71d314efe7558e1f2ba64efc78395d91d4d4efe01781f103da1c2c030949b210a15ac2b68ed71cbe56fc08d831d1d913c1e39886570ca2192c32a937f2936513402f805b00ba3c847708e691d364aac9df8d6d878a0a82655cf0928b23b3a3c0c02f2ba61cc432b81ef0c9607c40f692010abe14646558f091e1a15ac2b68f131cce1e047834cab805e32acada8f1a9957087c01781ef03e2367429892ff11da2a84655870b109200ac11c800500a235b40b68e84a41303344124f41abb212940f781f1043e480401580511e823c4c7419209005e24f44a191c1256a00140b381cb2b4e57727a0c4a5005e3d0449e894323824ad4aef8d9d000a) (q (ReplayFast.packedGroup 6 0x4b92051c2c30669028629688cc800b000c7558e3b024204ac72d806d1c3d000e05180050a26000c00280a309a2029c215843708020b9411a92f7046e087c94980a10ec21b64252828d13022aaa200c003000a028c26880a71d5607bc21881f11122087c37e804704e60a34126802b094a2804200898115220ccc5134a01894a13440f781f1140226048c34a01886e10c409f8e5b063e260475482f71a7922460018005014613447598eab000a028c0508e3b0a4e00ec75382bf15c622244288007112127d602086ef1c4e2b8a448ce111cb5028600180051122028c26880a701421692448c1ef03e222444bfc6c10d8600aa448c003000a028c26880a7086e07bc21581f112fe00ac3678891051a38ba448c1f103de25fc01586cf000622443b549839dae15ec72f48919c7607c40f7897f0056129497b8003000a028c26880a71d5610dc215843105660b94139898311223c244fa83211e263334ae14983886e10c44c184a51e3a10dc21883211e6e33342bd8e6c9123129421b843114020c8466695b3148a13747708e691e424ccc4488a4c94034bdc4fac4370862260e708831f25c925fe00184370856087c3688e2e89a31bec02485092895029e26880a3000a3aac21b842b014e087c17289f11e8225fc15f8e11044238fc21895991c660bdc4fa497f8d96087c71e80d701a2280c4bf859d23ca260c4fe40a7885610dc0028a01008e0b9426880a701463aac5028e3b1d660afca3088891162144c6358f3526b2294c75f8a4d1cb528160238ea6940307c40f78a0d0055260e26e8ed093033cd475944d19d76029e05180051d56000c21b84310de214543a1871b0e420c8466695b31901028e00280031306028c39380a713023ca414084d0930300144c1822116aa029c7868e4b01463aac0f781f1140a4aac73581211622011c01584a51e3613740f781ed139e260450080ab13462c7c5038611038228240ca8e9c963f16fc0b795b71d0d2c460538e4b1d56260c0518a05255639ac090800504422d5478680030e8e195c325855f086e10ac32a82e51ffe38c46368045162231ac256876b18de1be42f24a05800a260c1108b55014e392c00180a30e8e195c325855f1d5610dc0f7842b03e209f413982e51ffe281401586c10ed528168428f05085610d402280a11d0e0e5c795837b01a62c62053c6570c9600144c1822116aa157c755843703de10ac21a81f11c7604bc502828104fa09cc1728e19094a00ac02280a1014e02941cb8b1d163e139c7a08e8315ce05b458c4b1f9e1e3b4c15f8b1e9c3338647878ed31e3a14c401d82bf0dde48ec26d8e27a372491270cc6570ca2192c32a8a431c32367497f88ed0e160c44a30937e9c333c24767870b19ff4f44a304a4389c2139c7844a058006260c051872709a349c439387470ca210c426840a3800a260c1108b551d5607bc50280a304fa09cc5218cff1c7a39347288e471c8a010437184e7266224f48e091f1096608bc91885bf06de38d4022818899ff3aac002898304422d5450280a304e6290c70c8cff22b2262267fc6571d5600144c1864b04422d542af8a05014610ac21b827305ca290c70c800319fe4c4a70cc22103de07c4252872d0056029c8f24a439c963c347968f29210a2b8c38386e1279d028e75b8005130608840f781f10146011c01584a51485028e7558005130628148ea86570c9608845aa855f000610dc21582e5262600b40228e270e5a503c1789235025e386458f80a323c938667878ecf1c3222cca3052359c9a391c27392349c4f195c325855f19ff389c7118531163e028c67f84db09ce3c72711ce231e114c4e0f781f100564b6636086cf0ed5475615992d923aa3ffa96cc0472b5d48fe72682bf1da547568ea9361131148d671e8e4d1ca238d4377870726f24cc449e91f123c705dc11751d5898a389c8acc2bf0ad63b5a7ffce4b057e42127a0d1591c8d292e390937a940b001428b8a0494873adc75a856b1d7d28164c18721000a0a049bd8002932705bc73c49839306292c4c18a05000a264c75a8a2589ee52324c9ceab000a3adc4c9842b086e0b9450291c50cae192c2af8f411c763acc75d84e71449262632b86510c96195472482bf26fd260e502842b086e264c1728eb7000a3aac0018431063e262452195b3276631ec01c82bf1e7e5184444888d10a223ac4c18d9d2b81260e09786fb00922d544c18e31015a12fc29380071cd2012497b93569e7f39b417b8ee498f73b2417b8e5e94873aac4c48431086e0c7c502842b13260b940028a430d96284415f80d71da229249ab923e94873adc7558989025e10c421b831f140a00140f781f11e82290c0154b5583de07c42518049005526262188437063e281475b80051d56392471f8e3302520bdc25281ef03e2290c97b802b23ca27d405689889487195c32580490abe290c5968b0b0b12029c5954a438146028463c858918f5281675b8b55140a10c421b8b55063e195c8ea842b13260b9475b80051d56192c7ff8a430abe3f342988f3f23c60afc67f80a3163d3cfe91a8f3e948710c421b831f1ffe04bc0f781f100924bdc01586d114861de4ad95235857e478e2b68e5e9487262452180ad13e93ffe0f781f109b63f3402492f700561b443bc95b314220afc7ff4b55a3aa10ac21b899305ca3adc0028eab0006) (ReplayFast.packedGroup 6 0x16403d8e590e2a39d43858ebd0dfa007c3b687470af24984739940890ab000c03d8ebd0dfa003c002856d0af615e474a8ea110571d1c393877905e2096412482b3066915e602c8ebd0dfa007438a92690af2093cadd8ebd1e1a3cb4799874712524cac7984579849e56ec007801f1d7a524c7898f170e8e1ddc3e292608ae71c2c2728ebd1c0e38cc77e8841107e470492084c90ae615e42b68e4b2926291ca1d8e468103000c0078ebd0102291c0178e330ada524c7254081886210dc18f80830006020438584e500b2001475e86570ca2192c32a81ed011e20fc3be92410992179c4158e631cc24b0c96f91f707461d1c0e18855280e39d242ac08f107e1df438b81e11cc920ae272870b00060164002808f107e490426485e70efa10c421b831f0106020475e81ed0af620ac77d8edd0e8e4b7c1d1940703863bfc38b81e11ddd20ae75e865108624ccc52b87470ef6501c40d46db8dc2491212fc00300b2003c0028ebd1dee3934736802f1662023c41f877d04be3a7c03d8ee509971c64499425f9cda39340018005029e020c0c680811d7a003c598857b1e6e1c9c02c801d003e3af43a3802f0856192c047883f24821c540c58f3a8203053c0018059000a3af421b843103da499436d86b7011e210441f91f12482132c24e825f05e20c7c130807b04b2040477b8ed31c9a39b474f821729460afc05d882b0d562fd40ce84c882031274002800300b21b6c047883f10aa490438584c91306397c71e8e91017604040ce81a113f220924c1c00528b1132e78e8ef31312231c768425f8006132c041829b04be00146368f0f28b2260a787d2e51d7931b600180830536097c03d800500b21b6c75e814f0d6e023c41f9241108247c400e8ef71da639347368e9f15c6528c2bd87151e1e1bb479b8f3b27423ce235bd2650006003c63686b709ca2cc657e84e31e511ade78e8e4909da13ac78d8f091e0e1ada57ec4e509be524c78744cb800a020c0a58b14829f0014001808300fe01e4265829b15fa053c58a4afd8106000c03f84cb053610c403c8437063e01640078ebd014e3cfc57e8ee51d923b7471f8b311dbd3cfe27895aa95fb000c02c8afd1df63cdc76b8e511e262cc6275949a95fb1b6c932800300b2001457e8899256a023c598830318ca346c7a084eb247d346e77b84eb1de12bf638992c304a628061818e62899710c40018079086e01fc18f807d00b200140418ebd14020a7c26580a71a362bf477d8ef11dba398c77b8e4109d6505a57ecafd1e7e39c47368e612732399a79fcefd107e4ad43be89431d1224d4a108f369d133b9477493311dbd346e27895c295fb3af426c95c3148e2cc457e84eb1dbe3a640f389351d06226495a816695fb2cc45238e4d1d3e3b9479f8afc966339b42758e668997020c001807f14020a7c2188079086e0c7c03e8059001e00140a78d1b09962cc473684ed1cd52cc626c80831d7a2cc427687811d3a392c7719501005e02ec17b85dd03363a1c41f81669663393474f8ee51e7e00bc57ec0bb033620fc0f381671d11132e03c807d00fe01642658e4d1d3e39b47728f3f26c1132e02c807f00fa01e499381ed2b8256cc57e8b2b09962cc4ada8e611cb239c47198195005e385aadacefd0ade20fcada8ee8a64f39ac74e8e4b1dc63bf401780bb05ee4c9aae0c01d1d7a1d1c37e801f0e4a1b6403c807d00fe0164ae08e611cb238cc386802f011e20fc95a877d12864aec39a8e751ce71b7c3c48e72ab8301fc77e883f0efa4ccc7544efda66a38ea68dc00300f201fc03e801d1d7a3b747318ef71c823a5477a870d005e13b4a0c93351df6210441f92b50e8e1c948e0877d1286367495d8ef11dfe24a49b78efc9403000c03c80050106346c77b95c7029e570450055c79c82000c03c8e6300fe3b7402c8ebd2b8e505cae08efaab8f136427595c31de1346e001843100f210dc03f831f000a020cae095b31a35570e2a791f2ab8310c40018079086e01fc18f80a71d7956de3928778a8d30134a3455af82360532ab4c053140952ce39392e4815f076c05754698dfa0b8c12454678af63cb2a25c55524ed511e8d68137027a000a186c6f10619510e3d8839e92ff07bc0f8897ea85310ac325876b0df22002a07c56d1cd9501e3918778a7a30b74a9d53738e02511a2f1c2f126e50e562f1839490c31bb41c0886087cf1c7c1f353738efa094a9b0c02f266a02ec993c19b107d4c7617b81d107560ec492e8250a6271bdc1438742a59b0344508529390a2210a92bc887246148d658c80d716752d2e37f8b4aa3ab013c2a89276a30f10dc21581f101ce03ac02682e6a2b3012c0724fff828a010c0594f3583de07c4110807f00553cae37780411e0b495c91d46b1862e045a0cdc21910aa1df4129825102021ac40cd88249df313b438694569dcf4bdc8f24e318d120812717c0791df1389e2718ee69c33003c08d4e118f02519c7864ccda2da121a636cef709ca3bca635cc7901fe2fea5aaca27140d2c7e03f940e9623235c2424a4589da1b8ca2148db9142236a513c56f0ada3c82503c6570ca2192c32a8e6b23ee15ac7344a0583de4b32501c7ef100128060f68af90cae10dc32884310c9619541928b0b01fe398c73591f72b6615ac03f8e6891675184459833491234ca44b0440185f24c7496140a78e4a))) (q (ReplayFast.packedGroup 6 0x47c43fc8eb3246e149c07682b305c6231c38a937e8ff304c475e86570ca2192c32a81f10df6156c26180ed0bb60acc17188c726fe3b64030870b0dbe522404747179d7a1d1c007804f0096013441587170a4e03843fc91c10db63c242f18ecf10ab04c4a2c482b809a012c00782b301be1fe48f888c71d4d1fe63fc81ef03da2104478808f012204940e58eb50e1613242f391ad0382395c0e68e588ff307c40f6806100be016c7708e69063a044238bc04d0096013c06581ed01d6047438b8841011e024c030805f00ba072c7848e851da23b8474d86e1057a286c78147179d7a47c438b8e831d9e1b8c117876b07021be478a4717a3821b8438a8e851da20af46258f030fde3c8a38ac6e109360184385808f107e4ad4920894309921c5c3fb87f91c16085c35c419f9d7a07c47798061033e079c0478841256a47048f889430ae615e407695a5253915e629385550ab63bd491b8ef08ae73af415982e3118e3b2a0f3c1f103cd067e0308ebd03e204740cf802d006a039c2ad8ef0833f047475e81f1033e039ca2580e50a4e156c77a82b305c63bc491b8ecb11da0c4618888c6833f04743858e0d0196013c02695a51de23b2c0cf80eb0566231c442888d248223ac26492450a3a19fc2c6943a833f013c778870b1d7a155477a93bb26e904060408ebd020204740cf8ef31df601842bc802d0ae515e677d944b25f115ce3858e0d01963af4027804d1de23b2c2b58ef50aaa03ac15988c7110a223492088eb099215dc2b8943a833f047475e86570ca2192c32a81250262067c2b991f71e5a512c00791ac8ae71c2c75e85730bc649dc075802d009e01341598ecf0dc64f822b9c70b00c2032c0f6803526621b8449e893b2382490492284c90a4e15dc2b892772876003c93a8e08833f3af47908f1b0aaa512c8ea80eb005a013478482b31da24cc48fa88c6820302040f781ed020208842bc85731e421c1c0cf93310dc224f44a191c1256a12cc04780930b7e016402e81cb1d3606fc1e28f0303a64b5c742419f9d7a07bc0f88f090946013c015819f00b2515a2b9c0cb1d7a07c4030870b011e210441f92b5238247c4920894309921c54709882b0e2e3c4c2b9855b118e0acc07647178cfe1c2c37094090e2e4912415ce130cfe1c2c065804f009a3c4c76b86e1283e502438bc51d285d1c5675e857b0ad64cc4a2c8715009e013465547158bc607c412f80e701da04ec35bc2e32109178e2aa855b1e1915e61108ebd03de07c40168035006615cc0cf857b04be01dc01584a319560b8c07685550ad63c320cfc6570ca2192c32a81f126fe067c784457383e23c4c0cf8ed684bf07c4733819f1cbd079e01681e6829f04ec8d64101810210dc218832102023bcc77d857b029e398a0f3c03500663bc4765819f8ab60b8c076414f83da4be409d8116820304040408ebf00be3af40f892c312c6100444c86e105664ad4047802d01da15542ad8e231e1904060408ebd03e23b8477494591d920b8c02680ed0aaa15ac77140819d7a000c002800f00b2053c040807703ce097c0808e3f1dc23ba4017856b011e3b8c95a894329263a22080c003010201dc0f38ebd029e097c2b9807500b20014386819f005e39047248e3902023944ae4925f0dbe39143f28e52833f1c340018059001e001475e808f107e4ad43be894326ee067c17c92f929264dd4778419f800601643868005011e20fc3be93372482210421b843100ee0c8403a80f1001e020c75e81ed1e423a84709849d099219fc2f4819f022e05542c39493119e3c4a2b9c00300b2001477b8e4d1dca3cdc0178e1a84bf000c00786b704be2cc478e425f89ca097a0f3c14f0006003c75e81e70ae61adc57e825f1e3915ce0408ebd0e8e000c03a8077029e016400285730af239247708e9b005e023c41f877d26ee4aec17894071e4915e6002800300b2053c040807700ea3af43a381e70ae6003c71d8ebd0e8e03c4017808f108220fc95a877d2482250c2bc8e9326ee0bc4a038ea526561c5c75187ef1d2d15e638584c90cfe12742c38ebd0e8e1db438a85e90af24ddc96f82f1033e501c70a88cf29263c5a2bccebd29264dd476f45739e3a39347728e9f005e1c64493808f1e7620fc2f1940683cf3af43a38003010201d403b814f0af2079c2b98f1d1dca3a7c49394071e7515ce0a780810af2000c02c800f000a15cc44c92b5011e024c523802f0062072c5028e348ae7053c040857903ce3af43a3800300ea01dca0385731dc23a6c95d8f248ae7000c040807500ee016400780050ae5079e001807500ee0164178810903ce3c74770882b26ed079e0018059000a12740f38e4d1dca00bc38c941483cf000c02c8005010620ac9bb8edd1c7e3a4ca4d802f1d922c544cd808f053e20fc42181e7116239fc19a8157241120ae0018059000a226495a808f005e38ea2bcce271e52139478d45739d7a0404017857316623b9474f89271e7515ce272945a8203393471c8e3f1caa13944934081829e04040408f1d1cd23bcc7248ebd04be4cd441f877d26663b8442188b10dfa000c0078005105615ca12fc4ed04be3c6a2b9ce491cd23af45138f1b1d9a097e26c84eb2b863c22040cebd0202053c0018059001e001412f84e5010215cc017808f107e210c95a92411162250c42a8579140e39c4a4995c48af3) (q (ReplayFast.packedGroup 6 0x282c01546b798960e049f246578d6e195c328864b0caa3cb4790856d23ed1ade21b843106421ada3c4cf0d0252399a3c0d0850252397a39dc14528951c560408e1e8e130104377923a8d6f07b408b8b55140e15ec78d45ff823a512c00245e384ea51a22bccfcd1e1915ce75e81f101ce039429382b305c63b2c37783cfa48a46e491d42bd83ce074c95b888c81034714040425f8dde0af20f3c6ef27fd067e0bb816f15d5053e27d8e4f26f504064428863034902060418ebd086e10c4040810109b24bb468d8ebb09ca13b427587810bc63c240a7800f005a012c02685ff1d063b3c7898a53064a1b8c733805b024a067c0458e17108220fc76f91f110c61cb490d91c7045e47a42f383a302d2069474c419f83960734a26414f894a3af40f88f35289603b476f813b05660b8c3868e671d9e24cc01988df118d040675d808101063af40f88101094a079c0a7802d006a00cc0188f350bc6067c076873b0d6d053e0f3810101023af412f83cf0ae6053c1e784a5098a3cd402793bf1e1915ce040810103ce097c1e784a50ae63cd4027804b009a3bc4384811d024a46b47334573810204040f3825f079e3af40f781f10ae6480439d90851e5a3bd477186e30af115ce76f857300be3bc473381250e2a023a39dc6fb28791c5677895b30e290f3e75e85e3019607c4007805900fe01e407692770e760b8c08e8f3f1d9e023c7078edf113a399a12fc1e70202020475e8437086207c425583cf04be003c02c8079063e1cec2aa80a7289603b408e82b305c6023c7958ecb18f61c5239dcef50f123b8a12fc3cf03ce04040408ebd04be053e0a78ee300be1cea0a7c4370862029c0a7831e8e771c3439d47899cd60494ade89348e773af421b8431014e56fc18f425f879e1b8425581e7020212940408083086e10c4190825f1dba3bd477d805f0e76013414d84f914a6280463c473b9d7a15540f781f1289600ac076811d043e0acc7958eca84bf15ccad9825f00b61c5438bc125011d1c5641f92b50efa250c9bb8e8884bf398412f857980be258a2b9c08301e246b412f811d02761c1c771805f1c210f3e0f38101094a020403f8f35009615e408e8eab024a0f3c8d68e56879f1c5c08e84a51e6a0134396807f0dc2049412f85730e0e24f44a1937923e24ad438a8091235a0f3a38bc07f142a39bc77a81251cd515e60408101094a3cd4026804b00fe1b840f38ebd0e2e15e473e8e87266215547468747142a395c02d8f2b056650a22bcc101094a3cd4040804b009a1b8438b807f03ce020c75e8579108220fc8e091f10efa218c46784b30e7628547379085118e0acca3d473b80fe129479a804d0dc2012c041843708621cec1928b1f238e0a841e2878923c63b2a3c4c72d079e01fc9988f2d25c613e42f3921a8e7703c42b94579894a3cd4025804d0dc21c5c396807f011e016c1e78a150ae74cc412f43cf80b63cf4735425f8cae1944325865523ee053c79641e7820202040f3825f001e013c025804d0ae615e41e78a150e121b8439c8717801e24f44a191c123e24ad4259808f012601740e587152b4e39da38ac73b130d1c260f68ecf1d061b8c78987070e6a24f44a191f1256a48c404981671e02072c50d8e98879f003c0278579009a012c2528ebd079e3b3c7418e670dc6016c0478841256a47c44a1822f0e6a0e0438487071e2a3c5c38a8f12879f003c2bc804d0096161c25280831d7a0f3c91b852702a603ac159878910824ad48f88943118e4cc49ba8e7d0e12312c38b4789811e016c72d43cf83da23b48e08849127a023c049937500b601740e587091cb239d41e792ae8e7705c411747179dae3b6c76c87158e8e1e2437c92608af307b408e8131024e49d4731457384be003c2b9811d0262049c8e7457384be003c0f381010ae6023c049805f00ba072cad38e928ae7020412f804d0096013c00a81e702024ad44a185730af2017c77c4579a56a250c42091c1094a3af476f8e891cfe1d1c3928c4b26ea3bac38486f91dda1e2436c45739d9e3b24188c6e12909097e0f38101094a020475e81ef03e23cd418885270ab615cc38a8717011e210441f91c10efa15e491b8ecf1dbe087c49a802b00f2097a38bc1ef03e2016402f802b043e3b2238ac08103ce0c442b98101094a3cd438b87148ae73af40f8811d026203942b991b90af11c5e75e855b0a4e210495a91c1128648dca4a8ede862304042528f3503ce02040f880ed24ee0acc08e8311118e223495a8715811e017c7544311a4ee047475e81f101da0b8c2528f351d963b2402f870d011e20fc95a877d128624d49bb93750621079e08084a50102020c75e81f1005a00d4019803103ce3cd4098819f0ab603b415982e31d921cec49f831184be0bc4717419f9d9e3a0c37e946905c609341c7829e8203020475e8101033e0c440168035006600c438a855b1d651c560f880ed05c63b3c73e86fb0bba130a188cebd03e21c5c3fc8715023a039ca2580e5119e0acc17188ed0622421238ac7f90e2e3af44158061011e21048e08715119f149c36d85e28e2b0184047884123e2470475e80cb03e203b415982e3118e1c5484294931d9d20ae75e81f11e361554a25813b01da39a415982e300b63b440478887118d1fe638b81310ff22104ae647f98262032c75e86570ca2192c32a81f12382) (ReplayFast.packedGroup 6 0x473612b83d2a38b0ab421c51ad91aa45ac74e519388b63a728bdd1690405459640794b104053fbe43783331f993fa6113839c9f9b235c2444f41aa8247847184f3d8c8a541279dc2ab08713ce622782410f660e62769c6891da53cde0d593629e6b01b40594f33898e434a798c47d01e24e9243fd19310fd3cb623282049cb703d472d4f2983de0d8c8bf4db1821e36c2792c23f02fe0e72748c0f308ca3a42791d5611e4322844394f1d81e20e9278dc95d1a813c5e03d82689e2b1a4c8bc4f13a3221222787c5af14013c3601281129e13116422d8c1e9e070714108495392a601dc9d24f01a2d6489277fc3311a9d22b635d88ac9dcf10cc21484371dcd2fa65f481a116ed3bf62198429073136c6086802a987708448c581c497872f0c6d8819518753bee1b2879492d300c40e989689df30e641cd805104913bde5f783e31b6d3bd656b8ad30db13bce1b287a71fc904663e681189de303d47f74eef889e45fc8cf83650db13bb691284652a5d3bae47f8e929dd30c8476f83249dcf467c9db84389dcb116c22b8c3a9dc70cc41998cd29dc301349f44edb88b23b6a76fc07724e13b768c8848a9db7115c6954ed9825a3ed276bc47b23993b561b284389da703cc1024ed1834207fa6f3c95d1bcd3b3e4a48888980331fc9128c009d9b045c7f68ecb81ee03d460f4ec9999a489a75ec21122e201d408a4eb7a2da12121c4c44f07125032754c04f09853a96349847d140a08448b887cd00ea4d32751c02103893a863c786d89d3f169c8744e9d81ea1a1c1024e9b8666345274cca05280e03ba74bc3890871207e349847d103d3a563ba86d89d271634a8d4e918d060812746c45b04093a2623a84389d0f220c5004e85809a4f5a741c1a10d06080a73fc23b054139f636c8e7704c60f4a73bc7c90fa61b6273ac359073539ce1b093bc8347019c0d14ae988ca2ba2738c03d28fd09ae138826a96fb1fd45be4e6d80be4c724b0c70d12c139ae31b95649cd319e4abb4e67888e52f2732c0391da9398e38594089cc3139c97f4e5f89ce159a72cc05f24bd395e2378a1a9cab19dc8c145ff8dda17fa4c2c3311309394e22695449ca3162c8b24e4f8d0656820b3c03102cd393622294ee9c97113ca714e49807a5202723c03926f90f060af83c09c8b013c96347f780ca4b6a2d9c4a10b651e1e3fb878686bf08741af4e41839e4aa271fc447198d203e344880e98db118c636499b88a2266a3c4c0730f1138f6020941e949709ec5254e3980d6529271ac07d2b4d38ce1a194ea9c5f1134a9f4c4b807e312a713c0532735091614182449c4701f4a244e1b894a4a9270ac46f261523860f688e08ec31bfc3b04e13894a3cd2708c05527b1383e22695489c1b143c9c94e0b80fe486a704c0552531381e2389215268e206a68dc46f2b09331e333959c9957199c99e959c98f7199c24391912b39203e234880e98f3095c94a4c6d8d02535a0e3c68b038d31ae21f833309092d56332956e96631a248b5896b04060ebc407495d8cce2572580c8210cf61a7257ec19322b5295e3e783d494a719dc8bd4a47a426080a521c69308fa207c1ff81ad2a120e92513c683032a080a50dc34b0929285634e886b90d6203a503c47329592816349847d1035280628e86630c8527e60d6847507a1266e3d887fe931311342379544930f0c8419280bf29b5260e03b928493031da424c495d81a607e249fc6871036205c22a876d12ee081249ac7cb25d524ce69e8dbd06622d5a1d2c47d27010c1622b832d054a121421183a5060924a603882790165249e023828527a1155e2a385570cb1233e37c95ac913b09b4108482b8cfe16bcac485f28ff3017c9bb478989fa3ffa3c0d1c123e24d523b0c05327691cee28784d28e2b01c4140895c8d6f010437784b28caf01bc0ac81db038917fe1c0822e8af31becad14573a68a094a1e7c2b3118d02761d5825481331bbc1e740978dde010435b40058e2a00140398501013a3b9a040c0b1016607a414c40058102387c2bc80051d6a3adc2b694471cb500162bc809d198e026475e8437085610c421a81ed00e201b418f85ff000a3b8478d8e6926660bdc09488950cae22c452183350df64af492792ed056626242ee8249049a0a241cd400580da396c04c8cc70af217fc2188071086e01b418f806f00b2027475e81f103da1cec6358657012e001409492ed01ca039c2b98f0d0566149c84286e1079d1cee24e8ebd09ba13847868ee31d3a1bec92792ed04324ccc2ee8e4b11264e24743465798d6025c5808b2a8bff01b49014579813a02648e28ebd086e10c4268873b0bfe000c038806d063e195c2bc8eaa8caf01b472d457980e2260475493ed05ee025c5954099a38a1c542868513013a026478e8f290af215b4a238e6c8af301b4a07409d801e010c001409981321fe404e457383e215ca04ecebd03e202742b9c2e301c902760018005013902662b98003000a026404ec09d162915ce26c8ebd086e1944218865503e21fe407280e70566149c3b085730f0201c4036806f0cae0c7ca03860d1fd21b8c1e785791e111e060f880e70a4e039415981ef25ee20ac01587890dc20f3c4d091ad0f011e264d091ad0f1120ae8d6882a879f01041e745739d963bc402085729057088491c8b55140e519c78d47f9815a02640f781f1141a))))) (q (q (q (ReplayFast.packedGroup 6 0x3f44ab781f30c7205b41ba8bef11ae31ac2098ca49fa356ec15283dd10da21bc45188d718d650346ec4e8188ea4ffa721cd4f01a204741aa8cf9054a56ec9de867320463a04721959d1fa1408eadd82a501a2110cab781f30c720dd446b902327730dec1b993b90591408eadd8c6b1bad3a06068844306ae0474439886f1142235c16682c90ea61ff43d795bd1d0205dc1bd8c6b1b953a068118e812b3956f6025935d28ed4ef6add82a501a2110c08e80eb1c863f449de959d88865672addc45908ce3762adac7e50ffd2f8e0b6817717c5331eada844d08de125408e840f06a521d61ad8875198d56d6226937c86eb111c437889f105a07cc1ba82c8ab671d0414f55ab940e10cc63c542fa85e21c29afcfb72026012c9af55a786ce31e2a24c3df1b6d0c6618c9448ab4b0f945f7553790da21c446488bb2a6d568e1fa80b8ab430ad4464559d90da21cc46488a108420dc41645589856a108a521c7cf14851caeac581ad0e5627e2abbc4691d3930068b58c00aacb098418f556186ce10e23d2c6f7049516d63d285b4aa97257c7185549a2d625ac8b284331e81551637b82e891b3248446c8484aa7f1114332817703ed53de22b84869e8311a47a04e8388c23a0a9edc05527b54fd643888bb07054dde0d08683077a53dc1015203917621f28d9d1b3070945661ab8d889a0b0bac173804d27e9334e011801501cd0d5e1ab83f308a2334c339913c99a71144669835708e604749bb83611a0a54bc072920303e24562a97c04d00960e5aa93c11d2a4d34169bb811d1a09546e23c87a0aa331eec1de4ef792be38fa682cd050f37169c9468fbc86af1ec4228944b26ee546474d951b0f3604746828fb506ae10247db8ef72a32375aa93c5a7251a42e2a8dc11d26ee4a54075551999a611b43d0527782de3d223d0c4512a591e6ea8c92768d5b1e84356879aaa33334c8e2c46d1ca545668e29158aa1310fc1654e958ee63a52a82c00f030553ce22891751009507e916941ea31b0e6c0288398a2b345648c654ef808a0a5aa75c019001e03a2a71c025002e0392901d20301ca07c421c43b3876621b2a6dc68908d2080aa6bc4510f7219c44024b3188d22cc2718c4691c61247643b891ca97b01ec19454b188ae1212a56c6f70de60e7274dce9b1bad31660cc819318b10c8611182210641440e8879103058e3f42a52d4f7077152560899598a83f0e5ca0f8248a9131efc4094e7d86c21ecc3d38e7c876725ac1d9876d2a810ece3fa846122d625ac71883b301e223241518324a90306e40da802aa8ff5154a3dc07b063d519e2308e9c8767118c344880f0766080aa2bc04b009a0e72901c433055a03940259202a8ab0c9418f872724e151360078114a89719cc4004d0581a2034c6825449818a5152a23c67309321d749094f1d831a3c72a1ec43f091150ee43e942f905e075a96bc47525ad50a68b08c6ca31b507c8c68396a2cb1a24234916b12d64592766c11d1d99508623b9526a83f0e5c380839aa82f216c09a4ee388ea0f4a744c3611d1133e67718cf91a6d4fb61cc8439044e0a8c165517587321bf477c4eeb8d0a45d26a0c299054201c48e84cf986620cbc67c4cd3a6ee334c22887b1245e1ffc40087530ce64fb468a4cd3a6ee334c06884510f6248bc3ff88011a8e1d4c32d867316aa3bac6a053ed888e034419782a527da3c8679082cca81f01d40df46418d2208522fac67f1202244c2c186410be94a26944800f252d503623380f72a9550262978e3ca7ff1a440de8214a7db111c5aa8de6a7cb0cbc68a472b8e560f529ecc46508ce31829ebc1eb0c3e07229dfc69323114e862c693a0a77b25746f853b7a322121a9dac5ab21d14e962d78a478d06291a9d0c0f702652f3e153833b05cd21a69d08bce83b321a40ec53998cca4e625eec44117ba19946f353a182de372a482c68512092f762208de703ee25740b78bdca7371994220939982de07da9bbd37724ef49dc6eb539383625462909ca0501de1a4c3919212a6ef10149bb538982de46129c0c4c328be013c172537f8d921b3c3bb537d88de124a3dbc44f0f6e1d943ff53778172113c249842d089e1ec44cd82dd07314d8e06981f4a6c316e43e387a71df54d568c78ee8a2f711a4344917b2a810eb684f83ad21853e5626e8f94a69b0d841e85347842201d48b85091a1223fb418190aca66310cc172532b808602c2395c72b00ee09a2993c68308d231b40d0917aa63b22f443652ff8b7a566a954d2a925f301bc0e252f780260712975c07124e14b8e1a380b89ddf11ec77752db8f9e281296bc7d5037a0f52963c19307794ade3449226a55f115c1f1848692a71a4c23e8952a5530d8c0ac8396a54b0d8c1cc517d8d2603bc502821122e21db43dd818d01e245f294cc0ef274a1db40788308a4ef49dc94a9285245e266c68a8df10cb61d4c0688eeb23e94a56339928588a244f293bc4510f62465c4cd88011be21d4c32d9269888249960698eeb12b9498699e81f29dd73bac4394eef8eea1dcc777525f8f9e4a8c400523f8f6608ec1ce523981ea21fa91bcf1312b93a466a78dff18be37c4748921b92be2572909d189031548264af8e9ca40708e41cb51f7888236dc6f88457267a25728facd1516aa37e2176c42f05d9478e2208484a3c311044ae51d58d0a53ca8e7c1e10421) (q (ReplayFast.packedGroup 6 0x2e2c5f18c8f1966111433380d303f230044364be3889649fa5c5c15b049a0d5c778867117c632e46478c7f2a7e21b445e92db193a117c1ad8a050f7611c41938989197e2e2c0cc90af87c20ef2778c44b08e207b48cf95431a0b1d7c9094be388960d1c5694bdd90e621649d04ad388e249ea0adc15b1c091f4e22987691a0a465a0adccc315a60934778815b0fa521a61b483d28fa70d5c3e9841308a62fc40c283fd1302047419d8d8923ea36dc2318869024a04a485785ab08262f8c7a48513215d21a61ab818517ba21a480847d386760a9c1ab8d8908a626045f891f501e2281c6db952707be1f4a8facc5f2a96379a8f1c33b04ae11cc8d445bb8b761e528d9c4631dca1efc0cc927ca143034c6bc415b849a114c0ad4ad9a60e0a5a0adcad3049a047456c847903da0cec153835717e2260421c919f204642848ce82e51b1236dc6f3886d12d6169c946815aa14326045f8811d15b20d5c6c48de710e623fc85050238da600a41b6415b846a1d943af846308f20cec153902323520c7c3b68db11dca056c85791598c3e37fa811c25b04ea09c436c87a3204542860f68479054e10e44c0811d019642843a9915906da008400980e6a2b31e8c400865b1d2637c2857cbe3203142864c08bcf0ffe08d4a3c802101cd408e3c887f295b311e40f6833b054e095c1fe8a07235204344c08439233e0d9c56c823526fe36c256cc2e515b20a5a798d16b12d63d02778cad31de20932787c76d10193bc6236844b067649ea569ce0522b209345698ef1183e11a4904844508a63c6ca9f8769242e351a778c45327b2317c769887b10de26045f88de7888a54fc6f34ee58d025222569cad319853a6e220923695a72b4c6a74db98f5e465a569cad31b720934229898106ae36241988ca59b6e0f7c8fb4bdd86ae11045ee886f11ae32942424ad395a6375a6dccdb91c0938068c8953e9b7309342298bf113022b4c1fe8dd71b72187c1ab8d89087a37c46fc8dff12ba21dc3fa86811e1d36e65698357030a36249448df902ee404a6c5c3e5276e393267cc21f04420a62652d2891b112fc633894e495a72b4c6614b778a3a16342c14adb82ee46ca56cc04301cd2b4e126834708de112c93d4a9786ce0f52126c24d1a29279622b845d1b7109361268cc28f370ff41e9437593f224d2126c24d19f227941ba8e9b1bae3b946db915907be503454b437593ca093467c83751bae1e6c2098e9b06ae36dc6c483df21411e6e74d847901a204743cd8fb5274e1a4c1939297021e4bdc10849e5849a33e44f28dd71dca36dc8ac83df18d6235c43791f50c522a5e068844707be31ac46a88d722d621bca3381f302da2dda4f2c375049a33e494c832b0f36381419589e48f37034422383570f3636e46c58dd917e20f7c22b816d18d646440f9479b86ae36246eb879b17de235c0b6886f03e51e6e22e879a93f319cc65249e58c520d5c6c48dd708ba47d443788d70f3751248f1424d823a093407580d1023a1e6a240c5a71f79093667c848106ae362408e80d107fa0d5c74d90a11f6a2794811901106fe0dec857824d20fd27961fe8f3089030d5c6c48ad319f227e41ba80d1090204747e483571de24f94811936d2041120656989f906ea33e424047d381ea310a240c0d11de24f94240887b10de2d549af448187fa11cc12b87d3241a1f3c3ba83d3044a109c6158a9713ca120474e47d39bb22b6c56c8c6109021f4c0c681b304061a0c70053e587fa11cc12b93e50fba48343e787752aba0f4c0af81c1044a109c00f8c2aa7cb37641f28bf09de30ff408e83571f6e3bc4811901302ee4d7e3148df8a047012c07280210c520622778c11d06ae408c9af920d02da0c5c7788b7695a70d5c6c48cf913f22b4c1ba536d86fe0dec87f824d211d2b4e1fe8f311bae317c56b8ad308ba1a243e9818d04064db443d47d387fa1f4c63c536d90de18a48fa4f3181a20d5c08e8f31251356946eb4f31a5124d7a4fcc37501a233e41ab811d1e624a644fc8d8aa53303bc18b93a693f34b6c1fe8dd915b62b644fc8bf107ca408a4fcc3fd04ae27e2811d02317e13cc61ba8cf906ae3cc46c4528982da2fba798c44701a24a247984fd18f2e3f42944c3fd15ae095c6eb8ad307ca27e45f74f3187fa0cac33982571e6127e60d689f90fa7557421387d318553cc66eb845d090a235c43781f323ea05b43d78bef1002109c4fc424d8e0201341264f098ea6550a67cc375089a330c663c46d2a390dd668a83751a9d32963b187ad0ff90dd66638ca5023a0d541ba4c2b8ce61264400875d0ec64db21baccf9023a3ab4152835701a23ed49448fed01e630ac6218f0906ea235c635959d1e613b2e235950e998f331c9f28d4e998f0d5c6c48d4f194a5264663846518bd331e76582a5198e4a6443d876d18be485433a8204a93338141528ca527b2331c43d8ed318bd32966528d14a81b104c85053ff884e0f529dec7af0ff94a661528cc72931408e0b6935e994b0d5c6528d889fa31d4c3fe4ca5994a353a721c48507be4b6c6954cc781a221bc1ba86392add32966528cc719f2390a798c0d1088e55bc0f986392771390e721845908be4b6c6cb4e4381de1db415280d11c8655bc31c8375114a3cc41844e43854a11f443688a3253132961ab8d89198e33e47218d4f2b760a9406883dd0886) (ReplayFast.packedGroup 6 0x57ae0fa95e9a3761a6aaf3c44d0ffd57960c984611d2d578e4af8202abc339344af8a26a9931ec4a644375a6da0dd4502481988f62062aefc71f099d1d463ae8750abbb11140fb559788ce28529b1c66726c5229e22988a69da3118476850a187f642828eac46723a917fe01e85fe9caf112c72b45bb888a565a1b5c36b0b7550d621b80050ea610ac17540bd80d602f2182c8ab060912be24d84ae82fb01d40be4987808250d2190c321130d066e031819a920f118c48353678e7a4d9a655c4471955182e03e860aabb7118c69154f18cf653c434e55d98c025702aebc45d08b2115c69755d5888e07e2ae9c42507a95746317861f09a9573e00c800f01d9573633d867d0cee3172ae5c67b0cfa2c1aae3c45b144d3cb60798f2cab8b24bc34f55c180fa135293fc019001e03927a3d4890d3d3d0e93f8f431e8e04ac7d04ea98ab63aa2adfc67b244156f62209220ab77111c0fb54c988a220124bad4c912e921ae435869ea9e353c449655a7885a10941cc55a582ba060aaa4c21f2a91567622e8b7ca8af515c93c526f889249baab9c0c50871058e2db81629d1307b47444c7b888e31eaab8c0cb2a9711040fc554984460b9aaa3c65f0cba36fa69fc65f0cba34faa9bc753000954a637095c8aa4f1bd4260551da2da50f2a87cc6d1b2553965928b35065a2d4a76cc4651a5d1eae22887ab1009285633d8a14825f04bc76c4afb9eda43848699459210920ee41d8afaa96f087ca5b483b9c7e2c0a100c67d10760802a65c0e10055058e1b181628bb31764a6554b784420a5aa4cc86f1c7d4fd637d84ba9d531bec7544bf9a7ea2fe27a1c12502423d0aa3cd47929323ef408f8f6ca933048c0938f42a92b01cc02380b2a91321e410154799fea3e840968f469d2f19f4ab88202871b0e3474b534d8cee1a7204ec067013904be0978fbd02563db2097c12f02623d0a1cfc43308520e7a76cd0a71db23d9263bc6c70b792c3603a807726992c265848b0c98d345ac9134c6585f60bdc84d4b0d98ee2c346344b0998ca2c22a26c67d08b6512634f88790409511e05f804301d10eee22b83baa81f11943ec540d8e26225a586c32f16194fd65fb832d17e92c2e33e845b2ae52c265848b0a98cb0ccc1988c64a7cb19dc2f84ea380323a8a584c32d16113d064b5916b054e0cfc2398f40a7b354fc9dec95f1d054ee600d800f031107fe23281fea6ef38fc8c8943c914b11f4452536d8ce24ef29afc1772a6e54fa50dc4710896286a983c1ed2512085297bc17727ea54fa901c35b088a05b495b920307050bf63cb880083ff45ac45e88c903fe0bf41dc52e386b63692963c1b104c20f5a8d6d1ad18d52fa637886f90fe52f0e5f48bc29967118465951b9a372079a15ec03505794a361fe825726ca281a944c3cb087131660d08dfe82230444a074be998b22fa291fc409247d1e4623e92db064e0712184ccb906110f2e1e5879091b3115c46c527f9f6a3d9408f8feca4fb0044a2652759e76501a91bc011001e044a088c02100360442750d1891d4219626bfc16f1afd486e1128027003a07041ed48a78eca1eb43ff48a583da467ca2343758eba0dd23c8c15f06131e441b642c9a532533a0fdc35b088a0a9422f830911522294453863910de227c45f81fb05920dec1de51f588c24dda206c40d25c542860d495a6a04756749dc81fa9c0338042424ee588c63b92769c4671da53c6e22588fc9e1b0d643cb8ada9dff11ccaa44ef1aa8e124a76bd4b72a521ffa766c44d12453a461ad8ada9c8711345f84e21887a0e12179c2f30771379e0b89184996721f445f8cb29b4b0a94221882c99670d6c1f092c6994b0ff463c4b8b90f622e41c2498187c20e121fac61d0b550d5e23583f509250b2e44f882d06ee0b2a126c4531301056e0ad8cc2846f0f9476e8e4c82b72e2c126815b194a08da12cd21b1d3908de23d811d06760d5c12c8cb31036191456b82371af3114c7104d1f87be3ada659cad70f8a08da12cc47b10321f1412c435780460074a4a42379d2a08dc2298765179d096608e8cb308f60cec15383571dae55448d4865104b2044c010836d193932ce19d847b054e095c50391e30f9e0ff43cd83d7044a01d4786833b08f60a9c12b8a0707fa1e6c1eb842706d201d474a9275046e0b92652cb8b049a056c1ab847b03da32cc0778773140a0cec15392db194a4e9c49a831d046e1cfc3f482989967114c8cf4ca5a0463276229843898ff058432c4b8b849a114c5c548d987be23625c5cc7f193a2e2c77f8ecc993b31fc220815b049a0d5c7788c9d1a3e42846bc833123e932762208c9d1e3621bc46b8441194932761988459088234143388de710e621bc42c88d7090a0f7c96d8c9d1b49329696d8edb1dfe390a56dc44515b52e2e1ab8d891de232cc5c5832b194a375a56dcadb2a7d32ce1ab8d8902b632cc2228ef10fba3a42909c5a71fe947de011801d022132ce126832b17160d5c6598d1f1ace11044c090a11af247d65ee895c9967056c1958cb325b63294778c9810499341623e81ed233e34144014cbfa8f232e6010801b022932ce1268b8b088a32cc4ae89811b8532ce1268b8b065634dc43988591302370c64ec0d32741323e4af8e4c98ff2e2c6eb4c018a4219625c5c24d1716056c661844b067a2b4a5c5c15b08e2093422583571302))) (q (ReplayFast.packedGroup 6 0x25f4014801f12f626342388327038226640ca9058add325f44f5867d13925b0c33084412db62b0a936c6cf0d921f3c90683f9124649b41eb56e588e2394ab6ad5e92a7d25f64be862f0c3e1a5c25296690b46434cb728acea29311840d093a4875b128c1d690d0a0034624218842b10361f8c400497d92fa452431790010b1e2aaa8a4c6cf0d925a5a800c6290cc2187c33c869b125e21bc8008abb2a7e4a5453650018cc219e434d892d22d61b3c36489eb1d0640043bc920d2da9400633086790d3624b48b5892f10de27ac74190010d3624bc437892d122645ac3148ac30b5e54fc53a83ff12fa18bc52b91a1031a456c2f984c7152140063148a812a7e4a5452f497d92fa5b9c800847d0d2618bc34b85a90422077c8a44f8f89ca3e3a8a4c9a11556164c2639148adcf1f9c50250018c3e2b3a799c4a50946434c86384df1ed925f6012801f022618bc34b85a90c3e1294567900112fa3ccc4ed50018c5e1a5c2d4862f1342129407a859320025b962638aaaa293129425191371f2a45220ecd39902de0762b61c029002e128c25486710f5e5b0ab71c8ff12615b8643c95c6adbf48742435499a93224ba9dfc1ed277d284e5098e1eadbb1104b6dc69b2db346ec9cc56d788fa0c9ab6ad22514815b4e43c9224ada319844b256cf82e25822b66c69b237616ea43cc8790d355b2e23295e0ad930664b0a56c782da075ab62d2250a3a03fc2c58976ad2f4e9cb4b80eead8748bc2f2c1810bc95b0606b8fa2a9d354fca7485caad7f0cb4b5ec2a51ddb03fc77656bb8f762312b5cc029002e06243148180ad6f257ca9f56b586c25ac2743c6870b5e3a1cae356a788925a9ab59c47d2b095ac63d896af88a20e6a52bc36108ee295ab56d0b71ece139485d56ab89be3dbab54c4a709461da407191b6a32346440fb56a786c20fb41cd567190de59c2b52c46f2a590eb625290df075a137487856a3881208cc1ce56a1a3761a82b4fc46729e12dde5bb890110d95a762c989a0ad37166434f56998cf6545aaf5c16f2bd55a5e0858778ad0b19b425384a92d0946d619e91b4ad0b07b4b42569593d603cc52c5693803e005c05894c3016951f6237947cad230a343a1568f880649ba928c46d24a15a3620980b0ad17120c8525689a16a120c851568785821c22b42c68d0cb15a0e23c9584ad032a744108ae0acff2a2c0c9819913c5492602092489e8f19f42308f46acfb11e48b856798ad643e246fd6792c9d0eb625290df2cfa136436486c109be3ddc3f387eb0fe2440487f874321860a34140908f213e0eb402092df11be5072b3ec4a321a159ee25284a32cf6431427090c8acf7136c27390d4acf3129425190d109b6437a7cac4eb1f2959de10d821d1059593eb2790e8aceb11e4108567390e2243c2e45671925e59b2b37c449092959b633c869cacd7117424356698b162ad24bec59312f9280643b8a00accf1a2c8c4564f9d8a1a943539188ab53171425a51b989d61b84b2743c3807e1bbc8dc84b4877f0f0c1df49578e8e1d2c19249478d7656a2359c6df05861ccc49e894712ae1aca645cc8b02de2dfab32c11f0115598e02d812709da023ab30c05d2cc14e763be9241273a4cda782c06100663c12b30c03303a20242474c5c518960dfc47449f58a6227d2b2fc2e91a0158ce3739632acbb15b47fd524b82ae492ab11c6e92c45396638c84e302623962b2dc66d2c49384e02a8e1328e959662f3811d02f94ca63868131265102be03780aeacaf017c2b9565585f21fe2a0ac12b00be5052b29c4fd02925252b19c03b2c6559463b88cc48caf0e8c2f38656ac9f24f449d89432382490495a870b006a4b9cb2195b9248a16bc33f962b8a3a58aab26c0610062074c048564b8ae22332b24c11d0c56149c2d3542580a25092b23c4831bb5591628981e512b3052405b49558ee2378a005c95512b21ae4428800b01b1590e02e81d128a5590601a93b08eb3251c3ac4dd59baa1dc469a563f8dc213ac97353298e6a4ca4afe440182561002965d2cb24d558f602682db2c7704e49435349a6920d521cac055072958e6017812d011d58de386805f1276250c3be9241256a4b7c264819928a558d6386936eac6714d492256318c525112b17c5db2889514e2759452ac5b4b14788562ba306198c48b56298c024ba29fcc50127f1589e38c87f711be1c22b12c44d1001588e160923aac432514999561f80ca0bdc2b9561d80e2011c13980b2ac371a9ca1f489d878a2272a8bc8212a2d3c463708f10ac330a1c9e856178e8a0b1c3ad45738e1a15cab0ac16f285e4e62b09c45b0cfa4882b08c0f50b26513289ec4510cda44f2b07d1bb14a55836238881aac171a342378210ac13064c91383e12875581e01a86e7096549263779248846300f43768230910f221ca0e5605823a1692b01c7f7000e214444a48c391864b7a91ed23d01151ace3ce86b30eb5580603680b0a65b00bc9964ee1850e3b82affc033011d57f602f808e9dc30b6c77053238a2a4c8a935c71924d50c3e29a803b061e4c7a4adc381205d1ab64ad86ac9e273c4c8ae55fb92ea545aafcc8211b1957deafb8b570b2a2d6aafbc59b0b323772afac4492b4e1242af9cbdf01ae2e6a435c67b10d5492692484b4abe301c4134550580365412af6d5ed195d57be22495a7092557b65c680891629) (q (ReplayFast.packedGroup 6 0x128c56b862b0c32188454889bd15522a942d7968513b6070422d8195148e41743dd906310122ab42b0c68b102d128e54e84a31556189433085610c3a12a4727869d125a24bc8b5886f1392273452896a91fa62b0a4e6c9ef2b8e2b422b0c4a901d25a02251c5610c8a19d455584a30952198407489cd2d021a724e6c4a90c4a2b244e6892f221321bc9cd44a38cc2129c2518821221216742af80cb0d3a24bc437954aa21318943308a51904259a434f892f10de27249cd8ac28ac3396c0f684a901d2462433986712d0219e4884892d125e25ac437856127362b248ea8a50a2131984b34869e94571104b3549f393e628245154a9d81d22a72871cf6d2172074c80c4c659412129486e90f913ef15ac873447788ee20721a3c0f118c903a688490e301d227dc1a5834715ae27ac33e911d223e2b84a678ecd13922a2c43c92b6a23f03a450d89f6a23b0d1c3308ad6a237475452c510993ee03a41a38ad72d5259a2871c9f71cae03a2781d1cf26f93ba6349921493ef3ba44fb80e9068e2b5c721824d0cc23c0c4378fe1925e19e434d4ee9868e5a7456b49f7931203a44fb833d1dd127de52c834715ae5a741a38ad7095227ac2328e4f13ee08148b5892d1fbf198434d4ef988d63be2542c47115090c0e84e90f906063fea632cc6521213f760c98f469dd303a4225892314121b2423682a7198e3ba24d0c67b2d3503a672189a101d22b0a4d0c9a1139103a61a38ad70cc203a42c386790d3624bc4378fd29fb70d147664fd3a732111c51c4fcf888e4e6277cc3ed118927062dd953f13813bc62348a2687830f0421c4abb803e005c28980b0956b2b2455d8c6d15012a8677880b894eb19ec33b8ad0935b113493d49a18c5e268407483470b512686a6280e9299e05243608029003e113491484111ca6262421693d72d721ec477c40e981d228e22b0c9cd23aa26b2074c0e90ac2538c06589a1068e2b5c25284a30cc219e4aea886f125e29d455085192dd604e44f94aa1826e27ca53ac3470d362b5a515d6f121ca15ec7fa49f394125bc42b5856d1ff1268655580e914ea530c36486c10e861b4a2b0c4a70946157cb3d8560861f163c56b40e9868e2b5c0748aa1061e4b64871430f861e03a43698aaa861f1d4cb7940e98d9e1b0425280170946009426c96930ed65bd428c8a2b210a092413980ad050a03a47ef89f3134245047ee830f223527ce5048fe1223e0b0c4f949a18dba005c01280e9094a2ad451c89a101aa3f6c7e995c91f9d3f7e50484a50946452c8a9914322a24424a94911c94571b3c360876b2d26005c01280ed14563f7c55a80d7147128ae50486cf0d821dacaa18645242a5a4c1a38ad715c228e433d82c724d927ce50484a3228a005c0128a2b13e614d405680e91fc15bd636786c10ed65bce3f595e6861f1b9c1875693868e59a456b490588ce1dc407b8904868f19b41a34f8d89c213b47c64347acb61fbcb498e0f0172283436786c1068e0d3453a876aade3282425290d31fe615bc86c56938d4a18b431596931556284e5099188addf038c2af56ed8052005c316862103055bae3f880b8922f245c8c156e980064622b50d54110221a044f150bd890642f2b4ac62d15ad26463158990acff16bc0b78e6b9cd62332b3ec10b1d0156761fb8832a77f2084ace4aa18b16163c5504eb79d6e571a9bfc46316f94006b5085ba9e67034caf54e5b821659f20a8c0cb02a128269bf8a091cb6161caa7937e9cb7396c9bf93bf0cda400421588029cb74dfc72d967b09523ccab3dc6cf0d8219cc3b5566788b212229dfca0926fd400633696669e672b5c34590009cb74dfc504937f0d9e1b243bc8e5b067e4efc79985a10d4e05145558a132ccd3cce153847b067e4efc799831f0d16537c40d8153153a0f1c85c964f0906429a9dfc68b003e000c33691889e6704ec7994e5b803e00944d0866d277e044c9df96671cb627aa799c1371e6618ac555526d888e1984af481f8a4a3059406581f4942712942518a129e0727245618ab5134205bc9b14e4f8cf619f44f74a85889a124253cc33d24a129d625384a329c6295e339855e941312a456b49f7ad2a2682328c10b274d12a6254847d064e12a496d84a908fa1a4c4be8029003e3c0a254c97d0ca212a44f5867913922a2c53a816d2c111946254865112fa11dc19389f713d527ee33096cc93ef272454e8a75159e571c43d89cf90de16ea4c6c3fd2ab91b4eb3d84a50946431c86984dd21c112a64be86510da60f741f989c9153a007c4be8029037e12a4b3f922f15861104b0a46d38ca225f4014801f0da611dc0df84a91392007c01481bf2cfe2632254c4a509521a3c3e6860c931b2a7482983e315151b4e4be8029003e0c9c0e08a570ca219e494286610ce659a44e4869b125a45ac4f59227150a116c53c4651931a11c432883452cde26343288345017211c44be8029003e0c9c0e08e4f081e268c50489cf13f627dc23086612bc1194623887a1131a25f423883270052007c0e08e4f0d9e1b243bc881d0ca21b4c1b6844d0d9e009424a843906960ac2542d227144e2a12727c4710f9e0fe41ea842724d9263634b898d0b525a74b7489eb0cfa25f44e48a9d134211c407a8327159e393c8b58625125a2b0c32e869a931b27ac012801f0226263407a969d1fe92636b4e96e913d6) (ReplayFast.packedGroup 6 0x3a560368137261139f61998edd2add39de2298d79114e200c3af86d883171c8c40187470315071e3e781c6919f1c6c9bd47a98f52233a734c03d0e6a4de449e817127951c5e02d871694b3073452c4e4f80f2479a708d33324ba0ec2703c7470e4a1b626d8d0e71ff6049c7ba4c8b8cba1a72632c47d231530ae2d786770be52ede335859f0d5106c60d481b112f91e6633e94890d350efe375849b0e1208bc3cc875684cf1c9c18a83bf04cd2ebe09d928696271bfc4024b0d8e92030c2924af989c6529a00bc01722e50dd600b83748f57005c3d54ae5802e5202570c0171e6d2b5e00b8c2a95a3005c73e4acf802e3a52564c0171b612b0e00b8eee9577005c7734321802e0c8249ac01712692ad600b95ac919f005c4674aad802e39da555c0171c0d2aa600b959481b7005c06d4aa5802e53d254ec01726cd1e7600b92728317005c0c546d9802e1b62015c01700551ad627494088c131c3402f86e30066182499b86b501220f849f994848d6b1b8c94746098e1a181637193448bab0b7cb1d4547a3ca479c36286090c0a155c25f93f5002214942ea44cd80be527450e41638d1e1f3440b400ba3e6148c2a085470a92149c70882b3288a4f6c2ed85dd00164d3c0b1920100b201c4039806d212e434c7dd90d721b6405c82b8ff304321b9401b81570176048c06c884d10a620944a686b50eb5002e8f98541001658c426690d31ed643542768cae899b005ca2285db23e6148429185410a92193c32993db0e06087c70d96291df6058c36c9201099a01e4107814d28f22b945878af91626065482c8f5909da416a005c017288a176c8f985210a82151c2a486530a4e16fc70882b327b60dbc381821f153a1f9c8698fbb21ae3dac86d90dd1df600bc09686e50f061b64382871b0e42436484b87450432002c3ce4a9d802e47cc29093db0e06087c38f86d926c2133a54ac13f1e692a460399356951701449ef4a8184de51d253ac13128b929b6142965294d31c649dd93a889674914aad84b28ac754042b184bc94bf012425e4a59806601740484a5182b2076c02287809483012c4c34a3987be53da518c07105024c62510c1cf175e2dbc0d08bb691cb391c4729638943b017caff4a1382864b52506cda511ad28262718f0493e71b9c02082c127c127ae6a687711c0525564aa8d3c93c70a3c4ac49df828a4caa4dbc12111652666022806f03b602c2246c593091907d60b781f4932f005c23982a706c2460479481f1286a54bc0158b0d2ac9264e2198429072d22ce15f88b292fb005c06e94ca8d93414c7b381cd20251b060b68c8a8953005c37e95ac894b004c95640298b1e377200bc4a915ae00a44be8016875b05948ae430fa3aa45a4912411387e24fc200fc32b07ba3bfa00bc017136e2aaa00bc01f0052187c54e8ae109522b5c4108017061e1a84496896b02260eb45458f4122350eb654e8ae109522b5c4b583ad2d31044e54e84a915ae2b8441080290c3e0c3c350892d12d65a6449b882702260eb63df8ace861f12a4187411395c2005c54e845d09522b5c41086a1125a45ac4b5915b2d3206343dd8a39087e50f42438a8b065a0f741eb8a5904ae283200bc01713d50096199943c803f12a456b858f075a1b04014861f002e278c252801f004a044c2638ff28d83005c014862913be187c4f185af09522b5c5708a9d10421174350892d12d65a8449785752b250eb62548ad7153a2b8441086a1125a00a4314861f153a2b8422e916b002e12a456b8e4f040a20844b596a10fea39a42ba899713321974aaf40179326005a074c5932441005e1d680e909522b5cb4084a915ae00a430f8a750cc21a74496896b153a24bc4378937104e2b84a8b87bb08ba20443fa8441145645740fc848907ba0594065832b0d9211d40d683d503d623141eb8359084e10cc46882b7002e0b9450e953f1461005e360801704e6092a364ca9d104e117422084890656032c51583dd0fea28243648ab52a7e27ccb588359085a10cc46882f5056e2b3c6368a2126aa29024f9ca6d18da297a4e0c2a70dad26f6085958a936f18bc01449938c5200a24c8c6810fea16bc32e8699125a25ac489880d2c9617c21d6c3ad0051237e0698480895318b401443ad89525a52014c0e900520eb456b84a92d010eb61d6801f004a264446f86a713e65a140894991875a007c01286a50d1a044c4f948df875a46243548abb0c42284c31596ed154a264c4de402980522b5cb2789b700522b5c46f83ad132126de0148ad70c56164455549b38d42269e49689a392d647524bdc66116024874515402981d200a400b96c3030625ec4db8a9502de40824bdc4a915c200a400b96c3030619841d6867b160224bc49b886f104e270451583dd14a225ec4d995810f620e744d38233134529461ee844127320f8c53496b51501291e9d6892e93df042c23c89db854e0cfc19249cd887a0f9424349c982de56ea36bc47929811b4e8dd8b008d9f1f544c644a796164a8417d94f089471a4472d43ad894e2b5c25480e92d020eb425144a7ad0a128c30c8029003e0704253866d0d9e1a9436987f10fce1fac4008427084a0f5425186d30fce31945708acf0f7e2a2a367c01f14261aa40a281492dd1129e50486d70d9e1b2436084a70d16207440b84311d421f9c35386d2894703a45048029003e)))) (q (q (ReplayFast.packedGroup 6 0x3ddc86188e3052a04dc3be90f126663ff23a0c40908a21d02532d089149e3f0252ec8752165293e83f8fb305823ed2524c67d244d28fe1968484935707b44d54a3d88824edc9cd49d18cf620424e4c7e9140926fe4108adc935f03440f949ab88fa467a4d2c9a51b1626fa4d2c16f02da299a43aca99154626723bfd4c71e1211bc4f3877f1e1211c456e477f90ea3c24236877f1422533c235846d147e28f44d58193134a21eca6d49a588d611b451f83e106b6110c45c816d07091dfe3bf886f1e1211ac52494cf013221bc72189a514de54fc55e49a590de1fd47848455134a26bc9718a66935f19744e889c9135d292652e8e432a7e29fa3bfcf0908aa1a2443d820508da11c436886cb04421dfc1a34a3b8ee203fca994a2f8cfa3cb250cc19320c527564b791d490eb1e5c00a80231e121094400867301da196c0138e43031211b4235847108de11544d2887514ee2a3452d8ab7158a110c1ad82a5299a035c0bb886d1c6e232243ac027002a062443a89d514ba299406b95d510da45aca6792b7135d21d622187f51432293c53f8aaf054a21d250cc4430fea087c50c8a3f14fa0a94a6680d702ee21b4a688fa49433110c3fa821f06b62744524953f02ee035c4368fa52b423e9a4e8c35b08861fd415288c910da54fa4d2cf0908d611c42378a3b1432274450f8a2f2a7e21b48b592b7299e2692247c405091d3c261118225089a10e43258f0900093e8e27394049ec7441488782bf1fad3d5e111822508965524a9b84389e9b1da422995489e9716bc79b4ee388de11348cf4ea18da21b2c36186d51de9362e0bb89ae99f3088400e8027044a070477181c495b3084423c811495734334862857b1fe12a9e31585a495470ccc51a4a938442089499d4a619416104c4eec0a9296d26e64ce80f314a926563df91f4931f088400a801d043e2b6467c48478f7e42ba04cc62d138a18b431086190c56265404c88470d86005426086d5004e16f40c3866d02de007436584d50da2008c80a90171cf2136c80c86a52a29211e08e8015004e061c10f8a6113722a9c0b885af108e111479b900d06fa07624c5c683032a447a423caa70b5e26e4530801d0d96135400a8027030e11140b88221043e3cdc806900f202e0df450e805f0e32211cb0a40998c421b0c00a862b0982009c3168187043e334c4c589b91d42263c80a8fa3201a034c0688098931718b401386210c56005400e80b1132a1b2c30c84d50d8613040c3821f131626bc0bb89dc9317087c4c5817113bb277480b84df202927767a88f4f1e9613747aa87f10fd63d341be8f569317262c0449276932b188436a80270c3216f400a862d030e18ac336801d043e26fc5338aa3157227740f6868d05a6196454983e51b1602c44ca80891ec61fbc7b34d8b8da2008c9a2852495732a8c55c8a67137e007436584d5002a009c0c381fd032a07040b684c72011334e00a802301ca09346694b118cc61474a1648c3857e4fc23f0c82d16211ed62228d8a8e8300540138225043e0e641cb87b5030506ce112821f27e606cc3cb874108a20e623a0ca71023a0054011821f27b64fcc0d980e51f660df47db41b3a7e6282c08e8221043e50ec235847328ba282c9f98fc5287611ac239811d044206cc1eb87e128dd06ce3a0811d002a007405881cb07464f6c9f9943b08ea11cc21286cb044a087c0ed81b3072e135483e93e11f6e3e8c7dd8fb306f6230a83ec11d23ee088410f909320fa3faca04900e8e830474a1d846b08e64fcc505874128df0d5467c545d86aa0a5aa04c37b281150ee7e2822127e608943f183d29f8b4f6c08e8015004603947e2540993aa03cc51e53f387fa282a9f8ca1902da26929f0c015004603928d6c45b23594f6e0688a34a11341fc84482bf215541fe16382c320fd0f4621283d093e303444f850af86b642ba748c3df1d2102960528235052d4f2e2c78b56a75b095c8ff537d8d2e51bc5ef5379a6f23d7c83481d320154de69bc8f5303a240ba9bcc1cf039a3e1a9bbc325156a0c7a9b3c58b16054d5e00c800f01cd383e3ea928c85a711bc34693472c1638540f6844d1c1e470c24982d3078133366668202a6ab09cc97553458d1a2eda96cc459065a4dda96ac47926152dde5bb895ca55b3c044364751855e1d42947c67919154a1e22e84591b76194469652399d3a164c91c527b832a3a5a4bac97523a949ce23c810b041949b62d7950aa4b3062c40d52299c8636b290ec67719151f6e33b892f19151f5e3ed87d70db120369178dac8ad31fd42b4856b116a25bc40652018cc22c028e7d2f900264bc28c8c0d11e4256327f7c44101a23fbcaea518b904227327e9c8211fa545ce1539172a3130a9c4ed833f22e70c7c8ce84a905c945a634195c7032a16bc43e883522a7131c2f951518d1658328a5c441232228aa8a1c68d11c12df63b88b7ca2831a3c40b40178d1a4c2c00b82109d0f1fd4743511f88b64476a1d8202a237114440050979e0234b2829c68b0cda206c0c5881c9fa7117450a4f378cca05dca744f35832a4e92782c90f10f90b8627488e485ab0b54170843891df00cc09884e311dd28861bd8a209dff2004322864b1036467c49a4efb8a1a1bec9b592590aad3bbe370805f290e514a712c03509d2017c7124ee78586036276ec0bf0096005a750c16d14c1) (q (ReplayFast.packedGroup 6 0x3dd40199329134a02f487344cba1de143c38c803921ce33fc265450fa1de1c641958227049e136427284e109ba3dd487390cf1d9e132c024808128c201b44428ffb0efa1fda265d0ef0656089c1278fc7017a136427284dd1eea433c76780430aa24d5c04040bd9f8e1b8c38c806b1d86143c7ba8033119e1df426587f91ff60bc409d80bf022a01d4830939d017a0242467c6e325a5143e37193a304571df4a0193331ff500e638c856d1ff600e487786e31cc633fc49d94031f8d00e62b68ffb00da00e47e38043280604dc44288e3130e433c28792ed278e43d414a86e92c460b04860803d0456407c1be938721f900e62b590f90e3201ac1958227019627d415f90cf0a1e00e4442877d04a60bc49d9965e807300e4195962321ea233c14a8cd29d9f1c640a2813f1f8e3fec15f80390fee580cb1388930a4e433c8f88e0d118e43ba5a2c657203e2c4604b8a518fd643f232bc71900d6294444988f1266e195c93544d389a64bc42f6d0dd254e4184377824f1d8643041eb89250756224c9658b45238247c42f485ed0d6e38f4b4394010b1a2c42762c1311cb93a867fd80770ad64b8486e4e5d943a49743874e3b827603aa71bc707026213b42b5944121ba01748e490609c4315bc7fd4d8ba03e294449e4d1f91ca0af47e38d059dba407a669d0c12162440405c84831b79319633281770b9530ee00791e696ff030c2a291a28a9b12fc260854d0a82174432c4b0d8bba3aa2574c37f03a62dfa568c013001e07121d7c157075e073c0d24acb808e502a562c71b262514ce29986e9045a3b3cb0b4abf869253ea55ec1ef01b650d2130c473067e56641304abbac1e16ea130c473054e0c7c13084531576036c0f795609577114c23982a7286a48148c44ab78882487a558c42d08165ac2557c3df229527161f989c49527164c55e4a878d263192014c58b005107d633281f494ff1124b524a7d807e56a253bc6dd25f529c62738f9494c3017c9964a5d8e0e495252dc67d15d102be02280ae9463145c5184231870208c251ac42f1575152e2a58b0c946713f49ad4a2988be45f250cc44726bd0b2e22182ca9423111c81149f1a68e30ea4f3c05f293912be01f84ae938b11cc56849078d02241a4dfc3e12405236621e88d89357119c77549a58072528a4cec4531a09263e34787d7103522be22684711103496490a402588b600923bfc471064d0d1eb6f869c844b3c04496422388a61da48ee402788a6263c1118225004e3272182ce3105f655020e4c039115e48ea0dfc34721223fe417c8fea8367019c96190f9257643b2013c42501ca29845f88023002a009c112821f03064084a2189a4803b11340118223044a00747628438803b03942358a7f0046007401389e7150e282ca6289c5037e2862011c0e500462a64a618a0a80471b4436586c30daa008c04cc0991de9008e23f89bf01ca1dfc4f38221003a008c0d9920d150e072452a811b244a03fc8b588811cba3fac7fc88d505f2282c8488349146a10fc18241c988f604645658661039106ce072877f0da21b2c110877908f60c9c565866103921f3c0d941c98882279c111801d004e089410f81c9150e3a0c0d0887b1d1e4134437843903f2114c2288a3514e20afc079477f8da21b2cb4b41b395260ffc90d40f388b6347c74140e581ca2672073c3df06b63882072c0f304461dfc4d58479044a07b421c84530366047421d89f101ce19840728aaf142207e450fc86f125e1232508c661143e164c4dcc4570cf24882072c11d002a008c111877f135611e411281ed0872114c07280f30132039c562929914223ed24d5c9f1023a03cc07389b913ce116c2208259135648e2511c7b1232d26e60798a988eff04743bf91f719a626e47d08a1181a626ae0688ab08eff047407980e70da21b2c00e80230efe04543bc93a71356465c3d787b1142126ae08e801500460d540728a7c8eff27c408e80f30132039c53b8a2313564e9c22980f12da21dfa511c9f1023a03cc0738a2314b62a62511c9bf14ee2a64330844115462ada508c0f313e2047407389bf153229c455f844114b605dc78949f181323a8242bc3df19551dfe52e8a33142228a451185990662215c8f040f381e6362c3bf8341023a005401180e5089a11b48cf89f11c75362e236833d1ead03ce04c86d10d961b0c36a8ef514fe279c53f8a55023a47dc51780f310f621bcac68cd31f42034c558cab1049a28d2537c0d314dd2ade74d8ab695bb11047894ac5937e056a55ec32f01ee5b42557d57d144526fe4df8a98943f034450f49b99372279a551c45d15452576222895c95472084adf4a5b88ba116452d4a8d8b7a52d243ac5d10bf5039e00a802306562a3443a8f4d01cd026689e8098951b088c10f832b151a21d422982e4951b088c10f844d05ca1dfa53fc1ed1dc529f61108fb521224b3253bc599156129be51780f310fd299e220866703ed297606880d3145127763f487e30739263ea9b954891870fbc9d647418eda3bb225ac68d04210f0e46a88d7119221bc15c95d483031dfc0c0841313ba29720c0c01500460f0c4c780e50812009c00a8181043e423c859902111863f221e1c221002a009c10f8023023a1d040c0908f213e42cc81093f1134a00f415f82c10b7e3f2487b80ed0aaa156c29390e921a21bbc71283c3096a) (ReplayFast.packedGroup 6 0xb0450440bd801242c405e90dd09ea475ca4694130bce43e48738713025204e47e3853321ea0c3414890c1112e066e3009060817b002485886f51d8202f487381412866141c7e3819b21ea08b4442877d1c720bc42d481150d4a00442a6419b8a0e05048fd40bd801242c405e8f750252138c08e8139143a15ac7e3884121f247c418b93b3045a43d2019c009216202f47ba80330dea003c03a90610a164b7496784c1203e43f42df81cd02ae2182094c0092162020487780bd1eea04a414890c10336136427190dd23ae523496e86010bce43e480f940d20c1066e04090ef001242c405e8f7502520a4486081db0066017c0488841107e47c43be941d21fa0a6480f938709ea43749e08e39017e066a14cc08121de002485881290522430405e8f750066017c0ed8091108a474c42091f106f6392411782b30d5625b4178934883b7074c96e901e82530204877850b0251066e178856b1f8e43e473293b321e904a604090ef001242c405e8f7502521bd47608b0f13fa04b47e3804f017e156426084bf005615242db8659240e475c86e93c1110a4b742ed901f0bfe43f2094c4d909c64374a4691d725624b743f890f90bce418480f940d218102f6036813d05264f1a040c009216204a47e3804f0272066c7ba806d01021364059828f257a4bc474a80bd218102060368009216204e4027870d0dc61cd449e893b23e21df4a0190dd09ee02cc058828f218248c49fd8080833704a47e38009216204e405f8e4521ea1b8c0788ec3006613b44b09657127a24ec17891f10efa231c11782c50576525c2b590dd00f24a2a094c0f100123b0c0948f7500be13b40968a45099904a600490b100da04f42868049001242c4059828f21824af49789309017b43f48308e41203d020680f81db20c100e627b86151c9d002600490dd00723dd405e90cf0e7643bc0948ffb144a43e417c8081023a04dc4598fc6810302f486780391eea002486e873b009213dc039832b044e093c040412980723dd400490dd017a433c39d90ef0336439c27b82f7266626dc09488951f8e22c49768335058243d20cdc0391eea002486e80bd219e1cec877870d0dc6066cb108ffa833700e47ba800921ba02f4867873b009213dc039832b044e093c54a813f2d1a0a6205ec0391eea02f47fd84d321ce04fc0cd44d3817a3fec01c8f750012437426990f9291a136428189f521de4f8c7e344d3817a3fec01c8f7500124374389850f13ea3f1c0218137278a43bc28184d28a1f002486e80391eea01cc26c84e723d643ba0cdc0bd1ff6010401c8f7500124374a098a3321de066c46388850efa06cc14ad3f920c1066e15982c1057e43d47e38555288d02f600490dd00723dd4039832b044e093c05e8fc70086066c08e812921ce13f48f68080833700e47ba804100124374039819b21ce397c98290ee833700e47ba80bd1f8e019417b80f100124374039832b049e13f451989df028a43e419192c31656224c8f8962321ea155459684ad165e18549c240bd80ca1bbc01c8f750012437415f8ae3024202ec44281c90efa14c496190e7014f28cc87c403980124374019819b219e029c877871f052a13a487391e9282641847fd80bd024a00e47e34295814e43bc0cd90cf0dde00cc02f800921ba26947e380bd1ff6504c87381311d8a389479590f90a4e14bc159931121e902f609280bc814f066c86786ef00be002486e870d09d627cc14a896321ea0bc405390f8833700cc02f800921ba066c87786e30e1a143c961933321f23feca4684d909e24ca4873450f8066224c3be91f1119e5184b1184d91f8e4bb487a419b8012437427a86f50e3e017c0cd8ffb2826523487390f902624b0c44c8e272bb24ad480f816720c1066e00490dd09ea1c7c01995d920c239b40a7c7f1218102f617b800921ba1bbc05e96230e1243d4159819b052a43bc988814f21f2439c2748e5c852b1c3427586050ff1053e041800921ba0cac113824f0e3e053a0cdc5270aaa389487340bd85ee017c7608885111a1df495a92c304a61c5c87c870509b213a48738b7f099e50fcb0d85530b4500e602082f715c602ec0cd88848013089c05e803909b200247ba803309c6137c87390cf28661bd496e8fc7203e04ac3f88f750656093c860829703a64c9470b90f8801300e426c80bd0e3201ac00490cf0082136c8738ecf254e430414a8893099747c419cd41d14a10a5612987f727f60bc47fd906100da4d0c97840098072136405e871900d6012470686f50982149c2df84cb023a4af496e90fd203e00f42ff888511121df442888b10fee4cdc7fd813700da3f1c15f80d9001221840e580b5052a43041f18338899702f437a803909b2012426085bf25e24a9c95e92dd20c2430487e901f007a055c0e78860807302f4195822709963dd401c90e70a2a143c86784d1286643d41748a4f1a01143e05e84cb1eea00e487385151d9e13145a285ec899702f438c806b0066143c87384cb1f8e269409594150dd2397417890f5276643e2287c033017a1c64035856b026243e450e871b108220fc8f8877d2c46094c87a82f125c9132e01980bd2866433c37784cb107e22144718717247638f47fd82b30a4e38ea265c71900d61df496182530fee43e41788ffb0ef604ec05f8117278201d496840bd80d643bc371850f0996))) (q (ReplayFast.packedGroup 6 0x42340908ffb006643bc80f8ec11eea00c404981a321ba049c26c84ed288a47cc87385d70a8250fc7274127a13a3dd487782910516049c39290f885233dd484e805f052243ba0d1cf750126427402f803321de407c01884e503460a46873813128b5068e01990ef203e00c409c908d052243d43b7812b03450a4602a949284d343f42bc90f4824f1c3402f805505f2258ca0a86dd1f8e43d42ad82e3175d024e01990ef203e00c409c908d024e43d404990dd0ede04c409590e7034750dc7e34093806643bc0d190f90e0e049c87a86dd027242340908ffb203e1cb4134828b0e6a439c4a192b50125068e09390f5006643bc09c908d02423fec80f92ab0e4e09c486081d305224374134828b03450a46272870b11225932145c4f10741049e0908ffb024e43e40edc31d2965049e01990ef0272423409392b51286076ca4190e683b73a2cae14127806643bc09c908d00aa407c093809389da04c42b581670126437483081d3237e430209cc1211ff600cc877901f007a0024371909d02723dd414890f503b624f48f89461118e17fc7e382b321fa013c2ad8ea9175e1ea48738e3721f1076e7ba90ef0516076c86e428b80124274877872d04d20a2c396831d25c90a467ba8009213a43bc01e82270656588c44691f1256a24f40ed90dd0e5a09a49d48a590e0e418487c92ab1ada527a134c4d90741076e27294628273002484e90ef027247c449e81db04d243720edc07727cd04e6a3088c72c463f1c15990f50ab64aca090c12102723dd427b850900d504e609084d902724234004909d006643bc80f803d00b6049438b949b03b6210495a8fc721ea47c44a18ea90bfe43f43d4828ba65e43e2090c139211a002484e901f007a048487a962323e224f401990ef045209a6371870b0e65076e01990ef0272423480f803d2c46223495a8009213a059ca2c90611c464372090c139211a002484e803321de407c01e81db05f643e439382f10dc60cac37d92ed1f8e048405d9461057e07244468527256a12fc007804904d247447ba82a102ce0f1483041db801242744db8fc703b608a696090dc83b71c2c37192ed21ea4f3cb11413981e200cc877901f0e06076c01b80311f8e3dd409c909d05ee4ccc3be893b045243742b690e70a12254209cc70300aa3b0409c41db8e06015476081db1eea0a2c09cc27300e2384c09c93dc8517076c7ba870301e200cc877909d05ee4ccc449877d109e24ec11490dd0ada439c28484d123e6254487a85271f8e048405d8ee6845300cc877909d0e1a1c0c1958ec1152201cc27b872521f20c8c114828b0e66297436f90f50a8e43f2145d0c1213a00cc877901f20c2390495e90fc84530a2464041db8e06015401990ef203e3b04092807d03a60734860906103b642749998899256a598cafe90e709b213942a690dd0bfa4ba20edc3c504e246fc03d92710273437439380bc80fb01f426c813921ba13c40d1ca7521cd04e609280550ede15b487a8127a926439a03ece11213a04948f992c121ba1dbc2b690f50a9e439a019d01f00663fec09390b10272437427a873b1eea00c40929423213a0024846805523fa511403e85bf20c207340ab8e6d02ce4304420828b10ba4d043d24139824e42c40198ffb0dea407c0d190e72866141c7e3803703b6427411484bf23e6003c09c908c8453076c84e94331f8e02ec09085070dea149c2a790f51dce214c446857b21f24c9413a822d2119076ea198fc70a0e1c64004908d2b8647cc87a85270586580a0d1c0332cb9049e0198ffb203e08a487381271eea1cec14c41278a16407c0198ffb0452439c09380830ada43743f892b1061a1fac86081eb21fa266c5744127824e00c402d829104f6430484e81db0116068c83092b1053315b486e42298a163feca1987f11f8e430401b82c51eea076c14c828704f642341bd822885331bd414c42c58a161bd4149924f0c522562114d09d1ff6016ca198fc72cca210441f91f10efa08a4117822d05661aac87a82531e0e0c0a14cd32507ce43e4094c57b21b902f62bd90f880d743742b690e68067407c035807500da01e403b90611eea437484e81cd02ae00c4019908d017a42c400782870f4a0dbc9f482b327a243d428592cf288a47cc56290fd0b7e149c87c86e502f24bec4a4885e817b016428592cf21fa053c018837f1cb20cd4873406ba03e3b0405e908d2862015484e91fd21ba01ac285944523e6176c87e812921620a64146828b1eea430401881db06fe0cd487382c515f10cd60ed94331f8e04ac04582c5908a474c1f59100853302f484680550a1651148f985db21fa04a48588ec1286242748fe90dd00d64fa4159829921f259e48739433152a3f1c2008f748533142c37a93248253149c2df828727a22b149f487a521ea43e4159836f0dca1d143ad86ad129502f680f80bd213a482c858812921ce50cca098fc721ba04e615f803d0e2a3dd40958061027209fc86081db1c5504a680f80bd213a482c858803d0dea04a428587151eea04c409c827f2182076c1bd82990bb612ec2608527009e3f1c15f82291112223442892b524790a6680f90c106f63dd411390fd073a39c4575806103d64ac486e41398e2a3dd439092710fd61fc41d190fd2182076c1da4129a41604742c390b10a161c547ba815525da508c87a90dd0dd2) (q (ReplayFast.packedGroup 6 0x6249dc934b1ff5020602c92b512861c3401884d9275101f602c92b5128600c426c800b0ec258d487e4059806213640418059211a287428290e7010236c202cc02f006213640058703284a0e3c14190b114c23f1c02c84b70aa2061487381cb294d016600585dd28bd00be01884d90016430401786092162423410f807d00b23f1c16d818f21fa1b7c04e90611dba04b42a8814701d504b67fd90e70ada13cc86e407d8e1a00c426c800b107e4ad43be894325fa4dbc83090fd02b20e5202cc05f09b258e40b3402f8062136486087310106002c19580591f8e00bc84e829f0e1a1824530908d256a51c4096402f805e00c426c803321ba0184a4d908d024e01dc03d8ffb20c2074403e405980621364005820900660162104c32b0e62020c860909d053e1824846821f28e243f436f809d2c3e05e68308edd1ff5016686e90c100b2049c03d817880b3437402c90f9065600c4398808305424aac7fd856d02cf14148734127820242c401990dd00c21c2c01884d900163b0438181272182016487c81671f8e00bc095876f011e43d495a8ab512864dbc87e8761031e1e343c5855705aa205418d877a82cf43740b38179a0c20744385803109b2002c2828b0d21ce43d44488af882cf002c09cc0530bba0774916412d92864dbc87e412784e25092080c03321ba00c408090f9062a4ae4137908d0a0a439c2b68ffb28b20474096928b1f8d040601990dd00b300c428289f6806713cc018c00b00a6177490789f90981002e08090dd024e016483081390016430401890b1006643bc80f816721fa25a47208f75213a01249c7892921f205244fb4167824e040486e800b218200cc877901f257a176c7ba944509ca593492b908c824f040486e800b218200cc877901f09b214340938f7480b3016409cc03321de1b8c36f908d2c5e43f202cc10121ba002c860803321de407c09c908d2462223495a805921fa4af47ba84e52c99016600590c1006643bc80f8139211a48c48f8893d0202437402c8031216225a49b78f7509c20124978814921cd04e608090dd0016430401890b1006643bc80f89691eea0a149a741018016430401890b1006643bc80f8ec109e604048468a81288a42742ed90fd1c820456b1490608203016400590c1006643bc80f86e3279e48c202cc00b218200c4858803321de407c760870b0e1a1c1c86e909d21f213cc5408e231c164e3c18a908d20c2179c7ba91c7246201740e6815707460402005c031216200cc877800b00ab1c2c09c90dc801700c48588ec10016427413b8059211a01543818245150209ac12490dd00ee0b447fd82670179016602c87ef21f9016601890b10016427413b803321de407c2ff888510c6082c02c8f750092082202cc4d904ee139486e933f2606382c71690608017407c10c800b211a059c02c8f7500be05e4008800f009e3f1c3f790fd0bfe2214446877d256a094c50e933505e2047408a8ffa82f30864005908d006643bc0b380591eea017c0188ec302f23f1c10590fd0dfe176c26084f30a0a4374873856b0ada279cb1c420b806643bc371820b203d05e6005908d006643bc0b386e3203e05e487e820ba3f217fa0bcc03321de1bfc2ed84c30982154427990e721ba0204b2e4059a03e00f401890b10092143495e828f0f8607a49a780b5142627fc87e8ffb20c201647e385ff0176492a0b3c00b211a00c4858803321de059c7ba8049051e08220b3c4d9006643bc12780312162017c27284ed21ba439c0b38011001e013c7378fc702f222143be825305e250441814179a03e17fc116826882cf00c48588ec11e7e43d40b382b3058e3f1c4a88551028e1aeca3594eb2132175ca1f84d482cf3cfc87a803321de407c01e824f1d82231c44288890efa252412982f102ce43e41818a770516149c35d84be82cf1c943bc84cf0d7a17f42a6400b806242c401990ef203e3b0402a870305063a141248fc7056600dc0bc84d9288a47cc2eb852704123dd427290dd001650fc7278ffb2c52047c05d906102ce4a4c06c420989b207a405a895900e6439c27090dc834701cc0354179806242c402a870305060924760824b07123a147e3937321fa00cc877901f02f23dd42868cae82f31b7c02f80370e6e095449d894307461df495a82530122023c99a82f10396073408e8ffb20c2082408841398e1a1c1c84e90f900fe09dc95c4127a73e5932090c13d016759748734039a5824272018c0b30bce00e486e81211ff600c40368139211a1c0c02a803321de407c28692bd249e185487e80b50dbe049c13990e7213a138473192c524d502ce01c90dd006204e4846805502423fec01990ef203e143495e90fd024e439c27080b2824f2a5409f828904e64bc4860909d1c824182059c03321de00c495e90fd0dbe00e486e870b0e6a04e484687030062493c2df850d02423fec0368055203e24f449d885d024e092c05a80b3269e0dbc0e5813720c23f1c0ab803702f1049e3be803321de00c495e90fd0dbe04e4846850d23e6149c381924f0b7e00e486e870b00aa04847fd901f1d820a2413990c1213a0dfc04e822b25be41847e383a303be1acc0e190f504163bea049c115041255ca01cc031027242340908ffb203e1c0c548872d213a493427b870500da015401c8e4f016a179c300828920c2225c86040318272) (ReplayFast.packedGroup 6 0x38f42938031213a0024858805f006a239435a8fc721ea012c98885d521f250647fd40158062427402f800b219e016415e901f07ba00d404196610122023c83081cb023a056495890dd00fe439c6d88d1f002a33e43c085e711e249aa03fc00b219e144419c807d911a23ac4458e3c80b300c484e800b219e00d426f90dd256241843f581d107560ed487e40318016433c018828104ea09ec13f8f75211a42c4860803500b2137c27490dd21ce4ac4a0990611ff607441d884cb1081016602c901f0016433c0188275211a1bbc1408f75006a09fc860827b2162088403e90dd00c226947e38085108247048f88e3d2c461c2403f852721ea0acc87393112cf1021600590cf006a1c5cb30817880ff002c867803104ea4234377827b21620a047ba807d21ba01844d28fc7006a588c38490f5056615549888e3b013901f600590cf00620a047ba803504fe430413d90b104ea423403e8841108647048f888b11c7a588c384852721ea0acc988910121f2120c03f84fb19a501fe018827b216209d484682811eea439c09380bd05f60cda03ec059203e002c867803105023dd401a827f218209ec8588275211a088438b96611ff64184a098edd21ce27d47e340598016433c01882811eea00d413f90c104f642c413a908d03a6079c44692b507623fec01990dd2826439c09384e904bd00ce26f964c80631c8400590cf0062407c0808f75010a423401990b124163fec02d87f121820af426c84df0e86437437994ad00fe43f4ae88ae8806702148468059006604047ba800b219e00c480f81251ff6504c86e84df00c20af404b807d2181021602c81011eea3b0404290b1025604947e38ffb009a01dc9ef408580b204047ba920b1dc23fec08f8fc680b300cc09181011eea002c8678031203e00fc390805924163fec02d808b108247c43f890c103ce4234288931280b3048c0808f750016433c018901f007e42c402c8ffb010a23b442483b0810b42c40198721010a43d4288937a810b04047ba80591ff6016c0918031203e002c8678ec10dce1fac87e8a7d189639c429a84df211a3f1c86e804d00fe4f7a02cc033024604047ba800b219e00c480f803f0e423b7ca0983a321ba137c030808d108a474c09187f121820fa48804033a1ce021495590f900b215ac0194085a1ce04040938f75010a002c86784e90246054c7148b0e810b00c480f800b219e04047ba90e709d2049c04290c104be4234091803f24163b847fd8fc700b602ec298808d1082470492286af095d049e8738f75026236c490590b0810b04047ba808520c2017400590cf09d2048c018901f007e023442091c1189601f2091c1011eea00c480f81d3039a430404290608203002c8678031203e00fc3908ec127d64bac84681011f8e049c7fd80bb025a439c298812302ce42c49c790f9031e036416390f51496140c094418f8a621bbc4298851129a239cb0b8e4721ea136452541679ff63f1c87381230016433c29880bb0dde0afc0e4412d8016433c28a937b21ea14d41638167025a42c20b3c5150016433c4ac932307fe1bcc86090fd06f61714924412d858e002c8678535007e001c429888d0fd608c487e412782023f1c00590cf1d824fac84686ef00e21c84018901f24164aac85890f9024e439c28a937b21ea14d498f894d11d61fac53e90fc824f15ac093410180e2040428a8ffe820301c48738101024f4c1486e41019d824fac8468031203e294400590cf09b6025a040d38f21f100c60188a311ee900c604090e70016433c7608083006a13a4018906100ba04048469427151651c4860807721fa07446d886eb011a21048e092450a5e14c487a85e31f8d040601890610102439c0a7800b219e1bbc27480352cc221048e091f10d6a491491d90f50a4e0acc98890f90ade02f600590cf006a1bbc91d82b309d2491429386b521ea4c4475090f8806300c42f3872100f602f48e590dc817b3b0403d8a8b211a021486081590016433c04090e709d200d4041822100c20b8468f8fc71b62012c047884103ba1e02040c5110101027605e8ffa810328c47ba80310bce1c8400590cf1d824dec70590f521ba137c3f590fd013a4184080908d26262a2c858807701023fea080c00b219e00d40a788872cc1027639087eb21fa28c47ba800b219e00c42f38e0b21ba137c9bd8ec1010a01ec8608a8b211a0df44cd8c8880fb1fb487e40318fe201f47fd803114623dd48608721013a2c7c78b90dd20c2074400590cf09be32b430f8b84813b08a4390937b21ea020485883150179020600590cf09be00d438b884123e25a1c2bd908d291643e203ec03114623dd4390800b219e3b0403b920b25562a2c85890f9211a0164873941326f6437487a84df00c21c44b4392430991016695590f90ad608a2018c031006713fc86e403194623dd403084d90016433c760803100ee482c9558a8b216243e484687110dde132447789a511e2439c7e391c123e204ec52040318a2202ca017c293051a42c4004908c801700c4005850d1ee9002e005802f25ba43ba017c02f213a00cc86e805921ce01f4846812700ee597203ec02f213a00cc86e856d1ff601dc0808855216101662828030805f00c4282803100fa12e425b8059107e1df43fc82f1005e020c005805301024234a12838f050638248588abf2666)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x250c95a893b0efa014486e800b219e00bc7ba8035002a43bc38b8ffb291a0e8487c872d2caa4272035c01521de002c867802f1eea00d449e91c10db6149c4a192b500a243746ce933521ce3fec1d0872d213a017cb02808e80a3002c867802f1eea00d400a90ef00c23c4449e894323824ad436d808f0a4e04749dd805080d343040178f750016433c00a90ef00ce250c95a964320c23b0c8dc962921b9019e00590cf002a43bc370929d0e6e4374032c01521de1c3401c405580be017484e933f20c100ce00a805521dd00be017909d00e2019c98c901f006642c403290dd002a43bc00590cf1e2224f48e08c4b21fa1fbc86094912201019e01990b1002a43bc03290dd0e1600bc84e800b219e09cc13e908d2182019c78893d31b15019e139908d20c201a400a90ef0e16002c86789f300821b847618f11127a24ec8e091f1248238f435b94610e121324293851d0b5e3f1c159867f256659742594033802a43bc017909d00ca4374019908d04f21c2c0389319203e019c9e990c080cf00bc84e827900ca43740f487c312b202ca019d61d008e0bbc0194065805e00e2019c149016500be017908d0016433c00a90ef006643d449390b100ca159c7fd4065806643d400a90ef0016433c370802f211a249c858806521ba019c873870d027e169429385551f8e00eca024067802a43bc386800b219e1b84731893b1cc208ac7e34065805e423401990f5124e42c403280671ff5019600590cf002a43bc3708e5f00ca439c4b180a680cf00bc846803321ea249c858801521de002c86786e1291a43e44b18067052900ce017908d008e0054877870d0016433c3708735127a24ec8e0877d2c663f1c01990dd00d60a1414490b121824ccc97e8ffb257e4182035c01521de002c86794950f12050c09b90e72162397c7fd40338016433c00a90ef0e1a1b8439a893d238258cc7e3893b0efa00bc8468e39280608ac7fd90b101ee0a140a18b0e805f0054877802f127a00ca017c02f21ba0024858800b219e010400a90ef238247c436d88c70a4e0acc02c893b0efa01ac87a894700fa439c6ce8fc7028603aa03ec24f14660e847fd8065010901ae00a90ef0016433c370804123e208bc46391c10d6e1b6c00490b10e1a0864041849b27621d5c29a83bf21ce16c41ae87870292216c09a8b5680b30054877803380160c44867402f8016433c00a90ef2c5a0024858802f02920482017d26b0bce005487780092162002c867802f051e43043869253006501462d290e68067005487792df25fa0e8c830803183be473a017c0092162002c8678041002a43bc0418ec3005e439c0a48b0f006249ac01988931c720bc41a9807d079d00ce33f80410dc247048f886db0d6e231c28e86630b5e12c4a0b86428063010447888f523e2226c463938d1c7100be00490b10016433c020801521de29a4587813d2cb90056018909d002a3dd40178051211a00248588059203e011401981e3129e3fec035931712b2068a035c031213a01448468009216200547ba8059203e011401981e3129e3fec28a850300d500ce018909d218200547ba8059203e0114019802f0a2e0f6464a906080b30144846803300162c4486740518fe200547ba93fd20c2014480f81570016433c01f80332182073c4748a5080a300547ba93fd20c2145c019802f00624274a138c95218100ce019802f802a3dd4018802f213900ce26c80151eea00cc846804700a24374039871f2ba202d2028c0151eea00cc84680470dee136400590cf09b6439c9928a95013900ce3f890c109b200547ba8031213a002c8678227001242c401990dd09b6439c3f589592c8a43f41ce8629203e0df498640338016433c02080151eea01cc95893190fd6418480f90fd039e055c2e28860802b053c018909d00be002c86780351d86005484680510066224c44c91c1256a23cc04881cb03a6074480f906102b24ac444790dd21fa49ac375867f248a4b9c28e86630b82245a028c015211a002c86780350062427426c84df09d24374873871f2562504c989805120c100ce018909d00be002c86780350066238c47692411092024404781cb03a2047404590612562437493585e702f900ce01990dd00b24ac483040598066437400a908d0062427402f800b219e00d41d593fb12560944389924505e243e49d990f52c6614bc7e390e71dc2504c028d0b11cda3fea019c015211a00c484e805f0016433c01a8ec1124a38e496f906105e20e8c02c88f5109200cc048808f203e072c08e805102b2223c87e86eb25ce16fc0c3838b072601fc045c015211a00c484e805f01063fec6d88085024a144456290b080ff01d4049811080b300c484e92df074638e4178892520c20054846926b0bce016487a93b321f20c0c3878771263642c440f82871989016633f800b219e00d476186e72c0e49142d7962a802b00c484e805f0016433c01a8ec30dde016415e901f002a210441f91c123e21df49208e3d0d6e1c24117941d0cc60acc1b8837900fe439c045941321ba38e496f926b054a0ea42d7867f0a3a20a2045d0fd0de60acc00590cf1c7a149c35b92410efa00c484e800921621bbc10c849b1d863fec042809521ea58cc15d87551f8e051ca7591ed21ba1c6471c926b0d720c042d788d10f0d021684e90f90606506a03fc00b219e) (q (ReplayFast.packedGroup 6 0x497a10cc0f701ea3082105c67911aa237448088d30b0618dc34d420980d608520f3c45d0fea0a9421f87e083c745ac4b5830483b70d84b57412d825a18dc48241c9825606ce8dd895c8363393498e90ae8347127c25088b4833711ccaac418f8eba01020c5d0b52176137485b41818cda1fbc3f48801084a523a0bec07923ad05e6336880482cf0cec50341598d1a0214108414f8a9e4fd2098c67b0cfa315a096c4670b262df2095c65f134104a621f8aa2824f199c4b240f388e2113433980f2824b101472181848247050c15680c8824311ec19f91a8823f042c1914115822a05b40bb8bd4822b2ecc0b78d6e82270e043cf822e822309cc565401d8df21d24020400b803a002a080c01d157903ce00e888081cb007445740db803a263a05ec01d1db902ce00e81b0815f007470340a7803a1f5a04ec01d0315026600e8e76802f007400b4097803a414a049c01d132d024600e897c811b00741ba408b803a1eaa042c01d15c9020600e8ae080ff007456b407d803a271203bc01d159d01ae00e8ac880d3007449a4067803a2ab2032c01d1555017600e8aa880b3007406d4055803a2a92028c01d1539010600e86d88057007401540278ee25af2011c43d15450076505801d0046009c0c0401d803a1b4436586c30daa026454c80230656010452a8459007d01060728343141500fe3308441007319e490f4033887a03ca017c0d71e4638fa016c5fb0cb1005623c8c9c8017113456b40098ce62012000c01521de002c867800109ba437426c80650dc2251400a90ef0016433c00084eb1eea139c87384dd21ba00248468a6d2162011c519807309b200b4300906103664274396961d04e60e849aa8b1f016a044c13093d4805b0054877800b219e00042758f7509ba437426c9384801300b4860800109b2002c867801521de137486e806509d63dd400481df03ca418480f9231110a1df49fd8038801300b4860800109b2002c867801521de139c87384dd21ba01942758f7500e6277c7e3800921624b040a4909d2612407c91888850efa4fec08a4009802a43bc00590cf000213ac7ba84e721ce137486e8a3321f213643708008805b0054877800b219e00042758f7509ce439c26e90dd146643e403984d90dc207a44f189df21623f1ca5d908d0013500400482bf11124274458872d149a0e847fd4001802a43bc9cf801500160004017803f0a32439c8678f75006a43bcb318ffb00f200b402f909d0e5a0142016c015005e002c000803f0a323dd401690c1219e43bcb2190610c0200d487396631ff60244b1c81cb03a63f1c67c8d04805b0054017800b000200fc28c90e7005a42c48678f75006a43bc0198055008224f44a191c1256a1b6cb208d9d011e149c87a8fc700fe36c2020c015001600b48588033219e4dd4877403f8016433c00a90ef0dc200fc86e870b235e00047ba803f21ba018400590cf006a0104047801521de00bcb2486da80830054877803f21ba1c2c0059465219d00fe27c802e805b00b484e80011eea002c86780350082250c95a87171ff601dc0178015007e439c28c81310e5a016201fc0011eea002c86780350082250c95a87171ff60054877893d23821b6c29391f1007e58ccb438fc7211a04ec0269278807f43d42c3802d213a00047ba800b219e00d40208943256a1c5c7fd801521de24f48e086db2c7e24ec920802f1d86076c87c8707007e198c01a80612b72023c2bb85710b5e04aca164059811e014602e819b2395010600a873921dd00b60008f750016433c01a801521de1b8499490e7005e00b401fc4f921b900b60008f7500be0054877870d0016433c01a8ec300b224ec4a1963723721df492092b520c2430499995b9011e0784b2c8ffa800300bc028800121ea00b4858803f213a00248468047002a43bc386800b219e398472f8fc71ff604dc171929680030054877803f213a1c3401690b1005e002c86786e10e6a587c49e893b1ff6470403696331f8e500c09b80bf21ba13f487393b100024bcc2b9403f805e0054877803f0e16019a01fc03f005e002c867801521de1b84a02852700d2439c2978e6121ea3f1c28090dd0ada3fec9e292b305c6423201fc02f0016433c01d80411f8e4234139946921ea00fc2978050807f002c867801521de1b8401d8fc700824234139946921ea1cd449e802f0eb21d14280851321f2437487392ab2cb900b600590cf002a43bc370806b21ea01a4873852f00fa1cd47d18e61127600b401f80411f8e1df480f908d02860b6c14293d5015e0e3c83090c125fa07949e6909c80fb0054877870d0e0e020484e406b805e0144493908d00d643e49c7909d002a43bc386800b219e00bc03e90fd012e407c28090dd0ada195c7fd813d062e1ac43bd8693245501f63a3800b219e010437c800b219e005487786e1280a39842938fc705be1daa035c00b219e249c846801521de1c1c03490e71cc23f1c9e28e2080d3144c01740678a024372028c51321cd00be033805121ba01a400590cf005e3dd401a801521de1b8449e894323824ad436d852700d63f1c03e90e72762598c87a8ffb291a43e4383807f21624ca471b909c80ff002c867801521de1b8402a963d0baa514c846804b1cd2407a03ec06b1f8e0054877800b219e00bc7ba8035127a470436d852700fa42c40a385a480fb) (ReplayFast.packedGroup 6 0x307216cc95f2b190b4616882d90871135606980d11a05134e8f080d317b912762c680f50939134622e84571b69133622e845b18b90eae22d83aa866f475470140db866e1302006c0db0019132e06d88308993036c41244c387c636ca25cd35d038112de236844b054e4bd441944b3a44a3532258c62b1bc112be79692271a5112860698dec893f05b40b78d7c893b21fc718449b87fa56aa24bc4571a5110061f28c8c87d73534701833115450fa6199812887cf3ca48c081c4879f1dec4f590fa878b2a4c688436d9e764c1c65c836c877f16646f643b58b763612096c59302590ec61f18ec88757115c61c43a988e254b21d1ce4d1ab10e560c987988727109c395438f81fe26aa05fc47502b202fc985438b88e2470a1c4c46d23850dfe3b8858b092d0bce3a9802e859f21ec43e882d117e0bca113c7530732089c16743798cf6162c28e922501fe1dc44bb43699966489a19bc0130b790b4e346846f089a3c0c169431d82be0c02188c45d087e47541969162860301ec0e242fb8f6e2b0c170c72325ca266a145c58b04ef1dc49df426988b60cb4a8e922484ab045c7fe42498f6257d2118c65f2a2508a68b5896b0515088619e81a3880a49ba06dc31104522b040d18255138e0884b5982690f7608a406d8231159a09245604269940a0882114c22101b6126c24e936d0ce202340778a052dae26743a387cb0ed61bec13b913e8347068c54d4221860227a20d1c30113d2068c23886930422036c24e82692c19068e11081a3060226244f641a381b608c433084a1093e0bec0d18229058a19d44a041a3846219e417d80db046219840d184a1093a127c4a082e11e4e13cc3bf863085f7088406d82311396390c563816f0cf20bea188c22115bd0c0611880db0cc23b1c188427f8dfe12ea114c67101b6126cb1285db1e310886118867b01b61984250849f0fea250206dc22101b621dc56f82310cc2128424f87f50cf6190a06dc0db1c862b041108adf2a7e036c11886610936128424f87f50cf6233447c8a7313364a143a98673156638fc29b8599146e267c1a58301299e05bc4e340db844208a411880db153d09de8e584d700f20e92110c277045208c433084a1093a127c54d877f159a19dc13f87bb063a27a411085f7122a390c4c4886f116a2b044e3841927310c7611886770942127419b427f846208a454d877f159a19dc13b8a0504fe27a213bc22915121f3c95184a1043e2a6c53996251c861e5c79b8ac084cf0da470e422984ce08c441082290c3e271a133c26704622084250849d159a2b0456f867704ee29cc942899b043e19cc5448ab304fe27a450280ef0f761d1c9f28069122a229c4378e3f146d09de118953f02ee21c4487831c84cf08c441082290c52271a114c25506f2099c56f8231094212749178acd14e608a42dd89e910da09dc502437995be0c9c2128bf115810dd63e887c700810d764a392e4845f1164117433987ca46b219bc1a11d0648442fb43358f76583206dc8211535029e05380db228211ecadb428b8516204218ec49b094219742e442fb8936128417d431b8ed2467218ac457068d0c46250849f0cfa2502186c46f23850c162c5869a820f041c081802a84ff128424e827e860711e4035820c8603126c250849f0cba09aa17dc65d0b92243492342ef820e560a170c49b0942127c78c8940858b19c407242bd87ba38ba0edc3f303b50a66410848684ef244c3dd93e484d3135c86f4249894212749f291bd243908c60d18ad48443063496841a385f6068c1188683049208841348195139509a613481a3046209243418221034252a45474221857a1994134849b094212742f98915121a08842e34231834608c41348277046209a415e849d093e3854177960a84ef27b490c82c522a1068e13482bd093612843fa82fb0d021994170890b03460a6413b85c90b8e06343df816502ee1e5cb0589d92d4e275a0d1c2fb0d021fd415e8665034621ec170886d04d218ac2348a27060226ec741953f14f6548c531430188d20bec34087f5057a19940d1887b144e0b8448588f7046209a424d84a1093a13bc14c82770b92020c0c681a10f760594180841103d50bee30c8acc846308c433282bc8493539c13442318b0e19b498a8adf0b0e19b4354868d04621aa433a862d0fea09a415e82fb04ee092423583f911fa1eec0c693fe85f71fd424d84a1093e242413b890f0f7e17240b789b4846309a430c89e104620bea180c269057a26d40bb8ef913610bee31689c2858b1db43dd82c485df0634078882a85c3128424f87f50d022332162c4a1093a127c33f857d2b0e17c213bc4a1093a09da15ec621158108c623486890fea128424f8643046221dc0c98e4d150629ac15dc46b07da54d214cc7f50d02092214ac34b22cd0a460a78b4b0ff90a3eaa0828b8ade38c2142c521008109a61348a9a8493128424e824884d318b413442838d0609fe0d08e83242217ca13bc1a328d909a6310826884d74fdc2e44269938e099e12a8ac084531a0c11492112b8d097e22083e5267a393212ac49b0942094e332816f2ce64e6a128c36125ad09260d189150be50786226846f2c16124c0f0861705a50916a1585388463128424f86431106080a117c3311d3508b622d822b88820962114c4a1093a06542f942218f2e596a10fc4510f62))) (q (ReplayFast.packedGroup 6 0x37f23a2c4590e891ceeb6b873b1a86198433c869f125a25ac8ea8df28e8b0cb4a1e473badae017432f86792a2624bc437873b17564e6c3098d488e77197c33c9513125e21bc1458bf32736184c6fe4739888253da39bc0d5065e4e8202ecdc500ba34e239ac67b07eb111c1fa423f81ae57aa02ecbd10cbe19e402e8cfb1cce035c3a995eb26da373202ed6d70ef62f44b6b823f0cf2197c34d96cd125a24bc47d8d690cbe4d843d8928513361ad432386490ea653e4728803b0196017211fc7711bb501763e889010a3a19e4159865f0d221a5c389857d01e21314306861d036e168c02e8f2f22aa455c11f88cd0f0642142e089668e6705bc6b143b980b2463a17fc2ff07711cc669c832f19f51cb62c58b4c8e3326141998cd48e2f13ac777470d800a1c34a1a4715966a03fc58347138cf25382388c18d0f311c3e1be895a8e1b1d4c8c3438d871a0b92385c6612bd51c2637895448e0f191496447038c8e18321bac71f053d096630e824d04b21a5c30f844b0e0e02e4afb85ab2502184c1ba87eb0ffe0b74af7870286eb1c1c453870913361ec43af83750fe51c2630e824d04b21a5c30f95f70b564a043098703830a1c0a383c61f0c3a09649408613049a101409295f70d2e16ac381c0b72bda3d4c3608b8c8ddf1f1c37746f981ea03dc61146ef8fa21f9428387fe8dd707447a446e98d7e1b1c3a146e783de46c2372c2331dfa463a371c67d10f228ba370c2eb0dfa0b9236fc5991a851b76956953e8db71984b6a46d986b605b44c045b9978e3a445f343f58cc25b6a12cc3f504b22d44126882116b62d9c34796d72ac61f345828b330b9a12be28e80ff127d0966126853b04b2187caa385931b9a37145e886791e6509661fa88210b7212bc6f9825913361d4c934425987ea20842dc8df31b1a10f436c8c6308b6096236cc3f5104216e433c8df31bfa12bc2c986d901a657acb418bf28b731a5c2d385932dae558c2dc46d99b1a37f46f98d51087a54fc2cc80d306621164439886f10b2235c099848501e20f7c7408dba8c0b181487846d58d2e3a7a365c1170d951b4642c893109191b2e7fa80f501ee3062361c7b10d730e6c8c6922c8bc718742f146b788ae116459446b58a0e266a359c6970b4e173487446b188ba115c61f46af943e552a356cdeb02de2f822bfc6790a3a162c2bf46ab81fe513232bc3312ccd0fd630e83f48c2f115c3da460989922132302c4dd21bd16e608b85b88bff373ca9f8d6a8bfb19ecafd45f7a88a0ba21fac24d07e9005615380148bc71a5c2f145edaa7e2ce22f1d5f72769175e2eb85db8bb61374b5545dba1aa13ac7b545d7a18a43242728f6887eb1a5cafb83f48bab5ab4024818a833f067c579816d167917362c58b5a8b8f03fc58545bf8cfa51222dcc2191fe916de1988baa8b63064c88f458d8e9a031c292457790362074a5092748ae716646e2457188ba24b449b8b31104e0a62128c3f304a115be22e918a8acf3e6c5388f8f226d156e22e84672bb501760dd805d0f3a03222acc557178e0f7c5dd420988f208222abc3e307ca3572203c31326010cee2dc87948137101c19d82330136559a2a9c43d147112be32e84ae8a730d9c64e44ff8cbe37ca26bc65d0cbe37a21fac3f521d101b605892f100da083a258c65d0cbe313a257c65f1bd5100e20187a10f62266ca6782dd2b4d12862c58b5c86ff119c1bf43bf81b6537c5b180db049a12bc250869718b60efc2088e4309fe37d46a6832b198228bc43d886f2a7e36141198248877f036c2268b6311fa0efa250c0db131212bc7218b63049a1a5c19c866109422fac7018df50cf657aa257cb630d2e093419c85a709624b6c25744b181b62d8ca6f84d7022e3fd2257c0db08e211340f685130d26281407792230a660b843a7836c87d71eec7878322877f0efc0ad41878036003c0c343bfab9a0ce462d83bf22d624b472183eb0d350efe51784af17510ce61df8dfe845b095c1fd886881b708b45b184b11ba6036c62d913d049a361468883390c5a2faa27dc75d00cd036e6e984b1045a2d8c06d8e0308ba093427d8d11087e034489e862d1b0a2fac28ac3e502da498206dc4b1045a281407787230cda267434681ed13f218ac04685150f8a01a497285212b36036c2de92ef236d12c66e9822d16c637b428e858d01a64784333887311fe3a4c29c875326da37d425684b08a8f0f8c1f28d588a77114c5f84537863a0c7a299c8a700d1145e07b8b768a1b197c256869b2dc614ea281c6612c2113e6034881887d7197432f8de4863703ac26a8fc8845b37fc5b1822d078a374c286859308a619842208e030cf62a8c1f5869f065624bc43791e12a9637b4065831a89a754fc6fb43c58a06374a116cb63078a164c6e9822d09f63444b6880f101ea4e9c62d422d8a2608b21e2c4f91ba635341e28d4d049a134c6f6451581de28144fc850a8a27229c077850b1409144645380991af201dc3e58818834b0694287c865001914362818d111c0611743308fee8a171f1403b45098f1e05842de422d849a316c1168dec8a0f1d943af80408a07208470144ff9a9a37b427a8c5a89fb11cca9044fb9a220ccc6e944f99a9a0cc46e944f7888a07e227ac59914dd13ce410812c89e31e5c2e644ef835a290c3e7898c892f116424b44d9867a5a3a26bc0f501ee) (q (ReplayFast.packedGroup 6 0x1654af442498492197432f805d0ce3390c6f4424980ba1dfc124453d8b32034c287c16f0e1607d431e863b10e621c447f890f0a7a1fdc2e542498492143c12c86b51a122d7402e876f054a0cbcab787a510e221bc3a9890f125e550caf3869b0ce21e5c31d8deb0d5a172a35ac05d0492143c39b86b51c8609642508b9d1a1e20ac3e8c6790e151cde124850f16cd1ad62cc86790e6d143e3fc850f049237ca287c05d0efe092402e850f0b162fcc3f28a7f18c5183694286450c8e10149b087b11c8611341a586b52cde1f4421687f30d861c7c30647e59c860614721844d110611bc3f294c30d824062441c883185d143e2c5850e8fef1d4c3fb48898b1608fa443c16f2239221671f80d71e41220e33c89fa9103162caf4487f8b1627ea258c67d2d890926258824904b22d6c5498d06849312c433d880700ba2f7c2268e431bd2092468388fd1b4e21fc6298a7f0ee21dec0b78185203921fe7218de9256e212643d886f1f9d09267218de90696395c7668c531b4e5b3c6bd8249046632d2258c4b10b9a12c412c867b0c3a03ac34b85ab1f7a1a6c8dd884890f332ec11f89fb19c912c602e94c30c3a12c402e88070d2e1dec2d1858b10f211bc348821121ca180c404800090f30de4601481188ce1fd497147f78f2e579a31bce4d19bd184664591bb1f9d160e225834b124512c625887f700ba1dfc6f944b18fee350c33d805d08ce1dc44088973106e219431b830f096251f407886110b0512c672184b090cb1dc4b4f46118052184426b486384b2345a430c67910bf46ec118485d8ee2318a42dc92d12021c4a42ac5bb1a41206632f81fd10322eaa429c34d2b45213e2169174909b400460a484981a620c2423c5a321d11e7671f8cee8487016428382eb05d20aac3ce82430081211671f8cf0908716546f1483f9c7e304a418ce3f164512862cc84a0904b197c33d869f103f24bc43788159c7e30423fbc58b0ff201743fb8815089a209447e865f0cf61a7c496896b22d6207a412c65f0cf21a7c496916b10491fde02e87f9089a1fdc12c80eb0cbe1a5c2d38fe3105619ec34f89a701a62cca415cb6701aa345a3fbc46f0fed20964128d50902b205449688298cf208c2412d22518c5207e40c922523aa318a40ecd2f2bca308a40ccc212bca34b240ac96b22d62eac91291d516f51fe63bf805c8fef1f9487447ed8b322bd23f2c495028251f23f0c1cf148d1cb66f483e32c291c562c9872c8df31be438a46ef88a61bba2fec8210bf90a6622e8298824f0ccc09347318e621c6608e87188e27162c38947d78b264f2a36cc4450db117362c985cc845b11cc1164249880a09220acc47502b1049620881248f53118c3d447cd904225ea358c45b0d610efe12c83be84cf1f2413343a988920ea20b3c2a702cd1f1e23988c28f870cf4937438d90660a9c236833d286a112c1c647b788fa28a21e1c447078515a634285688f57116c66647a98332211a3d2c44723211b060e586c08127113c049479f8d065b823c7c45908ba116c611478d88b2116c610478988b2117459a478788ae4a1a3bec7b51b01017602e861d00511dbe2c984a08e73164c5784703904237ca27fc45d098b1dc433094f0895f19841d7c441068d0bfe1f1873884ef119495b819306b60f8443d887d22f620b445f82fe819f162c6e2405d819e0ebc41082771aa20ebc13b805d0fba0c9c212845517e234fc5d584c518410ebe69c8277819e017413b8821075e318c5f98df3095e14ec9b682f31a2d12be32f867d0ea90ebe1d784ff095d143e33e96d289ff0c9c2128bf10fba116426b84c58cfa1e6434d8193125e44246d644af8f9a1a3c2578bde875f2de4193842517e212c4193842517e231548848fe084ef37141d7827706f2376a1cace3f19f909de1d7846500ba09dc3ee8327084a2fc4aa384c5072a3642262c7cd0d1e12ba1d7c05d188909de5b88bc904ee0de45e942778d1e2dc43e684ae819f13fc381845b0cfa09dc26285e70cc21a7c496892f126e45ac437882704060ebc35580ce875f1aac5d640cf88b619f45d289a90cbe17f434f944d125a24bc49b916b10de209c101915d2a9628ac0ab8063075e00dc067850e8e0709dc02e8c2089ff34e413bc4c500ba09dc27f830f0cbe314a355c44122ba073cad842778ede131402e86ab04ee318a145c65f0515131626287870fba0c9c2128bf117be369c6f481930cba3d1a262c77d0f0e19f432f869f125a24bc8b5886f098a2bf43c487dd0c264e6c69344c58f121df43c3845b0cfa197c34f892d22d6080c0c68937104e240434787cd0fba058c5d0876d0aa614745cf857d250a131438147898f0e197c355877c8f0f0174629805d18421df402e87870cbe19e4a898937104e1d1460847878efa017433c865f0d3e24dc413845916f22734193842d180630b420487b11c951e0615482ab0a491df602e876f1a62306433e8ba30cbe1a7c496916b244e1f74691476f80ba371433c865f0d3e24b48b5922518891d8633d823f8cbe08fa3adc3490dc91d6671f8e4d19b51cee1968b9a80bb0174b6b873b1042354402e873b10425b5c6f9805d0e765b5c41087590eb51cde34d95750e6d1d6e3ad86790cbe345c3aa8e670ea64db23adc459173a399c19687531956266cac885588eb3208433c87578cbe14ec5f98755adba) (ReplayFast.packedGroup 6 0x24bc4f5886f068a068c1da43378cf608c4496892f12d621bc19b83b51c7e353439b8d10852b009414a8e031bb657341e78c630cbe1a74497886f24f601743fc87c3082e20741c681f8879f5734631865f0d3a24bc437805d1aa20d1472691671b190a56012865f052a374c1fa8c44852b0f3c01295cd0cbe0fd42c58699125a25ac63689b3052a223c60b42958cbe0fd42c58fdb109a0a5441243cf804a1ca41e747e59c9a30a2381c65f0b1625d2368c10b28fe49ca251c85f1c7d0fd6234927a80bb119493d402580ba00945ef43b188ba115c6d4431787ca128a08cc45b0761017601283f500ba046441095631be50466012870304b20fd434b805d0fc2218c23c869122e21f9436881190b9a169c18b90a716b60ccc68346d18da22d723f2c703004a0fd43f088632b221f92431c259160655f460543f587ea1a5c381825901d600945a68cf301a21c542404703804a017445f95630e06218a45fc05d117e218c012810b1d02369c3c383e3147a184c6f447e58cf6184c3f28c8b1bd122fe431802518a61f8622086610cfa116c34e83470fc23a5a431c02507ea371242dce4d1ac11f96497893710de209c9cd8a2b07c63682308cdc719e636fc33d861089470f8c6aa43f5804a2f7c012805d0fca1dfc6f984a304b219ec6838e431bd217341fa47e580ba11b4012885b0fca0d0465a485b8efe00946f9484596b655bc68347e58cf659bc6298d7b1c863b346f496cf1b4d1b46abe8d088c1b393461343059c9a3f3c6ba4133972a55ec578402582660094348805d1cb617320ddcbf310422f42099c13300ba00943488e5b04b222bc33c860c82671a5c09983050376096402e85a72ac623a40758fbd01aa22fa287c33f13b6016422991a722e50c1602e80250d22396c12c86970b4e1dfc72180eb0a1e0c1436844079d0206f476683f9080d1b4632f87e50cf6238a287cb2316ce08fe33d823f16bd04ce09981bb0a1e55f457a450f84b22e6a182c0d51f7904ce099805d004a04643b693a701e219e442d82308267162c28781bb004a197c182813310c610fc5b38333137236ea099c65f1d0203c44318b67066603543688132860b143c0dd865f0cf61a7c49b8827060a211421f83e905320f8c5a348458a1e197c33d869f125e21bc0dd91e11089143e0dd85cd0a1d1b3e0de86ce8a1f143c0dd825901d61a5c46f48e381a61c2c686450f83762d440dd82590cbe390c471882b0a1e2d82471c2590cbe19ec34f8899925e21bc418484584b22c8a3f2c82b0a1e343a1d9ce4d16310c16ac88024837700943488e5b00b906de3938641036e06ec22991a7048504964378844804b00940928b78804b22640928bf3004a049402e882117a211346638b8c804b19f4092865f060a0ecc12c87ed0d3e24dc41387e517a62bdc0128b9c8fcb19f434f825911c601721d9c12517e604941d9830500ba1f94471c92d22d638c40788937104e11a45cd8bd1287a10fc1958571171a383c5e248af9c7e2e6a3f2c125076624b449b8827060a01747a08bd1178a2cc45154305824a0c143f681250daa0c165f983b3125a017423683451e620a9c219892f10de390c3f2966f1c7e0c121d9c67d0cbe4df434f430597222e5c5c98445076654fa092c05d2ac604944578757024a01742268cc71805049602e9563115e0c1412c8697024a166447188e901aa23ae075848091d3345c472c82119f5238e092830504b24e0c2cc867d0cbe220c34d48cf92be55ba092c8af060a0494463cb51118720845b348bf81ae2c6c4108b24824b0c1412c8b2300ba11b42268e4301d6124c3d08125033e5b02457c3050b9a0c1436a489b84ae0a7244bc47324cd2246082810900551b861fe834304ae02b4ad943678dc24dda182c89100ba0d9cab183050eaf31144108c62860b0174ab1867d060a1d5c4108d171c7e21b48b5922722b6207e6dd818d0faa26346624757aac6376c33e8cfb1c7e21b48b592270d57536c6cc818d0faa26346534305aac619f418288210b161d5a182d5630cfa1aac32f83048d5714ec19f867d125a24bc8b5886f244e1aac2ff80931b351aae7188d9901e209821b3c89106ce1aac40f88288d5719f444b8231125a24bc49b916b10de209c35548978cfa08c4497886f1c7e33ea1b3c82900ba558c44b889b06ce1ac449b8827125e21bc220939b090e0f8c3098c3686cf017419f82a708e6114c13080f10212216c080876d193a48148d4836704c6090a44dc89711223112049c3f30125225e448805d112e2266ab1805c912f19f4118892d125e24dc8b5886f104e225c355c6ab22b5225e33e892d22d6489c32f8d99125e21bc496833f1e82098472681091ad604048c048938cfa5b3a448c72900b9223e33d834508da59bc118865f111b24bc4378e4d1859222e2c59352910f03c43894883925a24bc8b5886f244e1e7243cc19308c2221a3fcc92d125e45ac437922710891fde7268e3f180d1f961fc91648f8724b4497916b10de489c3b7ce4d1ab91cde1f687c2871b032c1c6424981e20dfa02ec05d0efe092235ac599166518368dd8fde849309246a1824900ba3544721865f17563524306853d166518365d5867b1c8618346108e5714fe530c356c58b10f118365d58e431a9219ec306888919a918367218d4917560d2c3068ecd1a425b3c69645959c7e)))) (q (q (ReplayFast.packedGroup 6 0x19dc34e892f10de38fc228865f0cee1a74497890d10de24b40508bf119e90f9e67b83c190c238fa1d9c6770cbe49b46e643a39c7e2c821c6c3eb04610aa671f8c0e846308cc32f802504622d8c33b869d125e21bc71f83b2846308cc32f802504620e34154423d847a01da1c6c12b004a0d9e349847d268e4b449d381ed089a3ba47178319078108c6119865f004a08c4154cdd30cee14fc34e423184660094154823085eb0d3476542a98cbe19dc34e892f121a21bc4968e3f014239347218ce08463197c33c83a3046224bc154886f1fb612da154c92d125e45ac437848684670bd415483eb0256197c01282331686579457f81ed08fa1a4c96893471d460f9c75e4233825600941b392d104660d24653423388fa07b411982a702160e32119c44f12a6329c11984090985155e22787b11336229c3af8efe89874aa414b4367804a070c1b384c30332418a261cc31032a418a1f5c3a902550aa601284c305510d9e32f858b07d50aa632f82a90cee1a74497886f06cd130ea6f84c28747197c118892d125e45ac43783a3244e1f92261c02502560bd426185570cbe19dc34e892f10de16ec59f4557804a04ac26185571cae197c33b888d0d39155e32f805d1031130e50d8b62890f48943f242f585ea087c09542a98cbe218415442f58cbe0bd433b869d125e21bc1b385830d650bd601282f4844b19f41128230875f03fca0743678b7635a2050c5af273207d40b780a085eb2d8c414865f125e21bc2c182a99c9a359214ac2ad112d068e641874518e904ae0d1812b0b320fa4350412b8256068c01282951c06197c33b869d125e21bc0958e3f1a2d0a5632f82a905ea380c33b869d125e21bc227844103f24e64065829508aa115caeb86b1169236bc153810b067e07b4a6b8ed506cd0a56220869d126e209c497886f090e487c1ee83e306561ec414a8ca085eb155c17a86770d3a24bc43783af08ae1dba17ac4d105e90aa632f84c3055219dc2dac3ad0d390aa63f08c5d010b0d8423a81ed193a0aa42278f3b0109130e261865f0cee1a74497886f0b763632261c65f1b0e218472642f58f6a361a095c1a305ea04ac1f4c92f10de478217ac1a307d21c2c17a865f160224bc4378fd30f7e16d43ce439b886610a41cd43e98e16068c012873707d2344421f84c305311df617f8cec8e6f0bd40d180250e6e235c4378e3f1a211cde39b87451a211cde32f8fd316021eec497886f096e1f1c71f8c708e170bd40d180250e16197c39b8fd30f7e1df45a3481d8692102414a477d8cbe3f4c3df8b01125e21bc64f834908121ec414a47378cf60c6c17f8db28e170bd40d185b58cbe2c041d6c92f10de0eb40ed43e98cbe23744698b0085eb068c32f82f50b3204ac1f48937104e15bc67281a305ea04ac49b88270ade197c2cc802508fe047406d85fd0f7e356c0958937104e15bc32f8599277e1db42da91e3192116d60958937104e15bc1458d2085eb068c012870b0e6e2cfc32f8fd30f7e0bd42da843f19c916d632f8b01126e209c22e94f10eda3f4c3dd867b068e487c1ee832b19ca1d146488d5b0336348217ac4410cf6197c22e921f06563f4ca78876d160224dc49783f50a5a30b464889c10efa1efc3dd82f51a3221bc3b691e310a90bd622992170fea0bd46ad88d108ea0d643cd85b504ba141a39bcd850e1719ec2b7831b91ba234c11841a38636068c6ed47039d120fcc3a591771df914fe497886f0eb1106671f8b1a8347197c01281a30636036cac7869d125a24bc4b5886f18da2d449b18165083236640edc7b103b510660e48d688637068c18d802516ce106441585991c0619dcabd870b1c86343a20ccb670b32197c1df86770d3624bc437936302de390c9408cbc8143172420c80a0891f1efca88431b8346162c18d848f0a7e197c33d869d125a25ac636892f2af614b49c18e4319d514fe32f867b11321a72296c90d10de197c2d7816f03ea564c29685c8891f0c6c247865f0e061664529892d125e25ac4378c6d1c9a2d1c59f87370a7d1c0e247831b0e0619ec32f8699125a25ac636892f10de207406981f524512076247831b0e0619ec32f8699125e21bc0699363039207d40b287c307da5ad23e1ce431b011c0e33d865f0d3224b44b58c6d0e062d1c33d873713f62cfa381c67b0d3224b44b58c6d168e27ec29fc44b08de2ccc59f959707da3a243dd936517c61ec473987f300f6274a18dc025063512de71f8cd0891f19ec32f802506360fd434e892f10de2054012831b0cbe19ec34e892d12d631b41fa8f1b18790c6e5b183bf06350fae6208fdd1b290f3e1a1825707d64a3219bc7bf14290a5611986e524a20e72042c3f30f623ce48c68067010a2312138c92f10de39343e18c2e83470a540d18271066e376a1c6d47b07cd0cde33b865f0d3a24bc437846f1c9a38fc6c68d1708920d2c247427183460a5413886770cbe1a74496896b18da366433b865f0d3a24bc43781ed1c9a38fc3818d6919f6460469c42718cee197c34e892d12d631b419b865f0d3a24bc437879d0e0609c469643378cbe19dc34e892f10de07b47268e3f066e0d149399167096e339219bc6770b061c0c66a41a3804a380c0128dd3004a0cdc0d1427182160d14237844b054e20cc29f8a790da2469c8d28ab504e22f3a0d1c67b0cbe36cc2c5823126fe) (q (ReplayFast.packedGroup 6 0x20f2306c6ed062e0c54228860d025636442208a53125e21bc9cc8bf11b411bb618b831508a2183409580251b46370422b83e3147a1cda308c3170c1a04ac01281c30ec2184218bc315075206c218ac3170c1a04ac01286ed062a036a376c1b10dda1a4c0958317004a198416281850ede4d34497886f0a7a07d23b7cb63077e127c26a80eb1f5d0c5e30681b10256009437684c30ede0c5633b8abb1aaa35843308441062e0c523b7cda30cc235dc30b8dc08ddb183401281c302561bb43b0c75920c51bb66d18c511aee224c3088e431bc9044e37681128eb306640ca8c348e971b7c596473797e23792306c1b125b6183231bc16d02de35d2306c1b1043e04ac0128661270618449a6892d125e45ac4378e4d0c1918466e087e118a118366b095c70c1906c609581b11be50ed622283e12c2906c609581b107ea0ed409580251bda369c1cac67b08c61efc1ca863514290ed609581b107ea0ed22b7c12b1b890fd64108dc4876b0ed40d8812b07ea07b423a856f08a20d8474483f3010a0b5430886610d865aec7e9456f825619849a6892f126e21bc413885b0ade35ea0d8c025025618dc9c18ded0cc2369c0cc84630f7e06c453f8d7a85ab535c3dc874b07320b548bb4637825600949c18ded1c86314c6d38de908d214fa247c8491de10fd6629866107e90fb60958c52876b04ac0128dec872b31b40cc848e860b0ab401541f5860a18da095c025025607d439b83ed08fa0ed41ca922f0aae1d6433b865f11011d669cd8e3f1a190e5696d858b07291d566ad8d2d0a5633ba2d8cd2d005e33ba1cac4410cee27ec1ca8d5b0a760f8c0cc96151b010ed6095802503ea1cdc1f68a050f7603bc3b6847d08fe036c96d84411b661e1c1f183b5245e155c4cd8df51a224c443a381d919561dac041832b1982102473f43b58cbe0ed46c2886d036224040c6888707490fb60fa812b004a1cdc2d8858b0cbe1e7c1f645b198b619f43aa922f043e37d46d9816f07c616c23aac67d10fe361239bc47f078a19dc410865f0e6e3634917858b0ea91cde33b887e8a5b0f9421e84848a570cb412f451387c60f2a20bd16d079710fc22c8a3e85c30f94b63423f87c65b220fac1f5047e197c0128dd319f619dc39b426b8a2611f40778a0525a20b84a0383cb1e7507d6229823f014200946e9867703ea11f42ab8d69019e27ea0fac6770cbe376c5f887f51b9a16bc0b7852d125e1a6c20b81f50a6214ac13547379c7e21bc49783b28beb17d449646ad90da244c72a423f804a08fc0508367098614f60778a050e461a4c226846f03da4b6c2ab85330a264b941558f3b2bce32fc98344c39cae0d9a11fc0250142130c72186ad0a7a19dc32f823f0b321a6ca4c88e2847f19dc32f8b2316ce2d7c418823f0fea105a29ec65f16c614f46fa46ad9c8629fca6187370cee1ab239bce031a2237d42c587608987028472b83bf0cee11bc32f8e4317c6130c20287b1133659bc16e839d02ca2c542cc869b125e21bc9b144c38cee130c2cc865f0a7a27ec3e144c38cee197c5b38b3f16be1fd42dd89fb082f21b426188708767033c34d431b84322cca050c0a1063631140128dd3019e065433e865f0d3627ec3cc892d1ad2107c91783b28637009420b80250636162c33e865f0d36220c04ac44d2842497c90686450f5a0254aa14487910238fa18dc31b082f316c2c583ed8cee197c34d89fb125a24bc616886f121a48bc243431b8e6e38bc32f858b032a19f41ee869b0f3224bc20b846508c221bc1f6831b2c2a20321f6c3ed29be215239bca1b077d1cc64408814872b197c34d892f10de27ec71f8ce4863739346ad40a1804a04acae6865f01421cc418d839518c6376c68b8e3f10da21c48b5890f144e107cb3f8e431bf90e5632f87f5072a1d5c40a8e4310da21c42618c54872b197c778887b10de0e54721922f0eb10e564378e3f0a5a343218dc65f06361a6c497886f072a20fc22688fd0ff10c6e32f87370eae390c18d4737832a11a43cc4731ab9a0f14688844d17e222246fa40a1804a04ac2c580a084e305b4a1740a1ab9a197c39882710eae390c18d8c570d3624b4497886f121a028218dc65f18aa14b49a942718cbe065434d8799125a24bc20b846908c245ac43787371b3609c4110831a8e6f114c5f88f1b2732373a398d5cd078a3c6c34d892d22d636cc5248c5a84e31e6423482708e17166437146d5898e363a2d6c4c70b5a17ca359c58b2da515de0cc87bf2305151e46091828a7f1efc79a44c3921e59fa1e0c84f133509c6138869a8637489c76c8a2685531a5c119c5a70b9a43a2118c731141d04ae119823102560094220865f05524b6c18d8a53125e24dc43788271c7e39349cd92af19b248bc675431b87821df433c831a85531f8432f82a914a624bc4378e3f27361fdc9178c0c896f0fbca8342a990c20aa2119c025025608c4119865f0cee1a74496892f121a21bc2dd853b22d6571c243847d0aae125e9cd8d80890f028462a43eb88fa14dc1d243e7809a0c82119c65f07ce08cc23e92db0a26155c24b87b51a390f9e29d845305e208cc0f6847d0d264b6c0778a050aae151c2bb8723093e4b94ada9032860311f40f682a71e520cfc0859181074a0c0418f438d88b22732119c7e118b508c6118811d0b321b52118c233004a08c41c683e70cbe) (ReplayFast.packedGroup 6 0x4a144cd84090c8a255c11382150ed60634a8c8be88dcf10fc0b686e68a27345423f85270042192c1de8e0508ba144c6c484510f621c0c4cd451388fe149c0108e3f10de235c438882f0cce0f9412f83cb0656330c6a783fd021656ac0c682e0877b11fc29380211c7e21bc46b8873114221b445e80d7087e4b6c2898a051b6e1e1c6ff87bb07c606641de90af1b12330c3d88409044d192e68a8e3f10de235c436916b18be116c5138dff0a26381432592b729b636dc0c687d5131a330a289c7dd2ac636dc2898d4e8c7f18fc63446d18c8a0852326c32d1a2914463228e5a884310b4219836526ed089e1ac842108a2089c3ff450f8ee2241a20bc103015205ec0f54321882e4892010c0211be1090e1a1864c82cf0cfc1538166804300846eb40a58a3a0292010c021198504860d087bf274902963fa85af11963b92010c121100e0ca412183210042143c62f4021814a00846db86d11b110c861908c5f1a2a5a0c72d9273137a38fc6ff8645031a36dc43687bf250a22f44908d8886430d0c22e86890826345471f886d22d6536c102818d01e256ac30f8c591b6d090e194812108ba201c3fa84130486353c19083490ef61dc485f84832159090e05482430692353c8ea896f10de144429c42439a9e0c4468a409b9a9e34546c486ed1b6d00863d8809b04865a8c010817a8dcf199c06b95d510e222ec41c83df06b60e0cac48caa8da314ec6fc93d922b1192e22e87f5064334546a782a5065a00bc37387530f2904860908dd68117114c15382e7233a11ec794824106421dd43b98ac30c96022a0b3d273137a11e408581a703561b4402c8350814b0cfc12b90a102ce0fec0524511819618bca86423da17a42aa116c3ff0f9e4b1c0548343251a095c8508297045a066c082823d005507ee31785a2824307ec2298e050a22194423d812118be36dcab18bf10aae37fc6fc93d91b11144670284530652353c5f8826b1bf2317c912887b10de299ca9f81651b122ac42ab450fa4e611e408581a70356143a052c109020a029401543b988f61442121c33f054e0ee2090c47b067e0a9c22982610212040415e92050486098c3ba812084d7114c0f6826a83f70ca468a8e0503f6194462f845b0d0e558c1338dff1b6e068477b820283f734546a7832d054a035c2998db70e82317c9d392d1140a03bc078818d0f761f2c3b692e503f61e564cd8d888e833bdc9124533a5b648343a08c5e86a302a41a1814a82ff104c1a8417b82f605fc01545118a221914aa8881b0ee614ca1dcc09b077119361fd95aa84cf50843e7920d07fe193432287750ee6099c02087ad17d21ff2323c6470ebe141c3fd85330f2908769de8e3e8437086c10e88c881ef03dc07a8b6c8b0719b4354435f8b0602e2006c35f00191f1e5798333172d1ee633f955e8e771cec5e8479f88a2025a3ced4cd0b5e28023bec47304ae0ff403388688edf47bc5c0476180b20ba20f1c45d10da21bc0f18fcc8eb348dcb0040e581ca133a39bc35b13291cb648d88aa8ddb11641ef835b141a0f2a373c66701ae284465541e7865a0f7c1ad81e68a6f14dc64e42fb81de28140f682fa86532fbc19486379c862f9489e8bb9089a23f430c8bc517d60b4c308d3d916f1160e3368a0286731864169432986722f7c5e88b9b065244f40e38bb9178a115c1ef88af195621b4199832d22d62bd45d585cf2ac62de47418bea89370cb4019432997362f445ef8bf30fea117489e8bb9115e57cc333886d10e621bc47f88d706522eac152832d14220f2a194d16b0cce44f45dc845d0fea19b424d8af5066631ac1ee8a1107be0a8c5e28b8d06522de43678beb0d02147474988cd0ea616bc9b68be48653095c23994db1c620634078898d18f20ca4213809c893744f45dc845d0fea173c5bc94db1c620634078858306562e34308849b1789184689e8bb907be0d6c50c94d28b07199c6558a1107be0a8c5e28b8d0adf0d0c50345398cce552a19cd13d29fe1ebc5dc879717ca54fc438890f0c3231942d78bea81cb393c07242bd854e11cc29c41f5979605dc5d840e58e4a4b04191409581a6035c5734065836204ac01280651bda198407281f508fa28143dd82bd0882369c0cc83e3012a58546bd82c5a45e37a215ec6611b22066404a8d61245e155c6df8cf31caa24747e741f58256019401281b101ca19846f68759012a15bc2208d7b1b4e48bc39640e5a84219d496d8ded043e314c6bd86612bc227ec22d80ce812b3934438882f062a0b846c8406583620af434980e50cb60b147748095089a11c4095802525b60ce429e922303ea1ec44cd84052cde019437e8efd073a1b9c0c18011001e2b449e183a483eb19dc0fa886f125e0fe62e6869a8673009409581b1012a0af434982c50d2e0efc5b183391bca13543e842bd8362025471784710256009433083f90386160c33b87a11c86103c15e4583877e2d8c6288da301d613540c98fb0812b06c4238812b004a130c7218661012a160c33b860d07520af63ac82bd192d18361a689ac857b18dc18a8c2708c20af488e458398a219f430683dd19620d3454240958b060252306cc511b4621e46f245f58bea1a6a18ac3e104e309c472642ff8c220c5c18a8451036204ac37686770c1a06649428bf1140a196c3dd934d125a24dc489882723060bfc6df46358c6a))) (q (ReplayFast.packedGroup 6 0x8c459182a506c622944cd82f316b50d8e22088c316ce50f456e87f511aa059473a88c885631efc43542518562094469043198cc2208422e8fee84a311fc330825101b619dc66a958d10de24bc94286730dbe1a6a128c6612dae094466a8d512bae20847f742b185620c1e5498ce4857b234c90e42b1a50a19cc075899b0ea60cc423f827306aa341c0698fb484e70a943d240c188fe03045dc8af5175616dc22882730376266c23e88a50aae1d4c5ef802f173509ce22c8af5252a3a6c5ef40c188fe07b415e847501822cfc59992db07e60d8422887b1010a06c4461800904622c8c3a9843f0e8a236c9f640c1857a030441092db1b1a031694a81b081830af417f92db018234840968d8c818319cc23a847f07e60d8422887b114465324744839929e60d543b1875d01820ac4062806723fe09cc7a142e58cc22ada15ec2e5167e114415e88c3114a0192172c2cf1ab6348417288211d4a3632172c33107c6122c46a88a3117a04b43db8d8c859f4a143398064857b4a5417f4277891a2d2211ac45b1d6d04060f6847d01de28149d3810125a1081e232913a83ff0684a528ed0835306a454b41b7884e4e52084c141274d040618c9288815f004400795ae8137004470c40218136093401040598a8e52e477240219986016401081cb01360d243d884092d46392c372836301be48bc0c14059813601641a58389013601641a580211cae072c72181851b123b346db8e4302da0e2c3bd8e05015e307c6a396b7256d02be2228c5f08c60d6c1f087f503261a2413b92b706d20b3c404902880b3008404d80af054e0cfc02c8d671b86199c1dc8dd9020209846cb83e106b6042436b84790eda0c7c8d981b71ba104266218c8f256d0406078810b1886323c71840599b12008404d80af0772016419f82a7039604040f686d7021611e400a831f036e0c7493941019b6e0f8c0e581010a7606140b683c10a261bbc00081091016582462f410998c237ec0c983b48203279431c405981360cfc153845304c204140848101057a016401582e5046a330a057cdd7015e3622073c7810cb102be1038edb0042026c0578c5f04d61dec7028d4f0fea10f40e584531be236dc333835b0d0a14743b8816d1c9a097c4368871065614ec45388c9119a22ec0c28df905461b642e09381207502be01083e5040e072c04d845303fa07fc4038bf1030a05b41e088a70a26039c20a86ef0bce0c9c0b1879706920004216842f261e1ffc40093810f06191c05793b3202a1c1480b901b1e22247c3e041ff80420f941038edb0396026c29d818502da0f0473d841506920c1c6a783e5087a36dc702835b03260b3c95b40e783fe34ac073868718d222da0ffc3e5087a36dc1ad80e7032622dc31f81fe840f375c10388070042072c04d8d891a9e0f940b6853b030a330c1fe877b0ee240c231ccdf10c6a3622103c2071c0a4b6c62f42078042026c22986391bb234dc6b38dc317e21f7492f84651b96374434387970cc6065407f8de71e0a081a31cc0210136114c7028bf10fba37fcae3887b10de11049cc8df88783072c0c283c11afe404a31ac6670f69008604d824d01360ca401085778696533a2a3c6810aed143e22182a50a1d0f4621383d08a671a043d487bf0332151a289cbc30386400a1e0c18502da404a183c1850781075e0b681d7060e09c2278c7532a610f060b690108707119caa6409b8136375ca618cc28643101422687a10f620f02183c63510cd0ad68459325210d089e3be80408137089c6f88d1501360c1c19082b518be042c1c192730356069c048835119850e0e33984f11b6e2fbc1f184790216381422e87f506b607cc1958a191bf227e45f8936d08524ddc8d386d6856b089c6f88d150ce60c1c1908db7056a2fbc70284f107be1cdc8ac42b59c0a1a2422e87f5087e489c942887b22d6362446a835b0a5a20b415a89be86430c1c04d83210596330a190c2271be219cc9428c5f0642026c1838e051b1218a46fc953f10da45ac71894db01e206341218cc28643026c1138df10ce64a145f78d8907ca05b466183fd202606145f884271c66184c9488ca483e7115c21f848503e6235a183c2271be20ef404dc2271be219cc18383211c0a1fd4942809a86430c1c6db8d151a9e193422c843f044e37c4339838306422fbc1e588d703e613c2190c2271be234546a783071b6e0c8462f869303da19ccb5992d1034e13e650280ef0f8a501c31492fe864319cc190838387be13c2183cd151a9e0a94326843f044e37c4339851318be11d41c18e050a662fbc70286850ee21fd41528459087e13e446a896b1146204c18387bb049e23241ac879b198514ce3b887f508ea1164ac581ad01e20ffc45489ab06b252ba289cd151a9e19341c180271c0913e629684f1a50a36221c1cd4f0c9a345415285328597042c1a182570ade4a3408f82af235507ce0b6835b03e502ae055859d02990b1e9d987f282ff3ab40bf8eb085733fa4a8441a58ce61d7435187fd095613c20b5c16b034907ce45c886f03ee07cc1c183850c720b1c15c82ca877b11ec4fc83bd00fe109c27c80770ea2010227cc7a31fc90ef6362877509f1089e23f85270042345421f8e3f01ae21b4439886f117a228446b864b077a38143fa845d0a2636dc1f18cab07960cac6618d4f021611e43738d890f62) (q (ReplayFast.packedGroup 6 0x6d612b856f03720fbc0da82ad047200aa2b4c69f0ad224ba16ac45105aa1ae22dac7ed0e710fae219836107d508e611c94ef1325145e19f82a7089e567a235cb672afa345a137c4050a2e0c82017c0a1007200bc1678b79252a390c4cd87b1080a11243d080b9085a11acad3918d0d8658649e8945f124e078c82d826f1eb2413c38b905489f31afc35d87de81ef03dc425402f805e16d427c81bb00d210245c644f980720e4c2da8bd109f22de22dac02f144601922d8c6250aef163c6de402f814219dc1c98039005e15dc23282cf0e7606ec1728bd08aef0b3c5bc42038eae105c622845905c900be22880a10cee0e4c01c92950f62087c03287ff0ea600bc23281e3040621ec2b4c86f0189078e0d08bc4805f2dcc5b8802f16d5028601c81e309fe15a40508577077d028623f85b10a4e02822d8d2950b3701945ed4569872600e40f184ff18b615a46888a5b06422d8a050c0a117d515a627f92951bd9151e33e8f2d10f621bc4224517869602e2289c67b160a560460841e38726078c27f83c51ba64a544cd8ded0ea600bc6888069081614360328bea83c70e4c01c84ff01b6374c62d92951bda197c286840b0f62110496c8d1100d2380c0f181f91982032c3ad450d85fe2faa27fd295057913e633085c689e7163c6264417988a0cb460843ad8b262c121c9cd2105df0e4c01c82ef075a100c20b448b8b361a6a217c6b50e95105e20b8321a9860c8220bcc21166608643308d5119aa233c71843ad87520bbe1c9803905de0eb2003c609000d0bbe2058069082e0bbc69c4417881601a43308c210cfa34e430f8d510b6a34b49938d4c80d31ec494285571336229c322842d0ebe191c03487f30e36205a1d6c3930c5200e41c98c21075a266c3a984510f6220043398d3905de33546a1821f0c3e38fc2d893bd1a990eb669c83ad0c3e35321d6c6611a92116c90e83ad1d2e068469643f181a248e21e0c8d30d3908a633e822882d7111caea80cd03ee00dc0b543939a420b3c5d5422f8aea1ee2042c5ef000100e601c8085045e262469c412d98da1efc4b88835025908be0428d21010a08bc94a83c0845f0ea41174307a3765632117c085007234e2081c69303da08ba042c307020602141b6d4c319210b5e22686731406124a124c39305ad06be12481ae8207040c01c8085131235a21aec5991af50aae06980d119bd040e1ae808502060c1c22586932842488cb06869308fa07b474c82ab06d90d760428b3f010a0d745498b9086bb040c349806501e60c1e04280391ad1040e0428307049a040a183c085060e2cfa052d27d2c01021604280a483f75b6464540c5915e2f7a060d5811735029601c80c5018229fc6ed81fb014a163c18540a58c3e18a4330958f252a0d746e6877112ea0fd40528d9886bb563c1e28974825b19842d789910ad217c2060c0c51312031401c8ddb0cf60304096922f1336288c5a88dcd0ea60fd42b980d30a1a0c2e3178dbc818308c409688e5133603045a8412d825a2d42062c30b14fe0312185c0390cc229fc1ae424f849e0c2a1aec8651bb50cbe6368bbc84e70cbc13941358112166c09a40c1854a1d4c3d2403980720304690422f8ce613e2060c03906ba0304968818d274e03c4b59845901de28146c2876d0e461eec13592e519ca4db4196929b045e36021c4c45907110d7601c835d06d301945dc435d818211f422c80390ce62674452843b17721984193808d25b636146c0823f0ea9040e0d88bb8818300e4afc803909fe363201cc0390182040c15e8369010a0d721e0c1b117550da60328baa857b187c01241038072030415e81fb06d24e9c96889530206020404f840b2dce45bc64043698c3e0d760fd82ef1a9a294c496896b1aa231b469642bd80720af422888a4857b0bbc1ae82bd125e21bc5d5939b1a910d76337928485df20846a842bd8cc259b215cce3f173107ee23a83612b160fc40d6872b05de105a01cc039010b0bec22887b10ffe03bc452835c8073030423f86970072288c0428821245e37f426b8df30516187c1e286770b161a6c28e892d0f7207ec75c428b80ca06ea042c039010a288c1da861f0c5219845118dfd1be6380c2d786770a3a3b1c4a040858072021422c86610572288c3d8840b057a0cac372828b19690af633d82e4810b198451180850f620bfc0128bc517d631b44b78b8d10de207215cc44106d100e623f8039057220844749285133610fc19682a50ce61d4c4428df2857313fc30f86290572345c96c87451bd637bc15e88dc8573102c3d8845108b2002468b8753065a0a943a28add11ae059444f82b8807311fc01c80c5818a06ea01cc4ff00710ed617f8bf2807311043308d17065a00e21c4c32d05c90da606581f910de24bc900403988b200e21b1ccb907490cde1aa823121650bce2f790de85631efc63694b91ca908be3968e54818303041df822f05e62c9c511808505f6198459686b71652230c59a86b505610bce060822f167e021417d8661118611641df8b47066e2d9a117c0c1077e08bc6908a23010a0bec36f86612bae34b46a887bf104221aa117c3bf045e19dc22084f31b1a03bc126876d0a2e35ea117c3bf1446021417d822f0cc219dc128cdf30b3257a48f0422f8882208411786572852369a060c251166609440608b3f0f621144205845908fe) (ReplayFast.packedGroup 6 0x349a158cc6d22c2154a011c0ab01f25a0c0919273021626f433c81ab034e19840118321068a0dfc0a9814b0b0e032c34f91bb09ed008e33080f900460dfc1588dab1bca342c6e484d1073d0ac633083a31b9e0ac46df43a38cc20e8c529892d125e25ac4378c6d2a9633ac06b8da08747343c6d78deb08ae0e7e1ef8c7a86ff355c6c18d7d1aea118c3df858b10d5008e3308679012205340a5858706561a7c496893712d6209c15c84411546008c6c142b99b9e0a546c940238aa6008c6d741af9aae31b46c140ab815600e4a9f886f125e4a3a092c5531a521d1467640ab931249cc0d381ab031a5a0c33c89bd0216048c32e80f9015606bc1bf81250572217ca9f42b981f2128c6714125a43a0ae4497845d08ae04921bfc65d07620ae46f78d771b4605dc55742b98882197490e921f125e0cac4379571029502ae33c865d01f20244055814d02960d442c3832b0d3e0ae449795bd10de117422b953f1ab90d864c48dcc856319dc2c589750d3234cc49689bd12d6543a0d7c2b11bb619ec1d181af2b1656440788dc106fe34d20d7c0f9073e0d841d78cf7035e332a1d7c55b299a21b44b589d10c3e37521b0cd9119e60d8469843a381f20e7cb418dc119ee53342c59578873f00e4b418d648563376c15880f9073e1fd433b83a3019e25d21d1cd310f3a332a158c0f9073e1fd433b9273137a06341588d910f3a33a21cfc677007226f40968d52873703e459f43619022275219ac677168204b459b432f866a3952190c12324e6042c1a281ab034e02440a542ef85de2752182cdc90a1e364a177ccf51022364a15cc6791952476c11dc96b122608ea14acc6d1ba508ee6e98c6d0daa30aa117c7f32622205a0cec1a1056103e614a836f033a03e411d822f014219dc01c82ef0d3a24dc41387451889067619083a904760dbc11780a10cee00e434e892f10de144c15c40f984760dbc1178039182100362328e97033a1f6407c87f5001a565a11dc23b052b196c942423b86de08bc1d782ee801b1ef4006422f847608bc608867d045e08ec1b780930cc21a74496892f126e45ac437882708161ec419781db052a11048ae830502ca0cacb58839b085a3cc46788e830c3e344a14ac36f0126076c197867d0cc21a74496822f09fe33bc205916b1d06344c67b8b3123424a540758b6309aa3f62117c2950cc208ec1b7809303b60cbc27f95cd0d3a24b44b58c5b18c631b461e416b8fea116c22386610cfa1a7458594f11d2e24b4497857100c621bcb3b822f02d50a561b0832f073d076e2058451052a076a114c67d0cc215c434f845b04510e7e3d8836f0126102c330843f0cfa114434e92a1161624b4497832b01e221bcadd8e3f02ca5ac41ce839b085a0d94192831f1e6212a40048df286c30dbc04986610cfa560434e892d125e45ac43795bb1c7e05940ed836123423664741861f1ba50d8694a8b5a865f0dbc0498697077a18bc18ec029108d0c1e33d845d05c9003633e869d125e24b474b87d92cee2324031800c860b1ac4244430181a6034460542cf83421eaa14ac36127260a540bd42ada25617bc899429583e20a52154cbfb22b6328a11dc2a90476396a091d2730356069c72d864f137a042c23c809f015202040918304850f0a1c13a860885534a54154422187462d62056c4191699024e01782ad059e0c04156836f005e0c0c19f8093055a0dbc0178303067e0a9c11182cf015a0ee408f822116f10c0e32582cf055a0dbc0178301a9be06ec23d855685f72efc71f8b9285732c1cab78c12855b11443d892950ffe1d4c0328bdf1cce2e6a110cbc5264e2fca082c0250572166a06ec2ad020a148c06e80c883731a8c3bb40ada52a0dbc01781b9044202b423c8557051506e691781b885ab0c1c7ef41b9a52a0dbc01780ad00ca06e40dd929903720dbc017929500ca02b423c81bb13364b440778ef300ee2e3498885b68477191494241b986de546c01741b5aafe07da056d22f0159047e17f802517d502b61b7802f252a0bfc056811f26fa0cfc33c86610ad1047e94a82ff0b6a047c1df836f005e088405681ed23024a5433c832b05f60bfc330869f125a25ac0dc84412b7a2a8c197411fa52a1a5c2d382ff0b6a19e417f83ee815b0dbc017864b252a02b423c81ed054e113c76a810b138245cc06f9181004a0c0418f87270eee3cec794831d060502b61b7802f0c96042c05686d7252a009408f81b50475096e2928c7e847711e418f872703da114421c831d07d608543bb864512ae532208fc36f005e192c056810b08a23a2431c40ad86de00bc157864b02164a5401284790d2e047c20480ad1dfa08ec3b5843303da532432282d5042902b620487b30f4e28d412d80ad0c61047e1b7802f0c961944325856f252a1ec41b7802f07e6042c23c85110d76469408f927128e6003ca828215073e1914a9d94c88a230abc3b58511299115be3d8836f005e042c23c8429086653cc2b786d0853f2bd4abe8b9a84b7096c39e829e8c974a5417f86970b6a3a7a0dac3430369191e34b85a90fae43a231fc7eb073918e623c947f04191826191831f0e3628d22e3c593162917060e786ea8b6f102491f8e7f008a48b22b7d18d283d0cbe22b8bc683730cbc5e941b5836a06e21f7c0eb026602547de4305860a515211cc4470cc207da0dcc3ef2b55))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc06e886d22962b7400f8124806f198407c83ad185a19e401b869e83cf45ac0eed2251a7106be71f8dc482ff008c622416b8b1e35c2003c629000d055e3138c4c81c354fc6b440dd8882154c11488d481670f7c167409f80461e3456e817718a900fe20b8c20800f00fc0038661004603e4622867d0d3a018e497886f00af015c67a953f19b5015e71f82391b7e05dc6b0403f800e198402b867d0d3a24bc49b886f104e00fca9f855300c60774686406380ae001c330867d007e1a74497886f2a7e24dc41380dd1a1a21bc21e81f903ee38fc0948dea807f198434e892f10de03e401f8ce480af1984011805702ae038202bc02302d6038201bc92f126e209c0594007800e19840118c450cfa1a74497886f02fe027a003c057006e06bc22d867d0a4e198425782e516161a7474b83df125e018c437915d2a9654fc0b9816901760774516800683bb19f41c48dad04ce35220d7c057006e008c3308157acda24bc49b886f104e54fc2a98c37181a1d145fe822d183500de0d1845b0cfa149c07c866105ca2c2c34e8e97125e018c437915d2a96055c01b80bb035e285c00341af8cfa0e241de83928347008c0704151a2d625ac147405780ae008c0a880dd0cc2311c34e892f031321bc0bf40dd8b0e05ac33e845b0cc20b9434e832b125e21bc06e416b80461984631867b08ba3f4ca7883070f9a080c3dd876d06560f741ef8c21187a066c601415181f2015c2c38d690046198422080e10cfa4a8434e832b125e21bc0a8954a81c303e461640dd82a213da02bc05721d102ce437953f09ee5774606812918ad027e07c8d6880af1a5c011861f0d2a19e407c867300ae03741ff86a1125e24dc4378827013e05fc0b580e1028a1514059818903d505fea9f8dcc82d7008c3c7843d09120cac0a580a917f2068c330953f094e31f204fc6a1125a45ac04f40dd80461a84497886f01ba54fc0f340dd8d4224b48b58679013f0e4c912820280af19cc34b80230c3e1a542ce80f901ba015c07081450a8a06240b581b3013d05ae01180f902fe104c350892d125e24dc8b5896b10de209c0f5818d02d6361426981af052906260c481ef267105ae489896b22d6008c07c816b035e0ae411d85fe835f154c8ad8c3c82d703e40d7816b098e30aa02bc0dd0c3e0d440bf83ff08e606cc04f805703ba0f541eb842704c601fa0d9c6730fc627e427d87fc82ff03e40bf86a1125a24bc49b896b10de209c6c284d303660a5614a8d9482ff008c0bf86a1125a24bc49b896b10de209c0d9953f057106ce2a9953f193105fe350892d22d603e46168e831ab5027e1ff92c708e606a4015405786a2187c33c859d004603e4009800f013e052c195817f27ae11cc0d984270856015c14c86a1125a24bc43784d322ca2ffa14ccd7d1b0e3594614865d08d256f202bc09f03d60634011859d06a219cc350892d22d6244c154809f03d606342ce800f23ce1a5c01186950cf203e402b85410b5a196202bc0572956175a0b5c023039603e46128d6f1ae6357c0b58cdc836719cca8f8057029e12620bfc6730fde27e43fe82470a9e015a0b2c1b30d3d04b6abd866116762ce406b95790a7104a622187f508ba04a49b88298824b2d1cabe8cee81d303bc74c874726d902ae178847f07be0cb40bf86ec807f38fc6bd40238c52049401182ef131233d2011c61f015600e421e8125004600fc33b81651642333c3308459066203a2055c12d024a02ac1648cf505df008c0928165aafa2d7a096c1250156008c2778b5f1a1a19847f784571b59049630f80ab08fa1a4c0118125007e19dc90e892d125e244c437953f025a0592092c125004611fc06d8677243a24bc437953f2b0209de07c8ce4825b08440c6832e824b008c5b1921d125e21bc07c953f167d02ae05581252afa3432092c0ab00462d7a055c0230cba02ac092953f10de24bc90e803f1a3612345a84125824a19ec13b8165295204b213bc0f91a362ce4124d57d19b504b607c8249025a55f4671412d8cf603e4ac0812d19b1092619a8b6282cb03e459c958119b5049607c812510de24bc32e81651a3612345a9416581f20494437892f243a00fa055c65d004602ac01c953f10de24bc58080392a7e21bc49781770cba123423f878929ca2b72055c65d004605940d682490cf609dca9f886d10de25ac49796990d3e1eec05585c684ef197407c839b0632164c2fe87bb0156319a124c65d01f20494437892f091a11fc90e80db0d9e2c5a0b2c65d02ca0924369953e8493117432e80f907363fbc67241658cba03e4092886f11ae24bc0b2855304ed059607c8b412afa339a092d53f16822d5467340ab87f6557201fc98901b5008e01f802308fe0d82011c023007e5acc6fa803f0046373432880391e2a352422c86771b5a0f7c257403f8046262432880392a7e21bc46b8f152d6624bc90e81251ba5008e01180390cc2111401f91792b1606b423a867501560fdc34e892f10de07dc0b281eb015204f412440ab804602ac177866110ca3522177c03f22f219d401180ab1a96343c1c48dce807f02ac011898900720c1401f8dcf05de34ca01fd58508aa00e401f832107be0c42190c67b2b0a1154257403f9a96343c196803e860b00e40f3c1e71b9e34cc1828cf483cf0c846fb8dab1a16079c6a243219bfa0ac4188cceb0622) (q (ReplayFast.packedGroup 6 0x18a43178dcd0aee1b6a070c25d1b3234e433b8f15188a0384912425d8cee09746228e8301c345ac496887b10de19841d98629252a03846e6425d8cc234e401c825d059d0c5e356953e859f376c3b8850f1dca23a44b7853b031109762f38a0501de4e9c96887bb0eda03c40c681a7059e040c6e2407f87aa0f5c213825d00fd0b1e16387fc86234f6439b8be6861b4f645c34307a2d63bc20fac1f5060b05b4399420d8cc2165203cd1e725d201e410642459e16091217fc69b08b224b449b8901117a209c38983bb05ee121217dc8812a7d0bbe0cc8314859f162c16742d78cc219dc34d8799125a24bc0d0916b10de489469283931a4e533466442cf8cee17d2164c56b18550ae69c291e7055301e40a5429187da2de213bc65f0d65099694a8d6884931da49f7419d833a1a4c0f685e7016619cc1de808d1d3203bc36685212b362a1c2de419d849211bc0ce4249845a09245e980b30cee08b4529892f126e21bc413953f0aa62f9c5e38db9173a0e245d682cb171d09261168bd108ba10f43fa8677045a09243308a530f9a0b94a78892f11a60cac3b6886f0dae5774151837308450926529892d13462eaa0cec2d70165047e2878b9a816708b4012815717d608b4059811f0cc21134124867d02ae06741a283b91246068c132869e833b02cc2268bf1045a024c1248157052209dc0ab819c84cb24b4497916b10de3a0c17d422581260da45e293d917c90676132822507264f645d0411f8166092411681570522047c7218bf3178a06745f2411f845a047a148d383016509de5da8bbf27b22f62059c157045a2f44116809302ae2ee4116815717be08b4012815717d60924116843d0cfa055c05981a30cbe09241168277087a116c33e81570b7e1a7cb0980f1125a24dc195916b104e456cad8818d07ba2f14ad58b8c84ef08b4124815717be089413b4265844a2e9a124c22d04920992143ce4316e909261248287051f0d14186428784920a1c1484249845a055c1248b7884cb055c5bc4249845a024c0ab8249177208b40ab8bd1045a00940ab8beb04ca0a3c1168157018a21bc46b855325b62f12147c265021619dc116815717e60314158886d178a25ac1e78b8c84cb042c23c81ed045a009419f828f04ca0e92147c9ef067e11e408582a7063e1c9c3b681ed045a1984012815708a6098413282150346476432293bf242e20143cb85b88493055c116824917a208b4012815717d608b40ab843d051e198433b82770e7611640d19220851f09ac1474299845a2f42143c34b045a00940fc822d068a0a1a14ac22d16f10a461c5828f845a0a1e14383b5045a055c3308679034625d2143c22d04ef055c5d54265854e098429b4249805e00e45b7423b90ba308211ccdcd0db635a2116c007049a18bc34b831c84470cfc153822281fb1dc469c40fb8aea03f407d88cd099617ac3c285b281170cfc23d817f1e52022c44887530eca1084002917e80d3102c03442298dee0a1a0ffc46103fd088632e848a8407111497b420188e6555a0fcc98906cd07de4218df283cf149c250403787fa00da0dac665271106c635f877c835f16d419441a3a6fa0ca20bfc0df0a2d05d60e58316802b07b400a402f86de00ba049c36f012502861b780a082cb072c0d8415783960bfa095c527025501960e5806482a3047436541138a0a0a4204fc5050a9900f601e8112801b0934003c0071c860034686800d013e09dc06ec44501b9027e04f800d8c5e003206ec65d02ee008a006c00d0c8d033e33e95e32a7d02b631d8c64804719f40da400d8c3e001c2268023039603e42088e53298623f4a9e8e2f08aa3b5cae690c31d8e423c31780ad001a0dec1be902121fe4ee49c393190fd609948688f7721e21c5c84f400d87260a9433084471d2e1a74496892f119221bc1d381f71ab2355c6ae8175001902b63308c2d0d3a0dc44978da517ed015e33d845d068d00de23d87cf2399001e3308037000e03c407c8679015a037406785bf0d3e080420f892d125e24044378057035e33cc28e857f0c2a22d42f48cf6825b18a46e640dd81ba02b401b800701e203e46b4812d0b1e36f40a886271b990546a9f886d077a079a096c6610b7e11842328d9904ce34e206ec0ad006e19e4330800701e203e46b48ddb08d204942df953f0b1e37343138dbc815b05fc01bc0370cc2001c0788b0a806f00dc04fc023182100de01b802301b900de003803701e219845854037804600dc01f8037034618a404f40378046304401b80f9004630b4330812d11ae237443788d32a7e19e4056869e825b03e40118c2d0046154c61e822d180502b62c7815718a900de011867901f230b433080370782237201bc5530cf2318c61e8c03006e1b84279401f8b320592003c007003e04b438a86790cc21a7c497886f015a55bc094895d19e504b600f800700460544281867d025a140c33e86610b9a1a7c497886f2a7e18a411041518cc2054433c93672af220ea096c0f916322cec2c5812c82a30c04357412981f20922092c86d10de0544ae240378cc21a7c497893710de209c8ae81292a95007e0038037003e001c09285031646140c13483bd166504960118c1101bb55f4582401f800e007c01bccfb2afa2d4200fc0070c52008c01b85031646007c1348b32803f140c22d866101f22d7c5b38b3f2a7e) (ReplayFast.packedGroup 6 0xbe46a440c5857a022a046c0c5011a0994048828a818b023404580292ac602846b4408d811a02440dd808b0cf216ec436916b1bb603143ab92270d560772062c08b011a024414581bb0cc216ec436824d11d21a44062847902163a0410a8d99019f063418a40c5914625ac33c84431bb634e43fa84670ee20a9440988c90f760d641ad8d991d0206f423a80f1049e0f6a046c36f0116558c3ee96d7064e10945f88091004a19cc40087970cc207d4aee886d10e245ac45d80c5244a0232062cb710db230c2048c61f011700a41e280911b0a02844cd929501161d4c6f68e671a21024601483c5012203146f683bd049a35346888459065a033c5f5852d01c3273c46b40cf849a34441de8d4d0c5237d4a9f886d10de45ac46b92250796316c1ef92db1b650316062812b17d503160628d4d077219441338d11075636cc733835b07be1d4c655936d0582080c6fa40c5818a3444135853b18b61b746fa40c588b20cb465583df1b663c543a08c5a812300a46e9408d9746348c4498d3280530234048828f08da0d14b3794cf005203141b4824d058d03160468091051e0d14a6780291c863b340fb80c52a7e4f644368bc5060e36ea048c0290122024c09181bb0b7621b48b5826f011a033c41095c71b761d5c1658cc4819f02440498029024606ec2dd886d22d609bc0468ddb1b323bc462282cb194d0246014808d0122048c0ed922f0052033c3ab81211042116c6fe80e11b7504866ed8dcd1b3211a40904123abf235a2067c029011a059c72d88e90c8a019494295f904c902463148029011a19dc04887570246208422d8dfd019e0384a9f818d1b7621b48b5820501e2090c66241239bb6373423493d91b320ffc0d2409186de00a4046867702ce042c091927311d206ac0d38065012205341a885870472208466240658cee0194410811f1be5019608f8dc480530194046802901260ef41b4402980ca023423d8677023a1a5c32883bd0772099c12e81ff250a266c3d88ef308161914aa8881b262201dc37e862f1c360e7401485a303ca2bea08fc661090d03165bc826f1879019608f8661011a19dc1de83b900ca068caf480c4823f0234328866106de19dc1de8267077218a416b80ab2a7e4f64437888b1b4d02ae33086771b5a0b5c686821d1bd102360b580ab005e023408f83930072068478d82c7977236343e18c2d091e33920d0cbb91b1a1f0c6168d5b08ce14fa08fc08d089a23f40468e43089a02ac08f80650ce607dc17e8f4a823f02ac0b5808d178a2eac5f98be50c22395c08f416b82d64e0c046416b815600bc0d08d5b03420e4c22f80ab007200bc0468661177206646168a490f3221ec4378c91069a2b4c21d93991b0218940b541a1811a11c430680ab089a068471782c9058e2e02164c08d0156390c137830d16d10b1e03282778ce6280a137c66105dd068604680ab0bce130a055c08d295202ac04694c5034200e4729826f0f8611546c68c2d0242356a0d0c9891c86300c65d93d9193d02aeb72808d815600bc0d088210cc200cc1458d51037657e412684590a5623a2019c02f00664b6c906876d011a0da41c98c2d044b093417d408d8f1a19840468bab2bc23082046c661011a093401f96cb0e765af45cd403f8f1a2de401f825e811b019414884b117bd00ce01782250a7602340198661175634b41778392806714ec2208033177230b46ad8ce507c60cb411a40338a76198433b862504ee5b2c019427796f213cc4fd4033978a1cec019408d80721e1c046806517562f1439d8b9b10ae2f7a112c277044a093416482ce844b0194112829084ef198433b8039140a03bc3e581f72a7e3d2c4378797125e1a6c97287fd0ce601940d141f78cc22f941778dac834302ac017867717a235a469c80650b7619844fd84452d960934436887310e221dc1778587188a33ec450890f1b320a9496d8ddb0fea119c46481a10b6237320d0c673088a05b42d781b50b92190c3cb83770956146c3fe84f10abd02ae31480aa81c3198441093d9034257e43cc92950c5e07da055c0ab01c220846a886771bfa0b1c3ab922504ee21ec6f9886f252a54fcafc42c79bfa198433b80392a7e21bc497869b0b1e087e3178de283ff35ec6ad821d19c902ae07080ab1e2a48341ff94210f9e087c3c6876d0c8a18a416386610f2e07fc18c831707263d2c6a44319a84219143e783ff241a0934317809900521c9c38883d6862f0be47a582fbad7e339217cd6bf1a1907fe62a8f4b185902ae31480e10cee198405582cf059201a412682d703fe09dc6bd41ff8cee07fc9ec82771b4d07fe6d68de900660f7c1ad80ff09620be40ff42d798aa314c17d8c2c859f3084696839327b23522164c78d0cc20b3c94a82d7244a21ec43e886f106a0c5c6ad8ce51b02068419696bd05921e6218bd53f1b5a126c68642d788821e3461e8c55007e30b41ef8e00859f1e3433b825d0cee489443e8835059e09dc16b8da71a0e068419682c92d790b3e68687411bd10976330873118a502ae01c8a0525a209ac3dd818d062e35246d680ab1a1906966ed87f50cc219dc6e685af2a7e033c7a5817710da21c4437818d0f2e2334487892f0b921a6c2c3852907ea19cc4fc81a51002019c0c4c4272ba503860708ddb1a7209746228379244a0fd443d86290312099212ec6770072))) (q (ReplayFast.packedGroup 6 0x1944748259078a19dc126853b015604b405688211be6166436d40ad804a018c014806511d209641e2853b025a093405586770ae61b6a032c0ab00c60094032828b0ce606ec221866102da16ec43888bb015a0ccc12f83e5083a106c3d28fd1070902b601280631bb619ec03281bb0156164c4fd406581565634437892f00ca208433d8025015618a409840658156563443788d7015a018c012812b0eae376c199808b1b7606b423a81351be6166409380f10c8201941e2413580c6009420989f90ce618a403f812d00ce1f543ae83c5019e1ff2098c12d04420c2a096c02500c637344108dfc825702ac33e8063004a5634437892f0256088410f8821061504ae0558063004a5634436916b10de235c056812b104204b2095ca2f1bb635446fe833322b62fc4045818d084e32946dd40ad80c600946628821194d02ae0128063007f00a44634025804a390c01f928101563434226806302ca19cc4008797015a16ec7a58f3710de344431d892f0c3a088468040ab9c8602b4226803f198e018c012816509321d4c055867310021e5c20780b906560344ac682731e9621cc0d08859026902ae1398d48804b113401f8cc701564a04056812b17362eac13987532bce12643cb80251e962faa01fc063007e04c40b2824d18e504c6055806300521984095953f10de24bc5cd8259049a05ac0d7869a8257390c0558be4807f1134031812b02ca19cc400879709321d4c721803f015a32ec601958d04e63d2c4388c81198222ec20386d9193d04ae0558b8c811b05dc5f2403f85661134031802915420f7401f827702c900fe05593831c8611340318bc5011a0c443cb8beb007e2002056ce43089a02ac031836f0052068c330819f015a05942dd867310e2200448787971e96172c5b1863b13f618743eb40ad80522bd2055d1c50256018c01486611c86262405681a7026205dca9f886d10e221bc487892f034a1fd433d81671822314c05583be82cf54fc436916b0cc228bc217816719a90696a9f886f125e19840d2810b18260964ae6869a834b54fc436916b0cc228bc2178cd702cf059c1df413180c604c46a48de912ba21b48b581a4834f069c5498c20834f5634436916b005228bc0d3831b1c61069e0318d50834b3cb462a40ad9c861134126867310021e5c0568d0d1e96187c68840ad889a19cc400879709321d4c721812b04e65634438886f121e24bc6a48f4b034202b411041a19a7a18746a6412b8052018c4c48e43034654fc437892f10e2243c43681770cc2572c09581a116b606941df816701561fd40f341a580522c8a095c02900c62624ae581a10255068e0148b5e8343113433988010f2e00a47218b5f1e96187c5b1416b8cee19ec5f6408b87be022a090c67705a9040eab7953f1a1d02ae2d78e6b0d35018e05580290d2e018cab183b9077a036c07585cd0b4e02847de80e981a6034468340a18cee00a40958b2280c700a40d080ef0eda28143dd92db08fa1a4c0f680e900c60dbc74c81030e9e17340b58719014204820d0c0e900c602ac091c0290d2e045c10c8123049a17349094123843200a408b83550e323fb2074c063087a02ac01480e925b62d1c1ad83df00525b5c06d867725b62d1c33080ef0eda28143dd8b3302062d6c2e682fe81d300a4582867d0052018c59980ab244a45ac49680e90a76093426b83f881d32ccc912916b11aa116421e823116461214b5e83df0eda48345a3406381560dbc091802902a24b6c23e80ef140a1a4c0f68e9901d21d3c081806302d7114c64e8309260d040e0778e990e9a4b6cb6b847d0d2619cc4f880ef1d321d3450287cb25ca03a4b6b869303da19cc08187fd22be0d8a0a8c5931a7200a434b81511526169c1268cfa824702ac0148b50815702ac014853d01561dfc0fc412199de2a4c69640ab824600a4055844b077e53b4195833d1c86093433085cd1e3619dc1b782cf05ae13d40b38de88157048c3bf8029089a390ca7693831c5e103c1a983bd0cc2173433c825d06de048405581678cee5b520b1c44d29da0d4c2078e2e8257047c5ad412380522c143bf8b63089a390c5af93d91e962d1c3cb925e824336cc68882d928cd042e2cc8c5280c71c54330867900c61a6a067c7971e95028646c8f1d07be082c045c43d296100fe3398024805300fca61803f019e02e401f808b00520d140508c90811b2f141ad8adb17c9022e01f8729089a022c04680250ce620041b7824d13f2091c72181851902198422287ef0926115408595dd2026403473d886d06e223241528c72821705b40bb8b86819f00fc226808b011a09dc012408d8c3e022e045803f0052113404680931b0a2fac0b28673100216ec3cb887111761b646d982f51981023601f8029298a3302045c03f00521dfc238808d01161834261929501e619d46c280919c864e0c5c48cb717fe5b3c64d408d807e1dfc014850d01175b9401fc08b011a00fc04884ff2bf103163a98e6711d10246046803f012206ec1f280c5049a23a4410808b0b7621b4437916b11ae0f2c6a880cf0eae456c57e881e819f1984348847902163a0410a80cf1b7500fe046808b0052558c0b196d701421db401f8393185a12c41128d7a807f022c193842517e2058c3b696d70fba558c04680c5049a19cc40087970122198401f81212a7e3a4484b886c8243) (q (ReplayFast.packedGroup 6 0x54fc0cf9581172d0036034867b00ae0094006843d08ba03140038abb00c61f1c17240c58cc200bc153845d0cf60094a78921f0eda0cac8f187d2801b01a433d8057004a003455d806315e62f2cac08b97089a00bc056c2a7067a3b2c3e9400d801a015a04acb7b18260f9473e4081805200945a9957d19f901a633080252ce2015c03483bf0122198401485bb02062bda034c02901a600340318be6801b009400640578cc20094056867b0d3a24b4497893712d621bc4138081087a11747e9805729e21eec1ee876d004a11fc04a8c6d00d2009422e843d09120cac0ab802f03362e34100826308e6009400381a908a60a9c38692050a0e0bac1f382e6810302b433080250cf61a74497886f01020256012815701220efc08240818cc20094056867b0d3a24bc437892d12d6055c63680950102031457681c9177d0316226802f08da0094003833d09290206040803e812b198401280ad0cf61a74497886f02ae00bc06280d5035e3b3419e8133012a13da06ac025005e567400340c58cc2009433d869d125e21bc06a803e815b00940ab8091003d023650183d680731da48da402f811a19ec056802f0072009406240e1ace216ea056c091015a2eaa046c08d015b02b423380250989035601281c91b89018e012806281a7009455d40ad815a390c012802f0156072c01c836f030a05b481040ad815600bc01c8025015a03841c640a18c262fb2048c0250459018e048953e803f198401280290166018c5f08af702d6007a017c029004a08b4050802f0726308c5b6867b018b1984abf85ba805f0284012822d005e30b406980c508ce02840148025047627444e7896e81a702840128294818b02840148c628143034c06283930cfa009406a8661014103560628025045a2eaa069c08d018b00941878025045a00bc05580c5019300a46c640c5a55a16ea056c0291bb502ae012822d00522fca050c1250b7502360148d5080ef00940ab8af480d32d1c6cc91e11b4d00a6014802501f201a404940338c263612014c077004a023403b83bd014200cc014802500c6036c33b8d7b167e197c2cc83e90d3d028601980291ad101de0198025007208b40178c2d004a08b401780a100660e4c03b826919c901de0128077049a02ca03bc029004a0cdc1268076814300cc0148025045a00bc6b44033814200cc01286610f6a11643f08abb02ae0ef461096d71a990286019802502ae0ef40198025157600a405096d71ba5028601985bb10da45ac01480a0811b0ef40594033804a02b411680b301560dbc1de803317d60c9c2128bf1030a02348104033804a08b40148032815b00a40128077049a0ef419b40ab8052009414c40778d2e01da050c1dd1889024643787da810325746c8406b95ea0ccc5cd4063804a178a01fc5ed169d00a601f8029068a0e2a02ec02501f255f4672403f804a01ac01494df007e009414f403f80520094a6f8006805300940148039072600fc11680b3005e03cc3478bb9185a00946c2866100b900fe0128063007e05d2031c697005200e40318077804a08ca035c1750ce658943f78e2e807f09340b1402986de11343bf80291312130c29e810080531dfc0128029157616ec436916b007d00a6721877f08e20094014822d0166183407986730cea58943cb809100cb3d2c5f24029adca00a2031c025049a001c014403f8966316a014c02501ee0952012c02500c600a401f8821118657e494a899b0cc211046f9875324c900fe012803f00ca018c3ab803908f235a413292850f62266c14586450c92102c03b88a7002a0a9c7948f2506ca0824035937701020b7c064407780ca018c01282651b8a35a4062899a80c70094031929513364a143d880930c8a01a4205822f0f8a028401c80ef274e01dc087810d0dfa05ec4ee40a18052019403180930c3e036c33b8069252a00fc12e4063807e0094014869700c630b401c83bd0772164c074403f804a19f4050803f01562084afc9285252a196c12840ab804a00fc05080651ad21a5c05592850cb603541328dc501a600a4181840b13361ec4228867d0b4e047c7de88e928ae0b7c45382e308420e6201fc0a100ca00fa055c065004a09942b940a18156164c05040ab80521a5c05680a101560c0c03480e981d603a424040d58dc60e4a055c025015a02ac6bd845b04560282055c065004a028405681fd02a235841dc8cdb01aa02aa050c0ad00ca00a4031830300d2187c05080da815b4a540fe8065077a018c0918150815700a434b82b311d5019603280ab252a02b453f8290815b019420180ab015a26240329295060200a4075810b0d2e18bc2d58fbc815b02ac032802914fe2c12055c06513364a5401480ad0606048426c840501561124236849106561d4c09380d31cce127468b41279be6341c23483f0824300a403280ad060600941c98403250a196c94a870b0a8d02b6014806506064a545ad867d08060c0c3178b23041a2d5a055c3a900cb009403280ab049a0484056816513122ee2090c025015600a4032853d185902ae0318593015601940568989004a1f0c6c68ce50e6a2ee2056c02518590196012806300ca09341ae80250cc21b8ca6f839280cb018c055806510da45ac01295771b1902ae03180250efe164c67281211b090196012958d19c9018e0128029167d009601280630052) (ReplayFast.packedGroup 6 0x2cc02e801f0156071c5028da70f760f8c0cc96151bd219a403c802511b20ccc4ce8d0680f3110407d80b30156071c6d383e31bda0664b0a82c480bb02aca6c80791be603ec05980ab273621b48b5891301c237b4ae38c530c564b4402e8ddc81c31864055407981f602cc055807918a61864310862b1bda37a48b48ddc80f302ac2e7807901f602cc6d383e31a86201c23f80ab0ef61dc485f913d01c2105203cc0ab0b9e350c40384752b221dec3b88ded0c56377403c84c721b10406220851481f718b40554023899e170c3928560803f007c0118b050202179c1698b51088203ec5af866502062d9c22e85af0cda44f4316802515ea14cc12f83e5168e585479b818d0f2e53fc4008231162a109c6524103803e008c58281010bce0b4c5a8868d08fa206c3cf87bb004a4b6c3168b4715ea0f8c0cc8102820304045b1410383ae18cc138408b87be0d6c101866514320f0c04540238206008c57a4103820605b40858b5107ca04044c58b62821704045b181031c86007ca738b67089a2d7c29988fd168d0416336911a8207009489e801e8203186400f40fb8c42007a07cc62d0165025e96893a708fa173c34681ed0cda025caa7929f0b3e281474c858d0c061d1cacd8a8726da54e2079d3f50bed03be2378e150d1a470c0a0858281bb1a342c1402980520374074d13d00490376014862d173603740148c11088a18643108d111a1a06549ec961519de0f949c18cfa81bb0374014833919f60f9433686210d1a05b422281cb2026280c070842504220634b0a8c6e81c31a3433686a90c321fbc1fe8a03275e109410989f1018e150cab540dd86de072c0c28621005101760c6805c81ab0f940b8898a81a7412c83d81cf2269032e3648f5903a6400a064d1d9037103160ca81991879030673c8e1f039a3a3a050c427266102662678e0b06e9024e2b690d8804b00940498c2d012a0ce46b44095804a02543168bb8812b02646c080250cda024c616868d039618640c286a91b0a05bc9cd862b0b5e21c46b88253121e12b40da8d7b0f2e4d1412688010ffa2cfc67284250aaa034426380791f55024e04a8b3f014235a48c980a110f621bc6b48025012603045dc4095814235a422d8039177202546c28025144e21ec43780c1a7365352050c0a106da2cfa010c34b08960d7a003c007004102ce0038328815b001c41140ab800e37c2050c0071b120284a738d8c8143001c6c480a11772188c6c080ad01563482056c0a117723b4c43d886f16aa33942068c9081573604332846929be3394904956e8143001c6c484691d3a21ec43780a102de5352050d3631af609346728447135d026600386211b11025600386191b11024e003862d1b11024681b904509ba4102040c3432519018e031806880ef19b404c406988f6523a031c50b2aa5017633f85af22a5015e1958f6305820b0c7e5403f8dee5a4201cc0070c5a0082019c66b2ddd00be2a8946a8053001c68a4025800e3622011c0070c5a2d9200fc00716c900360038b6502b6001e00380910125001e017800d00720a3c00f867b0046001c6b48441007e36040198007005e009400680390046007c01483951ab60b2c648403f804a07ea01cc007185a008c00f867b00721984012800d0166001c017822319ca111c09293990f8500e60038023185a009400387e11ad100360068007004a0244064867b007256041b48db919c900e60038b3e801b198400f867b000e00bc01480250d3a24bc486802302ca00e401f83bf072a003201fc661004a007c33d869d125e21bc003805d16323f3c59e400da32e00343cb81b51aad00e6011803f0cc2009400f867b0d3a24bc4378038807f1984012801f0cf61a74497886f000e125a01cc02902ca001c012803f049a04a2011c091000e2ee200fc0c9000f198400f867b004a1a74497886f2a7e16ec49684450fea008c02b8007045a00bc01c834500c6118c1ad94f111921db415186d7050d018e7218bc08073198400f867b004a1a74497886f2a7e16ec49b8827125a25ac02b822d007231b42a98bcb0c262f3201cc025045a2f12011c0630cfa0094330844501ba008c34e817302d200e4496406380ae19f4012822d0052198422280dd00461a740b6892d178e2f9c8b58e830141015e0128007003e19ec33084450d3a24b4497886f2a7e57740b98169007216ec012822d005e2de40ce967d17d500e64b5916b0fea11a471894db2a82203c10d80fa803f009433080e10155001e0038e430072007c33d802500ae198434e892f10de16ec06086610cf6009434e892f10de577427b85bb126e209c46984450fea2b9c577845d0f9a50f41b982b70845015e01c801f000e00946dc815700ee07245ef40398c52001a00fc0071c86001c00f80910cc200a401280390102156402b8e7d173a185c67840578cc200a40128af70c2e2d2200fc00700520094048805708d600bc01283bf001a2aec00f40578cc200a401280390102015c06d959100c6140c04a40638052009457b87e1160d015e01480250cee2aec57b9581173900e601283bf157636e400f400d889a02b2003c05700d219ec00680c5004a001c15880631b59001e01780250cc22aec0318a53125a24bc4b5886f18da13dc6c98bc1019600e4003400d80d219ec00680c5877e024401286610d3a24bc43785bb2bba)))) (q (q (ReplayFast.packedGroup 6 0x1c02d859f021a20043f580b301221684081813f0042005401980e700aa098405a405581ce001c02d859f0166024404d84531002168408681030042005401980d900aa02d630c81c301a602d4095901509ba405a095c305039e4144241906281a7034c05a90a92036120c18240d98ef602d406c80af02530f9401240d980c2407205ac0d90029024604d845300b6001c401875f0d4a167c0868033028a50d409f930b041e11d40ef8619024e3a8c12d4045808a024405a41038092040a093c06f25f24c840e0410d821a039c003805b0b3e026c01984530d4a200c40087530ebe001406386590bb248cc2fd85bd02ba07ac06580b2821b186400340e78136114c50140c78a961494063814a8043008400340998026006c05a4091830a5694073918e8083010400a4077847606544f5405b88a6026c5018007227a14ec316824d0166114c30c94ff114e01dc019805b0fd604a40e58185012218ac00a93850d820432048c1cb030a0244315801480b7001c04d873d0c3244f4316862b0166061400a805b01224e1404c409180c2024208acc45032a374a081d36b020612fa080c66d001903e600a860521a103ae263801480830104ab68f8309c6448203ec3f300fa0e72053c5190202005204ac4ad002b00540068339001a01740748095089a390c0c288fd0c32029a074d13d0019025602e8bd6802b36f40068621001a555400a8ddf001a071c6cf8441047e025200ac0151bc502563168bd6802b003400a824d012a0356310800c812b025422e800d1bbe466c332862d227a2f5c12f8d70812b003404a859f002a003204ac00d00ba186489e80dd17ae37846b88c4d0c42049a047c61900190176316800c802b03e431080e9002a377c30c8c4d01aa378200ac3391b7a44f43168185022a377c00a85cf012e1dec4aa901c802b0174331862d016644f404a83e50672023c6f1845d04be466c49994ff1e1a0052047c62d016619b40e3899d1392367c04780eb07c63ea2093c0d51bbd044e15592348033133c36386c5003104360868113206e13b481c411389d613a48224019a3ce006400d8a8c81971b242e080ca8123044c048408d836e0232089c1132086136c81c411389c2139c81a408f811e0e42087c61b001904262e7800c80eb4b4403a93a681c70a0419140d98316175449c400d800e0032068d057039a405a05dc6210979029e0e181151866400a04dc66d000d015e02b910281270cec1b581c0811f0acc0688b1c80c305b4012405b89764fd45894041a24644ac26f8f86807740dc0e7906c80731d8c0c74033800e0cfc1a48033007200cc3b685610f9601da01cd651190100ce01980390b0e553a01cc0330d16026c1a4833f00723acc86690c7115a05242d09325195e175c9b485f90d4e566c05340398066553c030859f0b4200cc084833f115a4c3c0a48349264a047401c80e3028e050401d8041069232ba020c4eb0bb6387c9b487252c361d34020403ba64a3dbc7df8ff70076023c2ed403ba64a3dbc02d82b3007614d487582dd1e560ad2047d36926b258a43079505023d0186019868b067e04748728149028e05042cf85a102123dc47e18ff900c213ac87687e7102d018602d82b3007614d487982dd011d00ee69d80ff189100ce04d803b0c9e00cc03c8061067e1dec04990e50a5e14c487982df1f85024e352803a8067167c0194061867e1dec04d90cc80bf18649c2403b867e1dec04d8349056604748668ebf012600ec8728149028216847b88ff92c52016c86c84df00be426ca9583c9079a0b44047403b9d7e0d2419f82b3023a00ec7b884e900be426c58f952b07920f3486c82d100c2023e795908a80bf00d4159805f011e3cac420908b23820b6c16e8fc32c6643ca01dc11d028604f401d409381360cfc3bd90cd01c60acc82e8093217e160c08781412715024e08e81d11ee205240a1813d21ca00ee7e18ff9007614c405d80d910a2239c6ce90ed2792024a087c33f0ef6417404d90cd01c600e42c181490b423dc43f8810f21da13ac3108619030a0fcc61940fd8a024e12057c0fd1bb5026e31586210136012425e92bd232d026e0898127067e188404d84bd28d602ba089c59f0d4e18840894127a68a188409381298c5612ea093c6bb00ed038e01c80b30b3e092401c80e3268a02ca071c33f0072049c059859f01c61884315924f015e1302093c0390166167c01c80b30ece4fbc37f9196824b10941764123894a0f62080c1010ace29c47c641219c6a030208fd05b039a406a087d05d039a4072086cf4f1ea6139c7aa410b87020092081c6ff02f1026e2cf80e3268a053404d80ce8203159c08084e909b63e5a080cf9109c644e207dc107271503be07f8977040d039e21b80e68013540425e8939001103863249390819f19ac5db8f3d0c9e540a055c6191ba501e602e8dc500f237cc055844901c237b40678c53080a23f42498da708da28ec6a140ab815603ec05980ef00ba37140c6960b18a60654a6e40ef804a01e46f9805d1b8a03ec05980cf18a61114a6d887b10de4e6433840cf80ba3714055868d0b0603bc0f085a480f302ac02e94e71b890176070807918a6116c02e407980f237cc22e805d9bda03ec059805d003e02ac89e8025019e341c06883330201033e055913d004a14eca7f80cf1bd101e66f6844101f6) (q (ReplayFast.packedGroup 6 0x161c06941e78c46003204bc09700190396006851d0c3218840728dd31b9a03ac2d78663012a09120f2d0eb1f7e14d486441e3954e0032081d06d20e204f483a40e78206039a0f0c72500e7479400e80730551077e037814a83bb1f244344155803a01240aa41a9826a3d720b1c163003d01960d4806482ab013c0aa41dbaa0a4c220ebc57b219a04f487641d5a0ae416c09e905481ef44bc07b91288397007405c407f80fe120c0a0407f80fe072cb4481431ec9072e885968b223105ee0848c808207040c0bd41c9a2163de40a6910c837719ac9a8400783761fac00340338e361d0ca5f87e70065071e0e3800c837b167c00641bb946605d40dcd0cb21d604f486b41b7803a05520b1c16300f106d67a281431fa904a60948f9c806b00d4889406580ca451a0d9c4a525e104a609491448363202437c410da75e001c2d440359efe050c88b4007a75e001a019c56100d222b2013cf690292431200ec0d5011e00d401380e9003a116c6fa81ab0656199412f8024803b03a4013808f006a06ac00e8033001a0cac62a8c0f18521994086825f1872071c2664027806a009c0d7c08f1ba506b67b481511edd068e7aa81471ea1065e80c901b02663d220c8c1970322055c0a88f88832f448c7c38015226106467c181332249060683a815720dd04a60a18157229900d60748034819b003406686bb0c5630ec26040cd8c56133a056c7f10c7d00d606a80cd015a00340d58035004e0c1431581290b5e06543418ef110f621f4486882f106a07542f981430cca1722094c0271b99033605685e7001a06ac01a81950396007401380cd0252071c06a81c3030a0c140c09004825302b40138dda819b00d434180ad019a009c6ed81ab07c2072c013800d038e03540bd8d9306861994b658d22819b06ac0138033001a336c6b58447038e03546a98d63244e257c9cc40ad806a06ac1958441025208d201ac0e9006900de0a19070806b00740138c45003a035462a81ab03460094006866503564e6c438890f230a1e5ca7e8427105e21cc45085af04a6110411f81ad0ea60074019832b07ca097c170823703b2107420d845908ba06440cb80350406085c01b82cd019a13244bc80ac806f304c6028bf5006e30220d6c6650356003433693af10061e5c21d9185122221dc9cc41ab808a00320d4c1a9026a05247c941a99f32055c89f41419eee43440a190de808b18b401c401d808a003401981a702824e2c109808f0039069e06e800c80b336640578dcd1ba601646ed41a59ee243640a6814321da43343109526803b1a340f6866d17e2200c40089470f4600748af41a382de31520bbc42523fd05b686890e9026a437a097d46b14be0552033c067025e432409a90d4825f05440a390c481ef050c7c540f5a16e42d409e90ba81b344c4891813d2255022e91987f2810302dc097407fa22a44640a18f8080cf434c863813d21c101967cf8143229d00e6011800d01b22f4405987f508ba00e45e2824d173603a4012808b29a501169a2800c807300e423a800d01b202cc1269345008a2e3431589f901022fac03281a300ce0034a7e8427275e2fac07580e9004a2e341fe80b300fe4ba43f986210f362f940c28a4b02ee409a032c0e9004a1e5c3d7806481030ff423a81bd0faa01fa01cc08f001a18ac00694d30046201c5f580eb16f21a1c06c8bd10b5e0a0c5e280f5007203c4746887d106a17c42f987bb031a437c4048b8d21b226343bd403996f23fcc01c80ff175602cc5c681b3010103d697485c31c160f5c1fe8b8c81b318dc006403981ea2de2011cbf300720034011808f00d21eec0e38621178a2de45f5914917c9008e34580b3176e023c06c81c70046078c5bc40238c56008c07b8117011e03640e381c302d900e65f9847d001a523c3e587c501661f8c01c93ae83471d749d741a186f6411a0cfc05d0165067602f8f6c83371fc47b3417b81ce324c1f08c868187030c0bd418b83163da47b7813d1ed5028602180470141063e7ac85ef1ed5062e0c590c9028643520c5c14d002a43120bdc5450a4905e6307800c82eb16840064173801e13020b8d3851c9e054a0b4d0bf1ee2074482e40b582460f52013c00d2cb61e5c9c1861901d20ce4a73862102e200cc1958029004a18b43f182a5016a009c6fa8c551bfa1efc1c740b59b662f146dd8c3d032a05a2013c443004e318c05a8bf2804f05cc0138c5a82e71efc0004171801a0d1430c862d0c42539c07493831a9a2eac6a48d51004a14cc696416d81d63f9a0b5c6210c5654020b4c2072a4a0e0a0b3c4a524fe12e20b2c05f1eb103d607a801e802b13ac00a41638b2e00520adc5890029055e274801482a3139c00a414d89ca00520a4c4e30029051e27080148287137c00a413d89ba005209ac4db002904ce276801481df1a1c07740f3a8d603ca011c08f004504c636681b0825b181c2844105820a0032095c79f001904361f181f282070f941f18c8481cf1dbc5c140d9a9ce036a069c5850c7a160205ac35b07c2064c0b88b8b040d026e0df8d508123550c06d40898c560032035c6210d4e1a94a28405f8112005202dc59100290156335800c808b01ac5e84021800e016c2d0810d00be001c31684530136016c00388010d4a04340a285a10b3e00cc01085df2a0a0112010c45317e2001c89e84530136) (ReplayFast.packedGroup 6 0x240c06a80791b9a06ec33185af1e1622d202bc00502ea0782026c057037a05d48f98201000a00740bc80f3029e013202bc1bd02ea47cc10081751ba603ac002801d05723eec8529083057e008467d404d94ca33ea001c08f02ea01340de8005003a0354001404d803a05d4026805700e6062c09f8095000a02a406b80dc815300740ba804d016a015c03980a9031604fc04a82f103f206fc03895f123a209f423b96890176030c42e81d721b1030e0ba804d00ae01cc00e80b50152062c09f8095037e0bc4af8827d2d1203fc05dcff3027a3fda054c09500ae01cc026820102ea011462280ff031604fc7f980a91fed025602b8073009a05d40c58201037a05d404a80bb01aa06ea05dc13f00ae01cc55c4095827e015c0398ab9012a04fc0ba813d009a075c7fb4095812a007409f832300e2015c03980b5009a00140ba811d2d1642dc0f494bb1f76429486a88b32105025602b8073009a06f403c8175031604fc55c809501aa352205ac04d016a031c0618039037a05d48f98005003a02ec008804900a6052c071811b01de039401280f114ca15e408240f18402007467d8c731822110414d82570d0e046467740e5800a030c01c81bd02ea47cc1008079003a03945328cfb1822116c31a40e5837a05d48f980e481df001400e804902960044063811b00a6004c0de817523e605fc10f802501cb15e47b940e3816a02ec00e8175009a015c0de91f30092031c100807902120114071817b25b2008463940e383ea0a6c150889d23a1037604d81be817706f40ba80bb0169035e007801b003a03ec08381de818f05d40de800f0175030e00281bd02ea00740f3810f000712ec25e86bf0d7a004c2de8002816b015c026817501f201ce002817500e5015e0ba81bd00ae03240268079016a00140ba801d011e0ae205ac00503ca05d40c581b9027e02a4055cfbb0a6a4312054c13d03ae3fc204cd017027a405203dc1e521be04f4868404d809a1c7410b8721003a01ec09f8323040206f403c81750e7a0354047805d0072026409381ff018101ee026871f040206f40ba801d0e7a02d4653400383f207ac008800f0a4a000c32c40578d76035425d404d809a1f9c10b404d82ea015c026402994ca00a202bc057040206f403c801d00f604fc054828100721fac04780d5015603060df8d391aa230846a68e871a9102ae0f5813f03fa200203dc057037a067c10081bd00f2161c03d8045188a02bc69c851d01de024e047811480f7001400e814b282606f40ba80b480af05d40de801d015601ec02b8093016b03543f8808700fe03dc85b96890286066a049c01d027e038a02bc07b003a05d405580050e861bd437b870900ae007419181750fce0014084814b25d611cc19284330fe2023c02e80b480af05d40de80dd000a007409f87f1005201fc02b407b803a05d40848201037a01e40028587188a1a1c03d87430dea1c2467d80d701c901ee00e873f00f613f4157822680f708040ba807b01e2042462281bd00f214742c38d99035e1a1c07591df1da101ee00e8005064601ec140814a80f705d4026c1bd01ba1d0c025c6f3042900160fc81eb02ea001406186c50096023c267404b800a06f400e8145018e07dc0ba818b0fd61ff2002c08f030600140fb8145027605d400e95df009603040a080d50fe21f9c2fd80010d7e1b1c366879301da1d0c3bb804d00f6026c02e8092813709b4101404d852e0c8c026809b10120692025c05d028a060c002803901aa1fc4065804b2b49060e002865503ee05140ba818b287e060a060c6550181060e26791e70d8e006c06a85bc81db085c034930e81bf0354047865500d617ec06540c18ba6457a002c01d0cb200143a9801d0cb2001406080df009a3aac75382c10051030606a8237003a1964215843703e206f407682e703de00ac0a2805d0072060c060823900f608ec1258431086a07b404787e70f36070a11dc7f1085610d478f4237803a1964215843703e206f407682e703de07dc37b82410e0208dca3b805d047305d432c81f7028a06f4090818a846f079c2f241f7837a05d400e895128d647cc02792ed0d7a07dc06181f90ba21964215843712fe0b9cae74233a0b208cc82b4235812a30d2119c13520a908be81c81331e9d048609080b2844b0894822422da0d6051c837422b9ebe3d6c0a88f60844b410409e903682fb007428f817d02a5068638781a08447016c00f422180aa07c48cc421f803a1d820ddcdcd012a01e2006c1bb001906960d2800c806700cc006416b82d60032093c127001901ae035800c843b1574006421ba9fa003205dc0bb001903ee07d800c819f033c00640e181c20032031c063001901a6034800c817f02fc0064219a62a003210bc561001905660ac800c842b4ebc0064213a91e0032106d1510019005e00b800c8417450c0064209a5aa0032103d60b00190816b2d800c84074c2c0064201870e00320ffd38b001907f6109800c83f7486400641f98d4a00320fbc669001907d6346800c83e71aa400641eb8d4e00320c6c15b00f10376064937a81a704f4b4440c98042251a063c749018d02ae38f92c107420c8a04bc00d2a9e0166006866b0e360322022c09701aa0034022800d015600346ed8685021202bc6e685e70b5e016423a84b526160634078808901d617cc48c883701ba))) (q (q (ReplayFast.packedGroup 6 0x3544c187f324fa24e200bc3130411003602e808f007600340fa8021002e013e568820f042211e493e401781aa01740478089001200ec00b800d03ea013c010800b288a001c26089392a0212f435d839d00a6015c9a388e1024a0d5400f8d410101015e058809701ce0a7415091d10626026a029c0550d7e07d42a485e113e217ec2de84791972083a00bc1f5288a014c9c3920f0982540435f8017289e178200bc05526a2005cad38184801b00ec0fa804f0042022406a800c809f022406a807b010d0036006804903ea11d41088203288a00fc44d927c801b540425e8159017e003201dc0210076013c024923728f2007a01dc08901aa00ea010c089004100eea80893904290026004805d2ad2022406a9445011e07b40e1842b086a0e5c7478e791d4e288475740258006036c74780851d69002621581ed01120354047805d004a12940044025885610c421a83d50fc6086a005c08f01aa0332003c089011e03540128057014e072c01d800b000e022402f80aa814f009404780892bbd017e01281cb0076002c003805d011e00e404480d5040a03a43f58191039e074402f937901473d3c0a88f5480bf061c8f34025839600ec003802500be029a01bc0a320da00dc7af40a3815205240ab906a804b009402fc7eb0409009604480d5288a072c01d800b000e017401c8025270e06149318449254900f602f80a320ee402c836908520f21e0c2e2803c8147018409a900680bf0184804403b8172017c044805d016e001c047803901aa0d04149803b014603f4063403b811e022402e80b7052603540ed80fd0016001c02e80390112035491f924f009602540e7803b0206054409a907280bf0174005808900be02da063c18501830184025405f817209e402f400b800e0174047808901aa002c06081f508de02e40f98493003a015421380b70062297c305829300cd030625281c30246214c978400b80ba001c044808f01aa02e4005801d030a030c02a81f303ea4e0c0e14007889a001c047805d092623f423781c280ef000c0f1400b811e017453f82bb0385001e02e80390112035400580b9000611b41a08493016e1124003400b80161f8c102400b840e000c02e808f00720224106800b0ef605a403b8165003d002e106877b000602242d280b900ba023c05b829304f203f4397800a8147023c06a924f257a1afc35d88ad0fe607ec3ef405f87a20d5a01dc04b0076073c116404581d6017c7b54025808a009204fc9390fe5025e0518097225604cc8964097829a05248984045808a4de40e681d30292419a022c02501464de40e78f61028e3d7201fc08f007d0096022802520860524822403f80ba035405a80970272511401f80c104fe24e402a809e818702cc0b190e2807f035405a9629027200fc9a780390d8257b402240c187e60e7205dc65922be04b43f94025808a00940999040812f023c05d80e1012d02ee05a80d500aa12f402e8ad0812f025c05a80d500ba2b442b14097816a0354027946b09821afc2fd808f017617840fa8096817707b404bc05d038500fe05a934f01aa06dc02784c1012e4bb401f40978c02570435d8096816b58a4033404b80960892055c22b03020054099906c815306a47ad40a39f0e3e140a38f88813f129404ec1f503e5025604a80d880f3000c00e803580f200d2013c027026a055c7b54095812a04d40a8912c813342d409a90b6812f000c0aa84c0812b44940a3912080ff1c1c03dc05503e501e603c813502ae3df203ccf7b02924442034c1eb03f250e402985dd0a82027c32c86bf00d2057408785bc80e71fac086407183d607e425e84bb00221afc35e8875296901a602995a480af479c26786bb02e501368f384cf003631da025c04b028e054481a404ba08604d481c404583463d4a014c04500060074047817101aa05b403387f100520634001801d218e429c85c8483037500a6001801d011e05c402280670fce00043f8816d00aa025c10c802921ca429c85c88092c8d0116001802181aa0074010812e80871c6c37892e500c64762014c003003a023c0b8805d00720354014818d1b9a01146e98115004208cc075816f094a48b480b402980060074047817102b601e4014802102da019c3f896888043000c02a8219003a023c0b880d502aa05ac2608021019d00a6001801d095604d40b680672d161fc485b402180060384010802904390086001803f008604dc01080d528d6019a010c00301aa03848d2801d0dea1cfc3f8821d07b2017404780b9016601e40ff80210646030201fc04b0006029c014c6ff042900960a681471ea500860389396800f061406540058132406a001c1bd02ea000c0108b4b0219000e010804d000606f403c800502ea007402b8025000e1c6c01f82e90051001e0018021003a05d400281bd00f2013402b8025000e01a403d81e501a602aa034c003003a05d400281bd00f201340108057004a001c09f811d03d20794055813d21463ee47f88069212a496c08882f1136e4202034d33305ee225445880a2804b00943f8818a804b01fc07b823d2d1214d40da4021800606f406491d925ca11ec010812b004a05d40348101013a10a47839311009a007470d805d00720f940c580f5027e0f1c18f404d837a01e4100851d008a311434380030eda05d42c3804d00ae023c6e980eb0afa) (ReplayFast.packedGroup 6 0x42c8264009800e00143f4800103d6000c3f88089011e017406a818b029e02440c7803901a2053408f40078006035404480050fe2001c0c587ef029e0852003c0050112023c02e80b707fa00c2002c089011e017406a80090016009c0018007002a003429080170316076c002801b00624bc40098047024e029403e80610071006e06a805d0112009c00180070012005c0c581db0039005e047808900ba035407e962923ce541400b40159d763acc09e80151d6a03f470f400d800e002c01381f900aa022404780d50cb2003400d804d003b001c004808900ba03d4002802f0071006e01381f90016015432c8007011e03540244007804e006c04780892bbe001c00180db00ba007c01c401b8036008401380030112017405281ff00360084005802700060224047805d016e029401a812680371f9c0478089004e577c003800301b6002402e8001003605040d9803a8037017401c80270fce0174003801b042e0084000808f0112577c00180db004a008c00e801e804b001c00580270042000c12682308047045c7f681b12159008602e8089004e000c00d80210dd207e404787eb0fce0dac09880232cea00940088016804b007414087590645008e0e1820b038900863f3801b011e022400580272bbe1fac003805d0042008c2a18214803f011400f4021811e0224013800300ba035432986550bf616f403580130041008e0fc800300aa196411081ed086207bc21b8025232a52f40e0401b811e022400580272bbe1f9c0fc800300aa0024003805d0e3600cc02180230ef6469c3bb85210aca006c32c822103da10c42158025232a08a45e781668037002c02a80090112009c021871b00461ddc2908565234e023c001805d01aa19542fd85bd00d6006c9958016804702240058027008600cc39f871b0fce07e402a8009011e017406a880700c6084c07680230ef210c4290959b0aca037c2de801b13bd009e02e8039004e002c02a808f005a0174014809d038500d60fa81ed00aa05840af8c0100a100a60448009011e00a4aef802d006e0194020800b000e071c01e805304ae09ec02c8035090602bc00f805b0251014e014803d0e420224004800b26f601fa01ec0290fce1fac005803d07a6109ca25403d80521fac0058425289500de014800b00120224047805d00de4bc401880b72656129423a82810e7e1cf452b81dd050900b604780890052577c3f38009000e009c06d8037005a02641564037801200a401b808900ba009c05b87e701aa03a4027828d000e023c06d95df0fd600f40e78223208217bc824404f830e4c2201bc08f011200a4aef80090022010401b81d1039e4de47a881351e9d00a604480090052017405a803900da02aa014c0090112023c07e806680170024044808f00ba02cc00580530052017c0f5804f01fa01b60c881d1035a3db202fc00b0112023c2e1805300520224047800b1c16017405980d500be07b40fa801880bf0f5c02bc0c51b66064c62d4053811258a4005404f8112023c00591d70a3e017406a81eb2a0a05f40614029811e00a404495df001500a600580090112023c06a8029015607e40f58e8f00310126035815d2a72022a014c00b011e03f2005c08900ee002c00480290465007600e8293016d00b68349067026a4192014c0490fce01dc005805d016600240038089011e0354027802900ae036c00e805f010600b41eb80110882014c03681cf207e120c812406da20e07641db8daa805b02240048007011e036c02f805d01aa04441408a31015a127c200802c80bf0104032848300f1015e3f380090022015a014c0070112023c02f802901b5017e02e80b3011203540ca819900be01b411a8c5480db01dc0d3405f80921f9c3f5800b0312086a02bc0530bde44840e7903480a7449c0e7903c809f01dc0d3805d0166001c049404980ee00240448066805f073c0ea400b80ee002a006c1eb03f2023c06a80ba8017017405980090112023c006806f004e4bc405b803113324cac02384a508ea00bc03387eb0fce0a4c005828102c60f4c8428049014206840898fac8093017403080b2805f022402e80b700120254016800b00c100b6817902b026a40b2013c007011200a2006c05d01660024044800d003a06dc0a980bd004e438a008c05d01aa03a40c2400d80ba02cc0448163033a007a005c7e70fd602b425b827502ed00260048089011e017406a800d029e01a40058011005e01cc016403b85e6418a017c0b314be032a016c00d03d607e4004808f01aa150432c802d002616f4a9c878b0fe500b6006800903f207ac2a0865901aa0174047808900160044034800309821afc2de8021803602c400bc0cb007100460f581f9094a130425e86bf0a8200b2005c00d03d607e40048089011e035400584750422080c00880710a8202ea008c1eb03f2000c04480d52a4e021c37a854124fa19642fd86c702621d0a005c00d03f2000c044808f00ba0354005804f2a4d002e02e8089001a000c0fc802101aa00bc0a7800b288a001c047801700760124008800f15a22b62024c00d03d60224047805d01aa130449c84bd0fe6150427c8a8725a201d43c8403ba2e207fc0fe8209085a0494568941f16120d3c07381c8804301240364017801a022406a9445011e017414e82a1002e00840ff8ad12506027a010c0030112)) (q (ReplayFast.packedGroup 3 0x4407481ab00021fc4044808f0006001c07e80c0800f001c03080a2800f020c0ab8061045d000e0d58001034e000c002801101d2040400087e90fe2022404780610096402c705808d00ad000e00080050fe20224047805d275600fa000c00500021fbc10a400181aa0174047808903f207ac000800501fa000c8f3800f099e1aec260804d0fe2150c00a86588007479c007801903e207bc09095050055000600180050fe2022402e8001000e062cab48068800f0014044805d01aa02dc204804e800300143f4800100061fbc044808f00ba001c00480b70812103c14480db001617bc80b90db0216420a005d00320be) (ReplayFast.packedGroup 1 0x200143f787f1011203540d580e9042a004400180610df6493c0cb4003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42543 : (runProg 6 (evenMask 217) (s42543,get4 s42543 0) p42543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h56 h80 h103 h108 h120 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s42543 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7137,(R u1 Z3 1)⟩,⟨(R (R Z746 u13 13) u16 16),(R Z4276 u20 20),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1450,(R Z5203 u20 20),Z1450,Z1450⟩,⟨(R u108 Z2224 108),Z5856,(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨Z139,Z3465,(R (R Z7401 u16 16) u80 80),Z139⟩,⟨Z1025,Z4488,Z1025,Z1025⟩,⟨Z1613,(R (R (R Z5336 u20 20) u56 56) u120 120),Z1613,Z1613⟩,⟨(R u45 Z2394 45),Z6187,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z321,Z3680,(R (R (R Z7488 u16 16) u80 80) u128 128),Z321⟩,⟨Z1165,Z4774,Z1165,Z1165⟩,⟨(R u108 Z1853 108),(R (R Z5469 u56 56) u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2557 113),Z6494,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z506 u78 78),(R Z3988 u20 20),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1327,(R Z4940 u20 20),Z1327,Z1327⟩,⟨(R u39 Z2000 39),(R (R Z5634 u56 56) u120 120),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2893,(R Z6828 u128 128),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3274,(R (R (R Z7201 u16 16) u80 80) u128 128),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4324,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1477 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5974,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩⟩,⟨⟨Z179,Z3531,(R (R Z7423 u16 16) u80 80),Z179⟩,⟨Z1041,Z4556,Z1041,Z1041⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5362 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6278,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩⟩,⟨⟨Z356,Z3735,Z7688,Z356⟩,⟨Z1196,Z4806,Z1196,Z1196⟩,⟨(R u109 Z1905 109),(R (R Z5517 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),Z6586,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z531,(R (R Z4036 u56 56) u120 120),Z531,Z531⟩,⟨Z1359,Z4967,Z1359,Z1359⟩,⟨Z2074,Z5673,Z2074,Z2074⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z6886 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,Z7257,(R u1 Z45 1)⟩,⟨Z927,Z4376,Z927,Z927⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5262,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2306 45),Z6054,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3578,(R (R Z7442 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1108,(R (R Z4659 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1762,(R (R (R Z5404 u20 20) u56 56) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2509 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z389,Z3797,Z7742,Z389⟩,⟨Z1232,Z4837,Z1232,Z1232⟩,⟨Z1951,Z5554,Z1951,Z1951⟩,⟨(R u124 Z2674 124),Z6694,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z560,Z4096,Z560,Z560⟩,⟨Z1389,Z4995,Z1389,Z1389⟩,⟨Z2144,Z5719,Z2144,Z2144⟩,⟨(R Z3020 u60 60),(R (R Z6941 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3417,(R (R Z7305 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z979,Z4430,Z979,Z979⟩,⟨(R u29 Z1565 29),Z5306,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6118,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z286,Z3620,(R (R Z7462 u16 16) u80 80),Z286⟩,⟨Z1139,(R (R Z4720 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1824,Z5436,Z1824,Z1824⟩,⟨(R u49 Z2525 49),Z6414,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3855,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1281 93),Z4888,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1973,Z5599,Z1973,Z1973⟩,⟨Z2770,Z6773,Z2770,Z2770⟩⟩,⟨⟨(R u108 Z601 108),Z4231,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1416,Z5028,Z1416,Z1416⟩,⟨Z2179,(R (R Z5775 u56 56) u120 120),Z2179,Z2179⟩,⟨(R u124 Z3080 124),Z7012,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3216,Z7179,(R u1 Z12 1)⟩,⟨Z767,(R Z4292 u20 20),Z767,Z767⟩,⟨(R u124 Z1454 124),Z5210,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2233,Z5883,Z2233,Z2233⟩⟩,⟨⟨Z159,Z3491,(R (R Z7406 u16 16) u80 80),Z159⟩,⟨Z1029,(R (R Z4499 u56 56) u120 120),Z1029,Z1029⟩,⟨(R Z1630 u16 16),(R Z5342 u20 20),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u45 Z2398 45),Z6210,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z332,Z3706,Z7607,Z332⟩,⟨Z1172,(R Z4784 u20 20),Z1172,Z1172⟩,⟨Z1857,Z5480,Z1857,Z1857⟩,⟨(R u49 Z2577 49),Z6534,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3994,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1335,(R Z4946 u20 20),Z1335,Z1335⟩,⟨(R u39 Z2031 39),(R (R Z5643 u56 56) u120 120),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2921 113),Z6833,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,Z7234,(R u65 Z32 65)⟩,⟨(R Z904 u20 20),Z4334,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1486 93),Z5241,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5994,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨Z184,Z3540,(R (R Z7428 u16 16) u80 80),Z184⟩,⟨(R u93 Z1076 93),Z4568,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5372 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z6298 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z363,Z3741,(R Z7696 u128 128),Z363⟩,⟨Z1200,Z4814,Z1200,Z1200⟩,⟨Z1925,Z5526,Z1925,Z1925⟩,⟨(R u113 Z2615 113),Z6606,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z541,Z4065,Z541,Z541⟩,⟨Z1365,Z4973,Z1365,Z1365⟩,⟨(R (R Z2081 u103 103) u120 120),Z5679,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u126 Z2978 126),Z6906,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,Z7270,(R u65 Z65 65)⟩,⟨Z932,Z4386,Z932,Z932⟩,⟨(R u93 Z1527 93),Z5268,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2315 109),Z6066,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z244,Z3589,(R (R Z7447 u16 16) u80 80),Z244⟩,⟨Z1116,Z4672,Z1116,Z1116⟩,⟨Z1789,Z5419,Z1789,Z1789⟩,⟨(R u113 Z2513 113),Z6350,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z398,Z3813,Z7770,Z398⟩,⟨Z1239,Z4848,Z1239,Z1239⟩,⟨Z1957,(R (R Z5568 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u113 Z2713 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z564,(R (R Z4108 u56 56) u120 120),Z564,Z564⟩,⟨Z1400,Z5003,Z1400,Z1400⟩,⟨(R Z2158 u44 44),Z5732,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3029 124),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3433,Z7345,(R u1 Z103 1)⟩,⟨Z985,Z4444,Z985,Z985⟩,⟨(R u29 Z1569 29),(R Z5316 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2356 109),Z6134,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z296,Z3637,(R (R (R Z7467 u16 16) u80 80) u128 128),Z296⟩,⟨Z1144,Z4737,Z1144,Z1144⟩,⟨Z1831,Z5443,Z1831,Z1831⟩,⟨(R u49 Z2529 49),Z6434,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u14 Z465 14),Z3875,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1293 93),(R Z4921 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1978 39),(R (R Z5604 u56 56) u120 120),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u126 Z2780 126),(R (R Z6783 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4239 u56 56) u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5042,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2204,(R (R Z5798 u56 56) u120 120),Z2204,Z2204⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z7068 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3235,(R (R Z7190 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z773 u80 80),Z4314,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u124 Z1458 124),(R (R Z5218 u56 56) u120 120),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u108 Z2270 108),Z5935,(R u108 Z2270 108),(R u108 Z2270 108)⟩⟩,⟨⟨(R Z165 u20 20),Z3498,(R (R Z7411 u16 16) u80 80),(R Z165 u20 20)⟩,⟨Z1033,Z4516,Z1033,Z1033⟩,⟨(R Z1654 u128 128),(R (R (R Z5348 u20 20) u56 56) u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2421 109),Z6238,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z347,Z3715,Z7643,Z347⟩,⟨Z1179,(R Z4790 u20 20),Z1179,Z1179⟩,⟨(R u108 Z1861 108),(R (R Z5495 u56 56) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2587 49),Z6550,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z516,Z4012,Z516,Z516⟩,⟨Z1348,Z4953,Z1348,Z1348⟩,⟨(R u39 Z2037 39),Z5654,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2934 113),Z6842,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3327,Z7244,(R u1 Z37 1)⟩,⟨Z908,Z4344,Z908,Z908⟩,⟨(R u93 Z1491 93),Z5247,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2290 108),Z6022,(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨Z189,Z3547,(R (R Z7432 u16 16) u80 80),Z189⟩,⟨Z1091,(R (R Z4606 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1735,(R Z5384 u20 20),Z1735,Z1735⟩,⟨(R u49 Z2497 49),(R (R Z6307 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z372,Z3761,Z7706,Z372⟩,⟨Z1209,Z4820,Z1209,Z1209⟩,⟨Z1937,Z5533,Z1937,Z1937⟩,⟨Z2628,Z6618,Z2628,Z2628⟩⟩,⟨⟨Z546,Z4071,Z546,Z546⟩,⟨Z1374,Z4980,Z1374,Z1374⟩,⟨(R u45 Z2089 45),Z5693,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R Z6917 u16 16) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,(R (R Z7295 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z957 u20 20),Z4396,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5279,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2321 109),Z6086,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u14 Z261 14),Z3596,(R (R (R Z7452 u16 16) u80 80) u128 128),(R u14 Z261 14)⟩,⟨Z1122,Z4692,Z1122,Z1122⟩,⟨(R Z1813 u103 103),Z5425,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2517 113),Z6366,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3830,Z7803,(R Z403 u80 80)⟩,⟨(R Z1249 u120 120),(R (R Z4855 u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1963,(R (R Z5583 u56 56) u120 120),Z1963,Z1963⟩,⟨(R Z2731 u125 125),Z6755,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z573,Z4194,Z573,Z573⟩,⟨Z1407,(R (R Z5008 u56 56) u120 120),Z1407,Z1407⟩,⟨(R u108 Z2164 108),Z5738,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3033 124),Z6971,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3454,Z7362,(R u65 Z117 65)⟩,⟨Z1017,(R (R Z4454 u56 56) u120 120),Z1017,Z1017⟩,⟨(R u93 Z1583 93),(R Z5321 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6154,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z300,Z3644,(R (R (R Z7478 u16 16) u80 80) u128 128),Z300⟩,⟨Z1148,Z4742,Z1148,Z1148⟩,⟨Z1845,Z5453,Z1845,Z1845⟩,⟨(R u113 Z2549 113),Z6454,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z475,Z3883,Z475,Z475⟩,⟨Z1309,Z4926,Z1309,Z1309⟩,⟨(R u39 Z1989 39),(R (R Z5613 u56 56) u120 120),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u39 Z2807 39),(R (R Z6789 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4254 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1442,Z5050,Z1442,Z1442⟩,⟨(R Z2210 u44 44),(R (R Z5807 u56 56) u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R Z7072 u16 16) u80 80),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3259 u125 125) u128 128),(R (R Z7194 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4318,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1472 29),Z5224,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5958,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩⟩,⟨⟨Z174,Z3505,(R (R Z7415 u16 16) u80 80),Z174⟩,⟨Z1037,(R (R Z4538 u56 56) u120 120),Z1037,Z1037⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5356 u20 20),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2456 u44 44),Z6254,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R Z351 u103 103),Z3721,(R Z7659 u128 128),(R Z351 u103 103)⟩,⟨Z1190,Z4800,Z1190,Z1190⟩,⟨Z1867,Z5509,Z1867,Z1867⟩,⟨(R u49 Z2591 49),(R Z6567 u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z522,Z4028,Z522,Z522⟩,⟨Z1355,Z4960,Z1355,Z1355⟩,⟨Z2045,(R (R Z5659 u56 56) u120 120),Z2045,Z2045⟩,⟨Z2956,(R Z6855 u128 128),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3337,Z7251,(R u1 Z41 1)⟩,⟨Z923,(R (R Z4356 u56 56) u120 120),Z923,Z923⟩,⟨(R (R u93 Z1499 93) u125 125),Z5252,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2300 45),Z6038,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z193,Z3564,(R (R Z7436 u16 16) u80 80),Z193⟩,⟨Z1101,Z4650,Z1101,Z1101⟩,⟨Z1750,(R Z5398 u20 20),Z1750,Z1750⟩,⟨(R u49 Z2505 49),(R (R Z6319 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z382,Z3765,Z7735,Z382⟩,⟨(R (R Z1227 u20 20) u56 56),Z4827,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1946,(R (R Z5538 u56 56) u120 120),Z1946,Z1946⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6662,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z555,Z4082,Z555,Z555⟩,⟨Z1381,(R (R Z4987 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u109 Z2121 109),Z5701,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 Z2991 126),(R (R Z6936 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨Z88,Z3395,(R (R Z7299 u16 16) u80 80),Z88⟩,⟨Z968,(R (R Z4408 u56 56) u120 120),Z968,Z968⟩,⟨(R u29 Z1555 29),Z5298,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6106,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z270,Z3616,(R (R Z7457 u16 16) u80 80),Z270⟩,⟨Z1132,Z4706,Z1132,Z1132⟩,⟨Z1818,Z5431,Z1818,Z1818⟩,⟨(R u113 Z2521 113),Z6390,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3845,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,Z4869,Z1254,Z1254⟩,⟨Z1968,Z5592,Z1968,Z1968⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z6764 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4207,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1411,Z5022,Z1411,Z1411⟩,⟨(R u108 Z2174 108),Z5746,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3038,(R Z6991 u128 128),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3460,Z7375,(R u65 Z127 65)⟩,⟨Z1021,Z4472,Z1021,Z1021⟩,⟨(R u93 Z1593 93),(R Z5330 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6174 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z314,Z3671,(R (R Z7484 u16 16) u80 80),Z314⟩,⟨Z1155,(R Z4768 u20 20),Z1155,Z1155⟩,⟨(R u108 Z1849 108),Z5459,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2553 113),Z6474,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z483,Z3887,Z483,Z483⟩,⟨Z1318,(R (R Z4933 u56 56) u120 120),Z1318,Z1318⟩,⟨(R u39 Z1995 39),Z5620,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6818,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4265 u20 20),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u124 Z1446 124),(R Z5197 u20 20),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2217 108),(R (R Z5843 u56 56) u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7078 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R Z7173 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R (R Z747 u13 13) u16 16),(R Z4278 u20 20),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1451,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1451,Z1451⟩,⟨(R u108 Z2225 108),(R (R Z5859 u56 56) u120 120),(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨Z141,Z3467,(R (R Z7402 u16 16) u80 80),Z141⟩,⟨Z1026,Z4491,Z1026,Z1026⟩,⟨Z1624,(R Z5339 u20 20),Z1624,Z1624⟩,⟨(R u45 Z2395 45),Z6194,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z328,Z3682,Z7501,Z328⟩,⟨Z1167,Z4775,Z1167,Z1167⟩,⟨Z1854,Z5475,Z1854,Z1854⟩,⟨(R u113 Z2558 113),Z6498,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3990,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1328,(R Z4941 u20 20),Z1328,Z1328⟩,⟨(R u39 Z2001 39),Z5637,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u49 Z2895 49),Z6829,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3285 u56 56) u60 60) u62 62),Z7227,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4326,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5234,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u108 Z2281 108),Z5978,(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨Z180,Z3536,(R (R Z7424 u16 16) u80 80),Z180⟩,⟨Z1042,Z4562,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5363 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6282,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩⟩,⟨⟨Z357,Z3737,Z7689,Z357⟩,⟨Z1197,(R (R Z4809 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u109 Z1906 109),Z5521,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),Z6590,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z533,(R Z4060 u20 20),Z533,Z533⟩,⟨Z1360,Z4968,Z1360,Z1360⟩,⟨(R (R Z2077 u103 103) u120 120),Z5674,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z6902 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3353,Z7259,(R u65 Z62 65)⟩,⟨Z928,Z4382,Z928,Z928⟩,⟨(R u29 Z1505 29),Z5263,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6055,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3581,(R (R (R Z7443 u16 16) u80 80) u128 128),(R u65 Z227 65)⟩,⟨Z1111,(R (R Z4660 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1763,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1763,Z1763⟩,⟨(R u113 Z2510 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z391,Z3799,Z7743,Z391⟩,⟨Z1233,Z4838,Z1233,Z1233⟩,⟨Z1953,(R (R Z5555 u56 56) u120 120),Z1953,Z1953⟩,⟨(R Z2677 u120 120),(R (R Z6716 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z561,Z4099,Z561,Z561⟩,⟨Z1391,Z4997,Z1391,Z1391⟩,⟨Z2145,Z5720,Z2145,Z2145⟩,⟨(R Z3023 u60 60),(R (R Z6942 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3422,(R (R (R Z7306 u16 16) u80 80) u128 128),(R u1 Z99 1)⟩,⟨Z980,Z4431,Z980,Z980⟩,⟨(R u29 Z1566 29),(R (R Z5309 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2334 45),Z6122,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z289,Z3632,(R (R Z7463 u16 16) u80 80),Z289⟩,⟨Z1140,Z4734,Z1140,Z1140⟩,⟨Z1825,Z5437,Z1825,Z1825⟩,⟨(R u49 Z2526 49),Z6418,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z455,Z3861,Z455,Z455⟩,⟨(R u93 Z1286 93),(R (R Z4890 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,Z5601,Z1974,Z1974⟩,⟨(R u126 Z2777 126),(R (R Z6779 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z605,Z4232,Z605,Z605⟩,⟨Z1419,Z5037,Z1419,Z1419⟩,⟨Z2182,(R (R Z5785 u56 56) u120 120),Z2182,Z2182⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z7015 u128 128),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3217,Z7180,(R u1 Z14 1)⟩,⟨Z768,(R (R (R Z4298 u20 20) u56 56) u120 120),Z768,Z768⟩,⟨(R u124 Z1455 124),Z5213,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2235,Z5899,Z2235,Z2235⟩⟩,⟨⟨(R Z162 u20 20),Z3493,(R (R Z7407 u16 16) u80 80),(R Z162 u20 20)⟩,⟨Z1030,(R (R Z4500 u56 56) u120 120),Z1030,Z1030⟩,⟨(R Z1631 u16 16),(R Z5345 u20 20),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u109 Z2411 109),Z6214,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z334,Z3707,Z7634,Z334⟩,⟨Z1174,(R Z4785 u20 20),Z1174,Z1174⟩,⟨(R u108 Z1858 108),Z5488,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2578 49),Z6535,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3998,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1341,(R Z4947 u20 20),Z1341,Z1341⟩,⟨(R u39 Z2032 39),Z5646,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2927 113),(R Z6838 u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3320,Z7238,(R u65 Z34 65)⟩,⟨(R Z905 u20 20),Z4336,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1487 93),Z5242,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5998,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩⟩,⟨⟨Z185,Z3542,(R (R Z7429 u16 16) u80 80),Z185⟩,⟨(R u93 Z1077 93),(R (R Z4576 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1712,(R Z5373 u20 20),Z1712,Z1712⟩,⟨(R u49 Z2490 49),(R (R Z6302 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z365,Z3756,Z7697,Z365⟩,⟨Z1201,Z4816,Z1201,Z1201⟩,⟨Z1928,Z5527,Z1928,Z1928⟩,⟨(R u113 Z2616 113),Z6610,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z543,Z4066,Z543,Z543⟩,⟨Z1368,(R (R Z4975 u56 56) u120 120),Z1368,Z1368⟩,⟨(R Z2082 u120 120),Z5687,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z2979 126),Z6908,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3366,(R Z7282 u128 128),(R u65 Z66 65)⟩,⟨Z933,Z4387,Z933,Z933⟩,⟨(R u93 Z1528 93),Z5271,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2317 109),Z6070,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z247,Z3591,(R (R Z7448 u16 16) u80 80),Z247⟩,⟨Z1117,(R (R Z4678 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1800,Z5420,Z1800,Z1800⟩,⟨(R u113 Z2514 113),Z6354,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3814,Z7771,(R Z400 u80 80)⟩,⟨Z1241,Z4849,Z1241,Z1241⟩,⟨Z1960,Z5571,Z1960,Z1960⟩,⟨(R u113 Z2714 113),Z6750,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z565,Z4119,Z565,Z565⟩,⟨Z1402,Z5005,Z1402,Z1402⟩,⟨(R Z2159 u44 44),Z5733,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3030 124),Z6948,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3434,Z7353,(R u1 Z104 1)⟩,⟨Z986,Z4447,Z986,Z986⟩,⟨(R u93 Z1580 93),(R Z5317 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z6138,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3639,(R (R Z7474 u16 16) u80 80),(R Z297 u78 78)⟩,⟨Z1145,Z4738,Z1145,Z1145⟩,⟨Z1834,Z5447,Z1834,Z1834⟩,⟨(R u49 Z2530 49),Z6438,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u14 Z466 14),Z3880,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1299 93),Z4922,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1983 39),Z5607,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2783 u120 120),(R (R Z6784 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4240 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5043 u56 56) u120 120),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2205,Z5801,Z2205,Z2205⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z7069 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3237,(R (R Z7191 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z774 u80 80),Z4315,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u124 Z1459 124),Z5221,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5939,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩⟩,⟨⟨(R Z166 u20 20),Z3500,(R (R Z7412 u16 16) u80 80),(R Z166 u20 20)⟩,⟨Z1034,Z4526,Z1034,Z1034⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5352 u20 20),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2424 109),Z6242,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z348 u103 103),Z3716,Z7644,(R Z348 u103 103)⟩,⟨Z1180,(R Z4793 u20 20),Z1180,Z1180⟩,⟨(R u108 Z1862 108),Z5498,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u49 Z2588 49),Z6554,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z518,Z4016,Z518,Z518⟩,⟨Z1350,Z4954,Z1350,Z1350⟩,⟨(R u39 Z2039 39),Z5656,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2939 113),(R Z6847 u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,(R Z7247 u128 128),(R u1 Z38 1)⟩,⟨Z920,Z4350,Z920,Z920⟩,⟨(R u93 Z1493 93),Z5248,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),Z6030,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z190,Z3550,(R (R (R Z7433 u16 16) u80 80) u128 128),Z190⟩,⟨Z1095,(R (R Z4607 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1736,(R Z5385 u20 20),Z1736,Z1736⟩,⟨(R u49 Z2499 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3762,Z7710,(R Z377 u16 16)⟩,⟨Z1215,(R (R Z4822 u56 56) u120 120),Z1215,Z1215⟩,⟨Z1940,Z5535,Z1940,Z1940⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6622,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z548,Z4072,Z548,Z548⟩,⟨Z1376,Z4981,Z1376,Z1376⟩,⟨Z2107,(R (R Z5694 u56 56) u120 120),Z2107,Z2107⟩,⟨(R u124 Z2987 124),(R (R Z6932 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3378,(R (R Z7296 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z959 u20 20),(R (R Z4405 u56 56) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5281 u56 56) u120 120),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2322 109),Z6090,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u14 Z262 14),Z3613,(R (R Z7453 u16 16) u80 80),(R u14 Z262 14)⟩,⟨Z1125,(R (R Z4694 u56 56) u120 120),Z1125,Z1125⟩,⟨(R Z1814 u103 103),Z5426,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2518 113),Z6378,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3841,Z7808,(R Z404 u80 80)⟩,⟨(R Z1250 u120 120),Z4858,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1965,Z5587,Z1965,Z1965⟩,⟨Z2734,Z6756,Z2734,Z2734⟩⟩,⟨⟨Z579,Z4196,Z579,Z579⟩,⟨Z1408,Z5011,Z1408,Z1408⟩,⟨(R u108 Z2165 108),(R (R Z5739 u56 56) u120 120),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 Z3034 124),Z6974,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3455,Z7364,(R u65 Z118 65)⟩,⟨Z1018,(R (R Z4455 u56 56) u120 120),Z1018,Z1018⟩,⟨(R u93 Z1590 93),(R (R (R Z5323 u20 20) u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6158,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z308,Z3649,(R (R Z7479 u16 16) u80 80),Z308⟩,⟨Z1149,Z4744,Z1149,Z1149⟩,⟨(R u108 Z1846 108),Z5455,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2550 113),Z6458,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u14 Z476 14),Z3884,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1310,Z4928,Z1310,Z1310⟩,⟨(R u39 Z1990 39),Z5616,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2828,(R (R Z6790 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4256 u20 20),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u124 Z1443 124),(R (R Z5053 u56 56) u120 120),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2211 u44 44),(R (R Z5813 u56 56) u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7073 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3260 u125 125) u128 128),(R (R Z7196 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4319,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1473 29),Z5228,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2275 108),Z5962,(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨Z175,Z3506,(R (R Z7419 u16 16) u80 80),Z175⟩,⟨Z1038,(R (R Z4539 u56 56) u120 120),Z1038,Z1038⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5357 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6258,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R Z352 u103 103),Z3722,Z7661,(R Z352 u103 103)⟩,⟨Z1192,Z4802,Z1192,Z1192⟩,⟨Z1871,Z5512,Z1871,Z1871⟩,⟨(R u113 Z2602 113),Z6570,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z524,(R (R Z4033 u56 56) u120 120),Z524,Z524⟩,⟨Z1356,(R (R Z4962 u56 56) u120 120),Z1356,Z1356⟩,⟨Z2048,Z5662,Z2048,Z2048⟩,⟨(R (R Z2969 u60 60) u62 62),Z6857,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3339,Z7253,(R u1 Z42 1)⟩,⟨Z924,Z4366,Z924,Z924⟩,⟨Z1500,Z5253,Z1500,Z1500⟩,⟨(R u45 Z2302 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3566,(R (R Z7438 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1102,Z4652,Z1102,Z1102⟩,⟨Z1759,(R (R (R Z5399 u20 20) u56 56) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2506 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z383,Z3793,Z7737,Z383⟩,⟨Z1228,Z4829,Z1228,Z1228⟩,⟨Z1947,Z5542,Z1947,Z1947⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6666,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z556,Z4083,Z556,Z556⟩,⟨Z1382,Z4990,Z1382,Z1382⟩,⟨(R u109 Z2128 109),(R (R Z5704 u56 56) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,(R (R Z6937 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3399,(R (R Z7301 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z969,Z4418,Z969,Z969⟩,⟨(R u29 Z1556 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2329,(R (R Z6110 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z276,Z3617,(R (R Z7458 u16 16) u80 80),Z276⟩,⟨Z1133,Z4708,Z1133,Z1133⟩,⟨Z1819,Z5432,Z1819,Z1819⟩,⟨Z2522,Z6394,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z440 65),Z3847,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1255 29),(R (R Z4872 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,(R (R Z5594 u56 56) u120 120),Z1969,Z1969⟩,⟨(R Z2757 u56 56),Z6769,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z593,Z4216,Z593,Z593⟩,⟨Z1412,Z5023,Z1412,Z1412⟩,⟨(R u108 Z2176 108),(R (R Z5749 u56 56) u120 120),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3042,Z7001,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3462,(R Z7387 u128 128),(R u65 Z128 65)⟩,⟨Z1022,Z4475,Z1022,Z1022⟩,⟨(R u93 Z1594 93),(R Z5331 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2385 45),(R (R Z6175 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u39 Z315 39),Z3672,(R (R (R Z7485 u16 16) u80 80) u128 128),(R u39 Z315 39)⟩,⟨Z1158,Z4769,Z1158,Z1158⟩,⟨Z1850,(R (R Z5460 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2554 113),Z6478,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z488,Z3976,Z488,Z488⟩,⟨Z1321,Z4936,Z1321,Z1321⟩,⟨(R u39 Z1996 39),(R (R Z5621 u56 56) u120 120),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6819,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4268 u20 20),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1447,(R Z5198 u20 20),Z1447,Z1447⟩,⟨(R u108 Z2219 108),Z5846,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3201 126),(R (R Z7080 u16 16) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u126 (R Z3209 u125 125) 126),Z7177,(R u1 Z10 1)⟩,⟨(R (R Z748 u13 13) u16 16),(R Z4280 u20 20),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u124 Z1452 124),Z5208,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2230,(R (R Z5865 u56 56) u120 120),Z2230,Z2230⟩⟩,⟨⟨Z146,Z3488,(R (R Z7403 u16 16) u80 80),Z146⟩,⟨Z1027,Z4492,Z1027,Z1027⟩,⟨(R Z1627 u16 16),(R Z5340 u20 20),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6198,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z329,Z3684,Z7517,Z329⟩,⟨Z1169,(R (R Z4780 u56 56) u120 120),Z1169,Z1169⟩,⟨(R u108 Z1855 108),Z5476,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2575,Z6502,Z2575,Z2575⟩⟩,⟨⟨(R Z508 u78 78),Z3991,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1330,(R Z4942 u20 20),Z1330,Z1330⟩,⟨(R u39 Z2002 39),(R (R Z5639 u56 56) u120 120),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u49 Z2907 49),Z6830,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3317,Z7228,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4330,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1484 93),Z5237,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5982,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩⟩,⟨⟨Z181,Z3538,(R (R Z7425 u16 16) u80 80),Z181⟩,⟨(R u29 Z1044 29),Z4564,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5368 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u108 Z2466 108),Z6286,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z359,Z3738,Z7691,Z359⟩,⟨Z1198,Z4812,Z1198,Z1198⟩,⟨(R Z1920 u103 103),Z5523,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),Z6594,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z536,Z4062,Z536,Z536⟩,⟨Z1362,Z4970,Z1362,Z1362⟩,⟨(R (R Z2079 u103 103) u120 120),Z5675,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z2975 124),Z6903,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3355,Z7266,(R u65 Z63 65)⟩,⟨Z930,Z4384,Z930,Z930⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5264 u56 56) u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2313 109),Z6058,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3582,(R (R Z7444 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1113,Z4670,Z1113,Z1113⟩,⟨Z1765,(R (R (R Z5414 u20 20) u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2511 113),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z392,Z3800,Z7744,Z392⟩,⟨Z1235,Z4839,Z1235,Z1235⟩,⟨Z1954,Z5566,Z1954,Z1954⟩,⟨(R u49 Z2682 49),Z6720,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z562,(R (R Z4106 u56 56) u120 120),Z562,Z562⟩,⟨Z1394,(R (R Z4998 u56 56) u120 120),Z1394,Z1394⟩,⟨Z2156,(R (R Z5721 u56 56) u120 120),Z2156,Z2156⟩,⟨(R u124 Z3026 124),(R (R Z6943 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3427,Z7343,(R u1 Z100 1)⟩,⟨Z983,Z4434,Z983,Z983⟩,⟨(R u29 Z1567 29),(R Z5313 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6126,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3633,(R (R Z7464 u16 16) u80 80),(R Z294 u78 78)⟩,⟨Z1142,(R Z4735 u20 20),Z1142,Z1142⟩,⟨Z1828,(R (R Z5439 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u49 Z2527 49),Z6426,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,⟨(R u93 Z1287 93),(R (R Z4894 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,Z5602,Z1975,Z1975⟩,⟨(R u126 Z2778 126),(R (R Z6781 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u108 Z606 108),Z4236,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1425,(R (R Z5038 u56 56) u120 120),Z1425,Z1425⟩,⟨Z2187,Z5796,Z2187,Z2187⟩,⟨(R u124 Z3082 124),(R (R Z7053 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3232,(R (R Z7188 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z771 u80 80),(R (R (R Z4300 u20 20) u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1456,Z5215,Z1456,Z1456⟩,⟨Z2241,Z5907,Z2241,Z2241⟩⟩,⟨⟨Z163,Z3495,(R (R Z7409 u16 16) u80 80),Z163⟩,⟨Z1031,Z4510,Z1031,Z1031⟩,⟨(R Z1632 u16 16),(R Z5346 u20 20),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u109 Z2412 109),Z6218,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z340,Z3708,Z7637,Z340⟩,⟨Z1175,(R Z4788 u20 20),Z1175,Z1175⟩,⟨(R u108 Z1859 108),(R (R Z5490 u56 56) u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2579 49),Z6538,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z512,Z4008,Z512,Z512⟩,⟨Z1344,(R (R (R Z4948 u20 20) u56 56) u120 120),Z1344,Z1344⟩,⟨(R u39 Z2034 39),(R (R Z5649 u56 56) u120 120),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2928 113),Z6839,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z35,Z3323,Z7239,Z35⟩,⟨(R Z906 u20 20),Z4341,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1489 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6010,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨Z186,Z3545,(R (R Z7430 u16 16) u80 80),Z186⟩,⟨(R u93 Z1082 93),Z4588,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1723,(R Z5376 u20 20),Z1723,Z1723⟩,⟨(R u49 Z2492 49),(R (R Z6303 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z366,Z3758,Z7699,Z366⟩,⟨Z1203,Z4817,Z1203,Z1203⟩,⟨Z1931,(R (R Z5528 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u113 Z2617 113),Z6614,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z544,Z4068,Z544,Z544⟩,⟨Z1369,Z4978,Z1369,Z1369⟩,⟨Z2083,(R (R Z5689 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u126 (R u124 Z2983 124) 126),Z6909,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,(R (R Z7293 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z934,Z4388,Z934,Z934⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5273 u56 56) u120 120),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2318 109),Z6078,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u14 Z255 14),Z3594,(R (R Z7449 u16 16) u80 80),(R u14 Z255 14)⟩,⟨Z1119,(R (R Z4679 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1811,Z5422,Z1811,Z1811⟩,⟨(R u113 Z2515 113),Z6358,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3816,Z7772,(R Z401 u80 80)⟩,⟨Z1244,Z4850,Z1244,Z1244⟩,⟨Z1961,(R (R Z5573 u56 56) u120 120),Z1961,Z1961⟩,⟨(R u113 Z2719 113),Z6753,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z567,Z4120,Z567,Z567⟩,⟨Z1403,Z5006,Z1403,Z1403⟩,⟨Z2161,(R (R Z5734 u56 56) u120 120),Z2161,Z2161⟩,⟨(R u124 Z3031 124),Z6951,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3451,Z7354,(R u65 Z115 65)⟩,⟨Z988,Z4448,Z988,Z988⟩,⟨(R u93 Z1581 93),(R Z5318 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6146,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z298 u78 78),Z3641,(R (R Z7475 u16 16) u80 80),(R Z298 u78 78)⟩,⟨Z1146,Z4739,Z1146,Z1146⟩,⟨Z1837,Z5448,Z1837,Z1837⟩,⟨(R u49 Z2531 49),Z6442,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u14 Z471 14),Z3881,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1304,Z4923,Z1304,Z1304⟩,⟨(R u39 Z1984 39),Z5608,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2787,(R (R Z6785 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4251,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1440,Z5046,Z1440,Z1440⟩,⟨Z2207,(R (R Z5803 u56 56) u120 120),Z2207,Z2207⟩,⟨(R u124 Z3093 124),(R (R Z7070 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3257,(R (R Z7192 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z776,Z4316,Z776,Z776⟩,⟨Z1460,Z5222,Z1460,Z1460⟩,⟨(R u108 Z2272 108),Z5947,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨(R Z167 u20 20),Z3501,(R (R Z7413 u16 16) u80 80),(R Z167 u20 20)⟩,⟨Z1035,Z4528,Z1035,Z1035⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5353 u20 20),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2433 u103 103),Z6246,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R Z349 u103 103),Z3718,(R Z7651 u128 128),(R Z349 u103 103)⟩,⟨Z1181,(R (R (R Z4795 u20 20) u56 56) u120 120),Z1181,Z1181⟩,⟨Z1863,(R (R Z5499 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u49 Z2589 49),Z6558,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z519,Z4022,Z519,Z519⟩,⟨Z1353,Z4957,Z1353,Z1353⟩,⟨Z2041,Z5657,Z2041,Z2041⟩,⟨(R Z2942 u125 125),Z6848,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3333,Z7248,(R u1 Z39 1)⟩,⟨Z921,(R (R Z4354 u56 56) u120 120),Z921,Z921⟩,⟨(R u93 Z1494 93),Z5249,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2298 45),Z6034,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z191,Z3559,(R (R Z7434 u16 16) u80 80),Z191⟩,⟨Z1096,(R (R Z4608 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1737,(R (R (R Z5386 u20 20) u56 56) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2500 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3763,(R Z7722 u128 128),(R Z379 u16 16)⟩,⟨(R (R Z1224 u20 20) u56 56),Z4825,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1943,Z5536,Z1943,Z1943⟩,⟨(R (R Z2651 u20 20) u56 56),Z6654,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z550,Z4075,Z550,Z550⟩,⟨Z1377,Z4982,Z1377,Z1377⟩,⟨(R u109 Z2115 109),Z5697,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2988 124),(R (R Z6934 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3382,(R (R Z7297 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z960 u20 20),(R (R Z4406 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1553,(R (R Z5294 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u109 Z2324 109),Z6094,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z263,Z3614,(R (R Z7455 u16 16) u80 80),Z263⟩,⟨Z1128,(R (R Z4695 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1815,(R (R Z5427 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2519 113),Z6382,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3842,Z7812,(R Z405 u80 80)⟩,⟨(R Z1251 u120 120),Z4859,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1966,Z5589,Z1966,Z1966⟩,⟨Z2744,Z6758,Z2744,Z2744⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4202,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1409,Z5014,Z1409,Z1409⟩,⟨Z2170,Z5742,Z2170,Z2170⟩,⟨(R u124 Z3035 124),Z6983,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3456,Z7371,(R u65 Z125 65)⟩,⟨Z1019,(R (R Z4456 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u93 Z1591 93),(R Z5326 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2382,Z6162,Z2382,Z2382⟩⟩,⟨⟨(R u39 Z309 39),Z3651,(R (R Z7481 u16 16) u80 80),(R u39 Z309 39)⟩,⟨Z1152,(R (R Z4747 u56 56) u120 120),Z1152,Z1152⟩,⟨Z1847,Z5457,Z1847,Z1847⟩,⟨(R u113 Z2551 113),Z6462,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z477 14),Z3885,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1315,Z4930,Z1315,Z1315⟩,⟨(R u39 Z1993 39),Z5618,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2831,(R (R Z6791 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4258 u20 20),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1444,(R Z5193 u20 20),Z1444,Z1444⟩,⟨(R Z2212 u44 44),(R (R Z5839 u56 56) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7074 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3261 u125 125) u128 128),(R (R Z7198 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4320,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1474 29),Z5229,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5966,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩⟩,⟨⟨Z177,Z3527,(R (R Z7421 u16 16) u80 80),Z177⟩,⟨Z1039,(R (R Z4540 u56 56) u120 120),Z1039,Z1039⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5358 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6262,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨Z353,Z3724,Z7662,Z353⟩,⟨Z1193,Z4803,Z1193,Z1193⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5515,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2603 113),Z6578,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z525,(R (R Z4034 u56 56) u120 120),Z525,Z525⟩,⟨Z1357,Z4965,Z1357,Z1357⟩,⟨Z2069,Z5666,Z2069,Z2069⟩,⟨(R Z2970 u60 60),Z6859,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3341,Z7255,(R u1 Z43 1)⟩,⟨Z925,Z4370,Z925,Z925⟩,⟨(R u29 Z1501 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),Z6046,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z218 u13 13),Z3572,(R (R Z7439 u16 16) u80 80),(R Z218 u13 13)⟩,⟨Z1106,Z4654,Z1106,Z1106⟩,⟨Z1760,(R Z5402 u20 20),Z1760,Z1760⟩,⟨(R u113 Z2507 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z385,Z3794,Z7739,Z385⟩,⟨Z1229,Z4831,Z1229,Z1229⟩,⟨Z1948,(R (R Z5547 u56 56) u120 120),Z1948,Z1948⟩,⟨(R u124 Z2663 124),Z6674,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z557,Z4084,Z557,Z557⟩,⟨Z1383,Z4991,Z1383,Z1383⟩,⟨Z2133,(R (R Z5713 u56 56) u120 120),Z2133,Z2133⟩,⟨Z3011,(R (R Z6938 u16 16) u80 80),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3413,(R (R Z7303 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z971,Z4422,Z971,Z971⟩,⟨(R u29 Z1557 29),Z5302,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2330 45),(R (R Z6111 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z277,Z3618,(R (R Z7459 u16 16) u80 80),Z277⟩,⟨Z1134,(R (R Z4718 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1821,Z5433,Z1821,Z1821⟩,⟨(R u49 Z2523 49),Z6402,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3850,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1261 29),Z4875,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1971,Z5597,Z1971,Z1971⟩,⟨(R u126 Z2768 126),Z6770,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u108 Z595 108),Z4226,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1413,Z5024,Z1413,Z1413⟩,⟨(R u108 Z2177 108),(R (R Z5757 u56 56) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3044,Z7010,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3463,(R (R Z7398 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1023,Z4478,Z1023,Z1023⟩,⟨(R u93 Z1595 93),(R Z5333 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2386 45),Z6178,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u39 Z318 39),Z3674,(R (R Z7486 u16 16) u80 80),(R u39 Z318 39)⟩,⟨Z1160,Z4770,Z1160,Z1160⟩,⟨Z1851,Z5463,Z1851,Z1851⟩,⟨(R u113 Z2555 113),Z6482,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z495,Z3984,Z495,Z495⟩,⟨Z1322,(R Z4938 u20 20),Z1322,Z1322⟩,⟨(R u39 Z1998 39),Z5632,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6820,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z724,(R Z4274 u20 20),Z724,Z724⟩,⟨(R u124 Z1448 124),(R Z5201 u20 20),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u108 Z2220 108),(R (R Z5849 u56 56) u120 120),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R (R Z7081 u16 16) u80 80) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3211,Z7178,(R u1 Z11 1)⟩,⟨(R Z750 u13 13),(R Z4288 u20 20),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1453,Z5209,Z1453,Z1453⟩,⟨Z2231,Z5879,Z2231,Z2231⟩⟩,⟨⟨Z148,Z3489,(R (R Z7405 u16 16) u80 80),Z148⟩,⟨Z1028,(R (R Z4498 u56 56) u120 120),Z1028,Z1028⟩,⟨(R Z1629 u16 16),(R Z5341 u20 20),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6202,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z331,Z3688,Z7578,Z331⟩,⟨Z1170,Z4783,Z1170,Z1170⟩,⟨Z1856,(R (R Z5477 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u49 Z2576 49),Z6518,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z509,Z3992,Z509,Z509⟩,⟨Z1331,(R Z4945 u20 20),Z1331,Z1331⟩,⟨Z2030,Z5642,Z2030,Z2030⟩,⟨Z2916,Z6831,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3318,Z7229,(R u65 Z31 65)⟩,⟨Z883,Z4332,Z883,Z883⟩,⟨(R u93 Z1485 93),Z5238,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2283 108),Z5990,(R u108 Z2283 108),(R u108 Z2283 108)⟩⟩,⟨⟨Z183,Z3539,(R (R Z7426 u16 16) u80 80),Z183⟩,⟨(R u93 Z1070 93),Z4566,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u108 Z2472 108),(R (R Z6294 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z360,Z3739,Z7695,Z360⟩,⟨Z1199,Z4813,Z1199,Z1199⟩,⟨Z1924,Z5525,Z1924,Z1924⟩,⟨(R u113 Z2614 113),(R Z6599 u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z539,Z4064,Z539,Z539⟩,⟨Z1363,Z4972,Z1363,Z1363⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5676 u56 56) u120 120),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z2976 124),Z6905,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3357,Z7269,(R u65 Z64 65)⟩,⟨Z931,Z4385,Z931,Z931⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5267,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2314 109),Z6062,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3585,(R (R Z7445 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1114,Z4671,Z1114,Z1114⟩,⟨(R u39 Z1770 39),Z5418,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2512 113),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z395,Z3811,(R Z7747 u128 128),Z395⟩,⟨Z1238,(R (R Z4845 u56 56) u120 120),Z1238,Z1238⟩,⟨Z1956,Z5567,Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z563,(R (R Z4107 u56 56) u120 120),Z563,Z563⟩,⟨Z1395,Z5001,Z1395,Z1395⟩,⟨(R Z2157 u44 44),Z5724,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3028 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3432,Z7344,(R u1 Z102 1)⟩,⟨Z984,Z4442,Z984,Z984⟩,⟨(R u29 Z1568 29),(R Z5314 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6130,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3635,(R (R Z7466 u16 16) u80 80),(R Z295 u78 78)⟩,⟨Z1143,Z4736,Z1143,Z1143⟩,⟨Z1830,Z5442,Z1830,Z1830⟩,⟨(R u49 Z2528 49),Z6430,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u14 Z460 14),Z3868,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u93 Z1292 93),(R (R Z4900 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,Z5603,Z1976,Z1976⟩,⟨Z2779,(R (R Z6782 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4238 u56 56) u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5041,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2189,Z5797,Z2189,Z2189⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7059,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3234,(R (R Z7189 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z772 u80 80),Z4313,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u124 Z1457 124),Z5216,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u108 Z2269 108),Z5915,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨(R Z164 u20 20),Z3496,(R (R (R Z7410 u16 16) u80 80) u128 128),(R Z164 u20 20)⟩,⟨Z1032,Z4511,Z1032,Z1032⟩,⟨(R Z1653 u80 80),(R Z5347 u20 20),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2420 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z343,Z3710,Z7638,Z343⟩,⟨Z1177,(R Z4789 u20 20),Z1177,Z1177⟩,⟨Z1860,Z5493,Z1860,Z1860⟩,⟨(R u49 Z2586 49),Z6546,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z513,Z4010,Z513,Z513⟩,⟨Z1347,(R Z4951 u20 20),Z1347,Z1347⟩,⟨(R u39 Z2035 39),Z5653,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2933 113),Z6840,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3324,Z7240,(R u1 Z36 1)⟩,⟨(R Z907 u20 20),Z4342,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1490 93),Z5246,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6014,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩⟩,⟨⟨Z188,Z3546,(R (R Z7431 u16 16) u80 80),Z188⟩,⟨(R u93 Z1083 93),Z4594,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1734,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2494 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z369,Z3759,(R Z7704 u128 128),Z369⟩,⟨Z1204,Z4819,Z1204,Z1204⟩,⟨Z1936,Z5531,Z1936,Z1936⟩,⟨Z2626,Z6615,Z2626,Z2626⟩⟩,⟨⟨Z545,Z4070,Z545,Z545⟩,⟨Z1370,Z4979,Z1370,Z1370⟩,⟨(R u45 Z2084 45),Z5692,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z6916 u128 128),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3373,(R (R Z7294 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z936,Z4394,Z936,Z936⟩,⟨(R u93 Z1531 93),Z5278,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2319 109),Z6082,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u14 Z256 14),Z3595,(R (R Z7451 u16 16) u80 80),(R u14 Z256 14)⟩,⟨Z1120,(R (R Z4680 u56 56) u120 120),Z1120,Z1120⟩,⟨(R Z1812 u103 103),Z5424,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2516 113),Z6362,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z402,Z3823,(R Z7775 u128 128),Z402⟩,⟨Z1248,Z4852,Z1248,Z1248⟩,⟨Z1962,(R (R Z5577 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u113 Z2720 113),Z6754,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z568,(R Z4192 u20 20),Z568,Z568⟩,⟨Z1406,Z5007,Z1406,Z1406⟩,⟨(R Z2162 u44 44),Z5737,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z3032 124),Z6963,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3452,Z7356,(R u65 Z116 65)⟩,⟨Z1016,Z4450,Z1016,Z1016⟩,⟨(R u93 Z1582 93),(R Z5320 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2360 109),Z6150,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3642,(R (R Z7477 u16 16) u80 80),(R Z299 u78 78)⟩,⟨Z1147,Z4740,Z1147,Z1147⟩,⟨(R Z1840 u44 44),(R (R Z5450 u56 56) u120 120),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2532 49),Z6450,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u14 Z472 14),Z3882,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1307,Z4924,Z1307,Z1307⟩,⟨(R u39 Z1987 39),Z5610,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2805,(R (R Z6787 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4252,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1441,(R (R Z5047 u56 56) u120 120),Z1441,Z1441⟩,⟨Z2209,Z5806,Z2209,Z2209⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z7071 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3258 u125 125) u128 128),(R (R Z7193 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4317,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1468 29),Z5223,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2273 108),Z5954,(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨Z173,Z3503,(R (R Z7414 u16 16) u80 80),Z173⟩,⟨Z1036,Z4536,Z1036,Z1036⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5354 u20 20),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2435,Z6250,Z2435,Z2435⟩⟩,⟨⟨(R Z350 u103 103),Z3719,Z7652,(R Z350 u103 103)⟩,⟨Z1184,(R Z4798 u20 20),Z1184,Z1184⟩,⟨(R u108 Z1864 108),(R (R Z5505 u56 56) u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2590 49),Z6562,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z521,Z4024,Z521,Z521⟩,⟨Z1354,Z4959,Z1354,Z1354⟩,⟨Z2043,Z5658,Z2043,Z2043⟩,⟨Z2946,Z6850,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3335,Z7249,(R u1 Z40 1)⟩,⟨Z922,(R (R Z4355 u56 56) u120 120),Z922,Z922⟩,⟨(R u93 Z1496 93),Z5251,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),Z6035,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z192,Z3563,(R (R Z7435 u16 16) u80 80),Z192⟩,⟨Z1098,Z4618,Z1098,Z1098⟩,⟨Z1749,(R Z5397 u20 20),Z1749,Z1749⟩,⟨(R u49 Z2503 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z380,Z3764,Z7733,Z380⟩,⟨(R (R Z1226 u20 20) u56 56),Z4826,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1945,Z5537,Z1945,Z1945⟩,⟨(R (R Z2652 u20 20) u60 60),Z6658,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z551,Z4080,Z551,Z551⟩,⟨Z1380,Z4985,Z1380,Z1380⟩,⟨(R u109 Z2116 109),(R (R Z5698 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u126 Z2990 126),(R (R Z6935 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨Z87,Z3393,(R (R Z7298 u16 16) u80 80),Z87⟩,⟨Z967,(R (R Z4407 u56 56) u120 120),Z967,Z967⟩,⟨(R u29 Z1554 29),Z5297,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2326 109),Z6102,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u14 Z267 14),Z3615,(R (R Z7456 u16 16) u80 80),(R u14 Z267 14)⟩,⟨Z1131,(R (R Z4696 u56 56) u120 120),Z1131,Z1131⟩,⟨(R Z1817 u103 103),Z5430,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2520 113),Z6386,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3843,Z7813,(R u1 Z408 1)⟩,⟨(R Z1253 u120 120),(R (R Z4864 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1967,Z5591,Z1967,Z1967⟩,⟨Z2753,Z6761,Z2753,Z2753⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4203,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1410,(R (R Z5017 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u108 Z2173 108),(R (R Z5743 u56 56) u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3037,Z6987,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3458,Z7374,(R u65 Z126 65)⟩,⟨Z1020,Z4466,Z1020,Z1020⟩,⟨(R u93 Z1592 93),(R Z5329 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2383 45),Z6170,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u39 Z310 39),Z3652,(R (R (R Z7482 u16 16) u80 80) u128 128),(R u39 Z310 39)⟩,⟨Z1154,Z4750,Z1154,Z1154⟩,⟨Z1848,Z5458,Z1848,Z1848⟩,⟨(R u113 Z2552 113),Z6470,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z478 14),Z3886,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1316,Z4932,Z1316,Z1316⟩,⟨(R u39 Z1994 39),Z5619,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R (R Z6792 u16 16) u80 80) u128 128),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4264 u20 20),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1445,(R Z5194 u20 20),Z1445,Z1445⟩,⟨Z2215,Z5842,Z2215,Z2215⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7076 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3263 u125 125),(R (R Z7200 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4322,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1476 29),Z5230,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z5970 u16 16) u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩⟩,⟨⟨Z178,Z3528,(R (R (R Z7422 u16 16) u80 80) u128 128),Z178⟩,⟨Z1040,Z4551,Z1040,Z1040⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2459 u16 16),Z6270,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z354,Z3733,Z7663,Z354⟩,⟨Z1195,Z4804,Z1195,Z1195⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5516,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2604 113),Z6582,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z528,(R (R Z4035 u56 56) u120 120),Z528,Z528⟩,⟨Z1358,Z4966,Z1358,Z1358⟩,⟨Z2071,(R (R Z5668 u56 56) u120 120),Z2071,Z2071⟩,⟨(R Z2971 u62 62),(R Z6862 u128 128),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3351,(R Z7256 u128 128),(R u1 Z44 1)⟩,⟨Z926,Z4374,Z926,Z926⟩,⟨(R u29 Z1502 29),Z5257,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2304 45),Z6050,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3575,(R (R Z7440 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1107,(R (R Z4658 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1761,(R Z5403 u20 20),Z1761,Z1761⟩,⟨(R u113 Z2508 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z386,Z3795,(R Z7740 u128 128),Z386⟩,⟨Z1230,(R (R Z4834 u56 56) u120 120),Z1230,Z1230⟩,⟨Z1950,Z5552,Z1950,Z1950⟩,⟨(R u124 Z2669 124),Z6678,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z559,Z4094,Z559,Z559⟩,⟨Z1388,Z4993,Z1388,Z1388⟩,⟨Z2136,Z5718,Z2136,Z2136⟩,⟨Z3018,(R (R Z6940 u16 16) u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3415,(R (R Z7304 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z972,Z4424,Z972,Z972⟩,⟨(R u29 Z1564 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),Z6114,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z285,Z3619,(R (R (R Z7460 u16 16) u80 80) u128 128),Z285⟩,⟨Z1137,(R (R Z4719 u56 56) u120 120),Z1137,Z1137⟩,⟨Z1822,Z5434,Z1822,Z1822⟩,⟨(R u49 Z2524 49),Z6410,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1278,(R (R Z4885 u56 56) u120 120),Z1278,Z1278⟩,⟨Z1972,Z5598,Z1972,Z1972⟩,⟨(R u126 Z2769 126),Z6771,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u108 Z600 108),Z4228,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1414,(R (R Z5025 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u108 Z2178 108),(R (R Z5770 u56 56) u120 120),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3051,Z7011,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3464,(R (R Z7399 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1024,Z4486,Z1024,Z1024⟩,⟨Z1606,(R Z5335 u20 20),Z1606,Z1606⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6182,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u39 Z320 39),Z3675,(R (R (R Z7487 u16 16) u80 80) u128 128),(R u39 Z320 39)⟩,⟨Z1161,Z4773,Z1161,Z1161⟩,⟨(R u108 Z1852 108),Z5464,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2556 113),Z6486,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z499,(R Z3986 u20 20),Z499,Z499⟩,⟨Z1323,(R Z4939 u20 20),Z1323,Z1323⟩,⟨(R u39 Z1999 39),Z5633,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2839 u103 103),Z6821,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4275 u20 20),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u124 Z1449 124),(R Z5202 u20 20),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2223 108),(R (R Z5853 u56 56) u120 120),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7091,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42543 ok42543)
