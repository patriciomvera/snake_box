import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s37479 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 96768163708966) (lf 57349)) (node (lf 6778429477) (lf 117657945423896) (lf 6778429477) (lf 6778429477)) (node (lf 17114325167) (lf 138550545711156) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600517712) (lf 137999715598372) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900803498022609030) (lf 3195245) (lf 90165859516452) (lf 900803498022609030)) (node (lf 59926403915789) (lf 9371864809538799108124) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 7896161336625625464904) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258185) (lf 138005084799032) (lf 7047258185) (lf 7047258185))) (node (node (lf 783713206245908614) (lf 7379409277394614468624) (lf 8560181070686570725444) (lf 783713206245908614)) (node (lf 106114751783085) (lf 9298167906335885885470) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159329734856) (lf 891797947497889800) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724904574675183108148) (lf 108860778528776) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118209782161559) (lf 9298167898639304491024) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 9297969756748374245422) (lf 3825639449) (lf 3825639449)) (node (lf 103971162662587912732344344) (lf 2056212) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089153) (lf 9529917454) (lf 2089153) (lf 2089153)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 130853695766576) (lf 1409392645)) (node (lf 100067236438150) (lf 6715326497336932417564) (lf 100067236438150) (lf 100067236438150)) (node (lf 46734412128261) (lf 9298077847537477845046) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 1130538757407031332) (lf 1925349) (lf 1925349))) (node (node (lf 42333143965709) (lf 3252619) (lf 792724799788285990) (lf 42333143965709)) (node (lf 130304812884133) (lf 94568603549726) (lf 130304812884133) (lf 130304812884133)) (node (lf 936859236700815496) (lf 9371900864724097204300) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792478765) (lf 936857584546742342) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 79724190736521) (lf 6641611572038928285712) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308953267) (lf 98967589650476) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 137998104690700) (lf 1744981) (lf 1744981)) (node (lf 69826975260759) (lf 7674593206973476683784) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 31337759301653) (lf 6346391613663047041048) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564827) (lf 109962840309806) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 10403102742) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 13959299092) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3244369) (lf 135253084520516) (lf 2617368583)) (node (lf 3288637449) (lf 9297933718055750565916) (lf 3288637449) (lf 3288637449)) (node (lf 1026937276696404100) (lf 9372080996614564446262) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16443580645) (lf 1071947981182058534) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293082253) (lf 3441023) (lf 96762929283120) (lf 95118293082253)) (node (lf 91276186993368266130636814) (lf 7527091324072197799966) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551710733) (lf 2064508) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930401964) (lf 127553751547992) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 3422724115) (lf 7379517363785671557136) (lf 3422724115) (lf 3422724115)) (node (lf 134153036538034) (lf 9298023798844391161900) (lf 134153036538034) (lf 134153036538034)) (node (lf 1098999269653364932) (lf 137998105247756) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577650871) (lf 882780299661443080) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268885128) (lf 7379481339386699038744) (lf 10268885128) (lf 10268885128)) (node (lf 8389107765) (lf 138550143057966) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 11006148635) (lf 6241820749) (lf 6241820749)) (node (lf 3522833) (lf 127550328602644) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1677860873) (lf 3440993) (lf 16375513176) (lf 1677860873)) (node (lf 10994736874783114616842) (lf 7822239228152575868956) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1646665) (lf 9298113881832055013440) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 1130537658700693552) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603766799) (lf 9371630615761105649680) (lf 891820483057057848) (lf 25840603766799)) (node (lf 8781505959783715651750) (lf 7896125284738862252062) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117504253868195217548) (lf 85221278121992) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986896979) (lf 8559919828922833928200) (lf 7986896979) (lf 7986896979))) (node (node (lf 1237015) (lf 109960827043856) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 138550008840236) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 1130500273023090702) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 114358605185036) (lf 2056435) (lf 2056435))) (node (node (lf 120958896808090) (lf 9371765728147973521432) (lf 120958896808090) (lf 120958896808090)) (node (lf 4362592303) (lf 7822320306140008218676) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 13959913552) (lf 1826911) (lf 1826911)) (node (lf 3473695) (lf 9076590800270807924758) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 114360350015526) (lf 1106053)) (node (lf 99517413499013) (lf 7896161310237346398232) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 105565330604086) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457315920) (lf 1130512369127571492) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9597722763) (lf 3162479) (lf 7305793448880598712356) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 138548935098396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745161) (lf 117661166649416) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108541542600) (lf 1130512371275055172) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 26939175854093) (lf 9297870661063897497616) (lf 1107993268392230980) (lf 26939175854093)) (node (lf 105564995961004) (lf 9372080983420424912926) (lf 105564995961004) (lf 105564995961004)) (node (lf 123159329702032) (lf 137997836812296) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443662517) (lf 129751499767816) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615985488007) (lf 6346382606463792283672) (lf 100615985488007) (lf 100615985488007)) (node (lf 499755) (lf 7896026214343152943150) (lf 499755) (lf 499755)) (node (lf 778333) (lf 138000520839188) (lf 778333) (lf 778333)) (node (lf 139654889996480) (lf 130851414065166) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 13959299128) (lf 4630814725)) (node (lf 1035927981531652230) (lf 7822131141761518780444) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 11953940565910847266820) (lf 123157516910646) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1990891) (lf 137999849816102) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 3187075) (lf 91265371144230) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 9371720695450234617886) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 139651667968076) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590604) (lf 1044943975603830854) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 97316510998665) (lf 95667175669776) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339638579221) (lf 7379517379178834346028) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610133) (lf 1130493675819008012) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826975031351) (lf 7231916385199915925512) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 48932092846103) (lf 86871619387416) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056371) (lf 112161863598126) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 792718756635082774) (lf 1826971) (lf 1826971)) (node (lf 3260681) (lf 16375513108) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 129755660517446) (lf 9597689991)) (node (lf 7046733833) (lf 95667980976156) (lf 7046733833) (lf 7046733833)) (node (lf 1468229558448218118) (lf 9371846814931498893376) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15906676933) (lf 96767425577008) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093893) (lf 5829855753602429288464) (lf 882802289893998640) (lf 112710479093893)) (node (lf 91277957943850287122137102) (lf 7379562407478526738462) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551661581) (lf 9298122900026426048596) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438324271) (lf 138004682096728) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 945853788618670227) (lf 100065222246416) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1499191) (lf 7896107278036934131756) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 1130533258238197772) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310323383) (lf 891787498916200456) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1286299) (lf 95667712540696) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 100067638165556) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 11141341222) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 90170020102166) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79791760533807327459983364) (lf 3539297) (lf 135255768875116) (lf 79791760533807327459983364)) (node (lf 11745452171) (lf 7822284264148849655836) (lf 11745452171) (lf 11745452171)) (node (lf 40136939708425) (lf 138551351017536) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 108862053597240) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961448981879765196806) (lf 6715317483540607893520) (lf 1044943972181000248) (lf 9961448981879765196806)) (node (lf 8781505959233624260750) (lf 116558836432926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898083468) (lf 10402988040) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880275) (lf 8559928836122088685576) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650327059) (lf 7822338300747308433424) (lf 30238650327059) (lf 30238650327059)) (node (lf 1107989974220161174) (lf 9298113870836938735660) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1108003719927611542) (lf 1130511268139532302) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020088513050675216444) (lf 135249326424076) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551960965571011592206) (lf 105563317338136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309023) (lf 7896125296833490157620) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 15570526312) (lf 8523604055) (lf 8523604055)) (node (lf 3457321) (lf 91270471270436) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 135251071254566) (lf 1204359)) (node (lf 125355869642884) (lf 117657945423896) (lf 125355869642884) (lf 125355869642884)) (node (lf 1441187619047669808) (lf 9298023804341949300790) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709958095056) (lf 1130531060825522212) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13624270987) (lf 3309935) (lf 8560181053094384680996) (lf 13624270987)) (node (lf 130303739125925) (lf 9371900838335818137628) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035271) (lf 9372081006510169096264) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 138001863344196) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398543) (lf 6715389541134645952528) (lf 1098987168514900038) (lf 44533509398543)) (node (lf 105564995944592) (lf 95669054717996) (lf 105564995944592) (lf 105564995944592)) (node (lf 5839151123) (lf 1071941932593037320) (lf 5839151123) (lf 5839151123)) (node (lf 16980549813) (lf 738665109437841416) (lf 16980549813) (lf 16980549813))) (node (node (lf 6715326495144419672198) (lf 7379400274593406222360) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94905178124558540946620442) (lf 105564793733166) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778323) (lf 138001997414420) (lf 778323) (lf 778323)) (node (lf 3219847) (lf 8560036925811680657422) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 16509747256) (lf 11074117765)) (node (lf 7046750245) (lf 6641602571436743295004) (lf 7046750245) (lf 7046750245)) (node (lf 112713432342661) (lf 7896161326730020814902) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 1130512369261789222) (lf 7852597349) (lf 7852597349))) (node (node (lf 95117487743115) (lf 3416479) (lf 891803991590617126) (lf 95117487743115)) (node (lf 1433647) (lf 9371729702649489375262) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 1736788) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 1130534361642156102) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 792713258540826760) (lf 9371729694952907980816) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64325255864341) (lf 7896026213243641315372) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 85221546852364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783987) (lf 8560081958509419560968) (lf 17114783987) (lf 17114783987))) (node (node (lf 48932092846089) (lf 7084324427007554584600) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227824150015983770) (lf 1425454) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 1130511268676403222) (lf 2056395) (lf 2056395)) (node (lf 3244301) (lf 891803990382395412) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134610055) (lf 3293529) (lf 127557308317776) (lf 10134610055)) (node (lf 7046897673) (lf 98966515908636) (lf 7046897673) (lf 7046897673)) (node (lf 118210990497927) (lf 9371864829330008408128) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 1130512369932877872) (lf 15369543845) (lf 15369543845))) (node (node (lf 7526974222789667537028) (lf 7084234350616960499728) (lf 8560181059691454447664) (lf 7526974222789667537028)) (node (lf 131403519221927) (lf 105563719991326) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871749) (lf 139652204838996) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452463) (lf 1130533264412213352) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004497941) (lf 7527136352371890192400) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508519) (lf 7822338316140471222316) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003799) (lf 1130538755796418572) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577896681) (lf 1044909887320686600) (lf 16577896681) (lf 16577896681))) (node (node (lf 1286173) (lf 98966247473176) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 7379562419573154644020) (lf 12685058205) (lf 12685058205)) (node (lf 16980386013) (lf 16845766704) (lf 16980386013) (lf 16980386013)) (node (lf 3391773) (lf 114359276273686) (lf 3391773) (lf 3391773)))) (node (node (node (lf 84122371432581) (lf 3260771) (lf 747687701855387684) (lf 84122371432581)) (node (lf 26941055131661) (lf 9371810766343270563868) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333745223) (lf 7822338331533634011208) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577847527) (lf 10402594872) (lf 16577847527) (lf 16577847527))) (node (node (lf 96216999387271) (lf 85771570872336) (lf 127550328864824) (lf 96216999387271)) (node (lf 26941189365777) (lf 139648580960286) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750363153) (lf 747682759421771784) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 7231799291609604079624) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301523) (lf 117657408552976) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558581) (lf 9371909854331165917228) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 85221681332238) (lf 48934106603593) (lf 48934106603593)) (node (lf 9335178535360133824700) (lf 7674638245168773726220) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 105014031999119) (lf 7822320290746845429784) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341855) (lf 116560312827956) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 15973179502) (lf 17114603743) (lf 17114603743)) (node (lf 3457325) (lf 108862657576996) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 872488965) (lf 3522881) (lf 114361021104176) (lf 872488965)) (node (lf 3691372583) (lf 138548666662936) (lf 3691372583) (lf 3691372583)) (node (lf 106115624304816) (lf 112162400469046) (lf 106115624304816) (lf 106115624304816)) (node (lf 942183) (lf 1098968479434702884) (lf 942183) (lf 942183))) (node (node (lf 24740957888523) (lf 3195253) (lf 9076843009546522525732) (lf 24740957888523)) (node (lf 130304007577765) (lf 139648446742556) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455598217) (lf 139651667968076) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 1071964473856475204) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398537) (lf 7822194185559232315408) (lf 44533509398537) (lf 44533509398537)) (node (lf 12282405043) (lf 7379508371979579588652) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 1107970729612066824) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461493) (lf 6494001586253917896712) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7896026205551489900678) (lf 7895909108658213191704) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548443) (lf 9371810776238875213870) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 138004547862548) (lf 1827037) (lf 1827037)) (node (lf 3293443) (lf 11811553300) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3293515) (lf 127556503011396) (lf 1105927)) (node (lf 3825524745) (lf 7527046286976412385308) (lf 3825524745) (lf 3825524745)) (node (lf 117111747289221) (lf 117659958689846) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 137999850078246) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835723) (lf 3539325) (lf 8707908129171172032550) (lf 112711552835723)) (node (lf 61026184060967) (lf 98966650126366) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 138552827412566) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 138002668650576) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 936845489248256136) (lf 98965710602256) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93091568025198314593337364) (lf 105564659515436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364932) (lf 891797947766325260) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783959) (lf 74772696727560) (lf 17114783959) (lf 17114783959))) (node (node (lf 10268885128) (lf 7895981166252251250712) (lf 10268885128) (lf 10268885128)) (node (lf 4362575901) (lf 116559910174766) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 137998776336406) (lf 6510321749) (lf 6510321749)) (node (lf 3326223) (lf 107756703383572) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355901063) (lf 3539291) (lf 135253889826896) (lf 13355901063)) (node (lf 3154485291) (lf 9371756723147742019612) (lf 3154485291) (lf 3154485291)) (node (lf 117661167575174) (lf 1572928) (lf 117661167575174) (lf 117661167575174)) (node (lf 7986815079) (lf 1130531061630828592) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046286980976582788) (lf 7822104113566684741648) (lf 8707800048277673082928) (lf 7527046286980976582788)) (node (lf 131403384971407) (lf 109961766567966) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323533) (lf 139654889193596) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017663150) (lf 1108016360619688046) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 46731190509573) (lf 9298023783451228373008) (lf 46731190509573) (lf 46731190509573)) (node (lf 93694038668630720082395158) (lf 9371864818334892130348) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 16845488142) (lf 118211661586583) (lf 118211661586583)) (node (lf 1024123) (lf 96766418878476) (lf 1024123) (lf 1024123))) (node (node (lf 10478164998020038606860) (lf 100065759117336) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091037) (lf 105565196386356) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 16845930564) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 8560027923010472411158) (lf 3522845) (lf 3522845)))) (node (node (node (lf 684626317392527492) (lf 3211625) (lf 792723698129174564) (lf 684626317392527492)) (node (lf 59926403964941) (lf 112160655638556) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874309) (lf 117661166649416) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 138004547862584) (lf 16577781927) (lf 16577781927))) (node (node (lf 6420178585566483398790) (lf 6420178585559972954128) (lf 1062977062656868408) (lf 6420178585566483398790)) (node (lf 4362477613) (lf 117658348077086) (lf 4362477613) (lf 4362477613)) (node (lf 123709085556937) (lf 85221278416904) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329300533) (lf 91268592222216) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 100615985504407) (lf 139647641436176) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558553) (lf 9372080991117006307372) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287332425) (lf 1130534357884059662) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114718399) (lf 9529622542) (lf 17114718399) (lf 17114718399))) (node (node (lf 999903581552459918) (lf 7896125281440327368728) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 139650057355316) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 747687708499165220) (lf 17114587295) (lf 17114587295)) (node (lf 3277107) (lf 129753378816036) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 11140530214) (lf 90117)) (node (lf 29140078338053) (lf 1245208) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114325151) (lf 139650057355316) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 882795697320525860) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900803498022609028) (lf 3244397) (lf 1044925280483213348) (lf 900803498022609028)) (node (lf 90671650296583557193433100) (lf 116558702215196) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333810761) (lf 116561655005256) (lf 57730333810761) (lf 57730333810761)) (node (lf 1621353597059760200) (lf 135250333057080) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 783713206178758790) (lf 86871082516496) (lf 936856480538820676) (lf 783713206178758790)) (node (lf 97318524526737) (lf 9371954882630858309662) (lf 97318524526737) (lf 97318524526737)) (node (lf 1008921229187940496) (lf 1130512367248523272) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13724936101521842143284) (lf 114358336749576) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 100615985488019) (lf 138548129792016) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543129) (lf 7084369475098456277038) (lf 4362543129) (lf 4362543129)) (node (lf 12691760790363645214744) (lf 137999715434516) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2072801) (lf 114358739402766) (lf 2072801) (lf 2072801)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 135251742343216) (lf 2483134469)) (node (lf 126456052433063) (lf 7084261378811794538524) (lf 126456052433063) (lf 126456052433063)) (node (lf 11953940565911115726917) (lf 9371864823832450269238) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1990885) (lf 792724804284579878) (lf 1990885) (lf 1990885))) (node (node (lf 42334217707533) (lf 3277175) (lf 8560081975002093977638) (lf 42334217707533)) (node (lf 130303739076749) (lf 7822194193255813709854) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 117661435084876) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792429645) (lf 1130517868967493702) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 97316511015049) (lf 6715398548333900709904) (lf 97316511015049) (lf 97316511015049)) (node (lf 16308920467) (lf 9297969755648862617644) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610195) (lf 10403020812) (lf 64327403610195) (lf 64327403610195)) (node (lf 69826975260727) (lf 747672310840082440) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 48929945346069) (lf 7084261376612771282968) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056383) (lf 112161863598126) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 738675561106538518) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 720916) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3391829) (lf 114362497499206) (lf 4764852231)) (node (lf 7046832165) (lf 9371720694350722990108) (lf 7046832165) (lf 7046832165)) (node (lf 1026937276964839556) (lf 109964048269376) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638241477) (lf 1130534359494672422) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479126669) (lf 3506559) (lf 1044931877552980016) (lf 112710479126669)) (node (lf 91277957943850287122169894) (lf 100066161770526) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162629) (lf 2080894) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 138004279394392) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3422740499) (lf 7527091316375616405520) (lf 3422740499) (lf 3422740499)) (node (lf 134152566751396) (lf 9371810775139363586092) (lf 134152566751396) (lf 134152566751396)) (node (lf 134155184283844) (lf 1044920335097200652) (lf 134155184283844) (lf 134155184283844)) (node (lf 140204310421719) (lf 8560172030501967134728) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1253512) (lf 95667712540696) (lf 1253512) (lf 1253512)) (node (lf 4094009373) (lf 139649654702126) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 11007123492) (lf 8389369941) (lf 8389369941)) (node (lf 3277077) (lf 129749620293652) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133852274697) (lf 3473761) (lf 16509747288) (lf 40133852274697)) (node (lf 11745468587) (lf 9297978754052024352796) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 9371900858127027437632) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 1130538758212337712) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603750411) (lf 5829873768000938803216) (lf 107758045659192) (lf 25840603750411)) (node (lf 8781442908838841073806) (lf 112160789856286) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707800064226900869260) (lf 137997836255240) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986896947) (lf 78074452492296) (lf 7986896947) (lf 7986896947))) (node (node (lf 30238650343447) (lf 9298059812248247402512) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 139649520484396) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951430) (lf 85221681070094) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056427) (lf 9395961868) (lf 2056427) (lf 2056427))) (node (node (lf 990895282651873420) (lf 7527136356769936703512) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 109963242962996) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 16846028880) (lf 6510338135) (lf 6510338135)) (node (lf 3490079) (lf 82469278122006) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 11140792358) (lf 1138821)) (node (lf 125906229502117) (lf 116558433779736) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 7822284278442500816950) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401323098192) (lf 90170356072484) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11476770955) (lf 3211631) (lf 882795692824231972) (lf 11476770955)) (node (lf 97318390292645) (lf 139648446742556) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614661) (lf 9298122893429356281928) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 936856485035114564) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898509) (lf 9371657637358869921808) (lf 936857580050448454) (lf 44531361898509)) (node (lf 97318457409680) (lf 6641611587432091074604) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229187940496) (lf 1044920334828765192) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664576181) (lf 135249057988616) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118208171532423) (lf 6641530511643681980440) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 100067235512366) (lf 516147) (lf 516147)) (node (lf 761939) (lf 10402332692) (lf 761939) (lf 761939)) (node (lf 3162371) (lf 135249460641806) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 720952) (lf 9463472261)) (node (lf 3288653861) (lf 86871887822876) (lf 3288653861) (lf 3288653861)) (node (lf 11953940565911115702276) (lf 1490998) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 133056612319460) (lf 882796796832153638) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 1044926379994841126) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 7084333437505344225310) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7181279307) (lf 9372081008709192351820) (lf 7181279307) (lf 7181279307)) (node (lf 13429720636300764741676) (lf 1130531063107223622) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114908697043081) (lf 8264925050528321617936) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412517) (lf 7527091331768779194412) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 747682759690207244) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086116386258998) (lf 7305703361494888349704) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 31337759285257) (lf 9371657641756916432920) (lf 31337759285257) (lf 31337759285257)) (node (lf 1400987) (lf 116559910174766) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 1130500273559961622) (lf 1728715) (lf 1728715)) (node (lf 3326217) (lf 16509747220) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 134153707094086) (lf 10134560903)) (node (lf 3825606665) (lf 9297942725255005323292) (lf 3825606665) (lf 3825606665)) (node (lf 12027736550504451858438) (lf 112163071557696) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15906676901) (lf 138000520904752) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 6346364587667236257808) (lf 8560172052492199690288) (lf 112711552835717)) (node (lf 97318524510375) (lf 7527136360068471586846) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947084) (lf 9371909876321398472788) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438291503) (lf 138005084799064) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 15944596496403) (lf 9297978747454954586128) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772796951) (lf 109962706092076) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426915254343) (lf 1098963530625744908) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310192311) (lf 8560181037701221892104) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302683) (lf 9297942723055982067736) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 7822239241346715402292) (lf 12953559213) (lf 12953559213)) (node (lf 8389369885) (lf 16845684774) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 96767089967126) (lf 3424537) (lf 3424537)))) (node (node (node (lf 84122371432583) (lf 3162467) (lf 135255903092846) (lf 84122371432583)) (node (lf 15772016811) (lf 7896071240443822080028) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852103) (lf 139650862661696) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577798375) (lf 138001997414456) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365067) (lf 7084252365015470014480) (lf 1098987168514752568) (lf 87420906365067)) (node (lf 1450033) (lf 117658348077086) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 16845438984) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 9126969352) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836371475) (lf 112159850332176) (lf 47830836371475) (lf 47830836371475)) (node (lf 1107986125593821334) (lf 9371900847131911159852) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108007568553853078) (lf 891797947900542990) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020088513050138345532) (lf 738667308461096972) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10551960982613777399830) (lf 9298023787849274884120) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341879) (lf 112162266251316) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 16846225512) (lf 6376054815) (lf 6376054815)) (node (lf 3309867) (lf 96768029491236) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 11811618864) (lf 1204363)) (node (lf 125356406513796) (lf 9298122867041077215256) (lf 125356406513796) (lf 125356406513796)) (node (lf 1441187618913452080) (lf 9371810780636921724982) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 843877) (lf 1062939682415673380) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3342703) (lf 1044925280483475492) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 117658213859356) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614601) (lf 116561923440716) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 1044942876092203076) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175837705) (lf 7084324422609508073488) (lf 9076843028238220197958) (lf 26939175837705)) (node (lf 1466419) (lf 9371729710346070769708) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 1130534357481406472) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 7305649318299359805448) (lf 16443547861) (lf 16443547861))) (node (node (lf 7895918115861830975622) (lf 7526974227183351070744) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564861) (lf 7896071250339426730030) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 16845045780) (lf 778315) (lf 778315)) (node (lf 3227907) (lf 7674638246268285353998) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 108864805060676) (lf 13221601413)) (node (lf 3825606695) (lf 6715389547731715719196) (lf 3825606695) (lf 3825606695)) (node (lf 125908377215173) (lf 116560447045686) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 936839992360697894) (lf 7047258181) (lf 7047258181))) (node (node (lf 112709673787531) (lf 3441021) (lf 8560226090190170095654) (lf 112709673787531)) (node (lf 26941189349391) (lf 6715425577628246376478) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980235) (lf 138552693194836) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 1107994370387132486) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 936828446616682632) (lf 7084360451406527102992) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987297813) (lf 100067101294636) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726246480931749908) (lf 137998104985612) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880279) (lf 882780298319167496) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330573028832560988180) (lf 7527046284777389129752) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548349) (lf 138550143057966) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 891797948437413910) (lf 1663131) (lf 1663131)) (node (lf 3293453) (lf 96760781733908) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 129756331606096) (lf 11208351879)) (node (lf 10920724719606016802824) (lf 7822230220953321111580) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 127007083520135) (lf 116561118134336) (lf 127007083520135) (lf 127007083520135)) (node (lf 9003074085041038983332) (lf 1130517867491098672) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7527046280383705464964) (lf 7379382255796850196496) (lf 9076689893756261417008) (lf 7527046280383705464964)) (node (lf 131404458762415) (lf 9298023791147809767454) (lf 131404458762415) (lf 131404458762415)) (node (lf 112713566560397) (lf 9372081013107238862932) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654017663206) (lf 1130537662458789992) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46731190542357) (lf 105562780467216) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508503) (lf 7896125292435443646508) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 85221680775182) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023657) (lf 9076842994153359736840) (lf 2023657) (lf 2023657))) (node (node (lf 10478020865789331144716) (lf 9371756720948718764056) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980091061) (lf 105565196386356) (lf 16980091061) (lf 16980091061)) (node (lf 15101304989) (lf 1269816) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 10067050518) (lf 3440925) (lf 3440925)))) (node (node (node (lf 110510650499205) (lf 3309923) (lf 747687704002871332) (lf 110510650499205)) (node (lf 59926672416811) (lf 109961632350236) (lf 59926672416811) (lf 59926672416811)) (node (lf 48933166964745) (lf 112163608428616) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 16845045816) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938927759) (lf 9297861653864642740240) (lf 129749620555832) (lf 96217938927759)) (node (lf 4362477615) (lf 116558836432926) (lf 4362477615) (lf 4362477615)) (node (lf 1513254010118275088) (lf 1130494775062216712) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 68727329415253) (lf 675614716802023432) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 100615582834835) (lf 123154966773776) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655861) (lf 123156845821996) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348809) (lf 1044920335231418382) (lf 53332287348809) (lf 53332287348809)) (node (lf 14093884496544902398014) (lf 8560081960708442816524) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 855771350710796430) (lf 109961363914776) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 117659824472116) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 16846274670) (lf 15101321375) (lf 15101321375)) (node (lf 3359023) (lf 114360215797796) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1409359877) (lf 3547567) (lf 11811881008) (lf 1409359877)) (node (lf 100617059360903) (lf 139648178307096) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 7822338321638029361206) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 1098968477287219236) (lf 942187) (lf 942187))) (node (node (lf 42333143932939) (lf 3228021) (lf 792724797640802342) (lf 42333143932939)) (node (lf 103915728511117) (lf 9372080982320913285148) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595131529) (lf 7896161338824648720460) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 1130534361507938372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389090457605750796) (lf 94567664025616) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12148170899) (lf 7527082324569524437036) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1130538755527983112) (lf 14430134419) (lf 14430134419)) (node (lf 139104664330421) (lf 747672308692598792) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7896026205551422750854) (lf 85772107743256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056381) (lf 109962840309806) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 130852286480404) (lf 1810643) (lf 1810643)) (node (lf 3326211) (lf 458772) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 129755526299716) (lf 1006706695)) (node (lf 7046897703) (lf 94568469331996) (lf 7046897703) (lf 7046897703)) (node (lf 1026937276964864197) (lf 9371909859828724056118) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7852564517) (lf 1044926383417786406) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321394720901) (lf 3359103) (lf 9076843010646034153510) (lf 86321394720901)) (node (lf 61026184060943) (lf 9297969747952281223198) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388921925) (lf 139652339056726) (lf 44535388921925) (lf 44535388921925)) (node (lf 1135037413930598604) (lf 1044949473161969744) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 936845489248239752) (lf 9297969740255699828752) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 134702322573477) (lf 7822284272944942678060) (lf 134702322573477) (lf 134702322573477)) (node (lf 120960574963908) (lf 1130512367516958732) (lf 120960574963908) (lf 120960574963908)) (node (lf 17114783927) (lf 1044909887320424456) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268885128) (lf 94568200896536) (lf 10268885128) (lf 10268885128)) (node (lf 8389140541) (lf 9371900848231422787630) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 1130531059885998102) (lf 6510321741) (lf 6510321741)) (node (lf 3408145) (lf 108856349229076) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 15570108504) (lf 13356032135)) (node (lf 3020251147) (lf 7084369465202851627036) (lf 3020251147) (lf 3020251147)) (node (lf 126457260597382) (lf 138551351017536) (lf 126457260597382) (lf 126457260597382)) (node (lf 7047274567) (lf 1130533260654116912) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 7895891089861657165840) (lf 1044931877553242160) (lf 1171471)) (node (lf 131404458746023) (lf 9371846796239801221150) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306960629957) (lf 698134917183275016) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654017630382) (lf 1130538762373087342) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46732801187861) (lf 9371810759746200797200) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 116559775957036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 738675560569667598) (lf 135804116164759) (lf 135804116164759)) (node (lf 1040507) (lf 9395699724) (lf 1040507) (lf 1040507))) (node (node (lf 85837127663780156267462668) (lf 7822239225953552613400) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9298023808193998979228) (lf 9298023803242437673012) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980353229) (lf 13288824902) (lf 16980353229) (lf 16980353229)) (node (lf 3359007) (lf 8560036930209727168534) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7379382255801213173892) (lf 3228009) (lf 792723700276658212) (lf 7379382255801213173892)) (node (lf 26941055082509) (lf 7822338307344378200092) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 1638472) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 130852286480440) (lf 15503777959) (lf 15503777959))) (node (node (lf 711647915559436422) (lf 6641539514444890226704) (lf 1099008059235991608) (lf 711647915559436422)) (node (lf 3288702993) (lf 9298122870339612098590) (lf 3288702993) (lf 3288702993)) (node (lf 114912724066449) (lf 137997836550152) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329169461) (lf 96766150443016) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171548823) (lf 116557896908816) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655833) (lf 6715425586424339398702) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332377) (lf 1107970730014720014) (lf 53332287332377) (lf 53332287332377)) (node (lf 9408965512754617893054) (lf 90169483231246) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140077751713934) (lf 112160387203096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 116560312827956) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 792723704772952100) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 130852890460196) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 107763280150566) (lf 90119)) (node (lf 55528894341157) (lf 138548666662936) (lf 55528894341157) (lf 55528894341157)) (node (lf 9371810785588483047582) (lf 9372080995515052818484) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1585320401457348696) (lf 1130511269615927332) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1006739467) (lf 3260781) (lf 1062939679261130788) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 117658213859356) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933703852041) (lf 9298113886230101524552) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257865) (lf 138005219033144) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 7822131135164449013776) (lf 8560226106682844512324) (lf 1187857)) (node (lf 106114751783057) (lf 138549069316126) (lf 106114751783057) (lf 106114751783057)) (node (lf 114912656949392) (lf 936833943771676680) (lf 114912656949392) (lf 114912656949392)) (node (lf 16980549875) (lf 9127526408) (lf 16980549875) (lf 16980549875))) (node (node (lf 118208171532435) (lf 139647641436176) (lf 118208171532435) (lf 118208171532435)) (node (lf 516157) (lf 100067235512366) (lf 516157) (lf 516157)) (node (lf 12691792317210438467608) (lf 91269867290644) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072769) (lf 9530179598) (lf 2072769) (lf 2072769)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 13153894456) (lf 4630618117)) (node (lf 126455515504774) (lf 7526983236581629083676) (lf 126455515504774) (lf 126455515504774)) (node (lf 11953868503918762827780) (lf 116560447045686) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1925351) (lf 1130500274633703462) (lf 1925351) (lf 1925351))) (node (node (lf 24740957888517) (lf 3309943) (lf 882796790993584166) (lf 24740957888517)) (node (lf 6936768500368374268044) (lf 94568603549726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249747592) (lf 9371909871923351961676) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68726792429613) (lf 108862053744710) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 114908697059465) (lf 7084333429808762830864) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089971177462849682) (lf 9371756731943835041836) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 64327403610181) (lf 16845471756) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826975162455) (lf 8560036922513145774088) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 31337759301641) (lf 86871619387416) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466539) (lf 7822338317239982850094) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 1130493676490096662) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 15570108436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764917767) (lf 3424597) (lf 13288276038) (lf 4764917767)) (node (lf 3825508361) (lf 7527055294175667142684) (lf 3825508361) (lf 3825508361)) (node (lf 1630279) (lf 7896107289032050409536) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 1130537658029604902) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552868493) (lf 3539327) (lf 7305793455477668479024) (lf 112711552868493)) (node (lf 91277957880799342247591950) (lf 9297978755151535980574) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535388872717) (lf 139654889193596) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413527748780) (lf 138004547862616) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12013723795) (lf 100065222246416) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319574692) (lf 7527172396562072010796) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1761367) (lf 1130531059214909452) (lf 1761367) (lf 1761367)) (node (lf 140204310421687) (lf 9076680864566774104072) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 237595) (lf 7822203197156533583896) (lf 237595) (lf 237595)) (node (lf 8389107757) (lf 9372080992216517935150) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 11006861348) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 108857557303316) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4899086345) (lf 3490145) (lf 129757942218856) (lf 4899086345)) (node (lf 11611234443) (lf 9371765730346996776988) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964805) (lf 117660629778496) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 107762541953080) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603750407) (lf 6346382602065745772560) (lf 1098986069003108408) (lf 25840603750407)) (node (lf 8781505959783715651726) (lf 9298077834343338311710) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132620) (lf 698140414741495816) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662547) (lf 6051171642093026263048) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836387863) (lf 9371846788543219826704) (lf 47830836387863) (lf 47830836387863)) (node (lf 855784546461073558) (lf 7896161321232462676012) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 999917328870719638) (lf 137998239203342) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 127552744914956) (lf 2072701) (lf 2072701))) (node (node (lf 990895282651873420) (lf 105563317338136) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523358271) (lf 112162266251316) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 1269848) (lf 8523620447) (lf 8523620447)) (node (lf 3522847) (lf 8560181045397803286550) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 127554489745446) (lf 1204357)) (node (lf 98967590576260) (lf 9298113859841822457880) (lf 98967590576260) (lf 98967590576260)) (node (lf 1441187619047702584) (lf 7896071254737473241142) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321425) (lf 137999715860516) (lf 15101321425) (lf 15101321425))) (node (node (lf 13624254603) (lf 3244399) (lf 8560172045895129923620) (lf 13624254603)) (node (lf 97318390292621) (lf 116558702215196) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147973) (lf 138551887888456) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 1130517868833275972) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175854089) (lf 6420241635954756255760) (lf 8560226107782356140102) (lf 26939175854089)) (node (lf 864788446912544912) (lf 7084333445201925619756) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 1130531058946473992) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 6125057697579801018376) (lf 16980549861) (lf 16980549861))) (node (node (lf 118209782210711) (lf 6715317487938654404632) (lf 118209782210711) (lf 118209782210711)) (node (lf 516139) (lf 9297978763947629002798) (lf 516139) (lf 516139)) (node (lf 761931) (lf 16844783636) (lf 761931) (lf 761931)) (node (lf 3187075) (lf 6125057700878335901710) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 15570108472) (lf 11074084997)) (node (lf 3825524773) (lf 9297870667660967264284) (lf 3825524773) (lf 3825524773)) (node (lf 117111747322053) (lf 138550679928886) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 1130511269750145062) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 1062940778772758566) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 95668115193886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5167996939) (lf 117661971955796) (lf 5167996939) (lf 5167996939)) (node (lf 139104127639757) (lf 1130533262130511942) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114910844559501) (lf 95667175669776) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339638464533) (lf 100067101294636) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 1130494775330652172) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13798700558169410289718) (lf 7674638242969750470664) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 48929945329673) (lf 6641602569237720039448) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056363) (lf 117659421818926) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 85222217941014) (lf 2056403) (lf 2056403)) (node (lf 3178765) (lf 1062939679260966932) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3211609) (lf 135253218738246) (lf 11208302727)) (node (lf 7046897713) (lf 9371729701549977747484) (lf 7046897713) (lf 7046897713)) (node (lf 1468229559387742214) (lf 7822338327135587500096) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16443547845) (lf 1130511270421233712) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552966797) (lf 6641512492847125954576) (lf 7674737344151785357360) (lf 112711552966797)) (node (lf 105015240155303) (lf 105563719991326) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724082885) (lf 123159530176596) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648378493627318318) (lf 135250333057112) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 29139004465171) (lf 9371765723749927010320) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508531) (lf 9298059827641410191404) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106488855) (lf 1130537656284774412) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372058511608756486326) (lf 936823495189987336) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1269907) (lf 7084360455804573614104) (lf 1269907) (lf 1269907)) (node (lf 12953559197) (lf 100067638165556) (lf 12953559197) (lf 12953559197)) (node (lf 15101305045) (lf 11812429872) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 10066788374) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110510650499207) (lf 3195235) (lf 135256305746036) (lf 110510650499207)) (node (lf 1053937981860438154) (lf 105563585773596) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57729796874311) (lf 9372081002112122585152) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 114359611818040) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387275) (lf 85771570872336) (lf 114355115524152) (lf 96216999387275)) (node (lf 3288719405) (lf 1294366) (lf 3288719405) (lf 3288719405)) (node (lf 53331750395977) (lf 738675560167014408) (lf 53331750395977) (lf 53331750395977)) (node (lf 16309182643) (lf 1044909887320129544) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447049751) (lf 9298077826646756917264) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107989974220062870) (lf 117659287601196) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798001593970114710) (lf 1130512367651176462) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852565098911132447113276) (lf 738667310608580620) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10551960982613777399822) (lf 9371810764144247308312) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 9298077846437966217268) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 15838961772) (lf 8523603999) (lf 8523603999)) (node (lf 3375405) (lf 11006312484) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 80273610948740) (lf 3473729) (lf 107763951239216) (lf 80273610948740)) (node (lf 1026919682631049348) (lf 9371909843336049639448) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953575601) (lf 109963377180726) (lf 12953575601) (lf 12953575601)) (node (lf 876645) (lf 1130533259848810532) (lf 876645) (lf 876645))) (node (node (lf 1155085) (lf 3482023) (lf 1062939679261392932) (lf 1155085)) (node (lf 103915728511141) (lf 9371909845535072895004) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595147913) (lf 1671244) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 1130531062973005892) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361882121) (lf 7527046280379342618640) (lf 1044949469739286608) (lf 44531361882121)) (node (lf 3691421747) (lf 6715425585324827770924) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 1098963530357309448) (lf 16309199059) (lf 16309199059)) (node (lf 16443547829) (lf 738665111585325064) (lf 16443547829) (lf 16443547829))) (node (node (lf 7896026205551489900690) (lf 85772107743256) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548467) (lf 105564793733166) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 127553751547924) (lf 680011) (lf 680011)) (node (lf 3260675) (lf 10066509844) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 114362363281476) (lf 13221798021)) (node (lf 3288653833) (lf 7084324429206577840156) (lf 3288653833) (lf 3288653833)) (node (lf 117111478853765) (lf 9298113876334496874550) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 1130517866820010022) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049483) (lf 3473789) (lf 1044926379995103270) (lf 95118293049483)) (node (lf 61026184060971) (lf 7527082316872943042590) (lf 61026184060971) (lf 61026184060971)) (node (lf 15772246155) (lf 139652204838996) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 1130538759688732742) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7674638247921714299016) (lf 98965710602256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93089501971846011145191444) (lf 9297978762848117375020) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470319301) (lf 882790748511567884) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880247) (lf 891787497708126216) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573028832560988168) (lf 94568200896536) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362575925) (lf 139649654702126) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 1130512368188047382) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211535) (lf 936845484885409812) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 130855843250256) (lf 13355835527)) (node (lf 10920940896786848202788) (lf 98966515908636) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 127008023044231) (lf 117660629778496) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 138000521166896) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980976582794) (lf 7526956208386795044880) (lf 936845485422542896) (lf 7527046286980976582794)) (node (lf 131403519221903) (lf 9371810767442782191646) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323589) (lf 138552827412566) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696983726) (lf 1130538761970434152) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46732801155093) (lf 7822284257551779889168) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633258007) (lf 112161729380396) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151126) (lf 1130485979371716622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007273) (lf 78074720927756) (lf 2007273) (lf 2007273))) (node (node (lf 10478164980977407000588) (lf 7084369463003828371480) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12684992669) (lf 7822284277342989189172) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 2056248) (lf 14832804045) (lf 14832804045)) (node (lf 3473693) (lf 127553416003606) (lf 3473693) (lf 3473693)))) (node (node (node (lf 110511187370117) (lf 3342691) (lf 8560036937906308562980) (lf 110511187370117)) (node (lf 24741897609229) (lf 109961632350236) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259986953) (lf 9371864833728054919240) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 127553751547960) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911371) (lf 9371648630159615164432) (lf 134148203937848) (lf 96217938911371)) (node (lf 3288719377) (lf 9298113863140357341214) (lf 3288719377) (lf 3288719377)) (node (lf 1513262256791027728) (lf 792718755695558664) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 68727329415221) (lf 8559964864919107715080) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118207768879251) (lf 1179664) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 138550008840236) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348761) (lf 1130531059349127182) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884496544365527102) (lf 1044912086343680012) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 999886538786652302) (lf 112160387203096) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575599) (lf 1474612) (lf 12953575599) (lf 12953575599)) (node (lf 17114587351) (lf 16846323828) (lf 17114587351) (lf 17114587351)) (node (lf 3457327) (lf 11006574628) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 2483101701) (lf 3178821) (lf 127555160834096) (lf 2483101701)) (node (lf 127005875364007) (lf 9372080980121890029592) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 7896125297933001785398) (lf 46734412161093) (lf 46734412161093)) (node (lf 1594336947366314084) (lf 1130537657895387172) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 15944059559941) (lf 3211639) (lf 7231916401692590342182) (lf 15944059559941)) (node (lf 130304812916909) (lf 6420241643651337650206) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035209) (lf 116561923440716) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 1130537660042870852) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605750792) (lf 9297933711458680799248) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16308936883) (lf 98967589650476) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 698136016963354636) (lf 16309182611) (lf 16309182611)) (node (lf 9298262528114529304756) (lf 7231871349203642138632) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1253401) (lf 9297861658262689251352) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 7896107279136445759534) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 138004682096660) (lf 1810635) (lf 1810635)) (node (lf 3416479) (lf 13153894420) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764803079) (lf 3178833) (lf 130855037943876) (lf 4764803079)) (node (lf 7046750217) (lf 7822194192156302082076) (lf 7046750217) (lf 7046750217)) (node (lf 954875284611965060) (lf 138550679928886) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6778560549) (lf 1130531060959739942) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743109) (lf 3383707) (lf 882802288551723056) (lf 95117487743109)) (node (lf 61026049810447) (lf 9371756724247253647390) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162635) (lf 1835104) (lf 59928820162635) (lf 59928820162635)) (node (lf 1135037413930598572) (lf 1130534362313244752) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1204243) (lf 9371756716550672252944) (lf 1204243) (lf 1204243)) (node (lf 103366241173668) (lf 7896071249239915102252) (lf 103366241173668) (lf 103366241173668)) (node (lf 134155184283858) (lf 936833944040112140) (lf 134155184283858) (lf 134155184283858)) (node (lf 16577781975) (lf 7305793433487435923464) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253526) (lf 9297933715856727310360) (lf 1253526) (lf 1253526)) (node (lf 4094074925) (lf 9298122879135705120814) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 1130534358420930582) (lf 8389402717) (lf 8389402717)) (node (lf 3457297) (lf 114354578456596) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 15838576728) (lf 7305658333200028598407)) (node (lf 7181017131) (lf 7527091322972686172188) (lf 7181017131) (lf 7181017131)) (node (lf 1035945575462789254) (lf 139650862661696) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7047274535) (lf 1071953478740197424) (lf 7047274535) (lf 7047274535))) (node (node (lf 17043571204107) (lf 83572547584016) (lf 1107982273275953200) (lf 17043571204107)) (node (lf 131403384938639) (lf 112160789856286) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 1130480481410842632) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 76974940848136) (lf 1990771) (lf 1990771))) (node (node (lf 46732801122309) (lf 109960827043856) (lf 46732801122309) (lf 46732801122309)) (node (lf 100617327796375) (lf 117659287601196) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 747682759824424974) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072827) (lf 107761535320076) (lf 2072827) (lf 2072827))) (node (node (lf 103364630364300) (lf 100065759117336) (lf 103364630364300) (lf 103364630364300)) (node (lf 1564735) (lf 9371810779537410097204) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 13288562758) (lf 14832738461) (lf 14832738461)) (node (lf 3408159) (lf 7305703369191469744150) (lf 3408159) (lf 3408159)))) (node (node (node (lf 900799099506311300) (lf 3309929) (lf 8560081973902582349860) (lf 900799099506311300)) (node (lf 59926672416805) (lf 112160655638556) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745221) (lf 138551887888456) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 138004682096696) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 783705509597364358) (lf 6715326490739862650896) (lf 7674737355146901635140) (lf 783705509597364358)) (node (lf 35737416605713) (lf 9371909846634584522782) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556881) (lf 882790748243132424) (lf 123709085556881) (lf 123709085556881)) (node (lf 64328208916533) (lf 9127264264) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 100615582834823) (lf 9298113855443775946768) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543157) (lf 98967723868206) (lf 4362543157) (lf 4362543157)) (node (lf 48933972287513) (lf 1130538755930636302) (lf 48933972287513) (lf 48933972287513)) (node (lf 2089213) (lf 91268994875406) (lf 2089213) (lf 2089213))) (node (node (lf 1351717) (lf 9371864807339775852568) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 117659824472116) (lf 17114325175) (lf 17114325175)) (node (lf 53332690018385) (lf 1130500274499485732) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424565) (lf 134151425392676) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3391803) (lf 108862791794726) (lf 1161938600137375748)) (node (lf 10773348927599370608644) (lf 139648178307096) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1581121) (lf 7527136373262611120182) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 891802896575283236) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 5033287691) (lf 3309933) (lf 1107975676205924388) (lf 5033287691)) (node (lf 90673421238059478307651596) (lf 1277980) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874249) (lf 9371900862525073948744) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 891820488761327684) (lf 15638241481) (lf 15638241481))) (node (node (lf 9346855575561) (lf 86871082516496) (lf 1044942872669519940) (lf 9346855575561)) (node (lf 106114751766673) (lf 139648580960286) (lf 106114751766673) (lf 106114751766673)) (node (lf 123159329734800) (lf 85221278679048) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443662549) (lf 127552476479496) (lf 16443662549) (lf 16443662549))) (node (node (lf 118209782145171) (lf 9372080975723843518480) (lf 118209782145171) (lf 118209782145171)) (node (lf 499763) (lf 7822239238048180518958) (lf 499763) (lf 499763)) (node (lf 12691792317210304249880) (lf 137999849668628) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1843393) (lf 127552879132686) (lf 1843393) (lf 1843393)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 13288128568) (lf 4630683653)) (node (lf 126456052375686) (lf 86871887822876) (lf 126456052375686) (lf 126456052375686)) (node (lf 11953940561512800755716) (lf 117659958689846) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1990887) (lf 91269867438118) (lf 1990887) (lf 1990887))) (node (node (lf 42333143932933) (lf 3449251) (lf 891803990382542886) (lf 42333143932933)) (node (lf 8707709976289488486564) (lf 9297933719155262193694) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044949476249731208) (lf 138552156323916) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792233005) (lf 138001997561926) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114910844559503) (lf 7527055287578597376016) (lf 114910844559503) (lf 114910844559503)) (node (lf 1482805) (lf 7084369473998944649260) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 738675560435449868) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975162423) (lf 792708304966385672) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 48929945346057) (lf 7822131139562495524888) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466523) (lf 7896125293534955274286) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 1130494776001740822) (lf 2056415) (lf 2056415)) (node (lf 3211529) (lf 15838576660) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 127556637229126) (lf 4765048839)) (node (lf 7046897701) (lf 95667980976156) (lf 7046897701) (lf 7046897701)) (node (lf 1468220762355195910) (lf 109964048269376) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16443613413) (lf 1130538757541249062) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049477) (lf 5756068777307456864272) (lf 7674728336952530599984) (lf 95118293049477)) (node (lf 91277957943850287122169870) (lf 9371765731446508404766) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162573) (lf 117661971955796) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 130852286480472) (lf 1957999) (lf 1957999))) (node (node (lf 14161436819) (lf 7822239221555506102288) (lf 14161436819) (lf 14161436819)) (node (lf 134153036538020) (lf 7822320301741961707564) (lf 134153036538020) (lf 134153036538020)) (node (lf 65426915254355) (lf 1062934733606715404) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204310323415) (lf 7674737322161552801800) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 253979) (lf 7895990173451506008088) (lf 253979) (lf 253979)) (node (lf 8389107741) (lf 7084369478396991160372) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 16845668388) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 1099008059235991572) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4899151881) (lf 3514795) (lf 135255500439656) (lf 4899151881)) (node (lf 15772000427) (lf 105563585773596) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 9298122889031309770816) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 138001863180344) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961448974183116652550) (lf 6641530507245635469328) (lf 108857557303352) (lf 9961448974183116652550)) (node (lf 8781505959783715618958) (lf 9371864810638310735902) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854107422429315212) (lf 1130485978969063432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662515) (lf 6124958618387998687240) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447000599) (lf 112159850332176) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974220161190) (lf 116559775957036) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108007568553951382) (lf 882790748645785614) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020088513050675347516) (lf 129751768203276) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1302559) (lf 7822284261949826400280) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 7822338320538517733428) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 2056280) (lf 6510338079) (lf 6510338079)) (node (lf 3309861) (lf 9076843001849941131286) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 130853024677926) (lf 1138823)) (node (lf 125356406571173) (lf 9371900836136794882072) (lf 125356406571173) (lf 125356406571173)) (node (lf 1441187619047702576) (lf 105565330604086) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305041) (lf 1044925283906158628) (lf 15101305041) (lf 15101305041))) (node (node (lf 11476787339) (lf 3285391) (lf 891802892078989348) (lf 11476787339)) (node (lf 130304007577771) (lf 9298113862040845713436) (lf 130304007577771) (lf 130304007577771)) (node (lf 110514274869385) (lf 139651399532616) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960523) (lf 107762542116932) (lf 7449960523) (lf 7449960523))) (node (node (lf 44531361898505) (lf 6641602564839673528336) (lf 1044943972181147718) (lf 44531361898505)) (node (lf 105564995960976) (lf 95669054717996) (lf 105564995960976) (lf 105564995960976)) (node (lf 5839167571) (lf 1130533257969762312) (lf 5839167571) (lf 5839167571)) (node (lf 16980549845) (lf 6493992579054663139336) (lf 16980549845) (lf 16980549845))) (node (node (lf 118209782145159) (lf 7084252369413516525592) (lf 118209782145159) (lf 118209782145159)) (node (lf 417835) (lf 9371765740242601426990) (lf 417835) (lf 417835)) (node (lf 761883) (lf 108862053597204) (lf 761883) (lf 761883)) (node (lf 3195139) (lf 8560027918612425900046) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 15838576696) (lf 13221568645)) (node (lf 2617548809) (lf 9371657643955939688476) (lf 2617548809) (lf 2617548809)) (node (lf 125907840344261) (lf 139650191573046) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 891803996086911014) (lf 7315726437) (lf 7315726437))) (node (node (lf 86321394720907) (lf 3391869) (lf 8560172046994641551398) (lf 86321394720907)) (node (lf 8707709976289488437388) (lf 95668115193886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1486246156249423882) (lf 123159530176596) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 139104127639725) (lf 1071965573368102982) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114910844559497) (lf 9297942718657935556624) (lf 114910844559497) (lf 114910844559497)) (node (lf 64325255864357) (lf 7822239236948668891180) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 1130500272888872972) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13798732086115580952630) (lf 792708307113869320) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 48932092846101) (lf 6715389545532692463640) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056347) (lf 123156980039726) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 137998776074262) (lf 1728667) (lf 1728667)) (node (lf 3195149) (lf 792724797103849492) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355786375) (lf 3277145) (lf 13959364688) (lf 13355786375)) (node (lf 7046832137) (lf 6715425576528734748700) (lf 7046832137) (lf 7046832137)) (node (lf 127008023060679) (lf 9298077853035035983936) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 891809493645049904) (lf 16443547813) (lf 16443547813))) (node (node (lf 6346382602072256233604) (lf 6715299469142098378768) (lf 891809489148756016) (lf 6346382602072256233604)) (node (lf 97318524477583) (lf 7822284265248361283614) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 138552693194836) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485231) (lf 138005219033176) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46731190509587) (lf 7379562399781945344016) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772698647) (lf 112161729380396) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 1107970729880502284) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023669) (lf 8560226073697495678984) (lf 2023669) (lf 2023669))) (node (node (lf 1269899) (lf 98966247473176) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 9371765743541136310324) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 11812167728) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 108861718052886) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110511187370119) (lf 3228003) (lf 6494001601647080685604) (lf 110511187370119)) (node (lf 1417261) (lf 9298023790048298139676) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 112163608428616) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 138002668585016) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365063) (lf 7822122127965194256400) (lf 1044949469739221048) (lf 87420906365063)) (node (lf 35737416622125) (lf 138549069316126) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395921) (lf 1130493675550572552) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 82472499068936) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84023517546404981246148614) (lf 116557896908816) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 9298122878036193493036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 936833944174329870) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549869) (lf 8560027917512914272268) (lf 16980549869) (lf 16980549869))) (node (node (lf 86441664369572064459407374) (lf 109961363914776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 9371864822732938641460) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 16846258284) (lf 15101321431) (lf 15101321431)) (node (lf 3391789) (lf 107763145932836) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1089541) (lf 3506497) (lf 108863462883376) (lf 1089541)) (node (lf 1368103) (lf 123155503644696) (lf 1368103) (lf 1368103)) (node (lf 12953559217) (lf 109963377180726) (lf 12953559217) (lf 12953559217)) (node (lf 942181) (lf 1071946881670430756) (lf 942181) (lf 942181))) (node (node (lf 15944059559947) (lf 3178869) (lf 8707908128071660404772) (lf 15944059559947)) (node (lf 97318390243469) (lf 138548935098396) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035269) (lf 138552156323916) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 1130533261996294212) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398541) (lf 94567664025616) (lf 44533509398541) (lf 44533509398541)) (node (lf 11289920813158069854226) (lf 7084360466799689891884) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14295916691) (lf 1130537656016338952) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 8560027915313891016712) (lf 16443416757) (lf 16443416757))) (node (node (lf 7896026202252887867526) (lf 7822122132363240767512) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548459) (lf 9298023799943902789678) (lf 1548459) (lf 1548459)) (node (lf 104576584825608356753915930) (lf 138004279394324) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3285391) (lf 11006148628) (lf 3285391) (lf 3285391)))) (node (node (node (lf 882795696314450053) (lf 3244363) (lf 13154058308) (lf 882795696314450053)) (node (lf 7046832167) (lf 7379472334386467536924) (lf 7046832167) (lf 7046832167)) (node (lf 125908377247941) (lf 9371900852629469298742) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 91269867700262) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093899) (lf 3506557) (lf 1062940778773020710) (lf 112710479093899)) (node (lf 26941189316623) (lf 98966650126366) (lf 26941189316623) (lf 26941189316623)) (node (lf 128656552321162) (lf 1753174) (lf 128656552321162) (lf 128656552321162)) (node (lf 130307497500845) (lf 114359611883600) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 936845489248256140) (lf 7822230214356251344912) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93091568025198314593337380) (lf 9371765739143089799212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206597) (lf 1130511268005314572) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783975) (lf 936823494652919816) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560971784) (lf 7822194189957278826520) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362575917) (lf 7896161322331974303790) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 85222218203158) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 1044931877552914452) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 134154378182736) (lf 11208417415)) (node (lf 1400875) (lf 9297969746852769595420) (lf 1400875) (lf 1400875)) (node (lf 126458200129735) (lf 123158187999296) (lf 126458200129735) (lf 126458200129735)) (node (lf 7449944167) (lf 1044931880975925296) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046286980775231620) (lf 83572547584016) (lf 8560226095687728234544) (lf 7527046286980775231620)) (node (lf 96218744414351) (lf 109961766567966) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724033677) (lf 139652339056726) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 1130537662727225452) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004465157) (lf 105562780467216) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633159703) (lf 9298077842039919706156) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 10403037198) (lf 135804116164807) (lf 135804116164807)) (node (lf 16510779624) (lf 90169349013516) (lf 16510779624) (lf 16510779624))) (node (node (lf 10478164998020038606868) (lf 7527091320773662916632) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091053) (lf 7896071253637961613364) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 13154607172) (lf 16980353237) (lf 16980353237)) (node (lf 3490077) (lf 135249997512726) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110511187435657) (lf 3178857) (lf 8707610890496253411364) (lf 110511187435657)) (node (lf 59926403964965) (lf 9371846795140289593372) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852101) (lf 116561655005256) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 138004279394360) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911367) (lf 6346391609265000529936) (lf 135247849783352) (lf 96217938911367)) (node (lf 35737416622097) (lf 9371900839435329765406) (lf 35737416622097) (lf 35737416622097)) (node (lf 12396644407632368042000) (lf 1130500272620437512) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 68727329300565) (lf 90169080578056) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 87421443301511) (lf 138548129792016) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543159) (lf 139649520484396) (lf 4362543159) (lf 4362543159)) (node (lf 48934106505241) (lf 1071941932995690510) (lf 48934106505241) (lf 48934106505241)) (node (lf 17114783983) (lf 8707800028486463782924) (lf 17114783983) (lf 17114783983))) (node (node (lf 999903581552459926) (lf 7822338305145354944536) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 138550545711156) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 16510050422) (lf 14967038111) (lf 14967038111)) (node (lf 3195187) (lf 127554355527716) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 4630585349) (lf 3195205) (lf 129754184122416) (lf 4630585349)) (node (lf 127005338427527) (lf 6346391615862070296604) (lf 127005338427527) (lf 127005338427527)) (node (lf 55531042086981) (lf 112162400469046) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 1107975678689460260) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 3228023) (lf 7674638259462424887334) (lf 24740957921293)) (node (lf 130304007577741) (lf 7084324430306089467934) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249747652) (lf 9298113888429124780108) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68726792478797) (lf 1130538759554515012) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10035389090457605734408) (lf 9371720687753653223440) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12282388627) (lf 7822230229749414133804) (lf 12282388627) (lf 12282388627)) (node (lf 1089988771796639890) (lf 85221546557452) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2023543) (lf 7305658325498614562824) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 9371648634557661675544) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564843) (lf 8265042160611307880494) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 138005084798996) (lf 2056413) (lf 2056413)) (node (lf 3449251) (lf 13288128532) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543626759) (lf 3211601) (lf 134153572876356) (lf 1543626759)) (node (lf 3825606693) (lf 94568469331996) (lf 3825606693) (lf 3825606693)) (node (lf 1026932878649892996) (lf 139650191573046) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906709733) (lf 1130533259983028262) (lf 15906709733) (lf 15906709733))) (node (node (lf 112709673787525) (lf 3408255) (lf 936845484885475376) (lf 112709673787525)) (node (lf 61026049777679) (lf 7084369466302363254814) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921869) (lf 139653010145376) (lf 44535388921869) (lf 44535388921869)) (node (lf 1067481769849749676) (lf 1130538760359821392) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1543675923) (lf 7084369458605781860368) (lf 1543675923) (lf 1543675923)) (node (lf 1098981675319574692) (lf 105564659515436) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134154714497220) (lf 85221547114508) (lf 134154714497220) (lf 134154714497220)) (node (lf 16577781943) (lf 7674728314962298044424) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268885128) (lf 9371720692151699734552) (lf 10268885128) (lf 10268885128)) (node (lf 4094074909) (lf 9371909855430677545006) (lf 4094074909) (lf 4094074909)) (node (lf 6510321693) (lf 1107970730551590934) (lf 6510321693) (lf 6510321693)) (node (lf 3490065) (lf 5906038804) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3408225) (lf 15972810840) (lf 1122313)) (node (lf 7181033515) (lf 100066027552796) (lf 7181033515) (lf 7181033515)) (node (lf 126458200121478) (lf 116561118134336) (lf 126458200121478) (lf 126458200121478)) (node (lf 7986864231) (lf 1130534360165761072) (lf 7986864231) (lf 7986864231))) (node (node (lf 17043571204103) (lf 9297843639466133225488) (lf 8707908134668730171440) (lf 17043571204103)) (node (lf 7010555477762724118670) (lf 7822338308443889827870) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132676) (lf 698136016694919176) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986913395) (lf 630578720528236552) (lf 7986913395) (lf 7986913395))) (node (node (lf 83418980840614172431630340) (lf 7822320286348798918672) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968418983) (lf 1409068) (lf 135801968418983) (lf 135801968418983)) (node (lf 122609976533143) (lf 1130494775464869902) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 108861046964236) (lf 2089211) (lf 2089211))) (node (node (lf 120956816408716) (lf 9297978751853001097240) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362592311) (lf 109963242962996) (lf 4362592311) (lf 4362592311)) (node (lf 16980353181) (lf 16845946950) (lf 16980353181) (lf 16980353181)) (node (lf 3440927) (lf 792716003695263766) (lf 3440927) (lf 3440927)))) (node (node (node (lf 900803497552822404) (lf 3178861) (lf 891802890870915108) (lf 900803497552822404)) (node (lf 59926672416781) (lf 9298077833243826683932) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166948361) (lf 139651399532616) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 134150821412920) (lf 1908841) (lf 1908841))) (node (node (lf 783713206245908618) (lf 7084261372214724771856) (lf 891820484265033796) (lf 783713206245908618)) (node (lf 4362477585) (lf 123155906297886) (lf 4362477585) (lf 4362477585)) (node (lf 123709085524113) (lf 1130511267736879112) (lf 123709085524113) (lf 123709085524113)) (node (lf 13724936101522781667380) (lf 107761266884616) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 118207768879239) (lf 9371900831738748370960) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542169) (lf 98967723868206) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287234073) (lf 1269780) (lf 53332287234073) (lf 53332287234073)) (node (lf 2089185) (lf 96766553096206) (lf 2089185) (lf 2089185))) (node (node (lf 3557138469) (lf 116558433779736) (lf 3557138469) (lf 3557138469)) (node (lf 12819226783) (lf 9371909858729212428340) (lf 12819226783) (lf 12819226783)) (node (lf 53332555800657) (lf 90170355810340) (lf 53332555800657) (lf 53332555800657)) (node (lf 3522869) (lf 135250937036836) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p37479 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49fe26e843e8aaf155c2da527d8cc2112293dc6d30e6218aa93cc03d24c949de2468688a4eb22ac436861ca4e71d0422f472b8e5601a2938c8310d9a216c448526f8d221afa936c2b90d9949ae34886d6a4231f443ee472f84d60ec2395d211103d186639786190e5549a600f925aa4cf19bc11352658cc6152c225526385a24772930c4030bf207da146c29b051a0ec292ec83124ba1a0a92fc5a509bd497642d887ca4b718e429284288ad7123c3f345698ad2168c2b551b580b646d292cc5130acd495e293842886db013c22e436b86d60e741b652558056048491847b791421eda929c0090325494602982248f93223c3e4434780aa116a1a1c347072a0d0a927c1c70eb617941f88773225607aa926c5cd249717bc308519380b6464a924c17b0bee159a923c5d90a792f6e5918bdb078a2c5a591c3bb076a0edc591419983323e6c0d6902a833306ac0d88fa2832b06640088194a48b49149238ff7048a40b2923c24904a23fb2922cf071dfa091c77b524380620832920c3e30bce47ba91fd23f1f4640ac0d08fd2a47f48fc7cd81a91f2948fe0d781a31f991b162e686108d831b1431086c0a47b13e42e784e8a4771d642e380a323ea1a9c1439239916a1fc644a87f0858f096416352378ca2085291ac3f906c948ce04480fca4630224069522f8b4e0ec2916c5cd0b9e110a405c3911036202a915c35b1182200e4538802a45319348d4844283c707240f152278be61842912c08901a1488e28a86ee913322ac44c5221811203ea90fc7770da548761328014a4370fd420c52198cce112290bc3190761485633a862aa4270134112521191561e9a907d203107920a641488a90f494836008801301f5482e740832d1b3d482629688b3108b229c42247e7805e1102374c62b0ec21ba42da42078fce081a457c3e108151e76457879d240f217c302520587721032901c8a9105148069009203201a08ac7fb5203848608dc7f452019fd640741189000a3ff16842d984e08ecf1d643b346e58ec21b928fec63308f2109a8fdc6d704c60ec2372c6e50b69036606c811702123e0a06ccf5502223d8206ac0d50016036289dc3fb227547be8f78604a3f3175421684e0a3ef071c1f4816303d5213e1f0884ea3eb0f14353876aa3e70eec2de85e323e3181c8f7c40f23db2194433881683ef072c0fb51eb8b7215e430047918eba175c387877081070714302852903ad0206041800901011e3e00387910f1d47a634b84b6a3cf023426780d2a34b01648d251e58c0e1dd48f1c8bb10b945a618091688f97229c3e540018002470a8d2c56123494786200877aa3bf191434445378cf6089229ac5350a6e16d28eec66f0449476e19083b0a3b3175427251d78e2e1d5a8eac66d08b9474e18c8366909f0eec20747978f2e213c2c141e5839207923bdc75f0ef5474601a8014a39f144c2da51cd891a471a8e5c64909b6110a444c8a9111135de6bc8d770b6947263288035087d209642d8824a38f19b422d49f18a4e27c2049c1cf0125471616682cb0761470e2c191850851470605080a3147d46fe447884ea37b024407d41e58b6a0e6c0f251ad8ce619ec17047e58676193c373871c8f471f9430387a310d11f6e8d687daa3771b1c17251b98c961afa8dbc6910da546d633d845aa36719e411351b189f218428d7c3d5235146b645e885ca357098c17251a98bb207828d3c5d50a75469633b845ea347212c30351a18cf6117a8c6c1c92319467e33d8228a33b173c27c84e0a337144c2a0519990421ec645087b0a31707248c547c3911e1f0a441c8a11105465e2e784e08fff1e8c3ff51959156207a8c9c67b044d464644188a11041211e45e8846a31f1f4442f47ef91621fba425d13310bd2126433884a8f3f1e7c424517f839245fa8c6c5dd23170f340f147e7904a216c3f351898796458a8c3c583230b207c455884ca23f177488f517f8bbe45fa8c1c81f115621e28c0c1cb039e03ea8bfc3d903c545f68b9917b8d221af28bcc7fd114e22ca8bbc26305c145d631386290da545ce30f86210da545c63dd88b6a2df025434e9162a2db10e42a1516b917622b28b4c3cb0831459e1b79165874a0ba28b1c263055545864b082fd1695457e25985b4a2bb1d741eb86b90ee144f63ac913ca2b7012403e800b01f544fe1ef913ea2b34514206515790221f4645887d0a2ab451420547bf902e046c3d0c7a10f7d07e607b81f8a2a720443fdc8b10ff545462878554a29f032c10482aca29b1bc429e514b8632452613183cf0761451e0e285cb03ad45168998810a2870f440f05141879e0c3c155513f862a0d6a89ec5cb0ed144ee0e5817903ed1b6e32684408db31b6431286da81ff03fc007810090d7231420588198f4620623c6c78d10d6187289cc17d03811fd644a87f48fe722f43f95137839607e289ac5130a7944ce45888aea263012407d512f901e44b645e87daa257230c3f1c8670fc522ee45e88baa2530254155512787921062892c3cf054d448e2079121917622f4407511f839203341ea81e2a23b0f841dc81c505de103c04f881703b21eee3d087d68827071404f81d90823046c3e888b10f7507860e481e0870b104c1c28410a23707142df83b903ad182e0e385e707c607aa304c4b109bd162630585890c1144661bc83df0821445e34d83ab0b69) (ReplayFast.packedGroup 6 0x4cc634c808b811609b2993d3271fe14cbe25d8834a65b206c995d1830d054c9e415804d23413f267e492b4a33318dc042802504fe02b48cc8426a64708dc84953198bba4c0298bd31923f920ae7f4931710564c8a992c527084920ae44a932508c23fd490c882b232a4c9a994c82f237e20ac8ca80270a4e161c2778424a64f3e5c013925b0eaa3ff2992c49b1fdd4c8e44a9317092a3fc2990c3fd07614bf6932854b25f94c7e3e8911aa63b18bc3415317a62e3fa298dd2b5098a4c66410884109e54c5e7fb823b1fd94a16942881aa62b19cc22f53138b9a14ea988c81d24064862987c4030bf244da986c5cf09bd4c2e7cb8fed035e3fd295ac02525694c2631c84288f271e4c0735307805e4c16321843ea60704447f55301879a078297fc3f703e54bf641791bf0b094bee18d8148a5f32eb40b68b84a5ef013403e52f58cea089c00a92f3863e0522978c5dd03bd1e4e3db8792a5df1754976c53b0b561382975c5a50c214ba602688aa9f93210441048a78be607d244ad1d5112a229c63c8ff11fea15347e451d5809e11628b6c04f23a9225644a804f22d94b9e2fc81fa912b22548ea916da2da3fca44acff325ce013c44a52e79fe6116444a528d8966024a703ce071c1216d28b3c3f922cd48ee8ca8424a11313142134613884e184c22448a7a112012c946800d032e064c1fd88a7005600bc9745089914e4a34015923b1fe5229e025908923aa4a3401788a71fe54226973804b251a00340cb819307f63fcc017802b21124ba67f991370b3216942708c6f1fde13147ab52e79fe64a34017802b211248ee038895d21233dec0858f56a113012c22c923b212211e4844528da51a3fb2972c08d09a647a2971c65b08924b3e90784f4a59b3fdc2418ff4a51b3fcc966804b08b23fd47bd916d1fe2010c63c854b1ffe19ac03e91b3020a3fa490c8233105a3fac3db81291eae021407382b1057e3fec9468864a59b012c22c88951fea3fc47fb8c790a9608ec7ff91b31fd14ad626291fca47711b4231908ca3eb192421f516d9fea11ac7f8513f8cd21a243bf9172a22f02bc00a508f87f6422e2f99136917b174c1e881e29163174c0ef4895912a423c236909291570b44454c6750449229e453908f08c6422a453c47708d64222451c7c3000d228644686cc912b120c23590908f8b068c3e240838b7e020a080c0510201223e024845a88270f0c20948758cc21b32439c3c5247521c63b1911690df014c967486780564b32432c6690d11216e3ac91f490b317548b641d7838a075a0f6c1c703d91db63ac876c83b307140ec41db838a076a0e9c1c503a507560e281d490af0dc489f41ef838e07ba0f5c1c703d507a60e381e883f30ffc0fc47738eb61dca3b4c7590ed11dae3ac876a8eeb1d6c3ba481b88fa4ad23ecc81b0fb11f0640d87c09013219c404480d90ce21923e6c8670f991e6e406879a8f7320343dc47ab901a1eaa3fbc85b0fed1e6642d879890a3216c428483190b620c23d9c85b0f6520ee44a883a8fd322543f447bd912a1ef23fec8a70ff9201e45888068fd722c43f54835917a20d2400c8bd10011e56447879490ab223c45144af914212ba420c8a110810c5e45583168f5f22ac3d747f991521fe23c5c8a90f15187643a861c90a721cc30e483990e2187241bc86f0c39165e42c8596906b214c2cb480990ae165a403c8550b2d12be41b84ae8ff320d425747f7907212ba1c8c80907211fae4038390862f1fdc18b47958ff20c5a130c7eb04c1001e3ca80068f271e4c003478b8f16001a3ccc799000d1e6e3cd8006a51f072494752e18ce6115a93ec04324f94b7e2e99226a4f311cc93c52238ec2488a90cc047243145a61fa9168a5bb19bc8ef4149839a0522377c7610ddd07760e481dc83bf07240ef469b8ec61a6a0fac1cb03e907ee0e581fa83e7072c0f947718eba1dc289ec3c7227946ce02b91b2a55319dc954528180a64a028cfc05b233d45762ed915ca5b7010c0238f8ca5b3135c21f52d7874a0e7c1b352d585ba1b62969c5130ac50406080817904414b460b88014a59f048c03e52cd825201e2965c0eb00294b263878788855f0134167822485530aa41cb82aea58f1d043ab52c5809e117a95ac02725694b0e02792c18ce6116a95fc6910d7549fe324927ea2970fe48a547d78fae0e444338808a57b17d48f052bb809a01fa8d9c36323654ae63c7882aa56f19e411148439162210a95ac63324ad4ace8ab8408a563016c8d052af8cb61122225c54d08954ab604685b4a43f1a4490f455d827e068c0b745578aba155a955c66d08c2116a954c0590ac21172445c68b10db1b3430e888b115621b2953c5d50a794a9633692a3809e116a8f2c5e523c9227632f868b0e5a49d444e488191562202446c8a111194a8613f863709924a0a402c8bd100a0e4294fd29124f94a7694e8068a4df18fc937529d8f5620344198446a53718a436b5299835e207a452c66d092a116a2a1c74106d514fe29f859b0a85207e29380270b06213442888ab10b6207c45284290c2e1cb294bc7410ad14a5615f929388924a4607387b710594a3e2ec81dea51b188436b528b8b5616942b15289874a0b7a943c39705bd1f160138527027e10a40b7881d11521f1293fc03324fd4a1640f8527115621342c352838d161aaa940c2cf23b9)) (q (ReplayFast.packedGroup 6 0x384e1278e929a8f384ca288d469c2709ec13f8e129abb357415d82b71c8135762d985a90b4216bc6ae82b91aed517e0e781cb020551761f1840ca8b7516c26384c31a69516e69e84c91d155166a2c822b048233c2a2ccdf9046a33b2a2bd457048608dc6fc54579c1e08ac71d5455824a03e2a29c1cd039e0052a28c27d1a4d1e5e2a5879724c94cce33d805b2665513e05481d8a89b16f48ac876aa89717dc3a0818d0acd204e4018812a8931d8c34b85b4a88f16fc9d4418b830a062c00a54458bca1d6c0e285bf100d1c66289853a8e171c2c38c862a823f0bec030811ea8870fec2fb818d03ed510625384a10cda117aa1fc5bf283d50f61fd817903e550ee2fb817b03e950e62fb817b03ed50de1fd818903e550d62df941f2867463c30254318b7e507ca17d18f0c0d1f062c4811b0f8221a2a16c44f093d50ae06481e2a85316ac2d28566a84f07b4a12c7db0c09507e1e1809f03b1505e1db82ef283d1656314871c8a5f193c10a44bb8bbe505a173c595097614ba171c2e7073e0b8aa11c3d103b9216e2dd93b710b55086176941f84b20a1aa0ec17f0381506e2e99142a833030c8bf541787b20782a0ad1210ee5504e06181dea82309641788872a81f146c0a4540d80a60882298c5311165502e1f885ed0ee950261fa83050831501e3258210a7fb0fd49fe53fb8786076c37d87d911724fea8ddc0db23750e1e1c38358a80b192c107540384320b02a00c095050d4ffe061918ca7fb0c1489353fb8d4e171c3b653f98b8e216a9fbc3d923514fd62f8877a8a63211429853f3843648d29f8c79910a54fbe1f28772a7db0df445753eb87821bec3b44555909215529f4c3d5018207729f2c4fd0b9e184205ec0bd27c94f9e131830308020b929f2c0b100294f8e18c8340a7c313849efc64908814f7640488b6a7b71c7c0b0836aa7b3102c9ebd1450ed545e61e091790ed14f5640187dea7a7174c0f053c987aa4f229e8c8bb0ee94f3e2f88610a79b145c0a453cb845e428a9e4c5d3272d4f1e15293c58c96084a9e1c3c70b961a743b553c18a2615929dfc0c122fd4ef63788340a7774bac27253b980a600529dbc8b7101a18029dac0c505554ece1f98418a76317cc89d53afa4720a129cec3ff27394eb61f88773225607b29d5c67708ad4ea60a881d6a2f345e419c53a78d4e2a5a9d2c6a716bd442620e857122114e8e18293a187ea0b929cfc7290ee517062d1853886570cac14441db877a1704054815b03b54e76079908aa73703cc1725399a2e62192424c849118520ee33b92a2899722d441d84caa72f03040f1539587e6449a9c9c1610e3e0da29c8caa5015228aa9c7c645041d4e365af8c9501522a1a9c5c05908b1470e0d78527004e470a9c4c645270f00b41085385a2da12540c0807ea2db12548b6483d80a620f29c1c05525814c2629593088f6f014c3db5381900a1fb4143529b8c4e4a6a9bfc03104214df6327820ea4ef190c93b53738ca24dca9bdc5f7226d1b9e3738324a667194401a9332a6f308948a58226a6ef00cc21e53758ca200d422151e9811a47a234cc69904d94d7e167935ea6e700d42205183a306109a9b8c4cd0b694dbe321849725b14db601a9334a5b300cc96c535b8c864d6a9b5c05b23994da602c91c6a6bb19b49ae50898c7a42229b3c4970d114d96258869aa6c719b4344536186320da29afc12706154d762488346a6b7123421f53598032041c9aa53578cc200f400c8115105211229aac03b24fa20a64148068a6a7193c109535186320fe41b4534f8b32159a9a6c61f08b54d2e30f8210a6930f3c8b15347818a138a9a2c17502914d0e016804d26694d063228210a67f168c308533d809601e299dc7170a7d4ce6025807ca66b19bc3229333844e0894109914b04214ca63288212a64f0f2c20c839f05554c9624e8688a61700bc24c807ca607194410852b98c664cb2948c2970421496e225854d0f2f1e5c4175223827e021401092b908954246016820c889b1e6c419844c9ff7013403c4dc5809e125403e4dc1809e2292080c2cf020122a6017849b00f92256024807889d30f442ee81e089c7138c2ce84e890cf009c992483d85ba20ae33a82288f6f0b74454444b808a112a149c6df24b61cb442a882281d303a47bd408b85261a540454613804a131430946e18c0a201c42f461389e620fc41e91952406184a331c04324fa0aec948462d86320cf230dc67904491866190922284d709ac3154615a66613ca2ffc149002917f643c868281d33fd40749327112a18544158ff3009a118498190911156219c7fd819d24fa4ca47cb40e9912a20ac99384451fe6185420d849f0086118407485fd26164bf2074cdc11b8a0134337822706920894158846101d217f63a98ffe81d317f42ff80430cc649942a5882d105e1edc446885501d2039c3968619010e186c37083f1100e22fc43a87748c2b185444a8fef09363fda30ad3271fe61114415889508c219fc24f865b008611249018877263a20bc8df802f009a1854082909100f23fe426e819d0c92110c29081bd0b0646cc2a58ffe8c2b18541268fec8c2b196c0218449240621dc98e882d111a210402693350d0613cc30a862d0c6212e443a8ffd1ff20ac43b78225266f189435d5335809a3fec4558feaa667195c41e8841111221ec36686150d05) (q (ReplayFast.packedGroup 6 0x8ac693466787420eac69f82df0b660e6471982a51bc220fc6e685a124de38ac2708d47098a514c333827b168a01cc4384667822e37e496d8d5b0cce021415b92929c5707340e78e2aa4df07340e784631a8e38ae01780149a8f380c6b38e2b04f60adc5874d3f9c66373469f8d4728ad468613d8dc29a8f0d141cc83ab1c660a9441f863f1a8e49bc8ff849b0d1134fe1d583a11a7d3a8613d8e029c67073c0e6883f1b0b00b400a4d39805a514a41fcd39107e34146e6945b1b0a46840e681cf046a090471994611fe520fe750883f271b51646e6483f9b0a20fc262938d1d423a1c2378d391b0a128463d54658da61df435d538d907e12e41d581cd073207240e791d1054a4e32750c83f1b9a0eac0e68399039e336c2628cfd23a20a94676827b16bd20fe69c8d850b6607342d081cf1d4251a467691d109c25192002c463004a13cc309883f000a1ebc05654659a02073c0e691d119fa118ca3254699b9a51bc750cd391b0a3a846e682411b9a51f42d98d390b42073c0e691d109c236140e781cd23a251962508c6ea8c3474425092dca557092c73451a1a332342a3c7d1950f1e053c2124d85a8b637a46c28d39068a4aac8d054518e0a1bba955c63f0d22485433d85b30b420e9c2d7919324ee1cd427086ef0e0a1aea8d0d2ab23423734a289459849634c2a28d1a11a723734a28824b1cd951466e68d39234216cc2d091cd09c251441258e64a8a33734a3484c51b9a16842d787550a72092c64e85251cfd46868e68d851a2233f468381cf039a005400b87530eaa464c8d08d191a2a0d242a2865f052538de6ff81b11c1536166c28cf128f637326c2cd391b9a16cc0e685a10b5e073ca28823528b234ac71991d109c238ac29d8d851c6e1314293813b12d1517e7198e2b1bf2131413d8b449a73516c69c8de8a333092c73a4d39a8c237341a283ab073218fc8cc82a51a72336ca3994651a02344433081cf039a474467e83ab07421a242308eb71a0e337ca2f82e1044e0d24a36868908c2152ca40ccf925323382a39cd11039e07348e883ab074219bc336866b19e20b8415c8ce11a32340467e85a90b4216bc68385630a76149c2a58bb6a8cb12443444d3f85c2517a69ccdcd0496374a68fcd351a7234fc6a78d1f007a487e2938796a3333734a39921f28c20d14a399481233218fc1d583a128ca28e41705465a8c23734a32945f2905466627d918123315216177891aa33337348cc83ab07420b94a41c92d23ba3572a40d48128e63734a3c947ea9030d143b786c0a8ff0904a3ec24b1bfd51ce6e6947319e251ee1198cf8a8e73734a3083450c7e51cc36086bd0c4a0eac1d0947b05ca0892a3dc689230313ec8c05473a8e61dbca3cc399074e0d049c7547787320e9c9c794758e220d02a39d46f19d951b63a98d18a8c30d14348946128da18fc35e86690efa1b4aa36d45b1bd15186a2d94611bd151a61258e70a8cf19a43695461a8c216bc334839907560a941a2864b0d220e9c3aa86ef0c5551861a2869107320eac152864b0cd249ea745d4610902121c74554619a0a11e467e545b9b9a093c67454518232044c69e521f8226348a8ccc10d0226347275bc0850212198a338c671243d3aa634892149c2708241524d4b89aa10fa6a3c3ab0742073c0e586690cde0b840814a398cde1a221a2c3451b99245620d84611472081c2134871822e131448a4345868a37b236ec085021202b21a2c39907560aaca2986dd19d20d140178dd70b4216cc01784e704fe51821a2ccdb005e00b46a38d270486350c3aa8d1f1a4e34d41cc85a1074e16bc6a583450a82519a36ecd230dba514c1cc83ab05563adc8cc8e1310e2093c6b9945f05ba08d471d4871849e21c474980350482383a438c11308d221c2709ce13049e3aa2709c27f0b661684339845b0916139ca308e12a3333adc8cc84c7049e3aea8ccc5b30b421394089827f00be0e641d582ab0276245275bc24123313a8675b8ea1090a3a9275bc46f08e63ada51cc1c9147216842d7815b0a762d428ccd19900be51641cc83ab05564e3c1cc83a728a146661259198a8a31d541a04e198eaa38628ccc6dd022607340e787b71bfe474496e84611ac63994438c4c923311b76a34824b1a6239ec2d085b328a616a42d7887107560e84a2882e128d20904127824b28da139c172801707320aac36e8de928e21324a2d935d1d0d51c613f8b4e8dbb1b747498637254213242348825910e209421346dd8cc21a2c3378dff1cca191431b92a10c5621fc36e878ca8db00d46ff5469a8a651a4a36841b28c651be11f8cf8a8db51a466d827f07320eac15585b30b42139ca308cfca8d30e641d582ab28a60e84a2882e50b661684017802d09ce351ca34812528b62d3aa34c1cf03960eac1d0945101f60b92a33c52b06662c7aa31d463006a00bc676546399fa00b47015451a8a2518ca339468a8d7179ca13546999da516412782250cde383aa33d46328a251641208243044a19bc6855465a8be04c2a31d4631a4551560e781cb28a9518e2d085b328a600bc273839907560aaca288d47005e518ca308e02a8c700bc121822b169e132474991dd1c5551462d085b3039e07348e884e728a600b41cc83ab0556514466d82351a560894337824f1a85514613f945128c313245a7545199fa08d471582250cde) (ReplayFast.packedGroup 6 0x339402d848d08be15147418e711cca197c14987551cfd33961a782451a721184717881f039a16a42d781cb0ac6338467280570326358c7348d31033a4d62672c81f1a7233841a7824508c238bc42a4ce18392073c14f8ce1025a128401984dd01ad33860e4829f1a56035401984d90941199669c84610cde38bc1a783492326089c111800900ae0b4494a8665105e1d4c7668e1f1af636fc75981a7003a4d649aa8d4f020a34aa66fce0726b2349a42acdad1ac639a47388d31034e4d62417ce17048a39ea332c5a9069219bc11182d1044e002494a834f103e0e8438f877b0cde0d24113805723261994394882f1b4609146d6482f8b5216bc2b283531ce2069c0df8a008ccb16a42d78565105e1994752854f197520be2d485af0aca36dc6d9854b197519962a98cba869f0d3c3378d3908c2207c7178d070b5216bc3328ce500ae46cc93182271a3234441a4865f105e15142b1848d290233f2417ccdf0cde117c680854b24c6344432f8d010086499441788550e5a1d5436f8d148ccb207c67c834f0cde341c1cc85a9074e16bc0b0866506920dcc1a99193044e3464680856500121d442a69295067e2fca332c161069e207c68385a90b5e19948c98d010aca1534613466582c20e841d3875306d10d3e40f8d07074216841d385af19e219946728ce1034633e46ed8365037e08b41a79295104e518c29d852713b5199640f86651bb6209e01a92948ccb207c6708d0719fa209c66d8ddb252a00243a88cf919e207341d083a703960d9c68c819b06a219942a2929899b7207c1cc83a71bb60d04433c299271d209e40f8d0708c211949718d008e5737b440f872b104e36846f4482799f2370c685472b903e34140fe864b252a0a640188017006a083c66d935f19d2347401d872b1d8239d46a18e931b2a11fc0d8810700d21eac4138867097235cc360472b807635741288d8b1a62399473881ad1036041c3954d7387320e9ca3a4cdb9a0a005c7178cda9a0b37246858cf1047633e266dccdb1a0a39b41288eba9a0b341468ecd7304a2358a682cd1d0b66168427081c90076341473a8d431d26365404284c508f606ac53c80690f1e1e9a682cd1d0b66168427081c904a234c40998d3499b7347400b8d0528c6336c2628d0b1d164c5a6fcc29928ee1b026edcdf119da33c41168cf89a5707240e78d2a9b9b376c6e68d0a9ba7207c6744dc99b92374a6f8cdf1048a08e46fc4df19c4e08bc6ff4de99cea09246ff4da184a236826edcddb1c7608bc7074ddb847a09246fc4dd39cea08f47134dcd99e208c46764dc984a208e471d4dc3848e09446764da19a1609147074d7f830206f269cc66f1a7d34ae14f80ce9413192c1518210903f34ac6f48a09009607340e58d39236619bc9748e2b1bee089c69f8df11bae197c1a48461092a51546f28ddb0326152c0ce881f1afd34e66e18dc8941337a46d08dc31b9201343378e2b1a7e12540de8a089a57370c6e4804d1b9a34e46954dc39ba608cc1168dc2a8b3127c03e4de99ba637a4123824d1b87370ca2b8dcca5f30afc97c8aaca8af00b494a54558b5216bc9b1c4950ac54b8e31f9362941316a42d781610aca168429d8ddb1412379296dc53d27bd28266bf8a091bad4a5614c94069413153429381a314114a4e174830aa4df04ac8d0c02b00f93f260e681cf00b60052750c2d501fd38be1678e2e9d1f17b40f64e338012040a717c1cf0396014c0814d858b960f1c3b54d6fa25e10326aec48109123a3a6abc043252914de02d85369a9720442044d3d8fe2205269ac8ed122e02a44b34d1d9a3a34d4083810b1a0934d666d810f1a79347666f8d1d022a35ba691c1531755245623692e29147092c713488f9146057a438c69107420e9c31f92150e6a0da241fc3451b9a348c08481131aae012467446678c9200bc24c8d4a868b20fca29802d068a24546e643459bd2199c41f8dcd068a0eac1cc83a10c7e127434486250cd219bca2982e1005a51541528d5d0d7a0eac1d082e1161e0be43c28b948ccf20fc1a285b30b42199c71584e110e2223c6c28d351d75361641f81cd039e36144478dcd04863fca447cdcd111e20fc0e681cf002a00b448ac2431b85223e1a286670b66168441f8e2b09c221c469a8dcd111e0eac0e68399039e3a4c2628025002a00b41528e0f1b2a09ec31e8915168a11dc7604d358cea1a4469a488f8cce21c433a83450d2216cc2d0883f1c5613844478d431a6b18fca32488f9b9a20fc0e681cf1b0a090c69348719bc220fc0e681cf1b0a373441f8871111e38ac1d58399054a16cc2d084e1169e34d42628e329a6b3a4c1218e02911f34e47178e2b1a6a223c23c8d4304f6383a447ce2b1a6a223c719cd270486350a447c11704f613147078fc909e521c641f8dcd111e09bc9c488709c5f34f413d8ff29a6b3a8469a4d4783021d041b4488f87560e84333866f107e08941728e2b039e072c44780fb020a37846918ddb1bae001626280049a7f18fc3444d2b9b8608fc6e9488f892a223a438d1a11a45199e6e686671c6620fc715887108c2515c2d985a90b4216bc8e38d2a90e3373443883ab0cce0e6471982a5107e16cc2d485a10b5e1384a2b8d3f092a34ae6958e2e9a7f515c2d985a90b4216bc8e3945f1a5708ac70348719c6621c46e646679c66373433388719a56)))) (q (q (ReplayFast.packedGroup 6 0x4fae8b88a08a77b16dc8a142678ec6099c1d84eaf879e082c38a833e8f4317b4757411d8f4204729dcc8ad11724eb66988e4ea5a305dc96853a9809201f29cfc20b0e2a0d0a9cbc17127994e3689781eaa673070c99c81bca6cf144c923535f8b961daa9abc31310094c5e1f681eca61344cc3b55307839a0c6c8a453038d0e4b9e38a8756a3cb03dc8f252c584120d0a95ec1fd06794aae07083ed1c914a7e8b8913ca533508c949d13701123a62948c5f922754a161d89137011e3a628c8d1910d5549ee8ab840e9ce317547385277a25e103a93acd8b0a7d49ce1e88340a4d344bc0f65265831607da92bc4b31d3148ee33a923780ae089290fc0fb05d147fe1d28397067d479607a8014a357129426a84a2a3470c7437747cd8f9a205a8ccc7392579460618d80148ca71adc10586870e2a194a8a8c5d5085a387c29c4749878a172c70b91710ed51d163a487448f431e8440b426d896212cc1364f7b9efa3dec1188f86a11309ac1d84ed980624d02766c053044d3b1e8ab838490e70bf443940d981b23d6480c810b1efd3b0608a8f589d7710048d54eb3863a0ec2757c0e103d93a966b791f69d3307dc89b805101f93a4e89784089d1700cc2214e878026065a741c4d90a0d39fe02488709cf7129c962849e9ceb01341104e71885a137a736c5f908061dea734c6d10c55399617b884e8e8b1d143154e5d84ce4d9272bc3df22b1393e40c840c9c9317ac0f64e418fa2228a439c3bb27f221cc45c838d1032103a71dc3fb076138de3f894169c5f05840de4e2b84ce1a6a713c0312521388e0b685eb03d5387e2d584de9c330f3c06681e29c2f172ca0f4e0f9b16084401684a68ca710bc3294e0b885a14fa703c3830709380e315873f043a0d9a6ffc3a5055937ee37992748e7f1cd439f862a9bf30c4c1a042878fe20a1a08fc0a3023d184e231861294731d6c8f2483f891220fa48ac49d1471088e23f82228b1b044448a42e78b1a0b9a6f8c3bb289937b6021929e9bd311f49424ddb8e2e4f8a676c5e319d9374e32b931c9b930bdca424dc38bda4eb26dfc3bf275136de23793569b67190c9b34023804642226d6c02724ad35ae1e18d6a9abb17b46ae4d4f87d6353a504c3c7141120ce02788329b53170c9f54da38cda49da6d0c0272611366e1ea93969b2b198415d868b0d9907e60e581f89b1f0f348d448558c9621526c5c035260535ee24d93069aef00d491b4d7187e244b445d8d709ae70fdca1c4d718bda35740f5871f02c2159a6b5c5c9289d359e2e4840d22ae513a6b1d1c924fe0a926aec3f10ee5356e89993bd2279354e2e18153078e075a6a7c5e9273d350e2e2941e9a6317b489688bb03d60d4c3b948a38b92228a695c5e50c09349e1ea93d29a3f0304a114d1d81864a3a68cc3fb063205e468ac73b06d134462f185bf0c09342e1bb83849a0f0f448d44d01810a223e010888e99fb17ac0b281ea99f315d42c44cf58c0a33c68f1877299db15bc8a84ce98b32168c670c7170a79337e0bc83fb06c9336e17082e501124ee2504c5cb03b127c62ee81e2914702840ec487188064b9a42ac0310546085226dc4d109b616d241fc633265649a2419c49324dd20be24d92a4903f19cc36947ab8bf61e22395c0510205199615d8bb0874f0aec5cd43a18cde118469f434586ae2e12111c1ad13e1007600e88cd02a6239a00ec15b02aa231a00cd1a30ed5005e6f680170032374c00e8251049e392200ed1991cad006631f82230cd60064348927a8033207c67480191cba092c73d4019903e00741a78ce9068a199402d83a7074200621d3d2ab1c9d0e8623092dc8033198440f801d069e33a49c68019068a00e441f844910661eac034801d069e0d1440f8ce90cca014c02d83a110aa092c0d28da88447088c1d0c81f003a0d3c674834500ae1992111c223103e33a43378664844718fc00e834f068a0024109881f19d20eac1d083a70b5e0da4332805304460b94348862b0e121bba332c6651146388a332c235047239221a7c0311411007640f801d19ea33b440f946e803b0074a3f8dfa803b09141208e48802f37b4395834f002e37c400e86c7002e336c31f8299041e199431287110d79199631f8299041e4a54004882700620eac1d08d3f0e221b048ff84fb23024a4a00ec017103e00746ed86690d2218fc1cc83a70532083c35e82938e160d0200ec017069e390411c8e7a802f0d3c2d985a11a72005c1498665003a12342488fc91cf6091470b803109c237e2332c293002e0d3c3a8882f053251e200ec01705260d3c00e882e852719bc45582d100ae21c4111401d9a72118471785b30b5216842d79295104e00249318d771d8e3abc76c8d9b1d3239ec01d81b1243d005e332866f1a721184717834f039a16a41d083a70b5e072c00e9295053200c44138009002e089c6fc84b923fe51e424887510ac60da40c9819d1a3e0a4c6b18d7b1ae235ac6b38d530cbe152c94c42938076041c9ac80691d4a363c74387a70a4e48ea00ec66f1a7238bc1a7801d23660a4c02d927323250a4e230881f0b6616a42d085af19c221541228d5b1c6e337a00ec6651a7216cc2d485a10b5e00747058e1f0526158c7038ce58a9632da149ce1f0cbe382c230866f00b6123422f8fc91c06151400b82931c310076332866f1a7211841a78245003a) (ReplayFast.packedGroup 6 0x77aadbc179037956d61dd876a8dd319dc37452578b4a495aad9c259077a1faa95fd173257d56c61bf8ec71b7d56be1b88e92ab5b0f5c1d85553a54e16acad05147aaa6451a409c371102556862ea84e72b421392ad5c64b0d7556a6009801101f9569e21c8036ab4b1ce492c55a38e761deaad0c42d0a11567e34e82a8ab3b0efc0a895451b7d566e376851b064954f61eb86b92a7a4572a91c3f12a45544e1908366866f0c5419b46ef87ca544a28ec51d0ddd566629d95978a7a1c4c21f5595ab161dd2884c7292211564e89688bb237545e637d85c302aa45e2a3cc3b928f15646387915caaeb55d489e5153862a0dc48a9558faaa245c46d4558b878e562aac6c37f20fa36faac5c8bf118a5626aad8e4eab0f0fdc20c558582ce48aaac1c31f06d155ee89688bb1d1e502c06d957a8f7f1efc1c2558189b614e2abfc5071ec155f61cb9532aaf71b1c174548587fa5212abcc66d0c5553761fd94dcaaef44bc71155758de244d2a79d4f30fa5556e1e3955aaae7145c28a83248d330ec416cc2d90d3148ae1f587292456353a928d43d02f2494466f55718c96559aab7c21b05bd55b618f83b0aad700c4ab4c6450425559e0168212aacb44b445d9393074a46ea164c26322de22fc3ee91ba858b0b241c682c4aac71d040c095618a8614dc2b4555f8c8a0aa2aaed5170b5647e2aadc7d12266451c198913caab314247f948139026215aaabc7130e0e39a2aaac02d037d204e4098408aaa70ccc89e5551877e17140ad81d6aa9f0f7c206516f878e172c3e8913322dd46ee1f891ba9c470fa4711516f941245bc3b5554d8a264922aa5c171064955263e881d6aa8f00d499455458fa61ff419a53d582da17ac1ad93d503d5454e2049153066d1f7e3fe87deaa87012407e5541801a004403c553f8e2618aa3b6c5cb078e1db4504553d85560a9c0189352a9af535c816553b8b4a1382a9cc7112a6953ae018833c8e07043c77d46ffa9d6203a30bc7030c2e1bfaa9bc3b7050939a63678e68aa6b0f4c1a0553385ca0b840299220aa63003c00480d2aa5f17b41f881eaaa5b0f4c38d85d70ee134c61f88d30aa5700ac97b4e8f87e23a3aa5fc3ff297d15062ea84e70b561502a94c3d12a4952fea5f80f7009607caa93d511005a0cf2a92d37f2845548e206912f2925548622784a4aa3f09a405b928c84ef09dc3b3551d8c8a19041a1551b8d8e036c17155198a26545e21691a6aa2b191c35e5513a8ca1dd291cd2390ecd544619e94ed0421543e0249220aa1b192c35e550b86321c543848e028e5f1d8c39755098a2617542168538aa0f189435e550591765414363940aaa0b1d6c1f481c7225a22ec747835501b6201412b82e4831306240c18014aa0753f402b82deaa030fa49ab435587d617b46ae835503d53ace3b08eb2a9ff00c41a154fd85ca0b7c33a8226a39f17548e754fb88064a4aa7cc00901f91a660478698a85717741e8942aa9ef146c2da54f5876e103aa79c7cb0365525e1fd9496a9e344846a754ef8e2e4d9a9bfd4ed26fe0cf29c9c5ed07e244b445d9392a9db0cf432783409c770c6471d426d84da0ec2a75c8bb1ab953a61f2840ea9cf01440c8428384b20a0aa72d145081d538e8a2913ca9c30fdc89b54df8baa137aa6ec5f7031a07ea94fd29f1c2d1db63ec876ca4a349441b454d99e363c341238f24a96316b42cf853aa30713248c154ada95a3bf4801823d20594f2e33494b0a0fb455c206506f8b8a5362068d4bb00560342787cf0f20fa4f2c7984f0f9e1e08f4124906e90f7220c43d54db8b8a0ee4a6cc15303ad535e1189002a9ab012402682dea9a7141c80c53f382fa4fca787cf0f04623c62a52c3cf0412529236ac6750da953460078220a99f169405a8092a99b0f1c45154cb8496093c11a90aa9e3b08cc78e54c9878e451a8d1c5190e661c248d1545f87e217b4a2f940aa2570fc489554c786320d9273fc04b1cfd1eee04a87ba8edb22e43b654c583ee014489b54c3879e530606381dca97f52ec0ee54bd915a408645d8d4ea00340047bf82bf204148ce91981f2a97700ac03c54b9a96e33ec1268d0ca96f33dc72582511cb152d60258190a967392c712823919ed52c6335877a9c33176470c52518cf24942a57c04924653fa62f583f11a9e05b4a2f4ef99df2091411c8fe89df33be41168ef6a95b52b411d82391e0d52b680682511df152ae1238fe88f771eec50454a986321cec1b354a78096065aa52c02b0549528e02b88aaa257098c16f917701b61b1c8958e8ea943013430d52858bf24a12a4fc2e505be19d4a4ec04d044d034600780d090570134415512ba256502aa4dc5290ed152661ff9148a92f1d040c68368a92b17640f154938bda47daa48c5c7098e1daaa47c00904414ade95b919f0442015c2b4547f86323abc8a5876128fd52361ef83790819522e160838f06b1522618d833ca90f0eec3b454858e961deaa41c16103d5520638f8d5ca8ff0c648a583f90ec6380aa3ec17b037951ee38b83429bff0f3c6ff833ca8f349ec45154778cf239b2a39c0a1082151be1cf82aca8db0ee44515469809201440dd54659c9e2312a31d1930ad151860bf84510ad1517e89581eaa72735749c981eaa8b7166c2d584e6a8ab1f4417e944ca89f07f41a1544d9022103a9dcc3e5277146eea0591bb1d1d)) (q (ReplayFast.packedGroup 6 0x5a265b386a719395a1e2f793c0ad0b5a0c4b084ed12d55a0e27884ef18e55a064fd89bb0152266a50bca0b142e15e44f94cf18bca33c2215c5d50a71081e103842aa4cb0fdc932567f82c60fa4855567d8b9a44d2b3dc075038559e6a64921103d5561618a9584acef0ffc2fc930f2ceb07dc0b891e4ac7f1c44b1f567386e2102ab38c66d08ad59be342849eacdb16fc47645319b521bec298566b877e075ab34c3ef19e9083e106820f0012187c113566790320e12b32c7171c151636021858c96830ee45a0552b825254aaa23c3d11bb514761df944686470c8c28e56638756005c34e83990555488e0219222803316f400c4b8387d62e0a799c3b91e6542ce121822b21654f462f293d10c0959861f283e107be2e3ab2fcf4108f23d42b2ec3c50ed1596e1e181d8acb34fe451a56578e9a1d5a5a0c3c316814c2655f8d4f15a932169848c8b0ade3212984c5730af23322852c3bb2611035e007800901ad3cce83e81d89e5b3cb4117909e9e3b3c7485282351e653c761258f1cacab3ca484e82392179594e2f285e70bc62bf2b28c64d088557ce07095f2ac9f179c9035171a2e24fe2b26c3e319f9592e3e88a09012a0f3c15583a51ab544a66ad8a09074a44a2902c3e324094c5e0709316ac9310141d84c458ade3112aefc00f0012033a3edc7db0c0d319e33d862a98c331842b78c669eab2c9c7f48b3c9dc7179c3e787d1225a217c0f681110c0d3b76aef8edd1dc6044c7aa5625806610fa745c4dd1d15234eb1288d2ac1346cc2b147038e06582477181191f05591e124822f216558a6afa9628ac8b0ee48f856299e8258a47a8445d8c3e1172b21c5ab0b3a14f2954d2a903e959061e181d6ac7f0f4c3b84aab9556230a678ccf10c0d4f469e8885cac7b0bdc17e8b12ac770e741c9833e81a717941f291f08027004c00680d2ac7313247b056378456090479056358bbe1dc2a5bc3e51471428e85194b6a4370f2490d408f811e0ec25a0c3c7168158ce006831b2a2158c628b819aac5f12048814e3b839638ea4afd373052e138a469c95f11a552e61518342a14752e4125824f1ced3c9679290a2ac5b0254b15c3b903b157d6afa910708d2443ab14c4671e9157d623a848121fd23deafa82ff11ed589e1dd94e8ac4b15fc2bc88d8a68b146c9a256238b7616e44b45621a05241441288f02ac3f472421d864d068558763218440ac3716f42dc8c60ac3344bca7a55ed94e23144050895aa997532c50685751991532e2bd856f14253cee48f893105de256a53dc5bf0b7616e453d4d678786359a385c3d30e161dc2464c8c90af6241267ac5e519e93b06af68ec09e4b532c7928237049a3c6a792d4cb1e4a08cc79d56178bb6137ab0ad1810681584e2ee84deac230f7c8f741e98bce1e8c0f4560f817e0052b06c64b270d4d1618d9344ac170f8c20756098e0604340888f0294ff16f42df85bb14fd23de47b82f92be9581e2de85bb12d9535ea6b8fecac0b39b420192a903ed2a3e2de85bf0b722a3ab01c3930ef5580682d900b047640aaaffd10b222a11d47a655fb8c9210ea745c6491d153b7608681091db953661dc83b70776290208ac11529b257ec7b055fd82da42aaafdc1071e055366085810f1db950960279321805a01f23edc7db03d504567c18f55022a3b8a381cf7f0e064062855c5e7284a07aa841c02d275141d63af831926413c5e78b908320ea08c412494d8a1073c5c128823b29b141d6788823d20e13c5e78b9075045a0914a6c5075a15608bc79d4f17a10641d411c8f16953f2a7cafd823104923c8aafdcf15047a41ca54fd0931ea208bc85a48f991f22a7aaf6d5ed1ec2044c78155ed822e046476e4ec1a0323b0477d50a3abda426c85182511e3157b6af68f3104763c9aaf6c23d0472430aa63c05100a6531aa72c5bd0b762b92492d4e51249313e2de85bb189d57ae1e881c923020ec2807c04f02712c3615d82b7201d2aae4068606953f2a7c55582f111fd2496af58b0d05f62492a72c2ff2bd92a761dd94e5290d27c606189f091f323e454e82f711ed23e617782fd11f157e62f383e32bef181c3ed81ecabeb2a7c17d88feabe70fb4a354aa787c2213ca7a8aa6abe316f42dd85b9193d57be2cd8148a84f179c1f19426abdb0bcc17c890c92bf15ec4af4e87801e3a1aaf5c2f505da244a8ddc8bb225a098c18183f9237557a62ec8d9aaa7f1c1ca9f55e79ad6455ca7a55e585da0964161559f9b16501492184e28fbf0c541df815129261f7c19a535f878e1f448998a0926be0254acf516ba2d61daa2cac5950d75578e18a95b2abc305f410d836aabaf490c0ee435f86be4712a73c5d90e3108a602b8228842b35dc10a864b09bd03e607c94e686c30d84aeb481387be204aaefcf591df6041c7bf54f9801653e2aeed541294d576e016807881f3004c00880f8abb3128c28455d7828a1bae3758324a7ab0c541f493d4abab088473a80570371574e323871cab731774adc486b90d6353aae8c3bb06e236a4ae7d145115d573638b8340a45705b491555cb82fe572602481c0a4cb17dc93255c7805606e2164c3cb07ea0c041644caf9b5232baae2c5d907aa031c0f155c384623d3a3d0c3ef0f4157062fb9258ab7f0fe4ab255bda6fa50149218d770a81337e66f82cf28790ce61da8338ab77203ca7a55b98192) (q (ReplayFast.packedGroup 6 0xe9e44f850486cf08341b381271ba208d496e8dca86cf0414322886500820e9c8ef812d25ba19546f98d591a4a0d9c6e543a78c8a21941d18041075a0b946f98d59074e37421b3c0851aad0836322804106ce0d3c737856d093a219410681251be635646e88eb71a4908362b6802d093a08322b6c3671cde15b4640c6450ec61d846b2456d99ee4b74679823319f50d9e2b683671a1d15b6016849d27120d5c106d083010201f401c804b033a169c222864510ca01041d683a30b5a1d4c96e82e90a0a14242b6889f0bf6083472a92fd1cc50d5e1d6839b06ad0d9e67f863706ce32043a98d1a9903345c67f8645088a01043b187610b4e167c2d6871f0a7234242b185250a9632046b2c6850c550d9e67f804119c634243a88cfb1a36152c8e1404180820d9c6ef8ceb08e6379a44fc5b10b3e39bc76c84e68ccb16c42cf84e1069e137a09ec59f0b5a3382020c367005a0104ab49547027a5ae47554357825604bc155413d86ce0104aa3802d2ad204f42338dea827b5ae474a404186ce118409e8041113e0d16b6891c880830d9c09e889f06ce010409e96b707460eb4024804d05be012c1a28d6d1c620d5c728434587460eb416f83450cca369c6d583571aa919962d383a3075a0b7c3af86d903f60ea42d686651cb235847128e5f0cd60dbc2b692f88ccb1d7c36c8d651abe19947214d658ebe1b641ab8d791a770ae45d84357856e2ec21a2c46d1c6904f61b38461075a0e6c09e8081025604bc6ef834508ce37646c5866705550d161b3804100920134025813d08c20204095812f1bbe0eb41cd83451b764e2415586671b6211946dc43459b96377c1d183ad05be1d8c3b085a7075216b41a28d751ac21914315866b0cd20dbc2b68d7d06ae35e21a2c3a3075a0b7c1d185a703f61d8c3b083a90b5a37ac322862b0cd619a41b7856d25f237ca09ec3a300820124025804d06ce1d8c1d68761075204f46b68e311b6a359475586451a7618ac16f8e510cd60adc1b783451d6935960208367009a38c411d8d64827b0104026813d08e2359411d8e389acb0d9c75f413d827a37ac69dc04100d601340248461075a0e8c322886505d214243c3830e827b01041d180490b4e012c0fd804d06ce0eb41d485ad05be04f46f5866b0cd20dbc2b6820d1cbe358471292f91b5508361d183a906de169c0fd820d1b4e08cc6d7420d841a357c1198d64841b08347148e471c86154c1a982bb1711083697c82331cf904f61d183ad0082012402682df00d61d8c3b0862b0c8a082c72c912712490106230802d00fa0eb42d880411d4649bc0928092808300b4230807f033a01f41b383ad07360e8c1d485ad002a04f47298ea324de04941068327029205cca9394fd0556575433380411caa39cc1198e3880833ae47188d3b1ada3a246c880410a4e340275cc4651c5a39341198e669d4711841b3859f0b5a227caa38e9199c24dca729c36708c216c42cf9457025e04a427291c9113f227c7298ea708c63ae2729c47708ca3a8a44fce891d1a11ac748436788c216c42cf889f2d925094b62836728ae04bc09484e523923af21b3c461113e5b24016804f00fe50941d685b106ce20cc0928093002a08349a291d4841b0eb41cd820d0426192c1554367a69a3764b6287630b620ebc2d3859f0ca25adc63386e90ce60d9c2418e39046e394c2418e54ada737ec3288c671c7a08d472c56d18b62167c413900309c9227e44f8dfb269a3a5432896cf98ce228671e82391ced225e36f878d8e021e3444b489fa69a1184128823d2d9e46d4716472d8e5a1a2c450889ead9f19446338e28ad9b39bc72656c9a69a33fc3288c6719e637ec686823b19f54d36b628481269a118423e84792d923422b65ccf3046e33dab64cc672d92509271ace53046e38d2b64ceb9025e395411b8e38a69b5b1423e848108c24d340278d08ad8f0eb42d8839b284a20cc03f812f01260aac00a934504195b166fd8deaaa1b0c9c03f819d075a16c4092812b1aea35140498041002a04f46cb8d010a4e3b0a6fdc6452af1319e3b1876118cd1aa64408dfb0d5135463b0875f0cf20d8c3a642a38ec61d748348d5105465432abcc7630ec255e2b61c6330c5e39bc74b56c1847638fab5fc4c9084d39be3b1875d1cdd5af63b1875f103d39be14c950c86af0d5c2a98e6ead775aec6848ea708d23a42b5dd6bb19fe11cc74456bb88ca11fc6814ebd9d7a3a4423c8eb89d7f39cc2388e6a9d7b11f42418e8c9cdf0ae45c44367875a0e8c17083a906ce3afc7298e351cde3af41a882b917155ae6b5c846708e23a42b5ccea708fa3a22023ce6b008e38a2b5bc7630ec219443154e9d8c6a149426184228c6318cc3188e9cad6b4dcc27c9374ad67010c95756b1809a4c82b57c64d2cf95ab64c186a712d55aae1e681dcad531a2c14086aaad4f246c17c8956ad4b34ac8f6954ead47054ca79906ead430f8c2f391f0ad3f204440b87d122662034041c08322795a760a994c9231e5a3ab4dc01f0c6e10a2103c63d040d5a661e7914904ce1b5ab4bc4b109c95a56024807aa0070a5c6c54583834e15342c14ed9852e3b62412c4c9004a20949504fbd86663ef277ccef91fda400c1178efcad270df42055691a4f6446ab47c56f1a2150561f285e9282a589a555c5e515564fbab46c3cd29295a2e2d5859d0a71) (ReplayFast.packedGroup 6 0x21e48ca8e9d1a111176686865d19e6016c45590a2849f0834020824f1a1a33fc32b845d19ee15b466e887b256915b61068cff0082389c3278d171132342222ec24f05d6428a127c20d09d61994020839b0b3e00b4127862f08ba1aa4261882519c620cc2b68d410c9e22646a64ce385d61b1c1d683a305ca14dc5d482bb19c51aa617586c7075a0e6c1d1859f0d5220cc1728537173708dc71648338242078491246a985d61a741d6839b055634dc263947088bb376402088330c9e093c32b845d008208343548899232a206c6cf48999a663a72354c20d0986195c31780411d961aa4211887ba32a1172354c4c30cae18bc34580411ba61aa443c4833849e00b410684eb0cca08442b6829709e639322b6c02d042209bc317820d008215b469b84c70bfb374c43d92828adb00b4108826f0cae18bc106804109864a0c440845d90f24c72127c02d041a1a2c0208e950c6e130c22e8e590ada0844713826f049e35122b6c64f1da6083474a84c309d619942cf85ad0ada3b0a22ece95041a13ac332859f0b5a3b0c22e864f1da615b629c852519391176020820d09d6199463982eb0d8e0e8c6338e0f1c7a45dc15c8ba8841b00e40208de30ada1a74106845d11323aac74a8d0d0c6e34844198d250bf922663228dfb1a0612749c4886506ae2e6c758445d841a00e422e8eab007219143b187610c56185e735866f047238c222ecdfb1bd608361068de308ba00e46ef87630ebe17f440f8d128bfb124c9618df288bb117401c82511cd5117610696bd1be508366f1867f08ba355c8518de308ba195c6ab820d04a23752106c56d0c5e01042fe8cff0ada18bc020859f0b5a465444c820d19ba0a5c71392430c9e34241938d170a4a185c29c8d549aaf15b401c80411a423a247538dd310f2465440d8d909aab108c3538b669a6746546ab4b9b805a1b1c02083ad07465ac49d48e311ada0ba415f8b9a9a4332046e8445d9bc615b434e883f1a4200b40278493284a04941ab96c708ba0842690c2eb122b19fc851483f8072377a2b6c0390ada3ab47378e51107e3aac1268e6a907f39bc728864b0ec61d8441f8d03046a38c4337862a907f394448a8e31046639aa2b6cdfb0ada3a54768864b1cde319c72c8e3d046a3434016804f09265094a8682128adb15b441f4c81892604bca12483f8896319c32591b509263202225cdd1055f08dc6e5424fa322083201cc039055d04063b186690ebe1b4a01cc7630ec2112c01c8645107d00e622580391a66130c26281010cca1d7c36a8ed11a92093c8b98e26849f093c6904d338202199464a4d218ec60eb41d1875f0da61b6433a82de849f040422287b719ce00c46998e25049e34846794d3380620404222823d046e33dc690c04902425162673cd2f046e34b2309c0430216184a671cd751ac208dc6af444b9be604043328039088a112c020849f18f531be09094ba8dab1d8c3ae95aa88971d8c3b086450c56191402087630eba19bc35d84f30896389c6a484c50d0a31ba225c3ad07460b8422544f389863252225ce3f1a76396a01cc1010cca1d8c3ae844b1d2a191401c86bb1d2d00e66718e9b0cc20404279844b1d2a3a343328041192a1b5426388911a6e20c40449219089238b401c803d008a19bc7668cff1b620484aed817901f5338e2258e950c8a1d8c3b0883f8cd218aa36ac44b1d2a19140808e8d0cca32542638d371c4e39341b386550cd219bc74d8e2d0d1649b2279c44b1d2a19140808e8d008235a441f882d10821b542798e4d1c4e34da41fc7630ec2486493e8e2d242a3a6a36ac7630ebe22346ca94671d35112e08086650082196c2258d692d6620c443e86d51c9a1b0c98e8e9689e7131c08584f28d871d8c3ae864b05321b0a225c44b1c9a1b561268e668897196c33f8101088a01042258cff007a4abc418887d2d861a0a225c02d0092048ca2c42af8202378a106c0252d7d04066f3820d088a010408084a3055e3a54686803d2962365c11181ad0a4e06fc3cb8e771daa08e48d98e3c855f196c0808de700820abc67f823d049e38b472686d51cde3a6c74b8dd310ee480c93c844b1d3e46cc6d842af855e196c1068de7088a0404251883e9903343c1278e5a907f428c67d8e6f113e320441f8e80990301042d8859f0c9e389ca588d8d09ce339c69942af8cb608346f384450202128c02085b10b3e094411d824d214633fc6798c811cde0abc3278e272962338c2738cdd19cf149c2648c70855f33fc68b85251ab2339c8d9875682030834020802d055e193c1088deb020218cc6aa8d8d047609346c38d891cde4ba414b8d991b3a34846e9802523050406020820d1bce00b4157864f1bd6196c1088e671aca08ec126869d1c5a39341ab92e91ff63a6c6e988772406112c93e8db1020235a26aac041041a379c6f586330cb64cb2157c20d1bd60abc68d46318a96391a000c54b00021e5a157c631055e08343ab42af8cb6379c0208679236635e42258daf049a36ac97482af1b7a49f46aa4d798cb6010492e4d659cce3a5c12696cc9ab306a492d4d5790f2374a692c8251a89346e6ea823b1b951b563b1875f05a21b52640cd0f1cde33da44fce7904a2343a2b6ce6f1bdd0e9e097808086cf1d8c3b0862a841b32041068367074e19144328041075a0e8c96e82e11742017c4b082f52965))))) (q (q (q (ReplayFast.packedGroup 6 0x47ba6cfd64d225e51726cec5bd2cfd36662df83b92d41365e2de83bb2d41364e1ef91f29b2315d40b290aa827b47b42064047827a011a209c5bf082536261fd817926c1361e0ff82f920f11a6619286989afb0c44ab24d798a0e414a6bac56d1f4535b61e493e29ad3100ca1c4d658bba504a68ac31907fa34526b0c4031d31357e1e091551b5135668ab81d69aaf0eeca46436586320fcc1b24d55a31e16226a6c3ef27a13516830902b065e3fd26a0c85f226636a269dc3fd295134de03b81c29a6713bc3034d2d82c2182a692c71f1a4317949f74d038ea639b2673c5531fc53396180918899c717bc2b14cdd848608ac85a46658cca433a63cc5ef0ac9224e1fb937a8f73224c3dc80e698cf0ffca1c4b9b8b32078248ac233205522aeafa8473091211fc88048a18bea16d2103c46508e23d0a014c029040d227eb1d91d2913311f47a547db8bce0fa43ed487b8e9e158a43ac3ff226d20fe8b88d6a90630f942064797898e40ea374c3c70fa244cca488a088d8702549f58d848d7f3c74b2a4665a1ba154c7ef46598cb211f495c46318c3e189435f46178cde190c34446158e364f8a157c2af20b6413c23690448bfb17f47e7854f209917f62a6854b1fad15b62908f9d0a4a3ea2290c5290a4e40fa22ed05b20360934815413d848604f2225d1c9018a362a1abc4ed19290abe157905108e2410a157c48308d6411a127c20d203a091c809420d848608fc816413d808e091c85f4047a1de08fc86b40418d1621d201ec03500723f249994039827a378c01e80392a8e093c26a871726e900f61068047007a00e4aa3824f1b1609bc32880410ec61d8438b93750972227c128823b0c5e33cc90a85fd1a25083601c95470b3e16b424c8e90808f00e40239373092e37aa023c0392a8e1c5c127403d855e00e4b5b80411b1a083467d803d035a39dc6fd866b0cde125c30b8e85008e4dcc2908796841b0abc01c96b70caa362c01a80410932199c1ab8081284a01f49b9819d1cd6012c290925b1b5d00f601c9547049e00f4735848b0e2e4dca01ec0391b1a33ec15781ad0ca201043b18761007a083474292790f2e20c4290887d26ea08f426a8e29113e48546e98e7c841b00e410696b6855f00e4aa3824f0e2e00e473993730932125c68482511d85093e01c954707360ea41a0420d8cf208f4714413d827a083401c96b7049e19e415788270895093e127813d0cfe117401c4423878e45646c242af9c7e08ec73c42a3891e4752127c5a700721944127856b0b5a5adc15786790ac61d8c3b09215196e0a8c7588edb0a963b22151c13d00721944127856b09d64dd4b6896b7055e19e42d385ad0ac632dc1a2875f198612e410695470082108c158821d18561ca415181170c29108e73a8bb105e64e5462c43459ca2398c2a58e54855f13ac01c93752da204f41a282af02790d16725823b1c4904f61278039027a126c6f5413d807204f4aa3424f849e00e432883450846340c6fd856c88470d14127803908465b4c728824b1cd5108e48a8345849e083401c8651104e3ab473c8dfb18ce5b04768424f841a00e4b5b824f104e343c73c889f04723b443378e3e849f00e4b5b824f0cde428a127c20d00725adc12783450846396c72c834f0cd234bc72f8db71b1206b472a442380725adc12783450c6219a42114631841a08d471f8e43069e34b46db8d87035a38e21a2c3ad074633dc6798d0d0cd20b8469d8d12849f19fc12796ca841b00e432883450c621b0c106856d0cca340a2b6ccf71a1a319c2b64665888a1b0c10684eb0cc9083601c96b70dd219d4361820c8dd300e46c5869d075a0e6c31882ab07461ba41728bb1107e25d417a8dd0907f00e4aa38d8b0b3e16b4062883399c24dd2374c039006a0ea42d6804902420224910807923a24b440a446c3807218c41a296b70caa551c0208dfb0cd219bc361849b027b04f49b946d598f231fc60a8fe915ad1b0e6818cf71a2633cc34582b924e24862354c4c7192918c601c954709d65b4409e937488bb475caa3434580be13ac01c96b708ba0d14b6986310ccb129433246318b4e16b4335866f0ac618c411a8e551ca2339473146318b4e16b42b18e311c7218c465b4345807213ac1a2845d2d6e1944342805f2d9e129222ec05f09d619fc22e866580720d14851445d8cfe00e422e9003049d11762d380390ca2167c3b185b1075e017c275867f094a1ba434e954709ca475c9ba424f80be428a106cdd51b9608ec6f54039841a13ac01c805f107e37ec12784a72369108e11a8e3c849f20fc6fd8039114200e411e82511c5100e610684eb0cca00e41278dfb1d12108c2798eac8847083427586650da9093e41f824f08ba108a2b6c23719e5117622e8def041a13ac33287630ec2192c3618c670c5619cc2b6465d8ce618aa22ec20d09d6199422e8e970c961b0c6338b9b1c9911760208657041a18cc3418879232a4ad427586651bde0d3c32586c318ce339a211c24f041a13ac3328ed10c961b0c6338e591c7a08cc73b424f849e11746f58dd90846013c633864f232619ec963845e8adb390c11b8e5e884737cc10684c30c5e372c32e87610ec619cc315864f041a0104211932b23f9108e0208027265601042118d930a4a367a22ec24f041a01043b187611a1a344c67f86730c56193c68b845d263a) (ReplayFast.packedGroup 6 0x7b430380db09d604d28c8c57b1a0146262de8a9c856b22ec40282b50ee9460e2de965ca137179c98b47d78fae076a7e3c4ff0d893f0e99190729e4f38a4793822f21353eb67e18fc7065e3eb28b8c5cf27751a363e891332ab6451c7f642618d1a09828b5c3e5228b36a48a28e8c8aa717f482290630aa63f4a8acc1810a85455638791349a971fac6a5514d877e563288bc5f52b49442677781a91e09440613f8ff904f6407a13fc28104fe3faa86ec37127a9428e38d9134a117257483cc4f112e941c605180a114853f8eb56891a9f9f141c284849709cd3cb61728ea905bd3b5e1038f3c9adf35bc0f54ecfa6764724a3d4ec58b9202847994e9787c20bbcaf34e8187c60bdc93b93169ccf0ffc8454e6187c60ee445f88c3118a1f443f1881903b23a3c084840e9cb715cc72ac4f10b1139362dd84ef2d4135861ff80f303e522be2fc8d608a670bbc457441b883614ca725c5750c0939161e693d29c87178c68047478a3606142b347438e8e1d0c3154e398aea3442716c5bf1a5538861dd93d7081d38261dc809f28aa596a702c5e50b721e746d44e0184c63802701c2631d2a0c0c700c2df22c63ae415247b98f721b326acc3b91ab2398a6fed1332ae91f360db87cd081937ae17e96269bbf44b43054dd5885a305a6e3c3e51b4b0ed42e5958c9b1b44cc8a687689b070f9467a4d5185220a841d84d4980ea01bc00a4d2f8e8206042b44d1784fe02b2689d1370726078a687c6250632189c30f8e029a13362cb0684e28f8f0d0c6c585408dcb0bf4763941e8d23098c8bb8393054d197602a84588a6b1a4432e434b8dca14d438e4317a0b23e2c0878f0a8287050c1a583170f8e05ba680c5b90c0933fea648d01141133ee21880c909c133de2f792d299e705cc0be8ec899df00cc74584430c9a1dc25f3c45b0c4a12da5f0c46d259e5aca5ead1c90b564dccaa38bd18baa338258fc12527512c662de85e51c852c5628785318b8614c2529c02f08791af601c86bd1cd520ee01c85450a9615347108d511b4904060808f1d048e375235ec2471c11149640c834586e2553a0f2c83b0ac904066f587551b0637ac1a287550b3e16b435e83a91bd604041a2875503ca00e41cd833f0b3e16b429c8bfb1c0a294c58a85251d0208b47224b159ce608b471c4a539cce08b471641e580720ea41cd833f075a16c42d3859f0eba16b4337952b1a721a2415686430a72139c6c181e516163a5c6a48a531d8a149476b4a53963e294c0548be69617300459086a717d50d166f580390736167c1d485ad068a33ec6778d090eaa0cfc68b832f161619bc34486430a7233fc2928bfa961700e46778cfb045a33ca1a2c0391b8e09146ea41019bd604041a287550b3e16b458586430a722c5472a8e611b1a33dc726852508fe2f8258ac039162a33ec11f8cee96171d843b188650eba55e4315866f16163cb469794b31e5a0eb41d1866f05c2343c58ac0390482092c7004b0bad7631ea1a2c03907360ea41a241019bd600e41cd83a902020d163aa833e820337ac08087550b3e16b41a286bd8c8600bc29e8440868b012c3aa8dfd0b5a167c29c8dd91bea379c2928be108ca471c6ef41018eba1d546fe83a3073610642d3859f0ebe0ea42d681f70ea60da42b387890c22392c29c810117ba2f1c5e88bd717aa1ca42b88ece820345b45fe85ad0eaa167c29c8039075a0e6c3af834502021af41538b0b1a260bf4095893896172c5458c8b25163e442458d46bd8ec61d7431f86ba820300e43b183ad07361d7427e8101161618fc26c82a50d792c2e01c83ad0b620e6c1d1859f054e139c6e4953312420bf45854e4ba6de3cb43338d13164138761bc95229bfb1d546c14d8d8072392c6fe832f1cc1360e01c8d8d1c0238741988d829b1b482c19783331b1934be31f86bc9a2700e46898dfd1a5e0a0472d4fc98cde52727d4d1572c4d3e6e09193a89c2b56cc4084d1380723e6c6898e149f3709f413d8d489e5b00e41d6839b054a49fc6db4f1d8072371a694c47918f5344e13f8d289a1f00e46798cef1a26343c15c827d16213b8e1c981e09db70f8c1dc85bf03b21f44771944c9b3f0dfc6cf47a19cca44bc3d04ed387f2098c18c914b260e073cb3194eb002a531cab74ed1874a0e5c19e4ecb806a362c9a493289bdb02146f64ec98166583a75fc0bb222d3af67e68efd033e3e6a75cc64b1d513ade006925286af0d5c6394eb589da31ea758c37d05f20e12756c2ff07093a9e38883429d470bf4a7a4d7d87f235f2744c2631d113a7e079943c9d3b0284abf4da787ca17942de8da69d3716fc69591ed1cc53a6698f885e9d2b098c18182e49d1b0ed47464e9185d60b92746c37f08193a261ff939a9cfb0eec9204e79a84e490415d93d09cdf17dc43a4e63877220c2586c0db1619397e1f993609cb3404483582bf1f152c3658690009ca703041524d338bca34ca728c3c320dd1f0606d87c09c8f0f349d948258c6e2092702c0391c1a38142928e1c9c871e743b54db7875a36da71fc0c509c138d67f996371e5938c601c82a49c5341c483c82351e21389607994dc9c1f3a4cb264dfb9aaa147243ac0f310e937ce8b5940a9ba313142618f669b97447c2834dbd87c2103a6dcd0352c72414a6dbc039054d36d61e1827f03b136c61e684189b5703cc9874da78776)) (q (ReplayFast.packedGroup 6 0x131431e87b30f62221c41096a900460e84834427b9f163da482c80032082131413d86dd0f622084011847720c5198e0019041093a34fc83484c90502000c82093250c8240c4836832d0a5600a2002c2d71ed2000c8208df726863ffc026866f25021edc811906b000a416424e935d1a7e4134834882508ca418a002c27b0006410408b800510510b5e00190411bee4d0c7ff863d009a4774337949d07f20d247d5802b103a198c94087b705ae048466d8dc525ee01e4826846102e6418c7eb80450f89207624e926e8cc73e2c02690590cc62074414c8a5209920767eb803f000641046fb93431ffe18f4337949d06923eac222846320c61f162fe87c48cc700ac00190411bee4d0c7ff863d0cde52740268fab20624e14826846320c636b440e823f2406408c93e92e920d5185e1259022811f08e48084003811e3c2c0019067089b0944818408f811e3ffc00190670483091c81841f1a36a4042047d063011e408c001906703e211c4241904d190241620f8d063011e408c0f8904d1902123c22641f1811e408ca2b90690ca2389c7b481f1005e0844137800320ce090482c90310cb618bc341887910ee22049019283269a41ac7c587b704764042226c08f2046515c01786510426389c9b991c90baa139438b96428483000c833865b0ca2023c8118e271ed200bc7d58499025e2c7c03e8f8b0096488c7eb41f18972131c8e4849920b1023e001801b20cd010607e81f1011d006e1269030800701048118003209a20bc785936b2965000e020902329323e2c7d5800320b24dbc24b8f690042006c6bd91c91e1609047ff401ba6de3da40428109092e190c25c84d520d2345c3d6888910ca36548354003a9323e2c02180412046190c7d581110006006c432405d9106226a00dc4451bee118424d8f0b20c6006c11a81ad202201a43d29203088e17f402b936d206208fc7ff40038082408ca4c8f8b02223eac835805d08c2126c3318f0b20c6000c0d6935480bb526402084eb20463e2c088805d089a00bc6bd92f7026e4bdc026866f293a01fc67981bc889b3e2c811811109d63c2c09c846f12b901767c5902320d60aec80882e3045624a47ff8139026e126c2254041a9323e2c3218fab20c60174785882f005e126c432904d20d6010c330804126de04bc7b4807d004202140258fd70bfa04fc22640419f1620bc826864309362194835905908d649f4416888d00823da40858ded0c2e3962020d06b24fe54ac8348e590081017683194991f56006c0d6805d1f16190c414936f092e21946d18f6920d64134239935890533e2c02f9059062e12148e6803b00d21e94901921926aa4044931906a80bb3eac83181ad003652647c5803b00be01747eb805900ae4134808847311b60c5c414921891b7190c9b7849710ca3da49ac906a80bb3eac83181ad0036526402f81610376418c02e8fff11b608bc80848db9f1600ec02f866f00b636cc82685fd062e11cc94e405d8012017c8318f8b1db23da40838bd500ba15a42fe866f11b636cc0994bd59db24a54336848d26b636cc9b98bd523b15266a4c804900a63c2ca639010a93337dca4c8fff26da4044a548f0b298f08e481854b3846a4042a54cdf726da4044a399023046640c2a4cd49920224a0481186170936090478554998456408ca39822f1e1547368e6904ca8e7012409188a8a73700bc027848f00f9400e1288f0a9ba740c41238fff28ae41a423092e920d6519c24c90031b16374c82c8f6904de21e426388812735519e83184612082519c8089471847640c2a33c63325d241ac32b868310f2465440d8faa8e6b1cd41908368a8ab0f64b1a5413801a00240cb525ba4b614729f5c3e50bca565297ac2a92a8e138a8edc17325e9011e0238ff29c070fe413182df04361d741eb8e03017a0734ab64e0387ae1d741fc82632cc6476c70153d7877247ba9eac39d2a714f4e1b88d58a7770ee44078811225a1f4430581a303ad454e1da91529aa300e46a84cfb8bba33ea6cfc3b51b3d0d5e75a8356a76b072ca4c420788e6081a9cdc62f25054dee1ba9584a6db00e49b6533580724cd28aac5d722a91d1e2fb8746a33717348cd461587a618529a6c46d2d654d0e01c9342a6931914ab34db7873636da72ec6b11cb9384601c8e109c1b00e4706478f804e1e3a8a9c3df22a5451e1df9146a6670fe4a85495f8532257a3efc3750fbd204e1da8812a65b17e4b02532bab7e203a994c3e31d454c8e38783d90f22382c29f927f22fd4c7e949928ea63b145c29d52fda8f6362c99d413d827a181297cc31f02e648d2969c3d70d724ed2967c75d2b5942968528810a00310041d84e5387aa394a7c4ce8f0576502a7becb0d20023e2415c8f7c9e3744bc3054e299c5208ac1208f1aa58f0f8cad78e22a5871c448ae526987720f8c2f38d99081e042c93452b98b7e3822957c3b92d2149e61df88a2a4ef51cca365271877217240eb526d8ade42aa92ec3c706ee103292dc7d110be38e2929c5731a21482e378967ca203172c54e86f106853d5e27e917084eb07144078811100a1f4413a965a8b831b142e685c084ff44047b3827f1eae09f47ac5179a28a0e2c8bc51fd862a45e28f6c5e723ed475e2de9486a3a3538c206507d877241f4a6d51c79d1e546ca0551c38bce16fc2068f33101e205c04a912d101a) (q (ReplayFast.packedGroup 6 0x1743804dad9b5a1da20d5c3bb0355042676d92690212045cafc537da2de217a9b6c3191ab503360668ce48643458c1528e010642354266fc31919bd4dae18c925084435034110805725fd4d7645d9480a6b30ffcb3a8e66a6ab4b248ae534d828a015c0cb4da18de23682996c3f10eb6071c89688bb06aa2012992c3c90632356c9765275a6fa49d2988d5470a7d222e2e587cf115a36d46c246f58bda0fc41da840f101e22ec3ba87730cbe462408986f50df2222a97dc30124354bb63ee88bf1aba54bc38f81611cbd4b2e40087f307be0bcc10c948aa34b1754764843925d941d633b91a48e871d0c83a52c78f9e21744568a092922181a959c60b255b058488b52a58e82397a94ec7172a114a0638b8d6ca34b117c8d2805510e149f61909450a4f71cf4399862aa4f31bc49f1526fa06244da931c3b902da17ac6b752298d6a1dc2911c5130bf2159a90cc17b222d34761f08d1ca41717a437741fb8bee062c0fd50a5a14a3a32904c17f22fe032605b80c90029480e21684fb2d1613828eed1a9072650e238cc5d90e32062a7c5cf8b0ac547362f385bd07760f8c303840f022207b28d8c033245141668d4928f072a0e4c05d80af20b10a061b88280a2cb4d14a118ebf02fe44d603581baa25f17dc68385130bb2072489a81e10a76077c3898393073610d41a581f7011a062a1d1c5f70a2617640e481f5226e344c0c583a325591e4e0bd943928761e4c1ce839301de0784af78ebea1530cb4815507583165702839c5df214541b69fc82ef2b9d41ae28d818525f541a63ae85130e1e56043c8506787aa0772831c17302fa3afa82cd3972062413696881f2a0835a243b5503181de4b2a811d43d1ffe4b2a808d1a92b724a3c1ca80b7272e4b4400a839328d207ca801c3ff23ca07ca7ffc0ef286d3f5e2de860499df0f642ef8cef22fd1e3e1fb878f26013f0e27e92269f5712c43154f8ba61e4e0c9964f89a266482c89e4f69802a10e429d4f5d8e3645723cbd5b90f2d3c562a78d5c9e1b04042da4f0b88ae116430f8009087d396633b83469caf0f540f04e038df648226fbc50525bd37b692485650e7a0d1a6e9c3b906fe4acc6df4dd180ee37160bd81c09b670de483e4719886a1c623ddc319292d1b0e21687bb0de24544b45869d0d8647e26d6c6f10ed6368634e91509b2b0c0c7014d4b8776517269cc5d30c21347617b94789a2f153ca0a4cdd8b9e46c266dc077037d06de0308381036d32065d880e115d92f5666e8fc2973747940fd48db87ca1d6c12c83b71a95229689688bb1f11226e18c9534911b219c444d18f24f1221e2e38d3280330f1c00c47bb8baa44f445b87bb25d914e62ea870f2d1614e4a6f85150d5a18aa2c8c57b1b5214c445b8591101a4642140c3bb1cae521a120c2410501135626a95fa90f317942f38af6871b0e3413c827310ef49ec0ec486f9aa615ec6aa48678b7634ca432c3b701a520be170812305d120b68ae8788905319ac00148258252207613480928f8b1f1479c822f21011f1611682391e291ece839824521511ec61ea81e28f5f098c17447a9873a45923d3cf3504663c7a349c6470d2618aa3cbc5cf0c22169468e80c327c23d5a3c9c1dd03be0e4c3c7c59903ed1e2e119823f1e19198e1da80d28c2f1ce4736461389f604ea2c1c5d3249511361e889f0881747dc897911887431c3ca84431786ee102a16bc3b5258d0a066e88f5c84f70df46b342419b7237443cb41f1878a4fe435393ae8357179c74041a58b7a4edc6d44119879e41d2089c5bd1c41043689688bb2a5e4f6c6ae41078352069478240f9aa7e4d9a055ccab11462a6a047d1932c11014e2ed8770807708248c0401f80a6023c81a8dc11e06413c00f803b2011023e01a8bd480a7370480c8f03049640a201dc2392051007e781801f08fe3b649408fa11f06045429381ad007601a43d391951b425a6c212905720a612e443382990e221b02018c13f007e1e2a00dc03f010a1e4a002cb9b03ed000e0029067003600c4001800520ce014c808823d28ce3c2a029c031000a419c8188dd3200500c60029067006211347854031800a419c01882411ffd00c6029904d006240440029067011e006e00d9022811f5ac40168003208254ac437812f1ed23e2c309905880a700c40f84051863e503a018c00528e2419a002c0311e1600148088dc1209a014400190411f561d5483693111b4101460188f0b00064104230906308ca4a948264041866600a2018d031000a023a011c051008203e2002c0051e16008c13d8ffe8047008c0028f0b1bee02ac8118113021a3da47c5803100a64cd2055c023000a3c2c9408ed91f16041c7b440238156008c0028f0b000641047d580270cde04649408f8b007606ac3d491bf206209147ff91df08c21244831904d0a4e160c9aa8fd7294641aa0d5c0030356410213dc245206106ae034847f20c5046681180051e16092c81840ab800a3c2c81886171f56000c82080051e16416423d8119206209147ff8023004e4a0476c8f8b1ed200ec04284c500d21e9c3d7878f0155046682c8f0b02320c5c9409022804700147858fab035640c2002c00320823eac013866f1bee4d0c0268fff23ba0ac416b8f69000a3e2c042866320b21314085827b20464ba48358023015a0a048348d3908c212546f6904c8047) (ReplayFast.packedGroup 6 0x3552b56c8ed2cda240c4bb958f12de144ca25894507be0d148a6881711ae203490c86072d5317944bc569b8b7e04229adca830af229ca8d8d35b22aa41e49ad85fb236259d2b41c5bd0b7e29bab3ac5130a121e242fa8739222e158c02c92c1233258ee07f963999023e0aafbc5bf0b7229a2ae7c5b9150555beac78c7caa47069462d54f78ace158c0bf92c0a70730146699551153537b60bd85f71bd946c62fd85f723624d6e83c85fb0a12413c63d8579196141e683c8c7a9aab3554aa852f589de1e8a914c85f10d22064a604dcb9b9625fa8fdc0cb25e9478601791f4a363144c8338f8b8e723e2a833c7892592175c29e50018bf64d6a72bc8eb2aa224ca6e5c8f5127a563c4c34963839a53da416c7390e9e20b2480c39305491c361eb870d2451232639c938290ef26a42bd8af28ee30f5c34287550d6a1dc23bcd5cf0172005200ec01d11de23640a889368e7b4dcc9ef82ac803f0f54a918779003e1764ae281e3016a533c88b42238ebe098c800401f8ef2548c00f8d2f03024564111821b0a6d007e3bc85fb10ee372c3bc95230e7235a42fa875f07aa072400f946104461cf40ba8203223e514490e94cf0f3603fc20091e10d9e57dc16a86bb22c5007e88f87792a4635a400f94510efa2322469c71d0ead2326ab7843d12c65a14b0789010bce181c42f886922662064b1c8d4b18560dc449c4779a35e1de48d895228ef3395c2cd906709760f540ee911f003e588ca91873902c217d40e4856300b2080c0a2818712a6234c22787792c7623241dd85e707c635bc1bb8c2a8ef31de43bd83dd2156240a3bcc75f0ef2099c8fd494186ee2502afbc61f2bed234e469956ea0cf56bc83355f78c46188419291faaadf17ec88f935b8a165a14827401fa35e007a3d8c0b503c5140e2f395f6803f0f5400f850302fe4d6a281d5230e72007c2b4822300aa013cab791b5269e17ec281911f0f621c0cb4182972ccf4024781822f1fe5140e88f8502aadf548c39c83d528c2088c9adc17504060772111c7390bea4d3c2b3851b2c6d007ea9187390bea0f542fd911f003e5a0c281904f236207740f08fa1018e4ddc2cd90350ac6088c02c807b1e0546c639c85f52add007e88f95230e7217d41ea956f2cce07740f080c70b36158c02c8203003e46c49ad8756803f061c39c85f50ac65824b3a801f011e5a468148ff3045a4022b3ad541094d599e88f85fb0a0d55beab78566a70715a4736938310e11cf60bf81750e79595617b89c88f6f13bc6538ba903562b8a1b7c7b706dd1cf6101917e8e671cf439953ad9a5e46d48ac496d87ca21749d6886892c725f44b68963083a15e4b2a4901920215e4482565589da440ab1dc8df0af625f2b1cc95512b236a4499563784061ec29a7c59b269d0dbe18c836eac6b1adc358862aab9f573c00a560f8b7a16e44be560d87ca3a32b04c4ef192958163a7834097070f941f78b82ab5f02d4ad749d3abde27841b889d2abf713c463f55f59b52283aad2c6850d0e18aa399c7330e9e56925cdc3ff173557be1bc837f179d54aea958bf88b2305542c855d58b7a16e465955cfa43a4a32ae0c867192956be063818aab5b167404955aba36a4e0c8bb55a58d6a5152acac2ff1a1556360c09350a39b22b445b88b9225a203440c91cc868b0ed41a254cf82fe533a101c0b5040556160bf8565009e06eaac0c31f259d55e62ef9142aaeb16f42dd8c968e5b197c8eb95b50dbe1cb2ab7c3d50b360782ab6c57b18a555a62778c98a507141c38148838d164a0c32f8882aacb13bc4fa553f8b762b72a95cc2f196a0dd4662552389761eaaa8dc3bb01a554362778c4aaa1736a46294adf8b7216ec56f54eb87ca17941da82ff23e1538e2778adc86b308641ac4bd18a262f42a6fc4ed23d5533e0ba8014a98702d4152541d82ea06f243bd4c310ed47f690e83b0a2a700546a4941c90ef4d14a1180b5002a05fc0de479b816a024c2ce87b086eb0dd48fe4723a8a250ec0bd85690e8e492402a859b002a02243d846fd942215ec663461d8436459a1aac3b910ed08161db91ee82bb0ed41f2840f101e22ec6ae912d2a5e20443fd815d0dfa08148a94203818e00520aec8bb2816197c3918169040618740ae879a84070ef445d940b0cbe44b43918d3106aa05a419a8203040a4fc2a5cc5df0e2258fca5c917e82df05bc3e4c7c9000d4ae61f292b8a98f145ca8b46b58d6a1abc31547a38bce1e8c84d4525876a1492730c5cb1cc23572a60c3bb2ab65172a59c635286d221ea66918f110d52a61ff826307aa5144002900323ca4b44a679136800b05c400254a3877e0762a4cc5cf0c1a13e478654978096066aa45c02f0385520634e945aa8e30e4c9495467a006168c9794bbf87ca2efaa28c3d5298150de4419282a7c31fdc429484b8b7a181c42593f8a2531f4489453db8bce2baa908d211287d4ede145829507611b5e36b8e6c90db031cb5546a39ca2332234fc5ed07c6171c1dd8e21153a103c351869f101e22ec9f7940b0cbe1b7c43653af86f23b1261dc3e507be30ea3c6c6350f19220e44188369f533ea4a6d4db98b464a9a120c2411b714e160a99678882310445044e7b893e19dc73d4bbf87c22efa934d1e52a3d219617e88649db7217c434955b2ccd065e983914b032d3a96277885a8e030de4752405da506)))) (q (q (ReplayFast.packedGroup 6 0x3b7479282251df10d7608a85fb25050896ab591a32b49063e449801e822b06c400f8781022a558c95b818f00de01d436c8225283a1de2112c5fb0a0e58247c1904f2052402482a822d04760afc7f9905105320a5c9a487550936090499d856d1749063e0e18115803e06c43c283cb0bf6125c3a08115031e3fec29b8dbd009a00bc01692970eae127c112835d0a0e189c30f833d2145063e00f87810f0a224c1e581b1092e045436c8741082a27d42fd854325ae544c02594bb2bb601e47e782ad005e063c3aa8685093a14fcb1a9609209e15b443c418f8cfa127cb1a8506822b125c3a0801f082a06c43c085fb0db2045429b8dbd252e491425184a5030e063c01a87790a0d0456a8994ad1df2569414b8e5d0a0e045224bc01f112606c43c085fb256e125caa086d9296a3dec14c828b052e576c02785690ea61a6c24f850728b615942cc85a509cd1a6e2b4865124f6397434d93750b4a4f027bdc01f112606c47e785690ea63dea7e7c4951ef732047bd487994fe21e45dc4497a56e06c42fd94ad1df21d4c14c8297022a141c24b849128b64a2c2b185991f9d45062758502a147546438e47df95da280c5fa8cc3150e1f7c61550618c3e4cda2d7c5af1c693ce631186270d1106c600f9169003e428c79c81b081071f7489687d1226621740414de1a0523c0c11c9008836317ec28481b11bc20204851801f1d82032c05c926501fd378685181010bf606c483c85091bc140062bd8c829bc3020400f90291bc23c0c80085130baa03fca7c85f722be4992800c95f048a3fca0d8c0810bf6142cb4290011e0640a40d8806513e535d66ba90610a5640da892cd312055428e2fd8509003e224c83c96389f174144804823720313ce66b980fe9e471f147914e9382c24a92741cf2304663ce2325c2ab0c960a924fad11f003e45a44fa4e358b5a566c1d849f593ea17ecb0485072c751e6e132879a9c3f13bc5d44dbd8a6e19bc91b92968453467c3a9866f045215a243cc8790c0e2174896909b15e527d600f85f707ee07dcad796aa907b0f041df8a6e8fff122423e8f3e8f6f0f8c3db4335866a1ffc43447b785ee3a4c84d472da322463c6a946b78bae428a00fc01f18b110ce24f802f0949106e1e7914e83d3166c70f40fd87be0f84491401f803e25d2011c5130ac6016492c401f8bf6008c07e81e922aa007c3c485fb083607a48aa91a30e2e4664b048e692cea10cc29f41e997a2106a00fc0fd003e45543d5401f803e008c07e877d222e29fc0b0872d14fe1edc6de8a2b03d2365c0708a4a8047106c07e91550bf6008c3c483ff0bee144c3af930f260e47947c584352675008e20d80fd22aa17ec3c487bb0bee072c28983cf0ebe486488b8739261e100c73685630ce6008c949926b074a4502084c3e507be2b1a07ed6b10b7e042407e8aec85ab0f941f08bb481fb03f4b5885bf08360b5435b89f510d220643dd8e348d6f1eec35b92c3196220f471a4e4187be30ba71ad595185520f640887d12266446c29491d719811ade1dc8cc32b82217c7208c9485ab106c3dd83cf03960ffc1318eb30bf61d7c987919904464c1c07b80f505aa39a441e803b23ca449415294a50d6e3a0cb048e3493eb34ac66148c987be0f845c240fd883603f44fa92c30f5503f620d930f13ea03f43dd92c32d624894ac592d481fb53e4ad487391cda05ec464856928c219cc07e921d24d602248a0558b877249840b0958b0af65a8cb0bc3791855562e5028e6513854b566598e651755489639c8e6d13ea106c8d196b10b7e20443e8962b012a48940bd939f037e50a44648569269e124c29a84e4a44b0ee45018d33a0de32c24fad6b10772106c3dd89f52cc234cc42f88690fa22064a36840f05ee2ea2699c41b0f7627d4b3096b10b7e34cca3c95c1193134ce17b8ba91a662f0a4fad6b10bf6007c98796090a0e53e49128d691ec202847d08c9302a627d26dec2f7149135563b887568e17176c385482d89de29e22b5c37d0819106e4ba841b18b1146617b8dbc8837355400f85191d8a13ac2fd8a870b7e2fd496a877d0ad6330c1f2914d2c121ae48ae8cb1140620b4378955102b605ec92494290fa61434b0b884508354b565fa85bf09de13acb5b85132d76330c96a86c319814b562df83e5229a325c4fa958b1a4a4922833d58f1981146600f85191d8b2a1c2df872d82122bb228ccbf51aaa17ecb58872d0a3215ae3be851320cd14662df85190bca0f944468607229a217c3e8962b2aa20254649856b13fd14663be8cb52aa21f44408885f068a1624617857b0e820feca6e818d28964a5c5039429269e146422791591a8e1c3431586b5074a4b5434d472d8b7e151476285e507ca28e4331888d0c0e0bdc42e885f10d222ec3e8913310323484aa883450e5a32cca8c8c969d8b16fcb5b851328965aec6628c2f07be0a041b886f11d8a542464c56bb8a26512c90c8c2b14065ae61ef914cad6f3304b59d58f19615ac600f8a86a3634a4452f456b82f6455435c85db22ba1c343a792490ad206fc2b5945a9aab46c44a991b121163552b56c5132895355600f91b11aaa59b42f3860710ba44b4305816110d2206442f87d107c65ab474688ed2aa253040de88d922aa237ab56c16111ce0ee488d945d034206f44664d55803e46c447689352d5a45544ae896f0af2) (q (ReplayFast.packedGroup 6 0x15bc721518f82ea482241ec3b5107904261f1810898df01e465b4049809231ba687c3f91a1d1a361e3868c84eb0f0c13a434b8c9a0d2a8a2c3b923a135be1f18d6e800311940005073878e5a7a769c3df24b933be1e78ed2840b16e4102437587c20f8c557401f803e0dd41ab47718b7a33ba1bacc95140631641ba801f0ee22bb42fd8cc10f120eec1f185e70b7641cc5439145222e53bc0b08bf506fe35ba8a2c3e3229e32c42bd9145215626d45fa50738bce1ba439687dd256632c2677c3bb02791dc600f837518b213ac3be8a0305aa16ec5768cc31762463c543877116be0edc73c857b22aa32c23b8c5df0e66488c1da8bf520e6468cb1f8cef0d6a1dc4a1652239762330c16a8e791c3a15ec6158cb10a261c3c93e8d54a31f16ec1dc8e79277647f28a7caed185632c4859c57b2cfd34ceab4897886eb0dd464a4be78b7e0ee409e43759a66007c2778c5906ea01e4494897716f6245a1bacd33003e3164859906b288644bc5f38c2b19822fd41ba8cb097cf2f9c4e150b38b7642cc5438bb119820ee41f086e9229a204493250b3938628144ca83e107761ba440890a185e6103a699cc590976280c3be82d50b762a1c5d883b9229a499440891550fa234ca689c3791a2541560a89678a01315ec6584ffb9ad62d0a00fc01f176129162df85bb1489007e00f85bb192910861dc911b0342517200fcc591406007c7fd8aec883f108420f93f09a970e0c6a54ffb8bce181c79bc869103247f25c0c31306d12dee1f08b80936b058468a486f98224fe4593482b8272415441590088b2724344938b7b1261132e42593f90d4e164c26547d785de26ea245c2590fad007e64a90b318b2122c00f89b510de2c3c5da8bb316f71794425486f8b762dec4378f370c0e17947fd897890df0f841d1886e96f733149118b60936b007c62c90b3091626d44e18b0f176621cc9fc8929117241ac40c944311922dea727c3b7291926d600f8c592166122c4da8cc11c9e428279bc85f10d244cc40c93f91cca245a727c3e1080617dc8359261298a061475f928f1c9e16242bd8b5b17e20dfc43d4e4f90be21a4899881927f23a3458e49b587c226d45028b8185de1a9c089401f98b242cc00f848a96f73a345bd8d57170121bea21906b0b762f9c437952b0bca181c43488191d1a355c5e4486f998a2fdc6598c2d06fe0ed42bd96a4803f4fa400f448b891621bc79b8e4f15122a2c51d82ef2145393e74b8b63229e2d82437c48b0b76393c4e182d5176a2ecc52385e510de4a5c3034e4fa31e393c5448a8b229f0bcc8514e4f87c216ec1dc914d1c9e21bc94b914f0c0d4a5e8a683b910be21a489988192b6a103c6ab869d05d6592c5f896ad1791393e6628bf70bca1eec3038c2d10d20de47275283879e3b728c7c5bb231d3cde5878bb3107e291a245cbb114062a1c1f085bb077245349328811102e1f44406911b29b616242bf81af035a2fd439c85f7196231ec28987170ac614fc247848b1e6d49961f0840d06f230ac3dd8bf4a4bf355c615522585d63b728fec2f31c0d42ce25d90b2a33f0f848fe50b38efa31648cf8a790b7e42ca911c3b705de034a8fec2ef29e9467e2dd877d216631628c7c995140e0ee417980d2a167280c54390b3229f17946615129a55e054c65a50b38c0e217c3e8915520db536c6584d138772553a5f3ca0520d6510c5f389d906e2273a5f3c87b27d226d2299c3b70a6521ee1dd906c874717dc0e485130bb244bc08085b5074603ac0778be710f64d9a1d1c5d90bee0e8c05d8d12a0d717dc8359423017602bc818818b03e91f5e1e181c5062a1f5a851c5bd2a3542864ba960900f2249403c85fb061a534a84fcc5b1896504459c507b92ce1a9c48b500da3461c543154ffb998a2d8c4398c988cb33e6480a901d0cb2406a7e7c0a116a93ef6a6c883d17b53e2e5a081d89c6b38d44504f7b831a1d2c9114edda2663b720fdd40d03f53c8eab192b6974b2e947f94443805e110a76ed3c3225107eea6e94d103f501e603c89749ac752b48ef8ef897cb1bac8fe4bd5a392358c1534ba5a166427c11890d681bf037c06e879893eb0cbc7de4915a016245480d48a18ebe228243cc63f2abd1f7e2cc925e8a6f3c9429b84a48f8b17d4a4241fba9ba523c0fd47b384ca024a34dc02f0a751a1e025804f278119f62778be48ca70aac32586ba80a3061c0284543933615ec546452197aa41ec850823121b5125e57880e117690d7686090db04764282191cf230f8a1eca112d4d7044a08eca5542259fee08b480641b1805e59420ccd3690ac5063e6c2876b01b30f0452a407980f245a400f407981b2007c0c7804901fe53e46b98078831f007c06c81b10f021b6407f94f928864adc0c78e5d295a3be434395a52346084a0c7c5fb0a0e58246f0411583323bac77e81af1e0903660d8801f0f02045436c822501b239740c78d732ac601bc03a92b70ef24d141ae87550ea60c8cad2435da4024d4c3ab871f15da330c6408dc2831f007c3c086d901b239741128115036227d41e593b32a824adc0c794b51ef607f4aed804f0ad249ec32987de81b3089408a81b1003e1e144fa87810bf6141cb0480d91ae60d743aa849b1f4214fc827852110f10d7628380d92ac64adc7c540d981a20362112c01f0f021b641ae8e5d022a06c41e593b3256e) (ReplayFast.packedGroup 6 0xf7c611486587f207241e88d0f0632468c39794ed0c551c061f1870083430ee42df85e707c64824302813d034242aa418c3b70e011efe030837b0369132e00c8c94823f25aca0f8b548033280c00c912f23a1006600c811f0efa1e0489784cb29564c3c06d944312ea028c17e96170f7d132e03c8b3912a6028c15c8c5a803344bc8e88cc3003244bc2dd85e50c0e21a440c92b309960edc432883106f22522265d2b3003216ec2f2860710d2206489784cb2b2a01e4596490f876e0ed44874019a25e474400c84bb225e01e42fd80d51af228d4051957e946b35e4897807901aa00642fd87851d3a28d26bcc019225e007e3c28956803344bc08f801f0bf600646bc8789079a141ca5f80611e0535e603c86c10bf63f8c6bc4019a25e01e436080d50032518c05182b929a250c42f28cd8a9a3028c9d38f66a8c744bca5540199fc60064a3185e520e20ae44c354639096260a00cc8e5123a247c2f28018a803179462e52b3a886047a897c11f0bee21d400f48638fa24aca08fc11f14050c86277884a823f047c19080790bf644bc43184ef0efa141c3609053242f2a943538b04a25f0c8403c8863225e16ec2f384ef0c0e21a440c8b5f26523162897c781023d218e19091d1023e0c8403c85fb0efa141ca00411f8642047c43184ef120d218e08f8b07064201e448385bb0bca181c43187bd225d047e19091d10642047c03c89850b76179c90b8606823f179c2dd860710c61ef4190807928c6047c5af54ab80f22d7aa49c78516c1518e2dd85e70c0e0c8403c9463122e0fc4434881912ae5a9ca7a54638bf60c8428380790f0a500636093b39fc6414a90bc4ef10c61ef408f8b62a38f22ec896952f238e0584a31514f87f2485a75ac3d501820c0c8b186bb07aa098c060864a9ca7098c729432186422bb2210c0ed01e20052190c4211d6a16ec2f38321185647dc1f4912d101e3164746914f29de2fd2190c5e7084216ec00f940107c60c848c893b3196245546608cb116be53bc35390a517e94ece0e4947f276632c2190d40107c6179c210801f10ba21a489688190c1607b4746816101b60c843a0935116423a5617c94f486430fe40e483d504c6030418183211d29500675a8c58a7670f5413180c10606571472993c522c54b5e3258f2c88433ad400f8aed0b76179c62c842127661812210c5e710ba217c434912d0fa22064305816108424b5ca49874126a128ce51993f914c54ece543920987724ecc904945d0f9e06a46ef53b3a2360ee490481af28b94b5e1f18e8d14a93fee7fd8a709d6b007c1829401079a4ecc3c28eb515da179c61591f725ae1f72a00d401003e0c14a558785160952ae3c094ab296b1e1466c54ab950e1e142f383f5295644b4ac991f7074a4e4c61e54ab8b761f3c6df8d6b18024bec5ba54a58f0a2a22a49c85d225a47dc615548f90ba217c89687d123ee4acaa00c01f150e0c1457683c7107e1e041fa85e728022ddc96395932a0a0e949c98b32a58f0f1c2dd92c6a8031e041648cc2a78736fc5e753c1817a192a94bc3e7043257924b1c963002949f62bc81a4a4c707fc0f847d589de24b23b6c6a719b10cae1e286a70eb235ac05487cf0faa1db440287f1065544be08f8aa49d6b0304b554de187de1d6caf143a38f0a29fa0c5c3cb024f0c1c9d9401f992a049c8e88bb1003e062c3c08cc28317062c12c927d003e280c660883f078a4fe43538a87115a22d458c87f10af632c41d1968d24c650020c5c12709de062c265c079122d062e5d8801f0f02330c09384eb24fa007c75a8a0316be33041838de107ee17dc44994c503ee03ac0c284cb0315378618383cb0b762bb46f086e9150e57a49d9914e9bc30fbc2f287dd292607ac61581612781132e05e80730275049e93e8de1225e049c0518bb3057316ec26541279bc2049c03c927d003e1e0415c512f9bc2049c03c8b0e9bc3049c93e801f1bc244bc3c092972822336294bc78100f22dda897cde120031e044c24de180f216ec2f2860710be44cc2c987a3281a17dc5af85bb0c0e218c3de82f101464a5a2c9c98327f2246a15cc593125d07ee58493f91551049e00f812703f64f0c55683f70bee224c07581f7031602ecb55412783f64f0c800801f155a0fdc2fb8893288603ac0fb818b00e60ae40938de083f74f0c00f81fb15da224ca218127024637820fdd001003e1e0493e82b9291e44bc36c948503f5523e9e18aeca90b402450142b9803e49f49e18aed07ee10641e58b5f150e20fc66041fb87ee510c0fd82b8a85b1794578540d960a4fe45524b13978a4fe458953c3a7862ec29f8cb7f0a3a29229e1c5bb0bce181c42e912d07da07ac0b08a0323ee30ac9e0c7412ac10ade80c82bb056d4ade2bf8c7aa0034adc80053bb940e15fc63f50018bf6400299bc59115d14b5e89992d5998220ae9fc8b5e81b30f1c06c42b781b6406415b882aa59726ec9fc8a188573406c80582b920bd4006280904e942f17ec50b857f20014ade63d857f14054ace5328d6b166d4a5e08d80db29c149f63c2801ea0e341c447a80a9123d49966b58b5e9bf72fd46fd8a86a4c722945764e99971e59fc5584de1a81a37826dec4ef11b906860d08e98892f125c4bc42299b7a08a292ec3772595488e1f49262a407175490152098b7e4eea8bcc37f22f14746b0489749c87))) (q (ReplayFast.packedGroup 6 0x49e3e787d305ce20d208cc3cf27c500ee2658119007632dc2dd8dfb10be44cc25d92d4807716ec265803b102e20346fd8cb68077132c0938a59023200ec25d85f907aa07242dd8cb70bc615d4302885f2266082c1118cc107aa07242dd925f2b6a51fc18f869d1c62458c17580c1070938c606380b503122e6a105c5bb0bc615d4302820b10d1366e17b898281830dfc5fa403b8232296409384cb1b3638c4060917f007538c626585fb196e141c8e88575209d366e407912d196e5934576403b81820f540e485bb196e178c2ba860510ba217c89691332c9a47f4557822306063ad472991630d9e3aec34e8d9b01e203b4ada803b15760d145624d9b87fa1cec3bd85991b3537ee2f18e4a958f0be4552420b903247f45d84119824e1df4543811909962b1c71c885f0fa2499208cc1270efa296409384cb196e33042dd85e30aea181442e912d2c9a21a440c885f2266475c378820b1bf60f3c08c87d1145651b48b78303120d37ee54385bb0bc615d4302885f0dd237ea105c5bb0bc615d4302885f2266475c3788869103238c471d8119a4be072c08c820b23fd38ee2dd85e30aea181442f886910321f449f883e11d1a2fd2718c5bb0bc615d4302886910322174896964d237136de4778d6b12312ffeb2c8a6e958f2d7465c883f15090d661f3835885170a2c768474599de2b42105c75f079e38ec13283fd0632072c133820b04121d140c48e6d06de21c252ccc590f02049a422c2fd16ed1a56af78ab1070a553c17e8b36870f09a48a741fb8bbe1d741e88694824f049c0fd84cb196e13bc7568cf883f70e1c42281270b76132c0fd8a591b6e32ec2f185750c0a2174434912d103259347188ac717fe247c727894c958f2aa47278ac69c63178c2ba860510d22064b308b8f06f238c25c7cb37233e2e3a718c5e30aea04f41db83bb09762de26dbcab12bde16ec65d85e30aea390409e4c3b8bc62c4e2ba813c95630edc1da8b24952b0ffc95941fb870e211409385bb099629645588b131976178c2ba860510ba217c434912d22662064b2681fb152a247a0fdc31903920fe41e8872f17fe536c0fd4bff90ea16648a14b1394b216ec65d85e30aea181442f886922662064abc91fd16252ac62658127108a0e1c52c85bb1976178c2ba860510ba21a489688192c9a2ac449e8eb1123d2ac65589209160d2ac65da83e1233e3a345924a59a7d226121c3c845024e132c1c38cb709de33e442f87d128da2a2a1c3c4cb024e21141c385bb1976178c2ba860510d2206452c8a43152b0be47034a59908a049c2658387197616ec2f185750c0a217c3e888451ad62dda1c3c5bb1562296466b85e30aea181442e8869225a200440c964d152a2ffc47a8a2f149a299413183ff01e60c0c1bc83df02ce0b7caa78217070d2ffe302885f0fa20f3c1dc81d920de02545ff8c3b07ba0f7cb308109129a30dc13180f30606072ca968eb325ad30ee1dc90a497ff0ee4302885f079e42941ef9661129a3104181916e952b178c2ba951294b357bc54a85e30aea181442f87d114b20f7c9e18a6494b3181443488191d1a04f41dc8a58952b30ec54a4ab197fe32ec1bd85bb0bc615d4302885d225a5934a89885f22660c6455888f5145e293454d8303276a0eec3b5869d1b6d2ac61dc85bb0bc615d4302885f0fa2076404a885d225a5934a89886910320c641e78383070a0bac5588e311ab62f12718c3cf04c638c49da4ab1961245bc55855139e6e1812a3ac319079e51d25ffccbb151616ec2f185750c0a217c3e88dbf17f12a565ff914d1529541620387aaa9b74ccca9a46958e221a54b1f54d7874a0e5c1a048398f2a20e2422c1270996211465b85bb0aea360c8b5c729185521168b5837b108946e68fe8aaea2d717ec09384070f112116093884510ce3ab643488191a570e0c7564845824e132c4228d2b22d624e42ba91b929ae0edc58e54d78b760f942f290a4a3734efc8dc83b914a146e62f285bb0aea0f94852516b97e634ae1f285e50b760dfc1da813d0aea32da422c1270b76132c42285751a5621a440c960d17ee16ec1f285e5077642961c1813c908b0f942dd8971108a33545fe90a522d61a9c66395e916d9211666a8a931b8e2ff234ace3b0d2a46e48ff42e7908a0b9aa69c9131ad623aaa68cc0906f71c4444d435986f60d623dfc1670f7d049e09394d08aab1ca42aa54d192ea13bc2658cb70aea52fe2fd8507209d52ae42e948f9176518e6a78c2aa72b4a0466741279986049c62c4e998f0a2ef2093ce990996049c2dd8c2b07d64e5465b4127824e17942dd8cb70aea181442f91330f0a4b52904c0f324114e562ba872919e9049e1e681269d333a649dc939518ba16ec2f185750c0a217c3e883f7153236fc6b58c0316ee0f241838418a72b4ee462c85750bc616ec302885d1176353c6158a870b76178c2ba860510be1f446b5818b16bd3a66265946319ae31acb299395160e16ec2ba860519de523c8b48e98a72b594c58385bb0aea181442f87d119de2f0c54c83051b7e4e546015463a77216ec74e8aeca773132c65b520987f644dc0f9859924114ace07995031ac148267ff8183225f3afc0ef4f039a9e302274ec3f11b2135e62f18cba99df0fb46c8438d87ca222c1dd93b9265a0e346c2488b901e222ca7a4c23a8fe0ebc6774a3587ca) (q (ReplayFast.packedGroup 6 0xf942de8da7214615bc277805c82bf057c44b8b7d125a144413380c718de2f045248b8b07be0bfc1dd85bd0bc651e48f791f1153a044c5d485730ade13ac378869d174245445dc4267879e072c1fd83191b123abc133873e8a2324b45e08b110b7a21cc5d484e9149238241f283df178634645c5415fa23231bc0af89350bc60f8417b8c010b7a0eec8f98a9d022647bc27584f109de1bc434e856f17c62fac8a88bfa82bf446444b80c702be260c47895050b1625241dd83cf080e0c3c76e88112769097e42f922523dd01761dd85e3081e2a74089805d101d057e17b88972232031c1e78c6f0bc609bc1f0819d198216f41dd91f3153a044c0af91ef09d613c441686f10d3a15bc53a91511519017645d805c818f508c8a180c7016a166496881f52a8606e20afce6510221f442de83e105ee178c1dd91ef0ade2a74089863523e613bc40b880f0eb207149578d5b2c560c4c04e8097100a097c355887f110a1fe43e188090a22057a02ec635282a1dd4390805ca23325d45fa88972a0a44642749423261e475e92a81c2a233536428c88110fa22d7ca1f8a86a0d3536454791ee9d5b0edc4de4e418af62eaa44bca031c82225c1bd8bf4912f225c7568e409e6f16fc9eb4ead97ee1eec65b8bb31e6e390c71c8cb31a0e2a22720c89717ea33041e98407039600ec2ed92c30efa24947208b8b178644642f28555102e32dc40685f7232241a45dc4e419d5a205c4068e41196e30ac2aa8cc29c83176c0e585f720d23902756d119233e2cca720ccc30bca355e8c88cb0912f355c1dd85bd112e274446e89c90f76595473283e1196e47cc408881709d636f42789133101a27ec4f98e431b5a282a44bcd57112e24b47568b7e8ef71cec3bd4897877616f41f0889712721eec65b85e31bf615d442f91ef2266372472091d6912f0f842de82f71cca4624089880f102e22ec3f9880d1bf6225c65b8c6f0f7653742fb8b211806036c9b086c7058d3ab62de87bb196e3ab46fd4d57940630ac5898cb729e6185c3638bb11aae203c3f98b1318de4a5c5af54f3880e536e3b287aa9627178c1ef83bb0b7a0de458953578baa37f272ac57f1ca9225e31a85e50eea34848c886cb0d92225a707c3e31c1d1e562fa91990e72555c3ca47fba6ae4e4a13bc315077a204413b87fb066d4ace1fb8e9f2566561a7b4c5d51ed14ace1cb92b299e733cc7968ec8a4d70f34aeb42778eb2203c4088805226609da2ffc0710bfd214e9218852a2f749ac30f917a9f1b0e2cace423d847a3e3291cc3fd0e7643e60b99582a17310b48fc84b109c6545490150ada4720a127d5c4e323b210dc7d5508583fe3fe283bc7ff29b505261ca81489f2b0034004819a9e87048c9874f099e123d0c123822d21713d0e84b823b20ed3c2687c9085046242b23ffcf090ffe403a784c477090612147a14eeba0ba3c240d68fa6834f3e8c7ca81a71dd53d3e7a795ff08e23d1aa6dd65f1e99513e95182aea80b01640c94e33801638ca9e6c07300da00529e0c3bb06fe4f02109c21326d701c40e1535da8764d1481845c5a5a2166c2cc81f703ea0e740a4903082df17141e1880f102244b43e88e8f2a5e58ac0eb803f014a02640b7532b863205e48e3d5270371441603891f49e5b0c7c9e646ff8dfe398a6f6c4eb0265373e27d9150952b17dc834486b84e2201238dc71b2a11214e6bb940509cd1fa603b84fb02651e961848dce8f33513ca9b4795aa1253da0b7c14f02dd1c2e359870a8dc709648cf8d3d2a6d1a061fd936a8b9337b4a1d4355874a0c7479642bfa656103212ac30304c62a52129c3e510d508063b78340827f418c0e040a78302070204dc5c906a901a69ae91c6800f0bcc1dc85ed07ca1d6c20792d7101e204440a910524e244b445d87e90136029ca9781ed2816357409f803f00621b2c36482bd057e1e6400387a50fd64cb437188530f2a08041be825504a61a0403453d9a51e418c0de4a959d3e2a529e0c5c727b14d861fe95a2a47701ac00a51d3863254a2767cd371d9d1dee1fe91d326c248ec3bd47358e76100418182630e6a0da47348395063e4f02a48c20900294f763ca8006897f524425f93dca97b236417e89b69c6f1a9c71b93f8a8cb52f49fc544d83e20cb42984e379c6e22d23ebc7d713d127660018a0713b21ca4500498b86fa262a18bc2ff062d4fc62e6853ca78702f415453b587c20bcc18b4d8d878e363296bc3e50f9e1f44452944ca5ab0e5c0f052659d7e078a86ec72921b938561f08371062a385429948db85de0dc418a88daa4bf51949f752098606458a8ffce23142144561b89222a20b1724b15500fa20a445423f8f4e868f116c1a3900ea3fb098c1fc95809daf58a44558ed693cf263c4f3815b139946e6253866d0941429685280a301422622852c8c70152232a208c0a101b61042312c63f0d76189469f4ed1827e33fa6dfc1c907aa088a173c2e71b7d3aee1e8875f080617e49f49261298a4c3c7439413230257ac16c96051cd93ad69308fff03063afca114e538b7a56d22c5c73b1cda34ec33a831903960ff43af96988aab15d42f283eb0e5215542c58cf49c9f1c6ca9a4e4b8b7e3a7201dc03b1929390637881188aab353c0b385549c771d6c1f7966910161c8439288389c63250c04f8b2a94b309a400a42e782a253ca105c2ed0505) (ReplayFast.packedGroup 6 0x427c4a9438f871e280c01d84e9150d212694e8a728ff34c64265426d8b6209b23e3cc5f18ca4d5c63447c5a2661f441e38a090ed6025434e87c6871f026c1c7877b8f0a31621c7c38f0b891d2e6a789d4871f280c1c7809b198631643a58cc10bca1cb4658474b99821d2c1e488848e970f241fb8419060e58cc38b889310b240c23a1d44318a90e3e1c785c58076280a294c5e50b7e181442f87d1286a5334294438f81360e3a294c5e50b7e181442f913327a20f1c58c94b30ed10e3e6618a03071e14a42bd85751962176c1e981cb152a32da294c52925862d7a1c7ccc314060e3c294857b0aea15fc65b8cb10b17546463d45298bca50d44ba438f998631646608b5f079201e4442414187de1d6c12c83c30b7e071468893d12cd22c6442e885f10d21b2439486a5100a1f4471d814103ad0dbe278943083f710e421b87428137026c5fa40ef81de4e5c8d29030831b217c07ec57f0c09026e04d80fd031a0dbc1c785c5058a291c767868103f50e3e01d89c886df1fe4265418d813603f4226818d148e0b143fc86812a0a4b0c97e81fb97562eb4b47885d11762f0c6a78b8a831b03f404d818d089a291a0c6c09b01fa06341b7838f03f61d2c2c5438f8bf21dec3be8529071e162e6888bac8a5314a427d87c50b16271a3e2c5750f890dbe42481fb06de1d2e3a5885e90931c5c42483191c9e5412424ce0b071e0dbc4e18e390f8b15fc5ce41fb83f615d42bd8bb68a5314a44e589c70d86162e2b989c08a5315d42bf8bbd0d862e720fdc9c50ade271a0c6c09b0b1606343af85f703961ce430b81fb0a521d2e3e8911b1a46270a2c5d4430b160dbc1c7c86910320e3a2c5c9c317a23902294c811071f270c6898b8486df38b45da43599ad626e20e8c5e51515026e07e81d10efa026c162d30f24c203ac161d36b25a1026e04d84cb0a5200ec43f89950076086626583e1142224844fd409b81360dbc10c911f150d08662c5821905860f844ee8a1106ee178c1798d0b228a41cc3b886f1141615cc70589f285870bcc4278817101a38e465b42199406185c36381cb0ebe17e439c81fb05e6162c1f092af109e054c4078c330fe6200410c82c50586036c1c7887102c20d621b7d11f1512162c1b78a19077216fc1f08c3d19aa0de461d436f8b1617e43af81cb0e72185c0fd8a0507c230f46d98cce81370dbc26585290076026c4ca45299d6a3aea1b7c44d06de1d2c1f086a30f8a53644278811102e44cc40685290a8641a42f18a928a5316f44c88fd70c0e13ac6d68529109226623e2cd6515111d2e1b7906b150d1a8e1778a3e86df1d2c35189910f8a0dba4c8c5e3196d1f1638b83b90b7e0f8420387c50fae388420791f10d3a204427596430fa258b48ec47c58f8a14a444bc4fb0d851f161f086fd85e63cda294c5750afe32221b7c3b90b7e0f84203836f0fae2a7495791ef0a52282a1b7c3e10e5a1bf41b78f368dfb15d437e46a387c21eec35187171c161f142f18cb88f8b0f841dc840f102e20342df8a0523de38e42bf8c8a8d470ee420788110fa2532c79b85e316de1a8c50947bb85de2dd23a5c5f90ebe072c3dd87390c2e07ec6588a0307c2054c83e92af06f20bbc599436f85de2d9a0fdd1cf253a008c960928a831b100ca6e87c50e9606341b741d181fa541466181d103f64efc5434799950a15bc54141fb83f64b0c17983b90b7e034c355cd3706ad07ee9df81fb2586225a0fdc3b9258651d401d84cb13ba202450841d183a212ec0fd8a8b03f61fe497e879916ee3a5c8cf8ca1194a1aac40b47998e220f4c0298b630d3a0bbc12c919f10221fbc3cc4283876e0bbc14149239856353c54941fb87a64cac25d892314761fe40fd49238ff24bf45af85e5077216fc1f082ef23de32c43f6c56f196d07ee1db899083a3074449181fb28322a2a0fdc3e116c6281c177919f2252205c4068e3922aa32ea0e8c1d10e22291401d84cb133607eca2a917f0d3a02544dd9417142230ac81087ec948b506454341d181361c44522409b83a20f84203803b2d021f5c04d89fa948b17941f08b5f14060bbc9578f3702a615fc6588e0b18f52646542880914bd249e1bb8c3e924700ec50d49218bc60bcc1dc85bf0136388426391f091cb099494648af8a2e4a9a44bc03b132922162df8cb7140637ec2aa885f26da30aa43fc03b140921262de856f0ae6265c6d689908b8b450ca1180bb015e17123fcd35d02f601c40dd47d5acda3cdc8f783b711c91cc61db8a3a8daf17945b14629a9f248c2288c7291a9e2124676415fa4c205c49878d690bf21d7c0e585dd202222bc04885b50a3e189c31487310dad03f60af851118de1fe443f892129724b0ca3a877d2cda249c07e892312621f543e1487f82be14443fc8935297251d43be887f077223c243fcc6f12922614404cd4f118a20649da47f98a2231bc0af87f916fa52e496194750efa387c522966117161f0c5e147f997ea0f8463794b9258651d43be87f9153229f44168c2b0b761f0a3fcc7f91a3a32a23fcc3b91a3a1464a788c1e8a231444496851102be24d425d88f10e220f4c1f08407124a246c12c877d077207144c294f50eb6203c6fc88048f871ca4678451182be144425d8a49162216fc70483e50efa2f0a288c51102bd1aae4068e428a23144425d8a868a2316fc88e8b5e80bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10742f18cef19fa341c2dc912d0fc6203c461820505d60cfc20594f5165d0cfe7818c62840b10740b381650076026c2a2819507a63f2c4f8892482cf177c388963f0d3a0f4c20e8bb101363b44683816706320cfc0fe8ad10dc62a920b3c09b17623b44102803b02ce27c418642058bc6081237ecabf0aaa2b520b3cbb101363b442f18167040b08142b789a682cf026c2a2819517623b442ba8fdf02ce30aa35bd0ab02da30aa102c9a31342269c1f08204883b006465b4289a7f20f143538288823f50cc6b5401997624a2c37e811f097200642dd83c90d6e1e1420e8079060e347c893839d2b9a2a1c18385e7079233046588edd1a62481a20ec785097200646919165150e4bf47c18b671a6e10745a54f8384b220fc6b583c319b21f3c3e8932d25da30f2691c4b90f0a16ec94e46b78f021bf208fc6fd1f064a2c5d8811f0f0a32545e89165151e179c1e48cb1150e330469886050d6e348c42f4d318af234dc63d46b787da179c3028b5f10be1f4442e912d2cb60254698411fa5162ec495292bd023e29fc35b8a7a823f01e44b385e7262e1e8c3ee882d0fa2047a95ec09b17624a2c95292bd17a201e45438cb107da179c83481ed0fba020c3e88977287e2dd295ec7850df94a9603c914309d212ec2db929d8d8217ec8e885070f464eca7c1c6fd25164a747c151f783d647dc0b092a518794a765d884cb27fe1e0494c92bd0996521450183ed0bce15fc97f81eb23ee4a740b092a518294bfe2bf87dd0b7a402428985d51b1a212295ec5bd0bce181442e885f257a30acb3f8a02a57b0f241f983192726356c54552998f0a33027c1c6fd1762026c3c284cb0bf603fc95e9299253a41e428492ff1f060384b3652ff8f4625d295ed4ef25335754a4295f312e94a5e038923aa517026c57652738bca241c55294351455489668392239a6e32128f9c3b90bce0f848cf888b102241cc89687d11bf2182a144c8ad116a20143f88313257a0a224fcc03b13f11f561f685e70c0a1f5442e88a51e75347e68f8c6ea2530f3c76e885e81070f1c04142ed84b20bb4a014da7914a369a88cc5bd0b7e28b2835c5bf0b7228a237ec6fd196d284601d8a109a0338bc30546fd81362ec437e8d0118b241ac88c8aec8287050c402511989960f848949118a0d72bb426591652231340662c8aed099634048358c6f07c244a68948a86a0d72bb468084cb07c22a1c835912985e63e4e1dc8d99081e0d5c6e4c80f1a5b01dc8968d2d037d340626585fb22ca52e46e4830d0a0e474407f90691f251076b0f841c8dfb026c5d88c5915da340437e8bd122520bcc8c7c3e1081e213c8a8c3b9152d44a62f38a87196241cc66046fda3460f4c38880530d661ab4315927b0dfa2f443ab8cb10d0a427e2bc8c7a9a03026c5d88c5915da427ca7795d522324594a77948519820eec2f383e11a0242ac73c886902c220646618a031a2a523461551198bce0f8403c8dc920d207b4896880f233e213c5ba509fa9de0f448d18bb10e224b0c02986b30d5a49ec84f9129196216e41799118a253285c88ed5a50ead446692083b716bd41ae6e4830d20d5427e1e8871100a61acc356927b234618ac8c787570cda15a2835c0ff1efe41a66408974a0c702541414af58b7a16e457a441d883a15e481b5021818a0aa2808c5bf2b9d1bf654383ed0bce1bf2680cd011fae333a768cad105de2a92767d07920313aee1db8e808c2701dc30946038af213c43014eb58f0a2eca757c377244539fe2b795fc84bf0eec1e785bd04be3f5a73ec31907a2508c83191c69c9f0eec2de856f05f24902720c5e70b7a2c64302885d10be4cb43e88279141138ee2de85e706420fc40e387590ade143c58c8cf528d61b8435286a10e421c9406e93e082b316fc1f185e710ba217c89687d10c1607b488d962b02b2053c00d46318e2e49cc18e94ef288e51ec99d80350efa54b499186312682595a70fd1430b3e07241e483f30632391c9db862c9bf3354c0f64d89879e0eec2f385bd0c0a4904912885e9aa700fc76881d69a630f240f581ed02c2036c0dc91c700d601c41d2928d230134762f3912d1a62182c0f68f331ab205a468e41a9835e06a4b3c4d23860e3b7268ec021003534669b6885e9a170c641004cbb82da1f6a645c5bd1cf9026e04d8bb098772c845f593f91801301e1ea94fb03b91bb63768324977b50d458e409b81362fd25d0d65d227a28c25ced4af25fd093e1278fea96fb41d498a8e6c9623217c7214a458f023162509ca6d18d23194b4e8c5e938728246c280952901026e4e1878101352756a1a8a8693973c949008e7f2bb51e7e4c188f11aa625ea340c99b286a26ea1c7ca83286a2d6a063d3411df1026e04d838f018e316466183ef0bca272c0b083f7224e0c1c6b992fd0d021dcc65b88c10f3e33b465849cb87ee449c97f812303711a06340916b139335cc65b49c78ade314a294c729181d031e04d838f018e270c2948cc2910f5a3c4b7452992ea35cc65b87851982221c2948c950ade270465849c58ade50d24e1c09b18b12486b328c468a530fbc2df8cf527a21c8439286c90a51031e49080c7150d27061fb871719d2070c7058859298a01f2063d14309d2508c06389b98b32475ca70492194ce450c2cc83d1018e4a641ce952490df217442f88bb2266353c4378c06910b) (ReplayFast.packedGroup 6 0x1c5c3e2419187f20c649c9418d940603dc3c083c906b206340c882190b7a1c6c54c8cd70aea38e4b3f885f26da30fa38dc5bd1d3a32da10cccd5152e392c66c4191960a28ac57c8e391a3208620c6c0f70f020d6438d85e70322336454c85bd0e5a334438b85d52a1237f40c68c8e832303dc1ac87810e36179c1f889410b7a1e7c396932503222d9c59985d51bfa1f748f6479f8f3e15fc42485428f3f59fc8558e93185506462de80f70f021c6c2f391a3264a064438b85d52a1237f43ee885f23da18142bf8c168323179c39685bd07e20f2407b832702ce30cc0b191ed2cfe517c92787dd142e06a4363871f0fa2356c7e69303283e1e7c18d8899032125062f38a9716ea47dc3ee87d11ca22f44667471ba2322c145158b070bca1cb457987170baa54246fe818d15b10d6607b8359099600ec3be837b142230ac4d48fe914350d6650184e906f61e143be83590e3620c44a08c0d14b6392c6094941928229ac7f48a70928347b4896885d1c72315243bca911fd2298238dc35906f61e144188a6d181e21dc2df871b2cfe15fc62348318bce06841f18c2b106228fa43bd5f7181e42cc62f435986f61df407b835904322be21acc77d01ee50b41bd87850efa03dc5688a2b158604241bc8be70afe21dc38d8ad883ab132c4fc8359133103b62df943303a902ce13480ed096602cc049492389f647e2078c0f106a9226618280f1113122ae2f193da8e17187c310870a8da7182436948a18bf614244504899a7420b8c10f826a912716fc2dd89928f77552442f4207ac523b5c455820711311c562f28d788e13175c0e58a9489cf46dc17440f781ee171219dc46f221d07e63849088832f1cbc99940f7864e059c2fd80f7032e0dec3c485f9261e34ec16e9360832f0c641ff81cb07921cbc9998d6c81ef0c9c0b380f704020c9c0b3875f1b5649842fc81f9032e4c3c3c083ff12460c444e58d0327961b3c4a08ef91ac64d04ad291a32825065e1ff81cb00f2065a100c7150e121d3c4d040f7864e059c2fd80f71ac221d43dd8e6f282616649fe87890e2258fca03834281ef0c9c0b385fb040203dc96183010f1103de07b875504a24e241a14251822a280a07bc32702ce0ffc10080f72a8209440f99003059e00b411242518622577402588932bb60b3c11240f7864e059c1ff820101ee09440f940f784022d2c193816707fe0c443c283c901ee0cec1a083a50636504c9a691e522fa0ba219dc32702ce0ffc3c283c903965454397833b248903de100831107920c9c0b38b4b28263a1c5be89db01ee139a5bec5fb0a1241e4b1044e7864e059c1ff91370b4a1664743941316fa10bc27384e9019d2df6a09821124892d2e19381670622224c128c2cf29590806193816707fe17ec90d878907a6176cb1f82010d5a1acc1d2831d0c560944337866905c109462fd832702ce486c3c4871107fe176cb1f83d304021acc1aa80f7063647944a083a50d5a0c7431591ad04a12506aed834284a317ec193816724361e2438894ff04a2142483c82af1d8240a44a0894e84a317ec193816724361e242ed91ab2c7d041e75e81071faa094477746718e220f4c1008757074a0c74338874d0cf20ba257ac685273219bc1744ad5935e353c4df474b8e9627b2553c56f1415296652c94fc948313ac8fc90788faf4ac43eb82e291ab36f4ab288d493e7390c6888a8293b74604a8849a7874a0c7473482e0934704e426c813085270ffc0e5872f0525228683c904e83f7144c0e585d5114212c40fd49a19cd239b2491c2dd28ee3b323ebc2df22ea45cc339826a8f7703cc1ff81cb0606098c1e78e89018a3acc70047458606098c1e78e128d4701645be462384d24a32205c6230c3e1d320b3c1671405097e2de85bf1339059e20e816717621e1412f8cef0b7a16e49ca83ed19de33f43f188c30b7216fc2de87850f02102c2a28d0712462a6a205ccd31fd230d212fc1670136107412f9281063200ec3c283c915ea37ec582885f1ab6102c88f8a2a881737ec42f9133154a0cfe93c965c84bf059c04d841d0f0208665618555160d08161f082ef233e345c9c64167883a178c5d8809b02ce0cfc10289e507c2102c4d4899b14325a6c12f88dd0ade15cc50589f3112e0862205c9e51a0e26a450c8a0b0ade0bcc6454205881608143518cef03421bf62de8a888d4744646fd88691032463c5158b0505d644a2205c2052d061d1219fca0302ce4b0c01d4205a23e00ea0b3c41d0bc62ec404d8167067e08143eb89e907c25364207880f1022205c89687d1101a390c4d48e4903d603940b5899b19fe2862102c33f040a16f42df91192d0629043dd83ed2c325932102ccef04090cfe19f840b0fae0cfc1f689e90d46341c50546a38bc616e42b791ef19163ab2205cd0707da33f4896885d101e33bc72185bd2c36467c5b4433f935208146838af4840b3b446fd886910322a9c5684167883a2ec404d877d02ce081419f837b0fae0fb44cd89e50772103c407912d1c46277219fc3ed0e220f4c01d857502ca33f402990ab0fc616fc4618d0b0bc615144918a7114ca1a8c20542058e220f4c76889a9007608146858052840b178c2ba86fd07c23cdc51785551441059e1bd8bb102ce0fb43be841d040a2684683833e934316e42b786b6867f276c7f48a0e840b2ec40b383ed0efa)) (q (ReplayFast.packedGroup 6 0x44b41588273071a4904175827119b256fc9968c3c871b006c63642738bce181442e912d032209cc305816119aa345413cce23187909ce9fe8c5a8323468c39c91990da21b3c734900d2a3a1d5a0a1c169151e179c302885f2266217489681c7013a0c9c083819d0eb20f14b2e876b032223c454693fd0de629b41f19241284e1dc43058e4f04e600fc0a14191878a179c302885f0fa244cc3b58db52482596c13c965d0de221740c893fd18b106463ac81c712ae0f246b68d5b2a0225220b4c18d02d2289c0b4818d15de05a40c68af3031a02740b481910ade240c57c810727fa0634412942d20e62b340848ac729e90646574856f0af22bac3e28ad682d306440b4809d0bf623b49fe878883231a840b4ca8f0a4633040b4883718a60f8c4458cd1071a064461948378bce41cc62c83e31d29148e04e93fd12e905a60b48cb30ade15e463e87c5197105a63c085e7020e05a41f1888b225a182c0b08d1504c2148c66387499c4630ca291c56f20e63b4c61c42618e7246643e285690da24a8c0e0416998a615bc2bc8c430f8a315204ec837147620dc3df85e7151e148c302885f10ba5a6c3a4809d196e05a418c826107f24e4c5a1426186320f241fa936d27262de20b4c5e70c0a21748968e231665037e31a84ae813b1d243df88370bce2a3c291860510ba041c1588545104a1eac1e4809d166a44945bc409d8bce181442f91330fa21d6489e8d85078e28246ad8635013a025c18980df166e2cbc1f88cf527a21bcc44e40df8bce181442e81c707d242aca35880502d2037c13047498f7e20dcb4d8748906f148c3df85e713a9148e2918b5e8e931e0459c46a18f321f149ad4523950e1efc41b87810f7e2a3c66085e72862507c3e78749253e18d43508759117644b427785e7038e330c6588d5d1d1e502c37985230cbe03749f08834906f5a6c62c48318212103a412c7412b191f168d187390f8a46623e3d3e128891f169818e688f7f0634576401baa5e006c747474d9a22390c51e4745aaee4ca2273c16d1add031e0cd84e700ae031a39bc5e728590e1e0e783868ce3508c27480132a62066a273d245295a015c0cd8227001a4d2a0c6c107031a35840bb88750b323a7c6d583ff287203cc39b87112c7e54d41d2867115ea089c2734737831a36ac3a242939ac205dc0b888750b4a3a7c07983ff00e24b444128a58831b06341ff810705264a44100834329ae1d349c487570e6e1ddca4e831105c11e7e18894fc8e9b070c083429387fe041c14984e92846450c2cc91d7226d0a4e1498745831a1eaa1aad13704d248ba149c10707a60d5418c8179246a08741494355831a041c388879f06aa474465b92fd0e8a15bca5f47458bc629ec303885f0fa21d143a64355831a0f4c38880530e16041c1ff953906220c6c1aa91e5068600b40e1474d9b6e25a23a2c5e314f6181c42e885f10d222ec3e888190e8a353caca874c8f3f17dc0bd9345173655541a1474d9ff631423a2cc1b14c251b46054209a9a625420c6c3ff020e449c66f8781020e06348a184e91372508a0c6c10727fa35cc1ff8cb70bc60f240e585fb0f0a063475987450746474428380d50d82181c7b0905310be3f8c899874d04121e7c5198a5c8f3f0284718474da0e232a23a2c3ff0792072c08393fd1ae60634759878513822a3c661820914be041c9fe89c10f0a35cc65b8c3d0e8a217c7218c248e8b44cc3e88107031a0f249fe85fb1b0a356c504913d0d3a0c6c04a86f10686362c27185090386352407a928c841332dc39483eb19e2000c27590790ea61d3433c8e7b1b1608920c6c3c9074a549c0e14107940603de0c6832702ce00ec3cf80f118de15d43af80f71bca452a07bc32702ce063401d879f01e2447c07b40f18ebe100498383cf060603140789663044503de07b832702ce063497d87c518de01e42ba8195020e0bac3a28575223237ec43088690f9620647038abf0f7e23fa083c0f7031a01e40ca8c6f0aea0c9c0b392fb0f8a1e7c01d83cf020e0254104874582ca3f4a104d1191bf6217c3e887452c5628b45898a20820f10041e782632cc60aac32582a504463accb1a8355134e082444a821f266a041a3a2ca2322de2b4a078c3cf04c60c0c06280b30e8a0aac32580f100291f163be879f80760634961832702ce4bec3d544af838e181442e912d07e24f4467a8e8f2a5e1a2c32f87210aa220dc3708087095d1c6e32f9133227a1b7c8998759078e361489e88050c6a1a2c41c4359945e242ca0f8aa8831b03dc1ac818d00761c6c9dc887f13f626a44f489bb259620fc72788ad1336282c89694470e5b388c615471b86b2063401d80f7064e059c1e489fb135226ec50c85e7281223544254219896256920c6c4e906b203dc1938167031a086412f89a91376266c50c89e9078a0f8c445912d0c16058438d8a1b1a2a27748ff81610bce1ce488b8003141641cc1a9945c8e370f8c445838d0322277210cc18d06b21c6c10c879f0b7a1cb45498a6d07c63642396c79f0b7a06845098c650e2e38e43e2885e843303dc38d88ab06b244645828a2b15f21cb471c8af30432217a38dc18d06b20c9c0b3871b0bce1e7c3e38a3f14da0f14418874126a205841c18d6e8f8f16f42f3854503421cb462f87c70e2e542442f80fd188d1e7e54b81a118d11c6e07b8aec8433) (q (ReplayFast.packedGroup 6 0x14c5d883ed083a178c083819d06ca164c1a482f1014a15cc2b783c915120f1453382ef2d4208145bd8e21153a13ac5488a771b422a021e4c32700a610742b78bb1018e041c0ce8b4107920e3497e8c5287930c9c029841d0ae6031c5d883ed020e178c1e4919f101e44b445d81eb02c2153c0df8d2100ee32421e4c0c718b502962f1860510be21a48998819233e02945378a7117fe1d641e2814f96321a9425740a58bc618144348819233e217c89987d107da42ac0b5946b01ca038c12c8b411f16148c05283c918da1d6489e86f3029d0f261f690ab02d651ac071875b07a659a2178c36503f2031c1938053176210741e492fd0ade0fb42f185b325560e94178912d2b7629a22d9c97d12fe08144aa43c9abe61f544ac88eb0282256a1c6d19f22ae0e321b2c1f9018e0c9c029841d0b260d942b9856f07920c9c18c95cd00a62ec420e85b3151a041c1e483192b9a16dc9928d37190d16de0638cce8b6725ec1d28a8c86cb0fcc18c83c9064e2ec41f68107083a178caf990ab0c0a058442e885f1cbe0d949c985b311ea4db44c345b3a26a186a2c9c32700a610742c9856f0ae607e45d892fd020e21dc1d28c831a6e25ea2c9c32700a610745d8837b87da1ada0fcc0c7064e014c5d883ed083a178c2a281f906f634540b090ab03d644b440787810b265364850437b83f2031c1bd87aa8b274bf40b4437b8632031c1938053083a15141e495cd06f61d34721816f16d24c9451e437b87e60f2418c885d10be4e4c5bc936d148507e61938053176210741bd92fd03f10dee1f690ab02da2cca063c4bb018e16fc2dc877d06f61854808437b864e014c20e92fd10ed031e3be837b0b260c9c029841d17621e142d9856f25fa031c8cf880f225a1d22063c0c7181516ce1f685e3215618140b688691032467ca684593864e014c20e85930ade16cc30a8b668b671df42c9832700a6107497e831d8a8a0c740b74593864e014c20e8bb107da42ac0b6837b1665148eb20888f2cb50a0e8cf8d3d05050fa62d9826c87a71c840a743a5a4224aaa1c6c5bd07c6179c4458ddf225a37e213cccb70bce0d4c1c686070b7a31645b08341101e44b413c438d996e2174896872c86a74744705907886834ca44c142e9807218b2029d2fd00a506e642e885f117644cc0c693f915822b846a78ae6831b2b145848d4f15f5014e0c6805315d9065ea068ae2810732dc04180c7182505660638c11181624fc60983c51c75031e1f48fe902da49b463140839fd221bc7218c0a80a7041c02984bb018e05640cb8083228635942db82e9185632dc71181b90fba15bc912913327f23272174d1430b6e0f8c5b68c2b1cfe2d9a041c053032e056406384bb196e020caea81b90ade30ac3a2897a8107014c25d80c7032e056465b8083037207e62b78b6683730f8c35b419787a2072418c83f9032e4f8a0c8cfe9185505660638407020e014c25d916502b206e4af8819083734d141e8942b0bba54440f18311068106461db85e723a2181cb50885f05fa44cc2c9896a82b3031c203810700a612ec0c8916510ca4d142f383d101060c445bb806910ba181c1a991d0818f041c0c6805307a20564a1191651cfa02bc05d95250636460403580c70371056602993bd05d21e040c88cb703f2271c0ac41f988021d7c1e881c90632343c9f194ed03f10ba60838053031a0ba465b838d06220e9442e912d1c4631acadf8c2a874b390c62f438dad5613a4a98801323a6066c0de42e985d231621a9d42b0bba54440f18341873a0e9405b80c9299e53540df42e9820e014c43283d10bf6450cb5584e907ea06f42cd859926fe070c04783a524aa00ac174917323a2141c108969082b3179c302885d225a388c604409d8192078a041c5bd0b722da2029c053013a020c3be805302b228ea18ec56f1fd22cba0b7cb6b0ade2dc20b4cb3b0ade2cf20acc08306f6014c3c28b3916ee2cb41588273101e0ddc90241439eaa2d0a029c18d028628ac0c6814320d6020c3be837b02de014c0b4815904c32bcc2b78af882b304240ac8ae3158e579a0acc15915b105a62bc8af280a706341bd877d02d22b8c02996530c0a217445d8af9160e353c56141699ad61f44583885f1c59014e8d1818d06f61df4084871107a61c2c02986ad0c5649ec3ab86690cde535c1a0839d05c20bac0b4416f8286020c0c68785159905a6a168f3682872a1c0b4814301060ac41bd816f18660c74668416f820e0ac40ce82610ade330c18e83e3076e05bc17c840e863b1d6c2df83e3076e071c13987cf101e596ca2e840f04e254e4189880b072223143f18d5d06a6182a139c5bf2d360f8c68e42618e2216fc1db85e707a61814920942710ba217c17580db0fa235aca9c834329ae0e7418e82e505be564c75c8053195105a63bd808282b3468c38883d30e16014c356927b2239050e3be80838286020c04ec18d1541020e041950504e5020e0a18a3b02d2050c04e8a8f05620c9c083819d04e605645ad81070bce020c2b7860b02c209845b641d7878e1f44899949b03ad05661f183c70bce1814a1390ab10be1f440ac8d5284e7050c04e891b27fa2ce20b4cb610287050c3df414f8bce181442e81c7215651ac402803f27b9050e0a18a97028605a4547809d1306333c2f3860510be1f44b20814f27fa596c05283c310ba) (ReplayFast.packedGroup 6 0x5be5418127818e36ac04d8d69024e5544ac787d110be390c18d8dab013655443e88811252235a442f8e4302de3152093c0c7024e1e1498780db1b56026c94881b9148d049e0638d69150a031c987926102e2058420192911b561d7c0e580531c8621744238ced0e3e39b416c929b064a0ec43be83da818f049c06381db87f607e2063c1db024e031c18e8d73195a031c09381db196a0c740f88c93184a16fc1f587291a9e1e1467888bf0dd232ca0f8c0c7024e076c18e81f103b50c7618e82f1a8720e740bd943b281e0bc218ec09b18a6071418e8ccb18622d9446d8bb6863b32d461282799a9e44841a241db818e2a0a093c2930385031e2dc80c701362a1caa883bf2b1e1f3c3e888bb1022217c721827903b6049c6b9831b8f0a33520edce4301360c6c0ed4279818e2a1c0f8809b2aa21f4440887cf117609e462c831b82f650eca21809b068a2e3c2f293ef0e3e1d1c178c1c105db01c48184279813655443e8885f1c8620441df8c5903b72efc2b5416f868a2e248cf8b30818f16e4633829301e61c5454380c702de076c182827902725544275942e818f2a1c6b0817102ee319c38a8e9f01e60a4c2dc8053018e049c17882ed04c255443e88811068a309a176ce4305da217c1f283df10c50bc62dc8a3505da32945f48c1d02b64f4a176c3b90b7215bc72191ef10be0bac3e8962d0261031e38a85b900a63b243f48133026213ac1758607018e217cb2287d107ca0f7caa88bce85131e0462942879176353c612428385de094e1b8825284f335cc130c05317e5076e2b7850f03b6056c298929883b715bc6b9871500a6026c1498d6101e63a7c1828161027213ac0ed85111791076e0298b2517de216c3c28c04824f049c62e82610e86014c0ed8c4b16722e0c3ad8c0909162e42130cc6718a9076e04d8c6717ad049e635805317a6056c3ad850f0ade178c0e2826118962ce409381da84c3180442f8c4b16721f440ed420580a624d20f8c78503e232c20fcc17903824944038831f204507c60b7809b1ae61fb465b815b0a1e14c466041b994762a246d488ad0fe6297c1f382ec82df0a4c6b080f3060a05dc0b88ec9026105a62b78b1482b30bbcae8414386e214ca0a0d29b0d31031e38a80c70282217430091eb1889050645d80ba818f014c5ee8c1318922d0c18a815b077a07fc1b9833523d502ee7818c54814b0f143b2819715c622d43539391050d020e0b6851080a702942dc85bf01060c9c029809b176202eca7284e9223102ee3c280bb145645fc7538631012a07f41418ace8177287c3188aa2814b020c1938053083a026c063856f15e60c9c029841d018e15cc0a080bb1762029412c80830bc6026c38b947b2c8607f4768814307c20edc8cf91f10dc60a0c40884eb0d3a025489991d9032d050e5698ac903e2382c5654141864e014c20e80c701760294041854501362ec4768826128f654b40fe869d0dc62b42063c327017602940418053083a178c04d8bb10c0a21a440c919f15a102ee0528083064e014c20e85e30a8a026c5d8810701761e143c092fd0282181406384e91cfa06e20a0c54504c1031e5828a2b02822c1a05dc78125fa0c9c029841d017615bc041809b15e502ee3c28083064e014c20e85e30136181442f9133017613a40cb40bb864e014c20e85e30c0a217c3e88083013649cc1ac40a581060c9c029809b1549020e05293bd064e041c05283d1018e014c5d883ed038e10742a280bb04b2020c2b9856f0286341ca118d65244a070c04a8759051201dc6384143810602ec0fc8327014a031c029841d0a8a05a4193841d0ade2ec42f189c7076e3a044bd4083810602ec0fc8364810702ec0fc8327020e02941e880c700a610742f185451762050c2b992fd02b2508c6b28e7d244a070c04a80831c6e01dc1028c7482b315bc2f185450b664aac3ee912d2266203c8cf8c61067e05620a1c0bb03f20c9c08380a507a2031c0298bb107da10742f185452be642ac302816d10be21a48998819233e050c6838d651cfa020a0a1c959127e49e48c140bb83f20294193810700a6107405d85730ade050c68381c300ee2d1a0a1c32700a610742b780a5018e15145d8814302d31c5ca238278828705a45b481ab123102ee05d832700a62ec41f6841d215605840b68d15165902ee052832700a6107408380bb0286341c73e831c82870c9c029841d017615bc0fc80a50a8a2ec4178816f288e050c0d5891f1fd224420b7c16f02d21e8448c42f1864e014c20e80bb0ade15cc05280c717622da448e8b79169a511c97a8fe92cca2caa05dc1f9064e041c05283d1018e014c5d883ed083a178caf990ab0c0a058442e82f12846471c05780bb03860c6c91d42f1923e244c6d3891c83f30c9c08380a500a62ec420e85450136363c8e9837b0ae615bc0de86711a6e320a052c0c7014a4bf454740a5864e014c20e81f905e202942b783a5071a4bf4546438d864e014c20e856f018e2ec408385e30a8a2d0497e819d07920e3462f43c987da3184642919f00ee203c8969483037d0e961938053083a02942b782f103f2031c2f18bb1074a4bf453488ef29b23a021d2c327020e06741d292fd12aa47cc4be40a585e202940fc8365864e014c5d883ed083a178c855860502c205b44348d151032467c60442f18f0202960fc80c7064e)))) (q (q (ReplayFast.packedGroup 6 0xfac6b0816106e60d6a0accd4f117e1f440638053013607c458e8a511ad62faa077c3052565031e05180c7196e052427d80ee818f031c051805302b230aa063c0a31aca031c04d8cc302be2a1c0e28d4f117e37845af41f38ae631ea0afc0a3018e2ec20acc5d5227650f47ff81790b4a03ac6798f2d10a6005403895a681df50e4a1d839d01dd052628985c882870ed4129411b8e1e01dc6e7842d09f646e43598538818f21d46b080b30b4605dc0b88f688147031c0518d69029212ec08d8143252232dc2f1878123a2333c0ac884b16cd05664b48b511836313417e8d928293056406380a309764a440a181f1013649840b884030bf2531475f96ab029232cc6298c2b06e221ec5b34159818e028c08d81431925052606381f11756050e0a480c70146046c9488d6909761e040a18cb702b215bc2f185b900a6057c4428b2305ee23248f7415f8ade178c5d18b0f1d4a2eca0acc0c70146050c3c09291029212ec04d8953125225dc48b81591289050e05180c70f02052404d92911ad212ec0a18bad18aa32e45ae8159184d050e06380a324c205c4987903100e2100c2fc94c51d7e1e040a4809b252212ec2f1856f02be050c27583090275050e2dc8601034a21a45b08c2d18b620640a1415f9762052606380a31ad236ac65b856f0bc616e408d84bb23a2180442f91330292069466041498146031c08d84bb00a630ea08dcd65000a057a051ccb1050e031c05181490512046c0f98cb7018e50e41c981e10b36510c6b98b8301361794924871f0ee622fc46188c52266203440c8da900a625dc62d8b2310ce14645d141f38ade026c0fc81f309de381464b41f38ade026c2f285b90c02069442e88bb1a9e30b489d817907f650f42cc862903c2462c1ca81f31a4a0da2144c14901460a1c08d80c718ce32dc2b785e50b7207e418e828923a218040d2885d1176353c6164289a27605e414485992b8e077a18ec5e500a619f4300885f226630ea0fcc20512ee36a445688bb1a9e56dc4a24149818e0a1c0a441f38bca548a0a4c0052b72177497881e1016e0e4c96881f328d248ca08dc4bb018d0016adc800502e249a4968400587fe400c0fb80050b460522051c287018e0c7c051811b1ae6319c628895b16862e6425d941118d9046e18f8287018e32dc2b785e31a6612ec0fc81a51989028e18f8287018e014c558831d196e50eca1c8c672886036c25d83dd01360cfcb1e840f1022205489987bd1a66046c6d48b79014632aa19fc407067e261a18ec31f050e0c74063433f92623cecae8894c863b15bc2f18d3303f2069425d831d130e2de4655943d05fa028c3e0431f850e031c2ee831f287650e463395a90726078cae580c8863f177418f930118b90c7e65b850f0ade1c54adc85dd0b72014c2038ab109760c7489d82890b4a026c5da83e1063e3cec48f89871abe09646d486fb034a14c419688b5215a13ac3f8869d20c6139218fc053156258f48f7431d8b720c7c18e8da911721494617431d80a62ac45bc8987063a310218fc053156224f45928bcf063b0bf4b084289a27605e4a334287818e1e4c18f8b5b195a031c18f828903e2026c6b283bd063a32d419f828711590cfe19f93f9199d0cfeaf89041193d0c7618e831f0f0a314a18fcb5f018e1e4c18f8cb6866b1e1462a431f863a031c14481f10136359418f8259066a30241e683f70f0a10641758c1924c630b219ac56f0b72330c3949668863f031c14481f1170a0c7406381f117222ed428881610f1d0c76063831d16b60a240f8809b1aca1e4c18f8c31176e326c1b884bb10f6332218fc28903e2026c6b2831f0976309417783b506e2094c669887b19410c7e1da8bbb170e0be4129431d818e1e4c18e8b5d03e22c3c1448b2d03e2026c1da880916c50c76063828903e2026c3c9831d063e12ec61382ef2ba232e218fc1f10f262eb218ec28903e2026c6b2856f0a1e0c74177825909760c7c60c8c2d289a21ea18fc2ef076a094cae88cc4863b07c45d8428983e244ec7ff83fb0b3249441ca831f24c907c643a8d610b3205dc0b8912e818f07c418e8289063a07c4063929112f62a345b385bf1c120f7c619431d863a07c498780531ae6100c3be87390c2e0f6c92482d9252216ba18ec1f1018e0c7419f8cb70bc6390c42f87d12aa21e0419a433f83e21e04533831d863a32dc2f1856f1c86217c3e8833f2aa250d41a6c05316410cfe65b8e4310d2206419f8345236207c219fccb71c8621a440c831d03e2014c5188ea307be4a44527431d818e25c4721885f22661f440f88053063a554449c431d91ce36a43be88f283e332c40638a87063a07c4aa887d110be390c65b8d7318b107c60f8833f00a635cc5e9433f80a624d45f985e500a615bc5de433580a632dc49989c5162d07c60f88d7318b907c602981f10fa2217c7218cb6863b2a1c2dc80c7063a0cd40ad837d1ab10cd6029820525722c7218ec05303e207e43e888111d622d8a18dc3e50eb60ee40e2885d10be21a445d87d1103234840ec8e6329ea0d3443541f980a62fe20f8d551127a350c59241b987c20f94526416f90323ac2093ca711a9e296a063c0c7024e05bc203828882df031c0938d69195a05bc09380c718a636ac04d92611ad21a8c0b0929117560f842f181c518662d9c1b882ef1c2a2f9c409854b1bb9) (q (ReplayFast.packedGroup 6 0x4c8c1c68cb71962179c1f19329101e44b40f680dd01b6182c01f8161102e203445d83b71d020bf42dc86032d4231ec2758bb117ea330ca8f8d210e3e50a467d80a318564cb412e815c871b390c658437b86b625d21b4c3e5027905be0b788b8866f0dcc19b436589ae14ea1b0c3932af90d6e6b2809886b331b4631958f17b90d561f883ed17310d26ac78c5a867f16ec97a432582e63cb2130c2fd11e107e627781f8842b22fc3ee885f061618120a7c85f29c6181a04ccc590132027c5438aed2d3625d205fc75b0ae6053a04ccc5916be08541308287017e2a1c0298099064a0cfc2ea8bb1233e32dc408877d1bfa330219fc57318f6225c19ac77d19810c965d88e97192902665d88bf50132330a08dc1cf01dd02fe14380bf150e046c5af427b87720cd20f9c27b1951046e1f182f91f2502fe5af8a87050e098410a811b0efa02fc1928cb6817f02cc0af911503e6225c27d90b9187a02fc139c73b014507ce88a85730b7e02cc2f38c7d182e48a439d92390c0e028caf084eb2349046e08d81f304e6225ca8c8cd484e7046c0af82b1198609cc65b93ad185507ce104811b82be16fc1f18573023607cc27d90b9012a0df479941f38562323c64682f90de9046e08d81f2866b35bc2a786fe864b144c3ca431f8b7e16ec5124261850e0984141c5bf150d09862f3860504c2014c1418b20863b027c5504215842a316218dd12d11760c2e78a952e81330c2c1dc85bf07c6179c8cf82ef25ae203c95781d9225a22ec0ab814d0132182c0f687730a9e03943e4855c8617071c46d8273868a09cc40742f186fa361a149c37109cd085610a8a8702be0a4c5ad83b92aa21f4440882b986fa5172149c215150e057c65883e302b60be495742898efa2f02141c3e300a621a440c94f505f22c8210ac09f042a0a0c57495510fa22a844088eb0850f027c5764283813e28aa134c09f042909861f185e7076a0df409e421580a62ae20b8c0952945031eaa88c5e814757841fc90f90029027e04f8781013e100c2fc80c70146098498f80c702e2474410a8171018e0354130809f0bf6141c360830d124a43647b88fe3261e036c54391c108262d52130c0a3013e070cb3b802f0a7e094e3a795571cd905c604f87810146031c04f85f90806094c90c817084a74a3c002929282ef516c8d3417182e2027c1298053042a0f6c063926108061d7c0e58361250905c604f825320ea085402983db018e027c20185f90ebe028c2fd92610baa072c0bb817106c203bc39783b10b5609a496884390a7e1d44a8a95a109be00acaec4253842a031c04f80a300a617ec1298e6d07b6100c3af81cb22f64a6c130826d10e256a4948832484db05e4aa54261876209b499895a084a7027c73680a32aae2164b3b42158efa027a077c5d50b6a12cc7b440a1886e39a204fc0a11392028c0508cb70bee05ec92c91dd01de027c129821504c213bca86882d25722d3a130ca7f0e3e1d045558cf107d6302210ac0ef014602840638cb723ba094c53f80531f7a17dc0bd92590e3e027c2f2943907ba25dc3b988bf226641ec3b54209a2aa32da04fc0c701de028465b80a31a66477404f86d70412290a04fc0c701de028465b80a31a66477410a82531516027c64c82b91989094e0508cb722aa028a110c5d9248e14ec3899624842b031c4bc42098b7e014c48f8b59164a07e6444860683e315046bb868c8143028c2fd80a127ee363c3c440a181de031c8e885fb0a0e03542f1805303e20e8c3c286c1150e07e4a188f610c0e40a482980a110be2c2caad8b5683f3031c07791d10bf6141c0f887850d8203547f18d351eed07c607780c723a217ec28380d50bc62a1c0f894311f9e3d820f8ca870b7e03bc06391d10bf6141c2f181f1209e30ac303817910be3f443e8854f04122aac4bc40ef81de56dc61541f182be330c13c8c5882bf014c5fa40f3aae6469a077c349018e028c02985fb01de057c07981f10a5e0c2c1108755240107c6079809b018e03bc1fb92570bf6028c0af8e0b0baa014c2fd850920f208547f989f520ad03ce2fd80a3018e03bc0af83f70692014c0de817702e2479489b85a303e203cc20b8a5883e34a9c05140ef814617ec96480a3018e03bc492830d1c1617ec2848ece82bf10e4b3d81c30a1200ac97740f387fe072c0b892d123ca1b9c1aa40ef8146216407788af200503be1ff817123ca4a9c2d19136818f0b140f880a3029232dc07980ef0136330c6a788bf22660fac18a882b01e61d6404d83c101464164063913302be07143f58ba904b22d3a0afca7d27f228fa077c15f03f203bc62e41f9880e536c079c0f303e330ac0acce9f03b503ce0ac80f305e22db2079c0c702b2330c2f281f107d6028c0fc81c501e6094c1308de1117e1dcc38f954d066a3352130c1491d322e4a129ce6f01de3152079c5bf038a0fac2f2837105e2236c7998d67063602545d3860701e60a4c6f641f98146416454341f1813639bc13041499ba205220acc1590562026c0f88d4f118a20640fc834529262ce20fcc0a320b205641f382b101360c540f88d4f117e1d6cad981c5077a0a0ca528a6c83e32d8c051815903e20ac404d81f9296a31aa0fcc1c50562101c17787a51c2907c682c8a8a82b3330c6a788c5103205641a2815f1d6a2e420afc159062a353c46088030e52) (ReplayFast.packedGroup 6 0x8862ea85bf1bfa217c8458606841f0a1c2f3820b06de02643c280a71305082e04c80691b1e29d4029809900d2363c52a80a70bf623c427881ff24ea5562053c20f00a601a41438221040a082c5f181ff24ea3fd47f68373191a323c60b868d014e22fc3ee830b1911082e034805324ea2fd40ff8fed0386082c3aa8ffd06623e5a105d2cd1fee3fcc126812f1fd5081604c80691b1e2a1a0d2cd49227200520b4c4ef285d057e89983a280d301a45af411f877e082a034ccb1050e179c04c815f044205a403480530f020a0408f8321034a32dca0e8269192906961e283a51c76300a08fc0990bce071c1e68053040a047c4b8941d04d21b047f195d72109047e2dc856f0a1e069419b811e850308846604269ab72463405b915282bf08840af9067150d083e3c08098841716e40ad808282d3427c03488a0823f4c644b5409fa1c643d42958fbe80d334dc034811f044202641e694090f024ffc04f8053213e333c5fd8cd115e6320c64e8bb90eb20f141f881c70ae64fe412c8cc71172202c18a95631855047e1058169023e014c0538c3303fe0dcc7f6820f21224e3ca56420b80d2047c1108d370af255bc5394169823e01a411092230f32563c69b8cc70ae631da08fc06900a62fec2bc8d3717c501a604c878100d1020e2f387bb0c0901a60418099044201a49ff831d00a649acab18f23023e07fc84083731855047e3608b0b21e6425411690b680d3020c03480a7814e45646978077236901a603480830132014c08f83051e4607fcb00938f1fe9047e034805303fe24541078ff480d3020c04c8221151e014c1348c01078a01a4ab18c0314aa39045e640698bce0fd41829409072a351c302885d00d2300a041c0990f020d342f381690b76020c3ce93f881070264110811f063a0d342f381c705020ef40b484b90d8216ec0298cd919aa333c5e0875b0106143c6158e4724d60bac0ff820b29be18046468077027e42542638f6c8417096442e885f106a1fbc14284c104150d36110809f00a6148c57c428180a6027c0b482211572047c04c831d17620a045fd431d879a5022140c5e7038e014c25c8b0b0b76300461d8bfd0eb20f1442d88b50a1e12fc3f89420823f014c0b48221013e0a0418e811f151a047c2f381c70b762a5c42d83370a1e2a4a19bd3f9115a1d649978532863b28ac58293fb15e50a0655c8a55023f179c2dd811e82d305a4110828100a6026418e93ff193a179c04c93ff192e1aac0d2431da7fe2faa140c09902d24ffc04f8ae282d3088404c816905021e041de85e7151e0c743ac8a872b1e181442f91330ed21dac6688cc70df212ba18ec5e7151e2a5c302885f0fa25544667428181321e040b485e7151e014c6008759078a181442f913317421dac5fe8c03095e1bdc5fd4169813e014c55c8a2b160a2be4579815b02d108863c2809882df10dc62f40ef8d4e31a204cc09918b102be1de81ff066d02660b7831d0132014c0578b2301de2d3c1a685e709d216ec14040af815e16ec04c831d0bce05bc11082818c0e13bc48d422190d2206429783b501320c740b7877d06f6104c48f40af82de03bc5aa4099813205bc02984e707d612b4297822100ee02bc0538281165e0fdc1a242818b762dd437d82811855088629784ad0b760fac2738099063a05bc077822109da2d345a386fb05024eb459444ed8b76014c59185e709da14c2297c05302de2c72256c3eb09ce02640b780ef00a62c6c5ab85bd095a01dc0578b510df60a040538b2a895b014c077816f16360c742f3809904422d142978b5087d734dc04c816f063a139c29c834d0b76179c1f58b6f169213b4303927d10d22d9440c93d9068a2cc21f5c09902de0c742738539069a16ec0298b2307c6179c14983eb27b212b42b98b2887d7014c2f385bb0a8213b430383eb10bd15065a683a5168d14e602984e716460c742f3816f01de026458d8b5316ae0a4c1d28b2b27b22d42298c60709d321a440c82b8815f539c29c928f086a02bca67431d863a05be29884e702de13a466045398a2646a494781bb072a02bc03585fe82df139c298809f00a62adc577816f27f114ce70193f88443144c110928e86d317941b4452f9b5215e429788b68a6303bc64a452f901a3f5a1e4c3c91275149648283a51211148e5828af3074a2ae2288c3df2ce513a69fc88ad225a3402256ce2f215512ae3ad83e3038e390c287856f10ba20d473c942727a2360c85584ab095a00fc32f87b889cf12ec04c44df9c863272245c5e312b2253c2de85730c0910de1d28c68882f1a3c36687f7112103be0778c5888270f8c029890f10ba21a44b688191222103c17588a52b7e2432077c0ef16bd0f4e0298b61239a0f4a1fbc81107d744cc1e9cb6107472c746d48b5a86f70f8c1adc2ff081d03be14383e306b60264029837b01de4ca417e880f1022205c8969133101a0e8c6608d972312044c27584f10de21a741a9860b02c217741c68cb70bea1ce42b394290a361394064946117be36a463b43d1996a1bec5fc40ef813207241d1875f07a217d439c83d3222e144c011817501dd0f4e14383e306b60dec4bb835b00a624e44bd86fb2d4e46221e8c28706b60dec4bb8cb71c9e25bcb5383e31b2e4624378835287930a4c4a543a59a82390a1d1c7ab06f70a1c04c80530efa0dec9948817101a))) (q (ReplayFast.packedGroup 6 0x33521cac0a700a627421b9ca7d11e2292419f8a2a86df4ffc01b4357814e26921a4d2c52ced0cc62f185e5142906fea8181be858b507caa88b6a85871f44a5142b7ad165682155c04b03250956193931084430ed41bf87b684270ed41be82ff0811077e92181de83bb0f5414b81dc840b3fd48548fa283db5514b3541db82a20554534405580aa04c20ebcb2703fe2f1a0c5c17325e505fe081809b24b62a1a0a4c0c50d720f5c90441038032280a079c37f06d103c6a0c803681d744b445d87fb03da0af4a0540bb84f22632056c5f926c100de2e28019814e05fc2df8021060e0f2c3c2940908320e741cf83dd015a03141b982a5055600dc2f380bb2ae20c9c150801901d613ac09b80db03da51ac3ee8d5b190903ae0538021060e0f2c3c09409083202ec5d8818b1cea05fc01b83dd0b7e140c36c8b0c817705fc01b80a700420c1c1e58419073e02b406282ab07ba16fc4d1813b01b64502056cd37006e00840538307079610641ee85fb2812062c0bf85bf0a020d5c15b8bb0806f029c01083070796561c576402180423162018c37d1805008601b85e702fe16fc05380bb029212e4062877d00420c0c07882c309d600c43ee912d101e2174902860519820954aad81d717f500c6200826306060f8c2f3860b03da058406d810327cd008605d8037029212e41f1817f0772179c2df8069020a03ac17592af081e203c408912d0fa2182c0f6962b0042021401880ac81d701a40bf80370176052425c80a70efa076c27580c507c60ee42f380f3040a01dc09a80db03da44b440780eb081d08161098cc10a8a0a14658958f17e903ce01b806902fe02ec0a484b9014e1df40ed84eb018a03cc102821399820f8c63d8cb724a60dec8948bf483b7179c2df8220829305240ed80a70292100413183030bce05fc2df85fb2bf2181c06d885d10be4f9c89687d10c1658ac0b0809519b61404081c13500d61cd4a4f40bb814e17ec05d830304c6084c05d80370bce05fc2df8103058a076c30342c59a5a2172081c0bb006e17ec3c480a704c60c0c2f3817f0b7e17ec1eb850106ae57e430380db10be36543e8962b012a4824152813500d601c4a7e93d5278902ee01b85fb02920b1427580bb0f1201dc05380c507c605fc1dc81e70d72176c8ae84e50e1a1c143aa84b1096618ac2528453020604d41758dc9081d02ee01b80bb02920b1427580a7018a0f8c0bf83b90b7e0cc41b7832700320d2406d813705d6257c920910119090dbe658906717e90d261f185e70b7e07b4a1387dd190a075c658433187c605fc1dc80a70d72457496193470db601c48fd81bf05d6058478d840e858b12e4161c17f0bce16fc0348221abf23664303885d10be44b43e8860b2c56446c04280210dba00c601887ac84274b4c3c4420580ee0b1205dc0370f56179c0bf85bf014e0f5c3c886b90176181c0a481db82fe0d5c03b83e3014e0c0c110839506ee30ac6118bf482930f8c0bf8f9301d70bcc5d840bb814e0f5c3c886b90e1e2174896860b02c214fc0df8cdb220900de57680a70292031405d8303039608141938213006e076c161930f24c2100c7a180eb06924b42162c42d2406248c27191b90e0e1a4a161c2130f5500de05d8149014e081419381cb018a0c0c161930f24c2100c9488f4301b603ac1b78161006e05fc1df80a706060bac5d883e1255e103c0ad880f24ba30ca161c5fb02921e24109c0a7040a0c9c06283d70d72176c3868213055a099416181bc8293316405d8aed1a6e029c102817f06060bac2df835702920b143be8d6925220ef41f09645255e178c0ad8cac858b029c18183eb2876048c6e24149814e0c0c0a483eb1e86070a150c3cf2b990a4605383d70f221c3c1dc81c510ba217c43487d11032446c206832d06520cc416282570522386c40242558baa03143e8913322de4d7c6c682a11d96270a05dc0bb014e095457642c587ae1c3c5ea853e817702ec1628aec869300dc629834902fd0ef62df83c310be0ef43e883df2aa22e1a1e1c6070bc62eb205dcaed014e02ec2fd8205064e1e2406286b90bb60aa4386821281772bb469b80ba85db271c62a40bb85da0d5c38a83eb02b205fc2df80bb10ba0f0a05dc8bb017631721f5c0a7040a05fc0ac83ea85db1724a1d8dc50a360bb21f5d66118f61c5465b857317ce0dc461543e797062e641f38c1287871804621857318a90ef642f886906f61f4440c9551068a30d21d1c3b910d220642b542b586520ad21cac3e306fa08821bdc3bf10be56244344373860e0314309436fa5a21caa15bc2b70a050ad61f7875b05690d561da82f327d905fe05393e9150d046e2758dac81e71d7c2fa8513222e05d40bf811b1ed100de21c803702ee03cc6a841d78b96075a1a6d4b90c610cde1da8510864300e49db431d87c60d52185c03b112500662a28018850f07348fe406984de01a207bc19d01ed059e1938166850b0c9c20e4147828e1bb2140c0b911c900ee0ce803a84d30f8473c42218772470a107c4fd0f2d081612a809a817f13bca1794cc813313ac303885f0fa244cc04c40a780d22d7a04cc9c31b1901a6143820500d202643c280a70bce02fc660820f041650c2107c0bf12e9082e27586c323a102fe69b80a798f6026410780a7050e082c03485e7107e0dbc1e185bf12d6088465b80bf2001) (q (ReplayFast.packedGroup 6 0x25ec6c7837301d64b1a089c41d12e216f44ab83bb01f2044c49a4141925a260c00f896b083a25c42dd80f912720ed4089c2690636203c1aa40f980422612056c03b11b902861ea820322c5008605680a100a6041c07c877d0ebe02b4050805308024c1c08380b30f02008463785e31856044c0a0911f18b23b144788eaf120d05068e895750c0d044e434881910ba44b47118ad12b2a241a07cc201069102ce1e78387063218b49f99490814302845fa40ad814202cc00c816701362adc059801902ce00dc0508bb1015a0f840e385e70efa044c0d08c0114aa1d642de83bb19de1c045fe8c2b0e7203e41fe8bfb0af64644645942721562034159816117020e42089c019139d02ce050809b016603dc55b8781014202cc07b8bb1015a179c0a0877d17b63a0449c40b38142026c57680a1176202b41f085e701661df40a081132d3606ac74082f72136038419f83890fc244b43fa880f0582085c69d8147223e2a5a0a3d5951841044e0508bb1015a02cc0a0877d18de044c88f898311e236242b7857312f659944b0411382821df46378bb1015a581c4b5898305e61d642f381c707c2051c42781131916203c40c84bd225a165c2a481ea828f179c6cb860710ba44b471181eb136a252a0a0c77d015a02845d889352d3606ac19f8a57223e2fb2059c5e700a6029c4d68ebb119902b60508781015a00640b38bd2815b02843c080ad01ee2f62056c7810efa028404d839507862b3405980ad0a8a02845d8878109d257cc5ec857312420bb2059c0a101361df43c08c4f098102b60508781050a31bc05389cc814302840a3803b085616fc92d851d0fb222e4522837f03424534ad8838b05d656740fe81410b22361434e827d030a02cc8108aa516da02b45b341858856051c0a08591148a16fc8a683e124b6061446483f717590616522842b028e16fc8a683e103422ab20a0ca450856051c2df914d07c214743e88811068a068492d80a105121df466a8b051c4a30f2056c1470076144c0fd40a1828e00ec05083270f0229141bf8273080649849878161015a16fc92d81510a3a4534ad882e7196e31bc3e9838b0af6185c3be944307b60b643fe8339095a16bc37892a6815b02843c0814704e64c3c9308403039600ec193875f0efa02b465b8c6f0c2e510c0c283db05b216bc1d886e7254e0c4a056c0a10bf6051c139930f028203d401d877d24c20584522837f0bc615d40d98253077a2c4c7eb8c2b10c221a439d80ad031218643e588190da206d41c282b711e2018c1308e0b146d0ade21c80cb2c6a0ada1dec545077906ce2ba837f13e621843e581b306830554546414181421e040a382730bf2100c98781cb148a00ec193875f24ae4a4cad4877d068232dc6378617288605021a0c03b0bf60c4cad08a410d3a33e442f8869226620647298e8d07c2292a189ca970b222a32139ca45028e09cc2df81a124b656c46378335120d09ce0a3803b04e61df452280a1062632dc8cc83410baa144caab853c86830c4c63783410b220f4c5144273948a1e040a382730b7e068492d95b118de23e2139c147148a02841898c6f0efa23c451583eb0bce09cc1e943139b3e28aa0a3c147140505061ed8140828f1e0401080a718de178c0a385fb148a0ed43be842b0b7e0c4c9488cc1096602fcb5982530416181c42f837b0fa244cc1ef94a30ed6307c04a850889cf0f7c1bd44b3814e31bc1d285bf0bc625ec4a483df09650c4e21585bf014e1e04010877d076a31bc2f180a10bf6330427396b30416181c42f8edb0fa244cc17b94a306261da43b580950de2142634e955289cf029c63783a50b7e178c4bd892d07c212ce105837b0c0d082e1059078885702845434357a9c6240a0a3c103028e31bc0538a02828f051c5228aed014210ac2f185bd06ae0284476442bad362a1a1abd2290c0e41e41058886828f0284522877d15de260cb4d8a88814302846b28036814314240a385f9148a0ed40e4875f06ae139c01d837f0b2232c4259803b0b7a1e042fd8dfb1626217c4348c2b2266206439d80ad0ed21dac1c286f10d3a249430c80a10855139e0a384e7140512ce65b8513239e12cc0fd4509828e139c501911f00750d5e25d8cc0857346bc053414786ae051c15c8aec866b0bf455242b9814e29142f38a0304e70ed41bf8d9f1ade4ab465b414786ae29141da832700f20f5488f95c5196e00ec2f191d1066a16f4303885f10d244cc40c87690de20ae448389a90a32525455780b5248e36fc1398146857347442de860710d220641da82b886af142403c8a450efa0d041e9933706ad0f4e1e991cd1b5232c21e9c0a712f645e446e434192ee2bbc05385e707a60d0440b880d140a46446594509996e1df46608503874a32c21e4c3c9121103e639c85f503921d7c28991cf0ac612c407c86732c0627c2280c4fb217113b61cb928c8857094c2158e0b0b561424b0944e98f02254a273c5f9014e52a460344c192ae2b445ca950d0f4512fe88f80a6895f25641d2895487d31f445884313949251b45d4408b96be41e421684eb17620f84ad9831307620fa4520808b2c2512b64bd82fd16cd114e46e82fd137510de2dc8cb0883b132c03c80a68833029c4d89435131d104e72b895487ef3dec5d541fb83f6469a1f5cbb304422bba1e1cc4f223e5a0a1deca9724b6) (ReplayFast.packedGroup 6 0x3e413c83b50bc6474430380d310ba0bacadf894481370ed40794097814e0064637408b9762022c0a3811b020a025c2f280d9013605040b5919119621e1466085bd0c0e082c543417f850618120b5c85f0fa2147454341418116025c98c803a8117051c04b80d90136050454380d90136051c2f2809702d646446588021007617ec0458575196e06843c4408b81b2026c0a385e50236025c0b591911962041401d875b039618142c4858f0b7a3164660960d0eba0f6410b881116be022c46d83fb185505ae43488192c1a316208dc0970076051c2f280d90136046c4ba816b02fe2a1c2df851d0fa2217c3028cb70afe162a0bfc17f01b105ae04b81470bca036404d8a870a3a1f4442f8d568237046c04b803b27fe25d208dc097028e036404d811b150e05061f785bf229a316208dc021012e00ec2fd897528321e2204bca03028e07e4082809703f6036404d80a718de046c3c28141097217546608a87041605aa0a0cc95111a2a1a08dc1f9020a029c63780d9012e080404d40e3933a5544506409783f607f45018147020a036404d8069014e31bc62c83b505ee038c4088817226620344338e5b1c8605042de809721462a0c53c811b14e5050608280a718de036404d80e3102e203472d814710ce17941f788110fa20bdc0c28c95028216fcb2294a309d60254aae8c7a830b04140c241fd83f6098450180d90136051c1f785e5014e0064637966d03fa08541d2896f11da0dec929860709d61b0c4ae421581b2026c0a381fd003208540534269ab2223ca0fec0192cda179447681fd23a2181a130c9e50032254a129cc4d111a29a2110c17906d5085e01085fb26a90856637898311e203c4ac8897a83fb07141da83ef10ba217c43487d1103259ac20782b5081907ee0fe80d903f632dc04d8d8f0403140c94c41fd83fa12fc50141fd83f2280c082841d196e051c06c809b057207f4434881901c631620fec86709bd07ee6b987f883f3040c4ba40fd8b7a008401d96a911ea496c28e8cb70fa2546442f80fd12c906861ec870882cf008466840bf817e32a20b1c021006e1d9420e8cb70bc616f46508dcb017e2a420a5d155142903c61f4955081db03b40108037083a267c4fe88e1066207e2076c0210b7e16ec54040eb8bc6008401b8a7118c657b40ad856f01d903665768bb10bce071c06c801902ce00dc1f680f10b7a051c0fe83c702063a740fd80eb17e654645ef857f01064f44302967f2cd251ac0a5885d10be0af438d40eb81b2051c0fe80f10206179c0fd85bd03420f1c3ac83ed038e00dc28e81510f9e59e4041912d1176058c2bf8e8f2816225c60a82bd01d6310a0fdc01902ce07ea0fec0d90032059c5fa80d901e2051c00c8167020607f465883c1150e16f474e803706de32dca8c8c59256e09a20fec59117e903c606c80f1020633040d0877a83f7280c5fa85bf077e0544804808281e32a1c66080f101b107ae00c8021140d0766010890b13562af401d851d0b22496c3e88af715fa217ca8c8e5515b506d65128a2109de1f0a04bc3ef0bc60bdc73294151e6e017440887210e4a151c9f594450d9244cc3e88a09227a025c6c241b3804233120d5c27b2055063e2f38214821b3fa41ea9495016a24fc192820322723524026848b021a217204bc0970c6a4f820c4c0210b7e16e454840d981b22bb20b5c3c70b7a0fbc2f28607147233c442f86cb0d921c843e891331b1a076489e850d012e1be43e340e3876a146206cc0d900a60f3c5d8828501c6426c19f87dd225a1f44899885d1c86396c0728fe902d60624ae6933b063237520c4c33f213644b442e8e430fba1f448998e5b01ca3fa40b58053079e30cc9618ccf03564db462f8e1f151905ae02983cf183e376c64e40e580a600846548cd1191e3d7470c842d2a2e33644e18a9881c703645d8828500a600844c28fe912920c6407180e5054225ea072c021130a3fa44a4831900a6390c42e8869114a4e4c40c92c307e6260c427895681c70a1401089851fd2252418c8bb107da014c1e7896b0b7657344bd8e430ade143c42e885f10d259a46a6946b215622949c9884310321c8439286c901ca038c0b583f3083e255c296884f0de2226c4c1417180421eaa06cc0d9176103761f8875b0bce071c2dc856f0a1e33d4a3593d10dc21c9406e841681d70fcc3fd40d981b216f466080eb12ea03642df85bd086e05045fa8a0304421dea0a0c0a7097e564454b40d992ea426c3f188c3028e502c0708dc30fba44cc07595f30f4613ac278818901b205040b88bf5198241e41e08dac82e332dc1d09078828315d450140d989d61b24365875b0bce071c03480a7097e31bc3908547100e12a406c86b91ce231ea06cc4eb226605046008be301b236b20a0c4eb22661f4425c817107821da40a0818e82e3323454b817123f1062684d912d10ba179c0c48d57140506260538185871a31ba0a3c0211985044e0108a8a81d703ac5d8841d0076008484d833f01c21f743f191331186044c2de8cb719522fac4fd8dc328160f0403487210e4a1b243b4876b02831be4a1b4113a13644b442e80e1067e00ec0898dc3194e328c4fd871f0e52390c72d80a7183e3274639870f0bae18646aa4113867e008465440eb925a25ac20e897102820fb408985e701f23fa43ac81c7127225241e083a507e6))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc0b1416b98de025c00f85bf0c0a217c3e8851d2cd6554400e9435136d058e00f81630f0a57da0b1c051028e179430281630f0a179430288610f96025c00f898f03b606da0b1c85f0fa2007c3c2841280a3051c2f2805102c60ed41f2816b014e062492d80f1297a3cda0c4c01f014e17940b7c16d0b720e3cb36416d876a007c1b4837f131505ae00f90110116098c1f285e523de0baca9e41638f0a058c0788c5282c71e1409ec01f14cd044e00f802114ca0f7c0e8813c819b008492d80cc821b007c08940f5803e0084538895b168650d4010940081d731bc04b801f0312008428e82c511c103360788a0e80a3007c20e8a7b00a232dc2f1860510be1f4406680e500a2007c53d841d196e178c302885f0fa2033407a80d301d503deac3818c81eb107465b803b003e038c1d2899711b222344fb40eb883a32dc066801f0826094c07883a514dd033600f802127060e940b14051803e29ec02880cd01cb0ed406c40cd803e29ec02885e50c0a217c3e880cd01bf00ec00f809718de0752066c0510f0a0332069c0df0115033600f8a7b0bca181442f87d10826094c0788a6680a31e14010801f007603b404b80eb0bf634cc283837d21d9007e00f805101ee2fd204ec1b30b2232d2028c09d080e00842fd8789003e00eca0c80cd00a2027400f803b0116039403c81470bca58344078817117620349f7871f021a2bb407a80d31caa05ac83c8c8d22c2428a0b5c5f70e324962069d60d102e203440891330bca0dfc1f2803b130616f46f8948701a6181a07ac0f52a3d043607280cd003e00ec1ec870900a22bb2072c01f013a0dfc65b85e30aea051c1f287711982027465b8147003e583440b880d19f203343878352819b007c0a385e5013a0334b0640dda91a03dc01086951299014600f803b00a2030c94780dc80a3027400f837f076a517440785e7028e1bbc36380dd0e02367c203803b011631bc65b8c2b03ce01441888361251d037600f809d06fe0ed4a2e85e7019b205c4068d56813b007c04e8575007632dc2bf858b00d2033400f40d389d6368483c40cd8b2232c204ec08b003e00ec62c8069028e17942de860510be44cc1e08b190d3a03341e085bd0ed21bc400f83cd01ee575c6a24069a5323162028c8bb225a1774747952f2816357406d81610d8e1c7c30e80510139007e00f8a0280bb00843a5810d13c5007e00f80d301ba12fc072808b014e52a404b806902de53940b6816b031e13bc02e8ae4831f0f94678872900ba2b120c2c3e529c645ac678416b82da039404b808b014e52a40b7826307aa01a40b58abb00bb0bfc02e416b839205aa0b7c16f02da03941f2808b014e52a4a7181850b762b7c1a68ab4830b022c05394a9012e33c439494b9156505be0b6875d0116029ca5481c922962ada0b6c0e50116029ca5494e32a7e53aa0b5c62d0072453a08dc02115964c24086d1e310cd039604580a72952037c56840dd8042034c04580a729522bc2069c4bf003e034c2de85bb0976329a069c09701ca3fa461580d301ca029c08281c901160374086947f0cf9043608d808b07f2025c2f180a704c652dc55595f90c0e1b1c38f80db10ba0b94896831b05d654bc645816126a22fda06ec10501ca034c04583f907e2025c0538263056204340a084ef01ba32720a0c08b296e57e433186c701b63a4208dc08b014e098c1fc81c90bbe0a1c96791d1296e57e436380db0f52086cb1b40d3812e03947f48c2b01ca025c1f885e30116029c069950d0c0e33c442e871f225a54bc0b0935117a6022c05380e507e2034ca86826307f2025c2f1860710ba55ec10d811b020a04340b7411b8bbe0a1cb1b40e582360f8c04b8185028205ac0c78e2302da1f7485587db0fa244cc2b7857309de03920c7c021187d061608d808b014e0f540e48021030a300c174914a830b00841da8ca905fe39320b5c0210cfa32ec5e741418bc600841da8293187d046e053808b0042046c0698c5c8237025c053808b22d203ce0108c51182613bc65d40dfa2d2029a069c3011c8d007e08188d70392022c0538097295245a400f80d301e6046c1f280df11f6242488f947f0b7a23f4394835719e1037e079808b0392029c04b94a922d2007c08d83e501a63fa406f84bf2c0e043461540df812e03cc7f4808b0392029ca549169003e046c06985e32c1e037c88f947f1296250c4a383bb0955037eb07818f22661d6c2f1893b126e0eec3b587690ade12ac06f411b926623fca3f8fe9127d03ce069808b014e45a400f809729520724010893d130e242c88f947f0b7a25340b68d330fb5034e04580a722d2007ca5c8934803f03e400f808b014e52a404b80d307ca09e407984bf2c0e043447e808b014e52a404b80d3076a178c00f832701f20f9407984bf2c0e04341e483d504c60ac40c791330dea1dac3b482eb0d3a1bc498882a6821b029c1ea9495016a571425f85d901160c9405196370e3e44e4678806f2d0903ce04b8525012e09e41f283b501160ac407983a50dea251c175837d057d03ce04b960f076a25f42b780d986fa0da2069c0f9003e022c05394a9012e12bc08688fe803f0c9c04580a707aa177c386911f003e034c38794952b8a1e4429f92470d5e215414f91f50a2e145431595a52c6e087c90040d3814e022ca548903014e022c88f9623012e) (ReplayFast.packedGroup 6 0x1cfc30c911d0d6a5a1410e814104422b62063c01b012e15bc658409d814e025c2b983d70136175c3c8870f0e1a1abc39f8619223a311a04dc9c7012d014600d8051012e020e65b9155003e150a028c01b003e15d44ca801b0ae615bc00f80a715060f5c2eb870f0f221c34357873f0c32447453a401dad3603e200dc01d0106006c2f2809a8037020c00d8051003a007c0458103013a155405d8e6f145502ee00f8a84810700740458021021a16fc041851d0fa2217c30285e110ea1cda041c1030039006e028801d020a007c05d801b018e1bf4082801b01a6041400d83f10bce006400f808b131a097c4ce860527a251ac1e0885d12da1b1c06d932d131e095c9d1401b8bce022c15885bf077e020c3028157029a217442f801b0585031e3c280c681a7007cb3f8a5e818f007402880bb00ba04f4b06880f003e44b48f68a5e8177014400e8019003e02ec06385bf077e020c0a881ea818f00844cf8a651b3a2a6a05dc5e70032008408685bf077e047c041860502a221744f08a0f225a388c0a54051803a01442f28079013716fc302885f0fa21474081401ba25a006a03cc01f150d017600c80ea80a300740458021021a16fc1df81eb0a3a05443e8808310be18144c88e2515e1007600e805d017601e402885e501c616fc302885d10be22ec3e8851d0136031c07280d3196e4d5c06f40d38042353c56a943f119d031e2f285bf0c0a217445d88df13be50d46a78c6f1379026e2f285bf0c0a217c3e8851d10d2206442e88bb003e008404d80c72ab63a6c20c874b18dd031e4f589df06e23a6a04ec01f14bd014600e805d017601e400f8021013a04342df81b301ca014465b84cb0a2654642ea8d8d10be162450395fb01f9027600e805d017601e400f8021107a031c2df80d301e231bc65b80f50996144c4e9809d0baa3634372881101ba26fa078c02124b634444f084e713d9034e2df802118da2874b5c8c40818f007c41e8021133e2a6c538837f0b7a044a03cc08b0042029c04b807904c6031c688885d1176034c07883f506020f2c072959301ed03c604b80c71a22217c3e8913301e2025c0638d1110ba22ec0698d4f18220f941d140d3818e025c688885d117644b40538079011600840698301079603946208e2301ed034e06380971a22217c3e88869103244cc06980f1a28e44f437882551fe9034e0108c6d068a3102063c0970bc6022c0538263003e034c06383f506020f2c06685bd0c0a217445d95931a9e561c51040c781a6025c2f1801f004203c42de860510ba21a445d88191a9e049c06388e881e329bc13c8a6281a7025c2f180a7003e022c0108a65153616f4302885d10d222ec40c834522d2049a05dc05d003a007c05d80d301c616fc1df80f10bca181442f87d122661474a51809502aa039458c913d214a1a74378816b286a07c44d9416b8fa2147446e41558b7e1794302885f0fa2147404588df286a45a44de40f1803a017405d80d301c616fc0d980e500a232dc26585130baa512c6c6964f03b103960458c6f06020f2c9be8d1081c702ec069801d021a179407183c101b216f4302885f22660394075803b0ed21bc443087cb2b7a0e0403081b70666382c0408f1081d7007c4cd40e5803e23c2071c05d019903668b4808a81a7034c05d40cd803e2a22063c3e5042502ee0b8805d8f0a031c0a385e5003a007c066805d0b7e181442e885f10d222ec3e888190a3a026ca1a888d017610641a289ae817731bc6a7821713ad026e4688345119d01760a3801d018e033404d805d185602ec65b84cb0e1e542445040bba6f6179400f898d04f2106204dc01f2cda231c04d88ea80bb1d9463780d92b22007c01d80bb00b9036600f88c704d200ea066c0a7012e033406c8d11111a217445d8d4f042e307a06cc0cd012e029c00f8217105a52ac2c440cd814e0f5c04b85e50bae007cb36860510ba21a445d88191a9e23a449f83bf07ca360c207871f0e1e56443c882eb0a7a1d5c35782910a2a5692063c785018e051c2f2801f01b203342df860510be1f4428e86810b7e1794302885f0fa259aca51851d10d2206440683bf038a1d6c46588d107ca3a6ca7a832904e20e42066c147018e033406c801f0bca04f41f2817f10d22064b068ea3131103660638147003a085c01d80d9015a22344fd40d9803e00ec185816d131d033600f966d02da23aa063c08b003a029c8b480a7042e0f5c2eb85fb0e1e1e44386853f0d5e14f439f85150eae1ad488e866f1af65a1428591c92ccd02762df802111c25ae44a640518042178c92d88e1286a26fa00ec01f00a22a3c045809d0bca181442f88690fa2206406683bf0a3a528cb359551012a031c071801d1632556c70b869d1cc626dc67289e6818f007c0288a8f013a03341df80d301b2007c0288a8f013a1794302885f0fa2031c066c01f151a014400f8a8f013a03342f2860510c21f2c42f87d11c0a038c4798155036d033600f8a8f01ca029c00f808b019a45a453440cd814e007c0458e0522d229ba04ec051003e00846e5816b013a025c0b780f11a220d6466982ff1db50276028816b0042033407587d91172027401095f5143905be0b5808b0042029c04b8301079603c4688937d19a505ae00f802115222a6c2c883a5012e267a0b1c279185501460a385e5003e014404b8c6f02d6)) (q (ReplayFast.packedGroup 6 0xb7c363917523d245cc90a851f0e3a1d8c2da860d00a601741f28775117e2314899881900d236a4b4484ad203d01a65ba9329032d017602e8c6907822b346f985c318bd017663496891b5222b445d940b15a1014e36085451fc6070c7d680e906660cb487d401d80a24ec43bf801d235206f41d9816115e231742f580311add007602888b100a2349c00d801d016e007c188803702fa57240104037ab7201f40e1402187f2086c94493f2803f56e466e81a50b46062a00ec0511a4e4ec43bf85d32a62488400f850503be0c4400e91a10e05007e02893b11a4e54c491080130ba6006c96a878307f21dfc2a281c903be0c44a9982df0fae45d48b992150a3e1c74a2485e10c1a33641e08af1003a31746a28703088603a424f87530006153c2a58d6f065e412a00ec95b05e2247a00dc05128362fd400d80210ba617cc458947103c1006e00c8baf006e1d94010801b080e1e2400c83e125224984987816101b6007c17b80532ba20cdc40787f31002215c38f8e6d0d8e0b1c66691af16e5006e00c80370eca008402e87891b1e006c615801d1a9e22fc8998cae803705e400d405d80321e0462b4053803230a201bc021006e014c9d88e450f061dfc6938b8d172e2f14492814280a700645d78037806e008402893b11c8a1e0c3bf8c5b05ee33140a18c2c80a3006465e4037803200dc4978783125500de01b801f00424ec43c1877f1296366c0a18986806f007c722878312b1008657680510042101c01b83c100a61dfc8d78925061a406c1f1840f101e44b418d84971c91014601b83c1004225d402883e305fe103c40891331b522eaa029c019175e00dc01089750bd60f04740403b9abe2bda010c0210f0e3162010c01915fe00ec00c80211b1e315a010c037003e00841f680e10bd636a4456912d1c5e07ba01bc037176601a401b83b500ba014c2f48e811609014e03483b5006e014c3bf8cc480bb00dc4c140538032260458080518bd63a0201bc037176100ee00c8bae806f1e0c00c806900762bfc00c85e9076a00da01dc01900d200ec3be8b02807700641da85eb006f3a044b940218032333200fc01912e5007600c8cbe803744ec2cc918b173a070200cc147003e0f9400d8107012e01e42df83b9003200746a78729117e231467887d1103258ac08b840e803b006c0298107003a099c6154019803e01e40a3801b020e025c00c8d4f118a20641bb8e628033006c0838053003200741338944803f006c029808b25f6316200ec03b003e006c0298037003a4b0c582401d8036041c01085bf003a025c02881850036041c00c890680a3007400d8107012e0064029808b25f6046c47f40378036041c010801d0322025a010c08b0036014c08392fb004217ec01b8788803f007400d8107012e0064029808b25f6007c0288a2d1446238c01b92c307ca0c7c0da40518036041c00e80971fd230ac00d810700a6007c0458037152d007600e803b8eca006c029808b25f605c200ec01b00a60074961810d0036041c00c805301164bec010898700762c2200ec021160e043400d81070032014c04592fb004200744c3803bad3631b200ec5bf0036041c04b801900a6022c97d8021006e0074079895a803b006c0838019003900de3ae82870165006e5fa805100ba00ec01b801b010615fc04c889718f5026602896b300b9020e081803a80a30144660405d8036014401d805d0afe15ec2ba80cd003e02740868a73078216f401b801f011613ec2168dad115a22e440c960d017654240418a670e261c1c1fa83051cde09acac98a2680bb017401d4083889e59ba01dc0510036026c041803b00f2330404c8cb70b7e1794b5985d51bfa217c10586068133563c2f285750ae627fc4f785d50b7e026201dc0830136029c055888d007627ea055c09b0159029e01d80ea8107026c028801b0042020c08681b32b1e029c65b81672a324eea053c0210aea286a04dc0a701b2006c0288079015602fc06380dd0b7e025c2b785e301360f941bd8607041632c204dc0970ae6026c0698c4681bb025c63482792d362c14adb8c3c818f025c2b9856f12ee25ec0698960817f02ac03c85bf012e178c0538051011602fc06e80c706020f2c164916f2b0e053a06ec05100f202ac05f80a70116031c18083cb0592561c48340c780a205c205fc983111a329a055c0bf015601e400d80970ae600840638c7f01a717542df80970bc60262063c01b012e15bc0b34099885a026436140bf80a206ca055c079077e16fc04b85e300a2008405580bf01f102ae00f80211956261c0b480aa813b007c5464083803e00ec07640518f0a006c045814700a2027401b814918b2034c04180c722aa16fc1f2914d076a00643ad89bb13ba282c18a834506e2056c13a81ec81a7006400f857504f2037c4c6409d80a2051c00d8c59013a037465b808322aa034a041cc59028e014400d809d0106037604e857504f2277204ec163012d01460a380510b7e027400c80dd18b1037e2df83e5229a040a063c5bf07ca453400c8a00813b051c028809d018e16fc06ec3e5229a280a069c5bf07ca453400d80d301ba056c22992ae81bb236495c89b681a72a9c63740c7813a006c06382090aea27a2063d56d13d1027602885bf01160fe40a3801b014e025c1eb82630ae6027406385d72b221e44387870d0d5e) (q (ReplayFast.packedGroup 6 0x16942d487b3252e03ce0b981452c9103c62e7953b27c903b63bf805081d709940588093096a194a072cf891021038e1ef831681c30d045fa40df87ca497a06ec5f31f8d03663a9936281a7073497c835f21f1033630f9506819346dc36940c796ee1db465440bfa42e2b8a05dca3f274e29f205bc3a900720cf205ac49b0fcd02b60d780a08157375c1268233047e092c81c90051fde4d0c77f40a988fa461c40d40a78bd605949c2401980322f82052c0190b19028600c8de8813b00642c0409b8032161204cc01909ed025e00c84f4811700642c340218b9a00847ab4087907615341238dae80d336ec761854d1d55004e2e991430025014e2f78cdc807f0e7c132904c80630144003c77f0f06001c543803f038a0edc66c8c030eb200c45838159273a00ecb308c3f178632a418a82ef04b202a435393808063300c13783e303e600c427e81ff2b3e3fb201fc007150e00fc66a8bfd04de20fcac78ca3198e07fc1be95bd1fd900fe01f8053273a2bb2029c03f1982014c034803b15d901a60348aaf17520564a328b8a80d30f940e283b704de0bbc12c80a5065601a2029cab902b200ec5e6946517d500fe02982b1010600fc60040838bd20f943ad81c50b96222c41f912d117654bc7478d5d28161c942a88835010e105a029ccc107ca09bc445830906360be480d4007996e2a1c003803b0f06014c5bb8cd9160e03141f18f5700621a74211405396be1e0c0628f570d3a2fd41f2837d08463302003c783150e001c0298cc280d34e740ac8ba91012307a029d39d07722ec40ac88091855001e6618a87000e2bb401fc37d0bd206aa003cab918022fac59085cb1fd22f340038b7f06060fe48dd912b0f9e22b4b15913d1b0a0254378869d038606f4154836326921d5a003c1c5033a0414003403b8b9e3f0a00ec5cf1c7d004e62c8005196e01442e980131dc650e2009c005196e01442e9924b00a600742f78cdd275a004c3c18b230efe00ec19a8ab7106220448998ae91b522bba00ec513003900ee0288005196e17bc0298cdd275a004c3c1803b16c201a45908345185500ee0e380510efe001465b85ef00a633749d681092b72004c3c18b232652203c89688bb007e020c6b88e8f1aba146c06d871f0076003c00d4083985e2fe41e8837104ed00fe994880f225a0bf45fb8cb3185a3314996952f1d1e096c12e803f02b9014e0098005196e01442f785d30f06492c282808b00a6020a045c013000a32dc0e4936723524a3ca7384350736479c1a5408395422bbc4398adc80a72c8c1f1805316c20d6c034c15f1021014e1f182fd29ea20448998cc117ea21cc6d48c9280771774064801509da078a01bd0770ffe00dc807847b220d00de243962e8027004c3c38005196e004c8b49563283a21b41ea81c9007610540ee80370202014c8c5859b0b32561490e8be507620ab42b186e725c61d5a029d41d039202d414686eb003500de0028cb7002645a4a0e886d1ae600dc8a9403b8032004c8b48005196e3c8ca0e878110da447c1ea8db1073e014c285803b016a080ca6795cb0db2006c0e08753009e0abc7be8b9e80a75074436915300a602d49e2932680a721b41ea941d1b62454c1cf94c280774f1c993403781fe1e6a009cd27000a32dc00987390e661e22009c01309761e2200dd4cf002a454c2b481c108aa4a8a009c005196e006c01b94a904c651441ea877d0bea10048cc85af29ee159ca3094cf00261e6a01bd45107aa1d040c080a3269e1ec200dc005196e006c39987391a4e1e2200dc005196e1c8c07f8005196e51441ea879b299e4d3c0f0401384c60f540028cb7039210048cc920d244246f43678ea105ba028432591590d76177471a400580320014a0d8cbc800b01443c3801300a200dc88f8783003600143bf8bd3126a2fdc55b8b1d17f237ac7f4880f1afa2f2201bc013003e0174028801b0efe00dc55b80792cf637da01bcb0b0d82300c82e831b115a30ea00fc78300a1004e0288787002500762e98365251d004e00e80510efe174c00d85450026001400f928f00421d540de81c300960324a638517271614ec26b82af0da90086953853f0b46135c308401f80a2004c88f801b000a1e0c00e877f0042007c029801b000a251418a83712456240a010cc5d021200844c28c2f108a0dc416b803a803f01443bf801d0f06007a009c051003a151402e80371bee004c45840539856437419a8142802754c445881bd0026066a010c98716f20bf4010403780a2174c00d805d25aa1e0c00e877f00a6007c188806907ca070c03a806f00f200dc36380831dc60b82041c2271f92189c30f867911a501a6028877f003a1e0c02e801b0ba64b54029801f038601d403480798be64d62034c3b515e217ac1498c2a803f317400f8c5a80a746a4947967b072654c4918879e806f17a43ba88bf226600dc6d48c2b21ba2bca01bcc2b21ba2c12010cc4105ae2c2200fd50b291e22b200ec01b00a200742f4801f251e06f40b091a90766174c8d792d507f24ec418895330d8e00841f28775118a2064a2f88f72d250086a2f8acc803f006c029911f2b72007c18880212752070a010c021006d007e0288053003e02dc458405d9a4e0142029c051116201442e9801b1a4e4b543c186c1003a17a41fc93b10efe15140e480132a6248840ef83112a66) (ReplayFast.packedGroup 6 0x6ce0948178800f280c0288179025e01dc08f821523aa22c40038fc90365001e01d8051025e1dfc0b48077023e085400f91d52626079400383430eaa06ca0f2c03b02d2055462d827b03c905a6848938902d24e1a0f2c6c103ca0d0c3aa8f0881eb014407b8123025201dc038881d299e03d2142c14902aa064a141c15514cd09ee0aa803b01df2cfc0778c9484f30ee439842779e0a0744780425f9e0e097c782421da6ee294c09d411987ca0ee408c421b8c1e087410d427583021d049a741b3836609d481c81a9208d09d669481c5206509ce2a590268367410c81a81b320a109c679781b5219108260ea81ab1e51081e10482070366079c867426987264a1a133d01b0a96405a132c661012d05ae0b584e284c33b7c0d28ee084bf079c77f425d80564ea212dcf0103563bfa12cc02b2671095eb3e963127e100160028cb684630234118425580a21e1c129c2ff18b10926a458216847b0bfc17d8b388463133c25b41f18eee207a04bc09703e107be021823103dd07e6045918503f108ce2f791ce812f483c04b4231a41e026210dd0390436416a09cd1d50cba04e2115d2830fb9089e6c5930d069e465a059c3f9016508861e383c51475087e2b68d74839b073c0e68d48842f085c823905b035640e210ec21d1a52079c827421da06e069481a421b833241420afc02f02bd085e10b81d103ce40ca10bd045036640da10ac02f087a084e2e6959883cb32545438bf5167e4fec62f40f58bde047c0f280f482830504078420ba7ca168c2e780f11eae1dbc96d4209a19643440d590da840f43240e890c482ff05fc4ba42038a422e940d28199215e432c115908c840343d487281ab21d507f62308682813b118404e409b88c2026a04cc4610131025e230809683f7118421441f988c210920f9c461084d022e230808a83e3118422441ef88c2111a0f6c47f18f507ae2408c7a83cf11f463d406580ca31ea0f1c47b18f5077e2428c7a83bb15dc63d41db8ae231ea0ecc47518f507562398c7a83a311c463d41c788de31ea0e2c46d18f506de2358c7a836b11a463d41b388ce31ea0d5c46518f506a62318c7a834f122463d41a5890631ea078c4fd01e1001e2038006834711e498d4031880e00c20b6c66d02d9004e0828012834359841f340b7873602da05ac6430169067e2e58d8c83371e8434f41198bda172c0d481191ab1066623b8c7a832f4964289819883270c2401d830e832315f463d418f8cca15342a58fe0831b3f74332854f21a5018e0318c7a831348b492541858ab2157c26d405b8cf6016c2f7845e82ff0bfc17a8b9482fb012ca53908f032505e60e1825082c706ec0b140bd807602f4210813682e32bb40b28cb6806f00dc2538c7a81d700b402791d50bde05c41e7807d00fe4f949a280150f0603aa0b8d2a30c3e559a0b7c03923924dcc26691ce82db12448ef416b9d960aa2033c06718f505a620592e6807f129401f8c7a82cf081c63d40b3a60e02ca06fc37907ca0eec6d280de82c7040c50141619f42130c7ce415f887e5abc21e415d8bde01420adc40127e905269ce805081bf451483e86ef01be108c36f868b0e4e1e3208dc5ed1add04660d18d6e807f00fc08d811902923d220acc27f16bd055e2e8805082ab1e1c02840e197ea0544070414f9dea068c77640a98a4e02a20a6c14d1dd23e441178f8e829b053477382311dc90536124823c82971a5c2724149823611b47a841439fe6591cae18f20823700fc08c848308d63d2a08cc487090a0cea01fcf4f2bfe1224239910c807701443bf803b007e325201dc03b028500fe181830718b200fc1c182d502360c1c62c82eb070a2044899880f11761e0c9e48149196e046466285c7290e2a64378907d0a7e32c208cc30718b24f241758d4f1982171ca4386f118562a1c6e9811917e905268998c591982171ca4386f1233632c483e8a86828700fc9e48303060e0bac3bf8c5915da0e0c1c2880f225a593465b85ef028613fc7e3811f1ae2052454c4143807e2bb41838c5907060bac1c2880f225a593465b85ef27ca1e0c63d806702963bf4094814320c21894a27414b825e3bf20a4c375077210240a3c8110fa241b20a1c11b268e04f61208c94824f0a741d8401d89fa007208fc59b267d046e08d811f024e190c6bd80b51b724f92093c11f0606049caa3813d023505069ef8f56827b1d5ca508224823f047c08d802f024600fc18381050c9a1d54916924b054604f41c18c58827b40a48168f810032409a093c11b0252047c07b81230f6600bc1e7828b273e049c38b84430e7a3d5c9e682992911049e017922d0c22168c1a1853d053245c4221411f825e046e08a803e822717f487b8ce721cd043682d810d2226153c7f2410d8a9615347f3403f807e280a084c39328dd041e0838ffd0c723fba083c63d0c7640fa081c1a70206067c0d68fd282073c140d18eee81fb40c445340f38b9a014201fc1c30252048c097805101ee1ecc94b81cd01da01c4181830701e606f401f8173028a10141908dff02460144097830727d204a40de807101ee1ecca6780f98062316207bc59d25d500fe01f92272b5a4b4207ad34f249503ce07681bd053a0a3c03b8101024604a40388303060e03d42ce85a10f664a5c96880f281eb0a741478077020201440918129025e0c0c18392270c22)))) (q (q (ReplayFast.packedGroup 6 0x2be02880c327ca01dc00381d7025603347af81e1042e40cc00f8625015e132464a41e1a02e35ec1269046819b01dc00380cd03a206ac0558d7b239208fc7fb41d780a2001c362821d03a7074c82181ab2069074e0db8199206504f6312813c8187370402893e500ee01c400380c30d8a184410e821a818701440038b1f236a030c90041c183a206ac8129305205906d60da9043034a411a0dac1b703a241420d9c051033a48fc0bc82ab1d6e145c10941b1836243240f58f2e8363069c0f38f28832b007c830415b82b601420a5c0510cea173c754814b0c55034689f8050819301442e78669019102ee6718050816f41740d7902e80d3167c0f08068810f39cc735854b1d0901a605b81c300a2169c1d785b10b5a00ec3b087632b4a02dc01c8493093203443ab8069196e34bc047822480d301a404380bb1ce5021e35e8d1b2366021a034ce111cee01a48d9822d1c7903462d385ad0e9e158c65b80d102a33b0c755854b1da903460ce8de71b0202846ec40bb8d7a346c123883b1c1902de05b8a03017636046f381ad19d502ee02885b1075e16b42d39499140600ec3b0875d093252c405d80d12ba6379c78e8d811bea15b41998bf081a301442d383af0b6216b401d949909fe00e41d680d1055902ee3ae86c11bde2c2c05d81511b01063e31f86470ead0636027931482cf128c0b341538ce6015622d8007009e0152098c04b0261015e02b8153041243120a3c18d1fd6051c793418d9c52092c3c541658d7e054c0b2824b046a06d485341658f4e06ac741415380ae08240f68f2a828f08b41228f1882370eec08d413f800e19b41a34091ac3a00ce003802f0065012602482a481130244044919c82771924221412f879e02cc9f18763266504b60ef81b703323cf2094d0e9016a4382019c0330275019e0338ef71e0e090c77d412384c656ac16f40f58bd20f9489193ee81d70d0c0d8817881cb063c0c640d384aa25d2030c2530622018477d40cd83aa07440d58efb203a35ec80a40c789fe0142061d2a30c3e001c07593868183001c09d40afa07606ac82440a7814e3c1481b81b52089029e12d81ed03aa40ca04ac3510005024e04991031e7e075487e4093812607b40da910a81273d1c0d58f4c80af09c4867403b8c1e3c32003c057196e055462c801f01da01442f78007050a00ec17580931a724f9409688bd1982025458380c707c604fa04ac3e501ea04fa049c03b04f20a1407680510bde0bac54380930b9a144c3c180952c16203c4088d711bfa336204acb07160a0394b134093950e00ec13c8007050a03b402882eb0f06024c5748b071f522c12049c1472c15015e04a8051014e04a445e80930076007c02b86c120ba00ec00f80570d82001c81781af1f4d024e02b801f0126001c01d827b017659345af87dd0fa235ac64a40a7822a001a02bc007014e025438b80c1085a0774457809302ca15140ce828500ae0aac7e94057814e014404a8717018210b42a2803b003e015c7ab80cd09fa04ba02bc007014e014404a8717018210b40ee88af09fa024c0b28545033a0a140948ec9018602bc01f819500ae3b643a9889e8187001c0ce8285280a3f4a060c05109fa170205fc0590205029e04a844d0126001c01d82eb014e593413c80be814f03b400f80070126055462d8a6718a6029c1f88c5c815f014427e8129007e1d4c2a9409585d6001c049803b02aa007c05780c1012a030c069803b1aca1b02069c051000e0a2477540c380a21a7413d80c31ead0306b2683bb017f44b4407960a812b0bac01d8155000e024c00f80af0442025407682eb007605540038093003e02bc0b285eb017e001c0b285eb07e20a0c82a8bf4817f02fc5a18a71070207fc2e58f8d20a902fe0aa80ed17b902be62d8b23012b03047074093812a024c1428a270eca034c003828500760bac0578d65017e048c1f2813f97ea4f0464a4123850a03b457840d38126034c1428a2681a7506c0284095850a007c58240938246007c057813f000e00ec0aa8b41050a0bac1c1809315d23b1c8374093800e0e0c01d815516820a1417580ed070a20443e892712992074c5728b09012a024c1f281dd01a504fe00382850076054c97e8ae8825f34fc22b803e824703b40288007050a05543c18acd156e2bc46e38aee81a7019c3e6409380761402003ca03000e034c049408398b232dc6608b5f150e020c66140d381a6070c02884fd01ee173c094807700e213849ef917081a700ec97e40af850a05545664093800e34dc04981c300a20a140aa8123025201c403581930282188c3a987550146095c0de409380a2173c27e924b041e00c408f81550076024c09181291a1201c4074819322e20504311869d252e0c949f8820b03ae1bc47de8c5b0ece22cc3fe8b39015e2f4a049c0510b9e13f4925803f27160702003ca03000e024c069812f038504ce9d592e12716459a069c05101ee04fc0aa803b0f06064c1ed81b301a6048c0bc40d387f204cc40e8077252e0404069413f8516014409f88b0851b3f6477a822f1fb50a2e0288289825222c2049c007140605e409781290246014401d811f01ee024c0c5929681270c6404983972a4d07964588050811f17bc8c9808f18f103d664a93a51981001e501800702aa064c0f280f502f10a1e3a9856283cb04bc0bc4007800e) (q (ReplayFast.packedGroup 6 0x432c86d81ed1e61030e75b816281530ccc1968200812705e400f90612546007c0bc91e10125026e12f809b034e07ac81b409ba0b607b481c409584ee069c0ec90448127189410b40858ea602ea00dc093025a024c00d8f4103523d22005c00702aa0c440c9866b012a141404d8085196e09c4007800b014d021604d87550cd6001c33780850aa6401c813822d04723fc4780804b264102162a2800702aa0c44414866f0cd6152c2a9900b2056001c11682391fea3c1414a808527c64d2204dc755012a030c0038155062209bc0c980ed0a0a20a4313867f039644ec1ff807918ce07dc42c92c5196e026c13683210152152c069821f1849034e3948c5d196a0ddc04f40a998ce32dc03c88590972029c02081db21fe3f1429591108083314c04e8201025241fc0208fba813b0df41bb8bca812b1d5404a811f011e14f404dc0b50385025630f80f3015610ec047c1d3027902160258f9500f9002e131936f0cde19a426a961d26e6002c0048109243d006e04981c703c643fa007c08d088a0574055827b0002144c34d829d04e2040404d400180020234222808f02810006047815d010a003c0468445042e1d5410f875300064eb47e48175033a006c0168343020e30945f8820500020254812408f94a60404017808f037a026e0ae94cf0ab6034a047c02f0db602d43ab408d82ba021406a818f0302023c33f809d011a01f4694802d01f2091c7f9408d81ee0224147808d205213cc817408d8a8a0674046904f01523e82046c07502ba03dc044828f051602142a2819d011a13cc82e408d813621348ca92b5049a091c2798f671ff2023480f409d811e063c0c0808901aa15140ce8199204a40dc81d862f0136214443e81fd0476093432b9005202a4ba481e408f81aa023c81c8dc102ba063c0c0811f050d023e0ae818f0302035408f819901b2023c24f844f00ea05740e081570b42167c07b8089051e0624042947d037a15840e7809d04aa1d5c32793530fca4e1c8a4900d1c560b4c80e41cf81fe25d46408f86813b259c04e9050811f05740e08275011d02762619064811f047c0478089039e15140ce81f11f4a149c01381fb104646fc04e81f1a1e2424c11690b4839f18f431b90968333063c0c080d502ba07040cc8dc10435066608f815d0ac61d4c10b418f81aa012c027806f0283050410b418181aa06740c08075031e06647dd8fb91f7e37040f38fc0833315140cc9025015240aa0ccd02d1b82409a0c7c18100ea4eb4016818f232637041124095812a40120c7c02d1fe201d49d6818f1f9208b4803418f80ea09220c0c15d010a01f4249849d037a411c06a9033033a151406a818f03020574042807d208a18cc054809b10a221f411d8fb1293a19540fe418fa1c2439c87480a91f750626289829281ab057404280d5046a1a1c98540d5805e03543288257031103560ae808527363fc406a815d010a4e6c81340d5816a0574042939b048e411a067c15d0b5650a434b81f10ac9023614b80cf01aa023414741418ea615a2007c00b001e01f207cd0ef03ce43b2069c0ab039e457a058c3b92c1502260448755016235fc08f808f044902c604482350e9e070c12580ab0276057404294570006034c32c40898112070c0de824b015608d409d815d010a047cac28343016200b43ab856128b102c60ae80b08113070c0ae811f011202c63a98dc10ac5022611a824b0156070c09d821b038606f412580ab046a04ec0ab849f0ac21d5c0c7859480ef3b044ba4071800e0c42035c007278500c60bc802180d601dc04285a302ba1164010820f0062085410b403180d6008403b820f011202140ae845900e24c1409e807700d602140ae8459011200841078071260a074a010c14100ee03e4035808502ba11640108217089600c40388ce90db60d0a010c0f900ee01c40588d7b24fe58743aa8020816302c40a0c15518b102c6044806b00ee02140ae8459016204f681b90450352413a058c08502ba03e4044806b00ee11640388007016204f40db8199218904f686681ab218d02c63aa8031027a02c41e79614827b0be45af40f9827a02140ae85990b46055467080f8827b001c044806b00ee02140ae845900e2050410e801f027a085a044c0c3010901460448050807700ec028408f811e014210dc21b00a1057e0af8050853b5a1c0284227844e014210ac21500a10a4e9898050846708cc028405b80b60142029c05300a105f60be80508523465c028428fa61a01420a0c14100a10a2e2c1805081fb03f402840f181e201420c4c18900a1047e08f805081ef03dc02840dd81ba0142010c02100a10a269f2805080f301e402840138026014200ec01d00a10a167c4805085074f3c028427b99ba0142107c20f00a109e68b8805084e333dc028425b9cce014212bd6b500a1092e9258050848b4b7c0284235a49a0142110d23d00a1084e91380508417467402842098be201420ffc5f300a1078627e805083af13e402841c18c220142073c60f00a1030e3068050815f174c02840ab8b9e0142042c05127ca01dc03880c3010a409c0e0902a810b014406193e500ee01c400380af208a0214362904f043a06a481b4085800e2c7c09580851af61172042c0511ec63e1404290450086001c80d8105042e02ac89f905f0576039c3da888125424174066c1951a7d) (ReplayFast.packedGroup 6 0x59c46e0866d0d12191400b8125028d005e00492e3022100266d1802101d6005c33980c70012008c01a80ab09ca4b0402c80cf25c100d6050810125ca46d46e692e102ba02ac08f85b4804719449b98e271f550026970815d014246d40048d0502dd0026b5e84cd2582002497080a1236a3734119806b0881005e00b91b501423c5a00bc017099a03ac01c82570ca200d41088e5d0c5619dc01d815d0466008ca29403b82aa4e2c32e80a1236a064c099815b0376040c4ec401781d6005c01d86511c4e09e201dc0a1236a050c54f80f50156092a00bc0a1236a209c0a1869d002e49fc54f81a503be3434096808f0cba4eac07c803b12e1023e0ef80a1034a343409684d10156155c047412d830a4e2a047c03b196e02240478a028257045c4ba40f5a7564e2c01d8cb681d702848da8f24818f192429a40ad847a25d2050c04f00ff4e6c247802f006201fa00dc4a10035005605084eb015a031c00a800900ea03d422c8206818f00bc00ac0ad025a00c499c80c70062003c05084eb002a06f2063c031018e028206bd37501d5028605680d7025602b406b819d0142430206bc0d70932406206bc13d203602b400791d501ad04f6056813f0282435486b813d03a200bc21f90cd0c3e0db20a0c0310a0904fe056808d02be111410340ad806202b465b800f027e406424e8504827f003c01880c6815b15148b6808b8ea6099c001407d893601f2013c037093e1114046808b004e3ecc7db823b25623eba045c445011a4ac41ae4027833a028401b813d093e067405690cb004e149c0fc808b0986131442690df1ee646541a781fb0c7a3faa056c445011a02b411d92b1213904f686a90c721ae42fc0568fb4814342f486180a11f6504e654f828d0a9e3d4c85d822f213104d617f80b1877202c4a748b068263031c05581c08257406c0958f98825b406c7cc9013025740740569014825304a40798ce92676070c24c81c081af405c0e8901c812b025406b412981fe4cea03dc00d0a0900460ff969500f607d4008817c80d30e6c03441238246049609280a7236a05b477c4125801e0e9a091c2170136111404683a6822303dc147410fa102421c2a5907e82173d6c816902903464092083c0070276472c7458e33026900ce0199440816b2a7c05a81a7051900ee0ef803b034a153c77a40f9828603e40a640ff8042070c017933881fb0c8c0db81df1e6a3c7c1168f1281eb00dc07a821681f3042c087826081eb111404640d981ea50548a840cd87ca324c9d78c24818f007c64a80cd018e280a066c155192a330406c8a87078e25d445187cf225a033457684eb18b2593465b815d023e35c4071c0ed1985036664a89751982055462c887300ba2d7a06ad64d225a203c6a540cd89d609144ba815518b23254543946d0fa220440668d2b1405033664a80c782aa316427580b312ea3304543946d0f9e44b40638c2b2b6e2bb40768cc30336044474740c792ea13ac0598a8728da1f444088cc10776038a059c28b000900560558213002a525c0a28155196e03b4247849b0166000c8d9822501da551c0b483cf2c0902ce06380b304e640aa063c52918d502ce8b58926802b09ec2d380ab042610bc0258155196e123c24d802f02e600544ba80c70ef202e407f827901661ac45fa95470e7e0814001854b204e411c1238ff0818f03dc1138311047a093a03ec02f018e280c01080ab0496001400f815504260a0c6618aed18b22a1c1dc8021196e17a44ba8e8117623fa46158cc11cc21c7caf0807c818f047c10a40c387f603540fb40c1812a3c1a05acef31de2079c77a40938a2603cc0ae869b0d0e01f2048c3110f5e064a033c021010100ee0d281df1ea5008601d809123aa024c00681b5007602448ea809300ce00bc0108007016a433c88792bb046e42c205ac093001a416c0e2904e8127019c01d80b51af603042d180928183019c01d82891af5024601d806702ba02441448a528123003411a408f834a077c0a7403b80ce003401980c1011e00ec01f93050122047c049c755254d023e07980ab26ed019e006808f001a04fc10b821b0077003400381c102ba04e2006c03b001a07840638067005e10fc035c0ed22e5019e03580c703c2001c01d803114064724033403b8076041c035c00d018e034201dc03b001901568da8122807700ec0638152801b01540f080c7239200ec00380cd001a2d7c049827e801b030c00681e1018e4724049806a819b001c0f080c700aa472401d91f505520562061c03114060784063803b001210f4061851303660024008800701fa40c409840c3818e0784004843d01e6565a02ac0c300aa033408340558076031c02a40c381b219e406391b503c2187c066803101f2041c21d843f04e200bc0614107818e085a07cc0c701b246d406681e10cf2187c07c843b042d03e606391b5006209c40bc80f303fe0784063812503ea05f4006843f26390336066866f01b3001c0bc812505c60362066c0c70d12001c01d88790c8a031c0f080cd0076001c0ac40d99efa2ec201dc0d9007604ac06380a726d2058a06cc03b0256031c04d403b818e0784003803b0256025409580c703c24dbc003803b01af3c1c82d81d5208d00ee96c86210462187c93f91c926ee116c785815d0a2600ec0e4839907560a9c06b40d587f6060c93740d38362))) (q (ReplayFast.packedGroup 6 0x2947cf4033805600a4010800d093e00d4125803320ca130c81c40358062280c00f80ed02aa00940078007256206341718f7d172a2f040b88aed17860e0c08d4033801a008424f802b005200c4501806d003200cc05b8fa6806703cc05785a10b3e12e40188a03003e05542618033046e401433d937901de0e0c81240298042001c0068025026e006407b8c9500a60a3c062822709362d7c074827d04864192012c00d024209e464a801f001a03b4010815502420064120848f093600ac01280290cb6003c0108105012e2bb462c8cc319820114126811a805341242638f5e804b003413c8f6520a21aa48324019801a008400381052032407c00c901d0052126c24a9015098618dc01a8f7f02423d6401281f31042210404c4035800e405c00690190042041404581ee8053001c80d8efb006a00a200cc007203600c400c8efb140600d60d68f988033001c80f800d203203dc010806d0032405c03f9015051e13ca00cc007203e003480c810500323dfc09082790d523d62019c031001a009c0b0400f806a03b40078031140600840aa81490342037462c8a87185636cc658400f804200347ff800f288601cc0194035801a0912016c03104a100ae0069029001a413c0068029035e3e82014c0311405002e1dc800a804700340039019202a13147ac401da0a240e42628f64803700ac0f24017833a019a007c1ff0185002e1e38c688013098c8bb82e307260122000c009006200040079083002e059c32292dd0d1205940058166801f00240078017aa8e04a49b9400f80120004007801b002e059c32292dd0d12002c17140178062005a00dc001001200c40688167002f00b499c400f806205540c9817f002a015a004c0310002002400b800f196e006c026866f1152007497b86891a7e00ac320951d0ea605dc011821f040a2fc2011c15503b6000c2a58bf118a60df4813401d802e002400d8fc92b6e00c402688a90cde05540eb80750046007403896350ef207a40c5401d8062005c004801b1f9256dc02688a9004601d40eb866f24260fe400a803d04c658d4140877905ca07a48ed401b802e002401881550156006c00a817f007a098c00e81d7039a126c109802305c609a416f80c9073a088a011c0512261007601880d105c60b841ff915a8037005c00480010036075c00e800b1a7d00760eb80d1003a05540c9875300e2098c1378031001e32dc33f84b90046456c7cd825d083605dc3aa8037021e00a401a90248053027c7df90e3015200a201bc21f2b6e055404e8c52806b56dc0aa81ab03b60102011c1d701a20554038803101220964084401d82aa01c401884d70cce51cc08480908037067403e815500e2044414f80f70521005e0048001002e006c3218753003a10c401880b30d0a569477c8023006e09ac01a814b05ba0b6c01f95df007a499c697803a807f02e405181be807b00c40aa80ac807732dc004801d2b4a3be40118001011500de0188155045205fc91b80e5196d00d601180010036190c135936509ba00c403b402382aa064c03882d11cb900760048001002e006c32186890cde03f4b334017801200040eb80a703ae190c344866f0016051a004c0010012005c01f84d702cd005e004803102aa02ac015800f037a012c12c81d7039a09ec10985a72a1e03a41068015032601c414d8779028a47141124009844a007400081d7001200c400b8015008e008c01a823f02563dba01ac03102563dd2011c031049a090c4ba81171ed5005e00e800103ae127c2178009039a01bc2198155001e32dc0c9807105960b341678779002e03a433c8035048e044c0438022806b003c65b810d02a2008e0a2812704f1007600080ff042d0026018803f03ae25d403280c080030004004801d004600dc05080350cf63c5a01cc3bb241500d601c803102aa000401b842f01420074011800903ae02ac3158017096200d42728089256100e60008037014200e413d815d08be02fc5014039800200740118037014219ec0048f16806f000400e81d701ee082a013c0e11405008e2468219041500760008023001200740aa8026806b01c40568f0e804f01c413d805b2401008e0aa8001003a0024038802300b609ea011cdc1028d00760008023004e19b4b1a801c804f008c06280090002075c2228027009e52ec04692b124020a7c3ef827a804f008c00081d7006d008e05080090002123405581d7019602e421784d300464ac478b402382ba5484228836712c5005e055862b2c6a5a5a004c001002e002200ec1d70221005e0eb80ab0cda1234322862b096218241a78290801300040eb8017000e007406280090a6e123c078401d81ee089a004c0170062001c00081d7018a05acb1a867b1e4a03dc004401782aa00040eb844501560074027848f005a576c04682132562063422f861f0422005c013817f05c6014407d401d8002075c01b803d085e10c47928e27252a09e200bc299052e0882004c1d7044e013c247801d2bb500060108001002e0024a12809a8003005c00491b5000247549d5938b196e02d454f81390a9e079c0d38f448003008400b80090002008c09180368047008400080230ce6005c0048155006900060408093000100d68da82030042034c0bf80350d22015413184d9120100d606980210159008e00b80092546026a00bc009236a) (q (ReplayFast.packedGroup 5 0x2ac079802300f6294c0e94001800a000c003801500be51f400e81bd2b6e00640aa80ed038201ec00082170492135c266807925a20c34b3087b3081e036c08e40019e720002006c007000a072c00c800f033a018c006807b002203b400b8f051dfa07740c88379221232dca218025032e30da014c255000d004e003815504a62a1c005815500263162008c00504f61d4c0088e592551004600180050156070413d81cb012a085c266802f0b6a5a54008855b03e9004e00f8cc1000e0ee4a74881107ca203c45d9479003e00a400981bd02f6518c65b4029800e0ee4a7488112266361489e86350fa2385c1f2880f117651e4a218cb70bd2036439088830ee9004e3e88a03000a001c1dc906f005209ec60c8013019900a6001808102290066001800509d604c2005ca8701c600a45768e2f003e0554a97912d101e0fc40058c59198253a444582eb00322d7a014c0e3150e2bb40aa8c59003e3304003801f02aa002c2f68e81140638741f885cb0232371c7048de517ea2ec4615947f16bd0076002801c804b001405581c10202025404d855926e1008e073904e80430014003802107ba0f840dc913708222f12010c00728f22a6200ec65d271607d2009cd1301be20442f48285196d003e0348de280130554009400582aa07fc5768003000e0824007831d02ba00240028cb703fe41a4724912d101e2a1c62c80b105d6249417b8019003e2f02007c209001e330a00cd12d101e1f74a60822b17e9003e001897518b2007c001815d001200140ff82090b32168c0078a87196233040cf88110269003e0ae8cb71fd2000c158815d001200141048a8718563304041958f025e2fd2004c0271406002408a400da09e3e840d79028801305740ff80032a820aaa003c9750007055400f8003001e00c40128a02800705e4010800d023e000c24a808480070084001801900a60654909800d046a092c0078107000e041464a9201069e0074011400380320034010824b02ae014c00180ed257d000e0108019005205e4029819500da003412581570d8201cc05e8187293a051401882350276098c08f8007020a20bc1718009072604849e29605000602ec24a8c950cb2007600e824d021500a60188027a47e280a00cc02d0042003408f800f0062055400f8a03003212543a980bb004b2bb462c8cc101aa32da00cc02b00620084501801f001a03b40aa8025020a00cc2478027049600648238f87008631646618cc1196e09941c18038803300640128033001a009c12580290972047c12180e91066551a013c03100320094010802b0066123c0138029097203cc06b402781e602bc0138fa51ef2) (ReplayFast.packedGroup 2 0x380010006002401340038006001c004800500364cf2002c0070012280c0aa805d00060184003400182aa316454380070026002c0aa8253000a001c000827b0032007c076800d04b6036c93b8c94801b008464a400187720064014800d140651f400e81c30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37479 : (runProg 6 (evenMask 217) (s37479,get4 s37479 0) p37479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h39 h56 h74 h80 h84 h92 h103 h108 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u17 := (R (R (R (R Z4633 u39 39) u56 56) u103 103) u120 120)
  have u81 := (R (R (R (R Z4634 u39 39) u56 56) u103 103) u120 120)
  have u33 := (R (R (R (R Z4635 u39 39) u56 56) u103 103) u120 120)
  have u97 := (R (R (R (R Z4636 u39 39) u56 56) u103 103) u120 120)
  have u20 := (R (R (R (R (R Z5393 u39 39) u56 56) u84 84) u103 103) u120 120)
  have good : Claims4 f s37479 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R (R Z7411 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u20 Z898 20),(R (R Z5030 u39 39) u103 103),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u93 Z1594 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2456 u64 64),(R Z6360 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z192 u84 84),Z3811,(R (R Z7515 u92 92) u108 108),(R Z192 u84 84)⟩,⟨Z1114,Z5164,Z1114,Z1114⟩,⟨Z1834,Z5768,Z1834,Z1834⟩,⟨(R u20 Z2644 20),(R Z6524 u92 92),(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R Z351 u103 103),Z4774,Z7735,(R Z351 u103 103)⟩,⟨Z1229,Z5305,Z1229,Z1229⟩,⟨(R (R Z2077 u103 103) u120 120),Z5994,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2970 u60 60),(R (R Z6784 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z548,Z4896,Z548,Z548⟩,⟨(R u20 Z1427 20),Z5519,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2264,(R (R (R Z6176 u16 16) u74 74) u80 80),Z2264,Z2264⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R (R Z7430 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R (R Z983 u81 81) u84 84),Z5061,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1730,Z5678,Z1730,Z1730⟩,⟨(R u113 Z2507 113),Z6396,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z262,Z3854,(R Z7571 u108 108),Z262⟩,⟨Z1139,(R (R Z5214 u39 39) u103 103),Z1139,Z1139⟩,⟨(R Z1866 u108 108),Z5801,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2743,Z6570,Z2743,Z2743⟩⟩,⟨⟨Z380,Z4813,Z380,Z380⟩,⟨(R u93 Z1293 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,(R Z6036 u74 74),Z2136,Z2136⟩,⟨Z3011,Z6810,Z3011,Z3011⟩⟩,⟨⟨Z568,Z4922,Z568,Z568⟩,⟨(R u93 Z1491 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3337,(R (R (R Z7194 u16 16) u74 74) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,(R (R Z7451 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u20 Z1001 20),Z5100,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1762 u97 97),Z5707,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2550 113),Z6434,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z287,Z3883,(R (R Z7636 u92 92) u108 108),Z287⟩,⟨Z1169,Z5249,Z1169,Z1169⟩,⟨Z1934,(R (R (R (R Z5833 u39 39) u56 56) u103 103) u120 120),Z1934,Z1934⟩,⟨(R Z2784 u120 120),(R Z6630 u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4839,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1356 u74 74) u92 92),Z5462,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R Z2187 u74 74),(R Z6076 u108 108),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u124 Z3035 124),(R Z6841 u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4969,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1507 29),(R (R Z5582 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2334 45),(R (R Z6293 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3399,(R (R Z7242 u74 74) u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3760,(R (R (R Z7471 u16 16) u80 80) u108 108),(R u20 Z158 20)⟩,⟨(R Z1065 u17 17),Z5131,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1818,Z5736,Z1818,Z1818⟩,⟨(R u49 Z2587 49),Z6484,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z308,Z4750,(R Z7688 u92 92),Z308⟩,⟨Z1196,Z5279,Z1196,Z1196⟩,⟨Z1972,(R Z5962 u74 74),Z1972,Z1972⟩,⟨(R u49 Z2907 49),Z6725,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z512,(R (R Z4864 u56 56) u120 120),Z512,Z512⟩,⟨Z1402,(R (R Z5486 u39 39) u103 103),Z1402,Z1402⟩,⟨Z2235,Z6124,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6938 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z5001,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u29 Z1555 29),Z5610,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,(R (R Z6318 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3464,Z7341,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R (R Z7415 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z926,Z5036,Z926,Z926⟩,⟨(R Z1627 u16 16),(R (R Z5655 u39 39) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6368,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3818,Z7522,(R u65 Z221 65)⟩,⟨Z1120,(R (R Z5170 u39 39) u103 103),Z1120,Z1120⟩,⟨Z1838,(R (R Z5775 u56 56) u120 120),Z1838,Z1838⟩,⟨(R (R Z2677 u84 84) u120 120),Z6536,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z356,Z4782,(R Z7752 u108 108),Z356⟩,⟨(R (R Z1249 u84 84) u120 120),Z5312,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6004 u108 108),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z2976 124),(R (R Z6788 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z555,Z4906,Z555,Z555⟩,⟨(R u29 Z1470 29),Z5526,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),(R Z6188 u74 74),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R (R Z7078 u16 16) u80 80),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R (R (R Z7436 u16 16) u80 80) u92 92),(R u1 Z45 1)⟩,⟨(R Z988 u81 81),Z5066,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1736 u33 33),(R (R Z5682 u39 39) u103 103),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2515 113),(R Z6408 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z267,Z3866,(R (R Z7581 u92 92) u108 108),Z267⟩,⟨Z1144,Z5221,Z1144,Z1144⟩,⟨Z1871,(R (R Z5813 u56 56) u120 120),Z1871,Z1871⟩,⟨(R Z2755 u56 56),Z6578,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z391,(R (R Z4818 u39 39) u103 103),Z391,Z391⟩,⟨Z1310,Z5444,Z1310,Z1310⟩,⟨Z2152,Z6048,Z2152,Z2152⟩,⟨Z3018,Z6819,Z3018,Z3018⟩⟩,⟨⟨Z575,(R (R Z4933 u56 56) u120 120),Z575,Z575⟩,⟨(R u93 Z1495 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),Z6246,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3355,(R (R (R Z7199 u16 16) u74 74) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R (R Z7456 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u20 Z1005 20),(R (R Z5111 u56 56) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5716,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2554 113),(R Z6450 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z291,Z4734,(R Z7645 u108 108),Z291⟩,⟨Z1173,Z5258,Z1173,Z1173⟩,⟨Z1943,Z5841,Z1943,Z1943⟩,⟨Z2802,(R Z6640 u108 108),Z2802,Z2802⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4845 u56 56) u120 120),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1360,Z5467,Z1360,Z1360⟩,⟨Z2193,Z6084,Z2193,Z2193⟩,⟨Z3043,(R Z6849 u108 108),Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4975 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z5590 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3427,(R (R Z7293 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z163,Z3764,(R (R Z7481 u16 16) u80 80),Z163⟩,⟨(R u93 Z1082 93),Z5141,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1822,(R (R Z5748 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2602 113),(R Z6498 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4756,(R Z7699 u92 92),(R Z325 u39 39)⟩,⟨Z1200,(R (R Z5285 u39 39) u103 103),Z1200,Z1200⟩,⟨Z1976,(R (R Z5970 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u113 Z2933 113),Z6742,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z524,Z4869,Z524,Z524⟩,⟨(R Z1409 u92 92),Z5492,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2239 u108 108),Z6132,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3181 u64 64),(R (R Z6944 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5008 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1565 29),Z5619,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2394 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3512,(R (R Z7398 u16 16) u80 80),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R (R Z7421 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5043 u56 56) u120 120),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5661,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6380,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3824,Z7533,(R u65 Z233 65)⟩,⟨Z1128,Z5177,Z1128,Z1128⟩,⟨Z1850,Z5788,Z1850,Z1850⟩,⟨(R u113 Z2708 113),(R Z6544 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z363,Z4801,(R Z7779 u108 108),Z363⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5427 u56 56) u120 120),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u45 Z2096 45),Z6014,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z2985 124),(R Z6795 u92 92),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z559,Z4911,Z559,Z559⟩,⟨(R u29 Z1483 29),(R (R Z5534 u39 39) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2302 45),(R Z6200 u74 74),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3320,Z7101,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R (R (R Z7442 u16 16) u80 80) u92 92),(R u65 Z67 65)⟩,⟨(R u20 Z993 20),Z5089,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1751,Z5687,Z1751,Z1751⟩,⟨(R u49 Z2524 49),Z6416,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z276,Z3875,(R Z7598 u108 108),Z276⟩,⟨Z1148,Z5234,Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R (R (R (R Z5819 u39 39) u56 56) u103 103) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,Z6588,Z2770,Z2770⟩⟩,⟨⟨(R Z400 u80 80),Z4825,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1323,Z5448,Z1323,Z1323⟩,⟨Z2159,(R Z6058 u92 92),Z2159,Z2159⟩,⟨(R u124 Z3026 124),Z6823,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z585,Z4955,Z585,Z585⟩,⟨(R u93 Z1499 93),(R (R (R (R Z5562 u39 39) u56 56) u103 103) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z6256,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3375,(R Z7218 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3730,(R (R Z7462 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u20 Z1009 20),(R (R Z5119 u39 39) u103 103),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1800,Z5724,Z1800,Z1800⟩,⟨(R u113 Z2558 113),Z6460,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z295,Z4740,Z7654,Z295⟩,⟨Z1181,(R (R Z5264 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1956,(R (R Z5849 u56 56) u120 120),Z1956,Z1956⟩,⟨Z2831,Z6656,Z2831,Z2831⟩⟩,⟨⟨Z471,Z4850,Z471,Z471⟩,⟨Z1369,Z5474,Z1369,Z1369⟩,⟨Z2205,Z6096,Z2205,Z2205⟩,⟨(R u124 Z3080 124),(R Z6863 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z671,(R (R Z4987 u56 56) u120 120),Z671,Z671⟩,⟨(R u93 Z1532 93),Z5598,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2358 109),(R (R Z6304 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3452,(R (R Z7299 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z178,Z3771,(R Z7490 u92 92),Z178⟩,⟨Z1098,Z5147,Z1098,Z1098⟩,⟨Z1826,Z5754,Z1826,Z1826⟩,⟨(R u113 Z2612 113),(R (R Z6506 u92 92) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z332,(R (R Z4764 u56 56) u120 120),(R (R Z7712 u92 92) u108 108),Z332⟩,⟨Z1204,(R (R Z5291 u39 39) u103 103),Z1204,Z1204⟩,⟨Z2048,Z5978,Z2048,Z2048⟩,⟨Z2946,Z6769,Z2946,Z2946⟩⟩,⟨⟨Z539,(R (R Z4877 u39 39) u103 103),Z539,Z539⟩,⟨Z1414,Z5498,Z1414,Z1414⟩,⟨Z2244,(R Z6142 u108 108),Z2244,Z2244⟩,⟨Z3209,Z6974,Z3209,Z3209⟩⟩,⟨⟨Z767,Z5014,Z767,Z767⟩,⟨(R u29 Z1569 29),(R (R Z5625 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3531,(R (R Z7402 u16 16) u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3619,(R (R Z7426 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u20 Z941 20),(R (R Z5052 u56 56) u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z5672 u39 39) u103 103),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2496 49),Z6390,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z255,Z3843,Z7555,Z255⟩,⟨Z1134,(R (R Z5189 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1857,(R (R Z5795 u39 39) u103 103),Z1857,Z1857⟩,⟨(R u113 Z2720 113),Z6554,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z372,Z4806,Z372,Z372⟩,⟨(R u93 Z1281 93),Z5433,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z6022,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2990,Z6806,Z2990,Z2990⟩⟩,⟨⟨Z563,Z4915,Z563,Z563⟩,⟨(R u93 Z1487 93),Z5541,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),(R Z6216 u74 74),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3325,(R (R (R Z7190 u16 16) u74 74) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3668,(R (R Z7447 u16 16) u80 80),Z88⟩,⟨(R u20 Z997 20),Z5093,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1756,(R (R Z5694 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u49 Z2530 49),(R Z6424 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z283,Z3879,Z7618,Z283⟩,⟨Z1155,(R (R Z5243 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1924,(R (R Z5826 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2780,(R Z6604 u108 108),Z2780,Z2780⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4834 u56 56) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1330,(R (R Z5456 u39 39) u103 103),Z1330,Z1330⟩,⟨(R Z2183 u108 108),Z6066,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3031 124),(R (R Z6832 u92 92) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R (R Z612 u74 74) u80 80) u92 92),Z4960,(R (R (R Z612 u74 74) u80 80) u92 92),(R (R (R Z612 u74 74) u80 80) u92 92)⟩,⟨(R u29 Z1503 29),(R (R Z5568 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2330 45),(R Z6268 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3390,(R (R Z7238 u74 74) u92 92),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3741,(R (R Z7466 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),Z5126,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R (R (R Z5728 u39 39) u56 56) u103 103) u120 120),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2577 49),Z6472,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z299,Z4744,Z7662,Z299⟩,⟨Z1190,(R (R Z5273 u56 56) u120 120),Z1190,Z1190⟩,⟨Z1966,(R (R Z5871 u56 56) u120 120),Z1966,Z1966⟩,⟨(R (R Z2837 u103 103) u120 120),Z6694,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z477,Z4857,Z477,Z477⟩,⟨Z1381,Z5480,Z1381,Z1381⟩,⟨Z2230,(R (R Z6112 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6934 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4994 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2362 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3458,Z7314,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3794,(R Z7501 u92 92),(R Z188 u84 84)⟩,⟨Z1105,(R (R Z5157 u39 39) u103 103),Z1105,Z1105⟩,⟨Z1830,(R (R Z5762 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u113 Z2616 113),(R Z6516 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z347,Z4770,(R Z7718 u92 92),Z347⟩,⟨(R u20 Z1212 20),(R (R Z5299 u56 56) u120 120),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2067,(R Z5986 u92 92),Z2067,Z2067⟩,⟨Z2964,(R (R Z6780 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨Z544,(R (R Z4882 u39 39) u103 103),Z544,Z544⟩,⟨Z1419,Z5508,Z1419,Z1419⟩,⟨Z2253,Z6156,Z2253,Z2253⟩,⟨(R u128 Z3246 128),(R (R (R Z7038 u16 16) u74 74) u80 80),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R Z774 u80 80),Z5023,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2424 109),Z6350,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3559,(R (R Z7406 u16 16) u80 80),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R (R (R Z7412 u16 16) u80 80) u92 92),(R u1 Z4 1)⟩,⟨Z900,(R (R (R (R Z5032 u39 39) u56 56) u103 103) u120 120),Z900,Z900⟩,⟨(R u93 Z1595 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2457 u16 16),Z6362,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z193 u84 84),Z3813,(R Z7516 u92 92),(R Z193 u84 84)⟩,⟨Z1116,(R (R Z5165 u39 39) u103 103),Z1116,Z1116⟩,⟨Z1835,(R (R Z5770 u56 56) u120 120),Z1835,Z1835⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6526 u92 92),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4776 u39 39) u103 103),(R Z7741 u108 108),(R Z352 u103 103)⟩,⟨Z1230,Z5306,Z1230,Z1230⟩,⟨(R Z2078 u103 103),Z5996,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2972 u60 60),(R (R Z6785 u16 16) u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z550,(R (R Z4899 u56 56) u120 120),Z550,Z550⟩,⟨(R u20 Z1430 20),Z5521,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2266 u60 60),(R Z6180 u74 74),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R Z7074 u16 16) u80 80),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R (R Z7432 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R (R Z984 u81 81) u84 84),Z5062,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1733 u33 33),Z5679,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2508 113),Z6402,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z263,Z3855,Z7572,Z263⟩,⟨Z1140,Z5215,Z1140,Z1140⟩,⟨(R Z1868 u108 108),(R (R Z5803 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2751,Z6572,Z2751,Z2751⟩⟩,⟨⟨Z385,Z4814,Z385,Z385⟩,⟨(R u93 Z1299 93),Z5441,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2139,(R (R Z6042 u16 16) u80 80),Z2139,Z2139⟩,⟨Z3012,(R Z6811 u108 108),Z3012,Z3012⟩⟩,⟨⟨Z569,Z4926,Z569,Z569⟩,⟨(R u93 Z1492 93),(R (R Z5551 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),Z6238,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3339,(R (R (R (R Z7195 u16 16) u74 74) u80 80) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3708,(R (R Z7453 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u20 Z1002 20),Z5101,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1763 u97 97),(R (R Z5709 u39 39) u103 103),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2551 113),Z6436,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z288,Z3885,(R Z7637 u92 92),Z288⟩,⟨Z1170,(R (R Z5254 u56 56) u120 120),Z1170,Z1170⟩,⟨Z1936,(R (R (R (R Z5834 u39 39) u56 56) u103 103) u120 120),Z1936,Z1936⟩,⟨Z2785,(R Z6632 u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u1 Z420 1),Z4840,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1357 u74 74) u92 92),Z5463,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R (R Z2188 u74 74) u108 108),Z6078,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3037,Z6842,Z3037,Z3037⟩⟩,⟨⟨(R (R (R (R Z617 u74 74) u80 80) u92 92) u108 108),(R (R Z4971 u39 39) u103 103),(R (R (R (R Z617 u74 74) u80 80) u92 92) u108 108),(R (R (R (R Z617 u74 74) u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1508 29),(R (R Z5583 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2335 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3417,(R (R Z7243 u74 74) u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z159,Z3761,(R (R (R Z7472 u16 16) u80 80) u108 108),Z159⟩,⟨(R u93 Z1070 93),Z5136,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,Z5737,Z1819,Z1819⟩,⟨(R u49 Z2589 49),Z6488,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z314,Z4751,(R (R Z7690 u92 92) u108 108),Z314⟩,⟨Z1197,(R (R Z5281 u56 56) u120 120),Z1197,Z1197⟩,⟨Z1973,(R Z5964 u74 74),Z1973,Z1973⟩,⟨(R u49 Z2908 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z518,Z4866,Z518,Z518⟩,⟨Z1406,(R (R Z5487 u39 39) u103 103),Z1406,Z1406⟩,⟨(R Z2236 u108 108),(R Z6126 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z721 u80 80),Z5003,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5613 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),(R (R Z6320 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3465,(R (R Z7346 u92 92) u108 108),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R (R (R Z7416 u16 16) u80 80) u108 108),(R u65 Z20 65)⟩,⟨Z927,(R (R Z5038 u56 56) u120 120),Z927,Z927⟩,⟨(R Z1628 u64 64),Z5656,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6374 u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3820,(R Z7524 u108 108),(R u65 Z226 65)⟩,⟨Z1122,(R (R Z5171 u39 39) u103 103),Z1122,Z1122⟩,⟨Z1845,Z5777,Z1845,Z1845⟩,⟨(R u49 Z2682 49),Z6538,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z357,Z4783,(R Z7769 u108 108),Z357⟩,⟨(R (R Z1250 u84 84) u120 120),Z5418,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),Z6006,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2979,(R (R Z6791 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z556,Z4908,Z556,Z556⟩,⟨(R u29 Z1473 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),(R (R Z6190 u74 74) u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3317,(R (R Z7080 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),(R u65 Z62 65)⟩,⟨(R u20 Z990 20),(R (R Z5069 u56 56) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1737 u33 33),(R (R (R (R Z5683 u39 39) u56 56) u103 103) u120 120),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6410,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z269,Z3868,(R Z7582 u92 92),Z269⟩,⟨Z1145,Z5224,Z1145,Z1145⟩,⟨(R u45 Z1879 45),Z5816,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2757 u56 56),Z6580,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z392,Z4821,Z392,Z392⟩,⟨Z1316,Z5445,Z1316,Z1316⟩,⟨Z2156,Z6050,Z2156,Z2156⟩,⟨(R Z3022 u60 60),Z6820,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z579,Z4936,Z579,Z579⟩,⟨(R u93 Z1496 93),(R (R Z5559 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),Z6248,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3359,(R (R (R Z7200 u16 16) u74 74) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R (R Z7458 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u20 Z1006 20),Z5113,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1789 u33 33),(R (R Z5717 u39 39) u103 103),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2555 113),(R Z6452 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z4736,Z7646,Z292⟩,⟨Z1175,Z5259,Z1175,Z1175⟩,⟨Z1948,Z5842,Z1948,Z1948⟩,⟨Z2805,(R Z6644 u108 108),Z2805,Z2805⟩⟩,⟨⟨Z460,Z4847,Z460,Z460⟩,⟨Z1363,(R (R Z5469 u56 56) u120 120),Z1363,Z1363⟩,⟨Z2197,Z6090,Z2197,Z2197⟩,⟨Z3044,Z6850,Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4977,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),Z5591,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2339 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3434,(R (R Z7295 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z172,Z3765,(R (R Z7484 u16 16) u80 80),Z172⟩,⟨(R u93 Z1083 93),Z5142,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1823,(R (R Z5749 u56 56) u120 120),Z1823,Z1823⟩,⟨(R u113 Z2603 113),(R Z6500 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z328,Z4757,(R Z7702 u92 92),Z328⟩,⟨Z1201,(R (R Z5286 u39 39) u103 103),Z1201,Z1201⟩,⟨Z2030,(R (R Z5972 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u113 Z2934 113),(R (R (R Z6749 u16 16) u74 74) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z525,(R (R Z4872 u56 56) u120 120),Z525,Z525⟩,⟨(R Z1410 u92 92),Z5493,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2240 u108 108),Z6134,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3182 u64 64),(R Z6948 u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z5010,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2395 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3524,(R (R Z7399 u16 16) u80 80),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R (R (R Z7423 u16 16) u80 80) u92 92),(R u65 Z28 65)⟩,⟨(R (R Z933 u81 81) u84 84),Z5045,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5662,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z6382,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3825,(R Z7546 u108 108),Z244⟩,⟨Z1131,(R (R Z5179 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1851,(R (R Z5789 u39 39) u103 103),Z1851,Z1851⟩,⟨(R u113 Z2713 113),Z6546,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z365,Z4802,Z7785,Z365⟩,⟨Z1254,Z5430,Z1254,Z1254⟩,⟨(R u109 Z2110 109),Z6016,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2986 124),Z6797,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z560,Z4912,Z560,Z560⟩,⟨(R u93 Z1484 93),Z5536,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),(R (R Z6208 u74 74) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3321,Z7110,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R (R Z7444 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u20 Z994 20),Z5090,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1752,(R (R Z5689 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u49 Z2525 49),Z6418,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z277,Z3876,Z7606,Z277⟩,⟨Z1151,Z5235,Z1151,Z1151⟩,⟨(R u109 Z1906 109),(R (R Z5821 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,Z6594,Z2777,Z2777⟩⟩,⟨⟨(R Z401 u80 80),Z4827,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1327,(R (R Z5450 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2161,(R Z6060 u92 92),Z2161,Z2161⟩,⟨(R u124 Z3028 124),(R Z6829 u92 92),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4957,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1500,(R (R Z5564 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2326 109),Z6258,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3378,(R (R Z7227 u74 74) u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R (R Z7463 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u20 Z1010 20),Z5120,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1801,(R (R Z5725 u39 39) u103 103),Z1801,Z1801⟩,⟨Z2574,Z6464,Z2574,Z2574⟩⟩,⟨⟨Z296,Z4741,Z7658,Z296⟩,⟨Z1183,Z5266,Z1183,Z1183⟩,⟨Z1957,Z5852,Z1957,Z1957⟩,⟨(R (R Z2834 u103 103) u120 120),Z6664,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z472,(R (R Z4851 u39 39) u103 103),Z472,Z472⟩,⟨Z1370,Z5475,Z1370,Z1370⟩,⟨Z2209,(R Z6102 u74 74),Z2209,Z2209⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6872,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4990,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2359 109),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3454,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z180,Z3773,(R Z7494 u108 108),Z180⟩,⟨Z1099,(R (R Z5149 u39 39) u103 103),Z1099,Z1099⟩,⟨Z1827,(R (R Z5757 u56 56) u120 120),Z1827,Z1827⟩,⟨(R u113 Z2613 113),(R (R Z6508 u92 92) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z334,Z4766,(R (R Z7713 u92 92) u108 108),Z334⟩,⟨(R u20 Z1206 20),(R (R Z5294 u56 56) u120 120),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5980,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2952,(R Z6772 u108 108),Z2952,Z2952⟩⟩,⟨⟨Z541,(R (R Z4878 u39 39) u103 103),Z541,Z541⟩,⟨(R u20 Z1415 20),(R (R Z5499 u56 56) u120 120),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2247,Z6146,Z2247,Z2247⟩,⟨(R Z3234 u64 64),Z6976,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5017 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3536,(R (R Z7403 u16 16) u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3620,(R (R (R Z7427 u16 16) u80 80) u108 108),(R u1 Z37 1)⟩,⟨Z979,(R (R Z5053 u56 56) u120 120),Z979,Z979⟩,⟨Z1712,Z5673,Z1712,Z1712⟩,⟨(R u49 Z2499 49),Z6391,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z256,Z3845,(R Z7567 u92 92),Z256⟩,⟨Z1135,Z5192,Z1135,Z1135⟩,⟨Z1860,Z5796,Z1860,Z1860⟩,⟨Z2731,Z6556,Z2731,Z2731⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4809 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1286 93),Z5434,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6024,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2991,(R Z6807 u92 92),Z2991,Z2991⟩⟩,⟨⟨Z564,(R (R Z4917 u56 56) u120 120),Z564,Z564⟩,⟨(R u93 Z1488 93),(R (R Z5543 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),(R Z6218 u74 74),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3327,(R (R (R (R Z7191 u16 16) u74 74) u80 80) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R (R Z7448 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u20 Z998 20),(R (R Z5094 u39 39) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1759 u97 97),Z5697,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2531 49),Z6426,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z284,Z3880,Z7621,Z284⟩,⟨Z1158,Z5245,Z1158,Z1158⟩,⟨Z1925,(R (R Z5827 u39 39) u103 103),Z1925,Z1925⟩,⟨(R Z2781 u120 120),Z6606,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z405 u80 80),Z4836,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1342,Z5457,Z1342,Z1342⟩,⟨(R (R Z2184 u74 74) u108 108),Z6068,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u124 Z3032 124),(R Z6833 u92 92),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R Z4962 u56 56) u120 120),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u29 Z1504 29),Z5571,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),Z6272,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3393,(R (R Z7239 u74 74) u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R (R (R Z7468 u16 16) u80 80) u108 108),(R u65 Z130 65)⟩,⟨(R u29 Z1050 29),Z5127,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5730 u39 39) u103 103),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2578 49),Z6476,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,Z4745,(R Z7667 u108 108),Z300⟩,⟨Z1192,Z5276,Z1192,Z1192⟩,⟨Z1967,Z5954,Z1967,Z1967⟩,⟨(R (R Z2838 u103 103) u120 120),Z6696,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z478,Z4858,Z478,Z478⟩,⟨Z1383,(R (R Z5481 u39 39) u103 103),Z1383,Z1383⟩,⟨Z2231,Z6114,Z2231,Z2231⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z696,Z4995,Z696,Z696⟩,⟨Z1552,Z5606,Z1552,Z1552⟩,⟨(R u109 Z2363 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3460,Z7326,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z189,Z3795,(R Z7505 u108 108),Z189⟩,⟨Z1107,Z5158,Z1107,Z1107⟩,⟨Z1831,(R (R (R (R Z5764 u39 39) u56 56) u103 103) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2617 113),(R Z6518 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4771,(R Z7724 u92 92),(R Z348 u103 103)⟩,⟨(R u20 Z1213 20),Z5301,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2069,(R Z5988 u92 92),Z2069,Z2069⟩,⟨Z2965,(R (R Z6781 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z545,(R (R Z4885 u56 56) u120 120),Z545,Z545⟩,⟨(R u20 Z1421 20),Z5509,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2255,Z6162,Z2255,Z2255⟩,⟨Z3263,(R (R Z7068 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z776,(R (R Z5025 u56 56) u120 120),Z776,Z776⟩,⟨(R u93 Z1591 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,Z6354,Z2435,Z2435⟩,⟨Z3564,(R (R Z7407 u16 16) u80 80),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R (R Z7413 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z901,(R (R Z5034 u39 39) u103 103),Z901,Z901⟩,⟨Z1604,Z5652,Z1604,Z1604⟩,⟨(R (R Z2458 u16 16) u64 64),Z6364,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3814,(R Z7517 u92 92),(R u1 Z195 1)⟩,⟨Z1117,(R (R Z5166 u39 39) u103 103),Z1117,Z1117⟩,⟨Z1836,Z5772,Z1836,Z1836⟩,⟨(R u124 Z2662 124),(R Z6528 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z353,Z4777,Z7742,Z353⟩,⟨Z1235,(R (R Z5308 u56 56) u120 120),Z1235,Z1235⟩,⟨(R (R Z2079 u103 103) u120 120),Z5998,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z2973 124),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z551,(R (R Z4900 u56 56) u120 120),Z551,Z551⟩,⟨(R u29 Z1468 29),(R (R Z5524 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2267 u60 60),(R Z6182 u74 74),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R (R (R Z7434 u16 16) u80 80) u92 92),(R u1 Z42 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z5064,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1734 u33 33),(R (R Z5680 u39 39) u103 103),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2511 113),Z6404,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z264,Z3856,(R Z7578 u92 92),Z264⟩,⟨Z1142,(R (R Z5218 u56 56) u120 120),Z1142,Z1142⟩,⟨(R Z1869 u108 108),Z5806,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2752,(R Z6574 u108 108),Z2752,Z2752⟩⟩,⟨⟨Z386,Z4815,Z386,Z386⟩,⟨(R Z1304 u81 81),Z5442,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2150,(R (R Z6044 u16 16) u80 80),Z2150,Z2150⟩,⟨Z3016,Z6812,Z3016,Z3016⟩⟩,⟨⟨Z573,(R (R Z4929 u39 39) u103 103),Z573,Z573⟩,⟨(R u93 Z1493 93),Z5552,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),Z6240,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,(R (R (R Z7196 u16 16) u74 74) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3710,(R (R (R Z7454 u16 16) u80 80) u108 108),(R u1 Z103 1)⟩,⟨(R u20 Z1003 20),Z5106,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1765,Z5711,Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z6440,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z289,Z3886,Z7643,Z289⟩,⟨Z1171,Z5256,Z1171,Z1171⟩,⟨Z1937,(R (R Z5837 u39 39) u103 103),Z1937,Z1937⟩,⟨(R Z2786 u120 120),(R Z6636 u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4841 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1358 u74 74),Z5464,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨Z3038,Z6846,Z3038,Z3038⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4972,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1509 29),Z5586,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2336 45),(R (R Z6295 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3422,(R (R Z7258 u74 74) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3762,(R (R Z7474 u16 16) u80 80),(R u20 Z160 20)⟩,⟨(R u93 Z1076 93),Z5137,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1820,(R (R Z5739 u56 56) u120 120),Z1820,Z1820⟩,⟨(R u49 Z2590 49),(R Z6494 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z317,Z4753,(R Z7694 u92 92),Z317⟩,⟨Z1198,Z5283,Z1198,Z1198⟩,⟨Z1974,Z5966,Z1974,Z1974⟩,⟨(R u113 Z2927 113),Z6734,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z519,Z4867,Z519,Z519⟩,⟨(R Z1407 u92 92),Z5488,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2237 u108 108),(R Z6128 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3158,(R (R Z6940 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z5004 u39 39) u103 103),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u29 Z1557 29),(R (R Z5617 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3467,Z7364,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R (R Z7417 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R (R Z930 u81 81) u84 84),Z5040,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5657,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u128 Z2469 128),(R Z6376 u108 108),(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3821,Z7525,(R u65 Z227 65)⟩,⟨Z1124,(R (R Z5174 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1847,(R (R Z5784 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u49 Z2688 49),Z6540,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z359,Z4799,Z7770,Z359⟩,⟨(R Z1251 u120 120),Z5420,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2083,Z6008,Z2083,Z2083⟩,⟨(R u124 Z2983 124),Z6793,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z557,Z4909,Z557,Z557⟩,⟨(R u29 Z1474 29),Z5530,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),(R (R Z6192 u74 74) u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3318,Z7082,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R (R (R Z7438 u16 16) u80 80) u92 92),(R u65 Z64 65)⟩,⟨(R u20 Z991 20),Z5071,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1749,(R (R Z5685 u39 39) u103 103),Z1749,Z1749⟩,⟨Z2522,Z6412,Z2522,Z2522⟩⟩,⟨⟨Z270,Z3873,(R Z7583 u92 92),Z270⟩,⟨Z1146,(R (R Z5227 u39 39) u103 103),Z1146,Z1146⟩,⟨(R u45 Z1880 45),(R (R Z5817 u39 39) u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2768,Z6584,Z2768,Z2768⟩⟩,⟨⟨Z395,(R (R Z4822 u56 56) u120 120),Z395,Z395⟩,⟨Z1321,(R (R Z5446 u39 39) u103 103),Z1321,Z1321⟩,⟨Z2157,Z6052,Z2157,Z2157⟩,⟨(R Z3023 u60 60),Z6821,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z580,Z4953,Z580,Z580⟩,⟨(R u93 Z1497 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),(R Z6250 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3372,(R Z7210 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3726,(R (R Z7459 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u20 Z1007 20),Z5114,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R Z1791 u33 33) u39 39),Z5718,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2556 113),Z6456,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z293,Z4738,Z7652,Z293⟩,⟨Z1179,(R (R Z5260 u39 39) u103 103),Z1179,Z1179⟩,⟨Z1951,(R (R Z5843 u56 56) u120 120),Z1951,Z1951⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6646 u108 108),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z465,Z4848,Z465,Z465⟩,⟨Z1364,Z5471,Z1364,Z1364⟩,⟨Z2198,Z6092,Z2198,Z2198⟩,⟨Z3051,(R Z6856 u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4980,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2356 109),(R (R Z6302 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3437,(R (R (R Z7296 u16 16) u80 80) u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z174,Z3767,(R (R Z7486 u16 16) u80 80),Z174⟩,⟨(R Z1091 u81 81),(R (R Z5144 u56 56) u120 120),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1824,Z5752,Z1824,Z1824⟩,⟨(R u113 Z2604 113),(R Z6502 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z329,(R (R Z4760 u39 39) u103 103),(R (R Z7705 u92 92) u108 108),Z329⟩,⟨(R u20 Z1202 20),(R (R (R (R Z5288 u39 39) u56 56) u103 103) u120 120),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2041,Z5974,Z2041,Z2041⟩,⟨(R u113 Z2939 113),(R Z6758 u74 74),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z531,Z4874,Z531,Z531⟩,⟨(R Z1411 u92 92),(R (R Z5495 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2241,Z6136,Z2241,Z2241⟩,⟨Z3183,(R Z6952 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R Z748 u16 16),Z5011,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),Z5623,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3527,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3617,(R (R Z7424 u16 16) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z934 u81 81),Z5046,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u128 Z1641 128),(R (R Z5664 u39 39) u103 103),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u49 Z2491 49),Z6384,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z247,Z3830,(R Z7547 u108 108),Z247⟩,⟨Z1132,Z5182,Z1132,Z1132⟩,⟨Z1854,(R (R (R (R Z5792 u39 39) u56 56) u103 103) u120 120),Z1854,Z1854⟩,⟨(R u113 Z2714 113),Z6548,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z366,Z4804,(R Z7797 u108 108),Z366⟩,⟨(R u29 Z1255 29),Z5431,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),Z6018,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2987 124),(R Z6799 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z561,(R (R Z4913 u39 39) u103 103),Z561,Z561⟩,⟨(R u93 Z1485 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),(R Z6210 u74 74),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3323,(R (R (R Z7173 u16 16) u74 74) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R (R Z7445 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u20 Z995 20),Z5091,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1753,Z5691,Z1753,Z1753⟩,⟨(R u49 Z2527 49),Z6420,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z281,Z3877,(R Z7612 u108 108),Z281⟩,⟨Z1152,Z5238,Z1152,Z1152⟩,⟨(R u109 Z1917 109),(R (R Z5822 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2778,Z6596,Z2778,Z2778⟩⟩,⟨⟨Z402,(R (R Z4830 u39 39) u103 103),Z402,Z402⟩,⟨Z1328,Z5452,Z1328,Z1328⟩,⟨Z2170,Z6062,Z2170,Z2170⟩,⟨(R u124 Z3029 124),(R Z6830 u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4958 u39 39) u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5565 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),Z6260,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3384,(R Z7230 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R (R Z7464 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u20 Z1011 20),(R (R Z5123 u56 56) u120 120),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1811,(R (R Z5726 u39 39) u103 103),Z1811,Z1811⟩,⟨Z2575,(R Z6468 u108 108),Z2575,Z2575⟩⟩,⟨⟨Z297,Z4742,(R Z7660 u108 108),Z297⟩,⟨Z1184,Z5267,Z1184,Z1184⟩,⟨Z1962,(R (R Z5858 u56 56) u120 120),Z1962,Z1962⟩,⟨(R Z2835 u120 120),Z6668,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z475,Z4852,Z475,Z475⟩,⟨Z1376,(R (R Z5477 u56 56) u120 120),Z1376,Z1376⟩,⟨Z2212,Z6108,Z2212,Z2212⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z6886 u16 16) u80 80),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4991,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1534 93),Z5601,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3455,(R (R Z7301 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z182,Z3774,Z7495,Z182⟩,⟨Z1101,(R (R Z5153 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1828,Z5760,Z1828,Z1828⟩,⟨(R u113 Z2614 113),(R Z6510 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z340,Z4767,(R (R Z7715 u92 92) u108 108),Z340⟩,⟨(R u20 Z1207 20),Z5296,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R (R Z2055 u39 39) u56 56),Z5982,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2953,Z6773,Z2953,Z2953⟩⟩,⟨⟨Z542,(R (R (R (R Z4879 u39 39) u56 56) u103 103) u120 120),Z542,Z542⟩,⟨Z1416,(R (R Z5504 u56 56) u120 120),Z1416,Z1416⟩,⟨Z2249,Z6148,Z2249,Z2249⟩,⟨(R Z3235 u64 64),(R Z6986 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5021 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1581 93),(R (R (R (R Z5628 u39 39) u56 56) u103 103) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2420 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3540,(R (R (R Z7404 u16 16) u80 80) u108 108),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3632,(R (R Z7428 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z980,Z5056,Z980,Z980⟩,⟨Z1723,Z5674,Z1723,Z1723⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6392,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z258,Z3852,Z7568,Z258⟩,⟨Z1136,Z5208,Z1136,Z1136⟩,⟨Z1863,(R (R Z5798 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2734,Z6560,Z2734,Z2734⟩⟩,⟨⟨(R Z378 u16 16),Z4811,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1287 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z6030,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2997,Z6808,Z2997,Z2997⟩⟩,⟨⟨Z565,Z4919,Z565,Z565⟩,⟨(R u93 Z1489 93),Z5545,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),(R Z6220 u74 74),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3331,(R (R (R Z7192 u16 16) u74 74) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3689,(R (R Z7449 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u20 Z999 20),Z5095,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1760 u97 97),(R (R Z5703 u56 56) u120 120),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2532 49),Z6428,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z285,Z3881,(R Z7633 u92 92),Z285⟩,⟨Z1164,Z5246,Z1164,Z1164⟩,⟨Z1927,(R (R (R (R Z5828 u39 39) u56 56) u103 103) u120 120),Z1927,Z1927⟩,⟨(R Z2782 u120 120),Z6616,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z406,Z4837,Z406,Z406⟩,⟨(R (R Z1354 u74 74) u92 92),Z5458,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R (R Z2185 u74 74) u108 108),Z6070,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u124 Z3033 124),Z6839,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R (R (R Z614 u74 74) u80 80) u92 92) u108 108),Z4964,(R (R (R (R Z614 u74 74) u80 80) u92 92) u108 108),(R (R (R (R Z614 u74 74) u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1505 29),Z5575,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),Z6280,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3395,(R (R Z7240 u74 74) u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3758,(R (R (R Z7469 u16 16) u80 80) u108 108),Z139⟩,⟨(R u29 Z1051 29),Z5129,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1815 u97 97),(R (R Z5731 u39 39) u103 103),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2579 49),Z6478,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z302,(R (R Z4747 u56 56) u120 120),(R Z7671 u108 108),Z302⟩,⟨Z1193,(R (R Z5277 u39 39) u103 103),Z1193,Z1193⟩,⟨Z1969,Z5956,Z1969,Z1969⟩,⟨Z2893,(R (R Z6716 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z479,(R (R Z4860 u39 39) u103 103),Z479,Z479⟩,⟨Z1400,(R (R Z5482 u39 39) u103 103),Z1400,Z1400⟩,⟨Z2232,Z6118,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6936 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z4998 u56 56) u120 120),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1553,Z5607,Z1553,Z1553⟩,⟨(R u109 Z2364 109),(R (R Z6315 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3462,Z7334,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3799,Z7506,(R Z190 u84 84)⟩,⟨Z1108,(R (R Z5161 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1832,(R (R Z5766 u39 39) u103 103),Z1832,Z1832⟩,⟨Z2626,(R Z6520 u92 92),Z2626,Z2626⟩⟩,⟨⟨(R Z349 u103 103),Z4772,Z7733,(R Z349 u103 103)⟩,⟨Z1215,Z5302,Z1215,Z1215⟩,⟨Z2071,Z5990,Z2071,Z2071⟩,⟨Z2966,(R (R (R Z6782 u16 16) u80 80) u92 92),Z2966,Z2966⟩⟩,⟨⟨Z546,Z4887,Z546,Z546⟩,⟨(R u20 Z1424 20),(R (R Z5513 u39 39) u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2257,Z6164,Z2257,Z2257⟩,⟨(R u128 (R u124 Z3291 124) 128),(R (R Z7069 u16 16) u80 80),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z883,Z5028,Z883,Z883⟩,⟨(R u93 Z1592 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2440,Z6356,Z2440,Z2440⟩,⟨Z3566,(R (R Z7408 u16 16) u80 80),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3591,(R (R Z7414 u16 16) u80 80),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z908 u17 17),(R (R Z5035 u39 39) u103 103),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1606,Z5654,Z1606,Z1606⟩,⟨(R (R Z2459 u16 16) u64 64),Z6366,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z207 1),Z3816,(R Z7520 u92 92),(R u1 Z207 1)⟩,⟨Z1119,(R (R (R (R Z5168 u39 39) u56 56) u103 103) u120 120),Z1119,Z1119⟩,⟨Z1837,Z5773,Z1837,Z1837⟩,⟨(R u124 Z2668 124),Z6534,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z354,(R (R Z4780 u56 56) u120 120),(R Z7748 u108 108),Z354⟩,⟨Z1241,(R (R Z5309 u56 56) u120 120),Z1241,Z1241⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6002 u108 108),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z2975 124),(R (R Z6787 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z554,Z4903,Z554,Z554⟩,⟨(R u29 Z1469 29),Z5525,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2268 u60 60),(R Z6184 u74 74),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z7076 u16 16) u80 80),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R (R (R Z7435 u16 16) u80 80) u92 92),(R u1 Z44 1)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5065 u39 39) u103 103),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1735 u33 33),(R (R Z5681 u39 39) u103 103),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2512 113),(R Z6406 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z265,Z3861,(R Z7579 u92 92),Z265⟩,⟨Z1143,Z5220,Z1143,Z1143⟩,⟨(R Z1870 u108 108),(R (R Z5812 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2754,(R Z6576 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z389,Z4817,Z389,Z389⟩,⟨Z1307,Z5443,Z1307,Z1307⟩,⟨Z2151,Z6046,Z2151,Z2151⟩,⟨Z3017,(R Z6818 u92 92),Z3017,Z3017⟩⟩,⟨⟨Z574,Z4930,Z574,Z574⟩,⟨(R u93 Z1494 93),Z5553,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),Z6244,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3352,(R (R (R Z7197 u16 16) u74 74) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R (R Z7455 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u20 Z1004 20),(R (R Z5107 u39 39) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z5713 u56 56) u120 120),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2553 113),Z6444,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z290,Z4733,Z7644,Z290⟩,⟨Z1172,Z5257,Z1172,Z1172⟩,⟨Z1940,(R (R Z5839 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2787,(R Z6638 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z452 65),Z4842,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5466,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨Z2192,Z6082,Z2192,Z2192⟩,⟨Z3042,Z6848,Z3042,Z3042⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4973,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1510 29),Z5587,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2337 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3424,(R Z7284 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3763,(R (R Z7477 u16 16) u80 80),(R u20 Z161 20)⟩,⟨(R u93 Z1077 93),(R (R Z5140 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,Z5741,Z1821,Z1821⟩,⟨(R u49 Z2591 49),(R Z6496 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4755,(R (R Z7698 u92 92) u108 108),(R Z323 u39 39)⟩,⟨Z1199,Z5284,Z1199,Z1199⟩,⟨Z1975,Z5968,Z1975,Z1975⟩,⟨(R u113 Z2928 113),Z6735,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z522,(R (R Z4868 u39 39) u103 103),Z522,Z522⟩,⟨(R Z1408 u92 92),(R (R Z5490 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2238 u108 108),Z6130,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3180 u64 64),(R (R Z6941 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z724,Z5005,Z724,Z724⟩,⟨(R u29 Z1564 29),Z5618,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3495,Z7386,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R (R Z7419 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R (R Z931 u81 81) u84 84),Z5041,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5659 u56 56) u120 120),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u128 Z2475 128),Z6378,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R Z7532 u108 108),(R u65 Z232 65)⟩,⟨Z1125,Z5176,Z1125,Z1125⟩,⟨Z1848,(R (R Z5785 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u49 Z2693 49),(R Z6542 u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z360,Z4800,(R Z7776 u108 108),Z360⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z5423 u39 39) u103 103),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u45 Z2084 45),Z6012,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2984 124),Z6794,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z558,Z4910,Z558,Z558⟩,⟨(R u29 Z1477 29),Z5531,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),(R Z6198 u74 74),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3319,Z7089,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,(R (R (R Z7439 u16 16) u80 80) u92 92),(R u65 Z65 65)⟩,⟨(R u20 Z992 20),Z5072,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1750,(R (R Z5686 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u49 Z2523 49),Z6414,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z275,Z3874,Z7591,Z275⟩,⟨Z1147,(R (R Z5231 u56 56) u120 120),Z1147,Z1147⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z5818 u39 39) u103 103),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2769,Z6586,Z2769,Z2769⟩⟩,⟨⟨Z398,Z4824,Z398,Z398⟩,⟨Z1322,Z5447,Z1322,Z1322⟩,⟨Z2158,Z6056,Z2158,Z2158⟩,⟨(R Z3024 u60 60),(R Z6822 u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z581,Z4954,Z581,Z581⟩,⟨(R u93 Z1498 93),(R (R Z5561 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),(R Z6252 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3373,(R Z7215 u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3729,(R (R (R Z7461 u16 16) u80 80) u108 108),(R u65 Z118 65)⟩,⟨(R u20 Z1008 20),Z5115,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1799,Z5723,Z1799,Z1799⟩,⟨(R u113 Z2557 113),Z6458,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z294,Z4739,(R Z7653 u108 108),Z294⟩,⟨Z1180,Z5261,Z1180,Z1180⟩,⟨Z1954,(R (R Z5848 u56 56) u120 120),Z1954,Z1954⟩,⟨Z2828,(R Z6648 u108 108),Z2828,Z2828⟩⟩,⟨⟨Z466,Z4849,Z466,Z466⟩,⟨Z1368,(R (R Z5473 u39 39) u103 103),Z1368,Z1368⟩,⟨Z2199,Z6094,Z2199,Z2199⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6857,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4983 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5597,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),(R (R Z6303 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3451,(R (R Z7298 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z176,Z3769,Z7489,Z176⟩,⟨Z1095,Z5146,Z1095,Z1095⟩,⟨Z1825,(R (R Z5753 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2605 113),(R Z6504 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z331,Z4761,(R Z7706 u92 92),Z331⟩,⟨Z1203,(R (R Z5290 u39 39) u103 103),Z1203,Z1203⟩,⟨Z2045,Z5976,Z2045,Z2045⟩,⟨Z2942,(R (R Z6764 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z536,(R (R Z4876 u39 39) u103 103),Z536,Z536⟩,⟨Z1412,Z5497,Z1412,Z1412⟩,⟨Z2243,Z6138,Z2243,Z2243⟩,⟨(R u128 Z3195 128),Z6953,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z750,(R (R Z5013 u39 39) u103 103),Z750,Z750⟩,⟨(R u29 Z1568 29),Z5624,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3528,(R (R Z7401 u16 16) u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3618,(R (R Z7425 u16 16) u80 80),Z35⟩,⟨Z936,(R (R Z5047 u56 56) u120 120),Z936,Z936⟩,⟨(R u128 Z1647 128),(R (R Z5668 u56 56) u120 120),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u49 Z2492 49),Z6386,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z249,Z3842,Z7552,Z249⟩,⟨Z1133,(R (R Z5188 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1856,(R (R Z5794 u39 39) u103 103),Z1856,Z1856⟩,⟨(R u113 Z2719 113),Z6552,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z369,(R (R Z4805 u39 39) u103 103),Z369,Z369⟩,⟨(R Z1278 u17 17),Z5432,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u109 Z2116 109),Z6020,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),Z6800,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z562,Z4914,Z562,Z562⟩,⟨(R u93 Z1486 93),Z5540,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2312 45),(R Z6212 u74 74),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3324,(R (R (R Z7188 u16 16) u74 74) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3665,(R (R (R Z7446 u16 16) u80 80) u108 108),(R Z87 u74 74)⟩,⟨(R u20 Z996 20),Z5092,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1755,Z5692,Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R Z6422 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z282,Z3878,(R Z7613 u108 108),Z282⟩,⟨Z1154,(R (R Z5239 u39 39) u103 103),Z1154,Z1154⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R (R (R Z5824 u39 39) u56 56) u103 103) u120 120),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2779,(R Z6602 u108 108),Z2779,Z2779⟩⟩,⟨⟨(R Z403 u80 80),Z4831,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1329,Z5453,Z1329,Z1329⟩,⟨Z2179,Z6064,Z2179,Z2179⟩,⟨(R u124 Z3030 124),(R Z6831 u92 92),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4959,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1502 29),Z5566,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,(R Z6266 u108 108),Z2329,Z2329⟩,⟨Z3385,(R Z7232 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R (R Z7465 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1042,Z5125,Z1042,Z1042⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5727 u39 39) u103 103),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2576 49),Z6470,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z298,(R (R Z4743 u39 39) u103 103),Z7661,Z298⟩,⟨Z1186,(R (R Z5269 u39 39) u103 103),Z1186,Z1186⟩,⟨Z1963,(R (R Z5859 u56 56) u120 120),Z1963,Z1963⟩,⟨(R (R Z2836 u103 103) u120 120),Z6680,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z476,(R (R Z4855 u56 56) u120 120),Z476,Z476⟩,⟨Z1380,Z5479,Z1380,Z1380⟩,⟨Z2229,(R (R Z6110 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z6932 u16 16) u80 80),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4993,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1535 93),Z5602,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3456,(R (R Z7305 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z185,Z3793,Z7496,Z185⟩,⟨Z1102,Z5156,Z1102,Z1102⟩,⟨Z1829,(R (R Z5761 u39 39) u103 103),Z1829,Z1829⟩,⟨(R u113 Z2615 113),(R Z6512 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z343,Z4769,(R (R Z7716 u92 92) u108 108),Z343⟩,⟨Z1209,Z5297,Z1209,Z1209⟩,⟨(R Z2056 u56 56),Z5984,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2963,(R (R Z6779 u16 16) u80 80),Z2963,Z2963⟩⟩,⟨⟨Z543,(R (R Z4881 u39 39) u103 103),Z543,Z543⟩,⟨(R u20 Z1418 20),(R (R Z5505 u56 56) u120 120),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2251,Z6154,Z2251,Z2251⟩,⟨(R u128 Z3242 128),Z7011,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z773 u80 80),Z5022,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5630 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3555,(R (R Z7405 u16 16) u80 80),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3633,(R (R Z7429 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z981,Z5058,Z981,Z981⟩,⟨Z1729,(R (R Z5676 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u113 Z2506 113),Z6394,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z261,Z3853,Z7570,Z261⟩,⟨Z1137,Z5211,Z1137,Z1137⟩,⟨(R Z1865 u108 108),Z5800,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2742,Z6564,Z2742,Z2742⟩⟩,⟨⟨(R Z379 u16 16),Z4812,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1292 93),Z5436,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2133 u97 97),(R Z6034 u74 74),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2999,Z6809,Z2999,Z2999⟩⟩,⟨⟨Z567,Z4920,Z567,Z567⟩,⟨(R u93 Z1490 93),Z5546,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),(R Z6224 u74 74),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3333,(R (R (R Z7193 u16 16) u74 74) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3690,(R (R Z7450 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u20 Z1000 20),(R (R Z5098 u56 56) u120 120),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1761 u97 97),(R (R Z5704 u56 56) u120 120),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2549 113),Z6432,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z286,Z3882,(R Z7635 u92 92),Z286⟩,⟨Z1167,Z5247,Z1167,Z1167⟩,⟨Z1928,(R (R Z5831 u39 39) u103 103),Z1928,Z1928⟩,⟨(R Z2783 u120 120),Z6624,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4838,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1355 u92 92),(R (R Z5460 u56 56) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6074 u108 108),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u124 Z3034 124),Z6840,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),Z4965,(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,⟨(R u29 Z1506 29),Z5576,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2333 45),Z6286,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3397,(R (R (R Z7241 u74 74) u92 92) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3759,(R (R (R Z7470 u16 16) u80 80) u108 108),Z141⟩,⟨(R u29 Z1057 29),(R (R Z5130 u39 39) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z5734 u56 56) u120 120),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2586 49),Z6480,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z305,Z4749,Z7673,Z305⟩,⟨Z1195,Z5278,Z1195,Z1195⟩,⟨Z1971,Z5958,Z1971,Z1971⟩,⟨(R u49 Z2895 49),(R Z6724 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z483,Z4861,Z483,Z483⟩,⟨Z1401,(R (R (R (R Z5484 u39 39) u56 56) u103 103) u120 120),Z1401,Z1401⟩,⟨Z2233,Z6120,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6937 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5000,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5609 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2365 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3463,(R Z7336 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3810,(R Z7513 u92 92),(R Z191 u84 84)⟩,⟨Z1111,Z5163,Z1111,Z1111⟩,⟨Z1833,(R (R Z5767 u39 39) u103 103),Z1833,Z1833⟩,⟨Z2628,(R Z6522 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R Z350 u103 103),Z4773,(R Z7734 u108 108),(R Z350 u103 103)⟩,⟨(R u20 Z1218 20),(R (R Z5303 u56 56) u120 120),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2074,Z5992,Z2074,Z2074⟩,⟨(R Z2969 u60 60),(R (R Z6783 u16 16) u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z547,Z4888,Z547,Z547⟩,⟨Z1425,(R (R Z5517 u56 56) u120 120),Z1425,Z1425⟩,⟨Z2260,(R (R (R Z6174 u16 16) u74 74) u80 80),Z2260,Z2260⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z7070 u16 16) u80 80),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z5029 u39 39) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1593 93),Z5642,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2446,(R Z6358 u92 92),Z2446,Z2446⟩,⟨Z3570,(R (R Z7409 u16 16) u80 80),Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37479 ok37479)
